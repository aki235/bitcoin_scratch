from __future__ import annotations
from dataclasses import dataclass
import random
import os
from dotenv import load_dotenv

from utils.hash_functions import gen_sha256_with_variable_scope_protector_to_not_pollute_global_namespace, gen_ripemd160_with_variable_scope_protector_to_not_pollute_global_namespace

load_dotenv('.env')

# curve, point, Gの定義
# secp256k1を利用
@dataclass
class Curve:
    p: int
    a: int
    b: int

bitcoin_curve = Curve(
    p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
    a = 0x0000000000000000000000000000000000000000000000000000000000000000, # a = 0
    b = 0x0000000000000000000000000000000000000000000000000000000000000007, # b = 7
)

@dataclass
class Point:
    curve: Curve
    x: int
    y: int

G = Point(
    bitcoin_curve,
    x = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    y = 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8,
)

@dataclass
class Generator:
    G: Point
    n: int

bitcoin_gen = Generator(
    G = G,
    n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
)


# 秘密鍵の設定
secret_key = int(os.getenv('SECRET_KEY'))
secret_key = secret_key % bitcoin_gen.n
assert 1 <= secret_key < bitcoin_gen.n


# 公開鍵の生成
INF = Point(None, None, None)

def extended_euclidean_algorithm(a, b):
    """Returns (gcd, x, y) s.t. a*x + b*y = gcd"""
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        quotient = old_r // r
        old_r, r = r, old_r - quotient * r
        old_s, s = s, old_s - quotient * s
        old_t, t = t, old_t - quotient * t
    return old_r, old_s, old_t

def inv(n, p):
    """
    Returns modular multiplicate inverse m s.t. (n * m) == 1 (mod p)
    gcd=1のときしかmは存在しない
    """
    gcd, x, y = extended_euclidean_algorithm(n, p)
    return x % p

def elliptic_curve_addition(self, other: Point) -> Point:
    if self == INF:
        return other
    if other == INF:
        return self
    
    if self.x == other.x and self.y != other.y:
        return INF
    
    if self.x == other.x: # self.y = other.y is guaranteed
        m = (3 * self.x**2 + self.curve.a) * inv(2 * self.y, self.curve.p)
    else:
        m = (self.y - other.y) * inv(self.x - other.x, self.curve.p)
    
    rx = (m**2 - self.x - other.x) % self.curve.p
    ry = (-(m*(rx - self.x) + self.y)) % self.curve.p
    return Point(self.curve, rx, ry)

Point.__add__ = elliptic_curve_addition

def double_and_add(self, k: int) -> Point:
    assert isinstance(k, int) and k >= 0
    result = INF
    append = self
    while k:
        if k & 1:
            result += append
        append += append
        k >>= 1
    return result

Point.__rmul__ = double_and_add

public_key = secret_key * G


# アドレスの生成
sha256 = gen_sha256_with_variable_scope_protector_to_not_pollute_global_namespace()
ripemd160 = gen_ripemd160_with_variable_scope_protector_to_not_pollute_global_namespace()

alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'

def b58encode(b: bytes) -> str:
    assert len(b) == 25 # version is 1 byte, pkb_hash 20 bytes, checksum 4 bytes
    n = int.from_bytes(b, 'big')
    chars = []
    while n:
        n, i = divmod(n, 58)
        chars.append(alphabet[i])
    # special case handle the leading 0 bytes... ¯\_(ツ)_/¯
    num_leading_zeros = len(b) - len(b.lstrip(b'\x00'))
    res = num_leading_zeros * alphabet[0] + ''.join(reversed(chars))
    return res

class PublicKey(Point):
    @classmethod
    def from_point(cls, pt: Point):
        return cls(pt.curve, pt.x, pt.y)
    
    def encode(self, compressed, hash160=False):
        if compressed:
            prefix = b'\x02' if self.y % 2 == 0 else b'\x03'
            pkb = prefix + self.x.to_bytes(32, 'big')
        else:
            pkb = b'\x04' + self.x.to_bytes(32, 'big') + self.y.to_bytes(32, 'big')
        return ripemd160(sha256(pkb)) if hash160 else pkb
    
    def address(self, net: str, compressed: bool) -> str:
        pkb_hash = self.encode(compressed=compressed, hash160=True)
        
        version = {'main': b'\x00', 'test': b'\x6f'}
        ver_pkb_hash = version[net] + pkb_hash

        checksum = sha256(sha256(ver_pkb_hash))[:4]

        byte_address = ver_pkb_hash + checksum

        b58check_address = b58encode(byte_address)
        return b58check_address

address = PublicKey.from_point(public_key).address(net='test', compressed=True)


print("Our first Bitcoin identity:")
print("1. secret key: ", secret_key)
print("2. public key: ", (public_key.x, public_key.y))
print("3. Bitcoin address: ", address)


# 2つめのアドレス作成
secret_key2 = int(os.getenv('SECRET_KEY_2'))
secret_key2 = secret_key2 % bitcoin_gen.n
assert 1 <= secret_key2 < bitcoin_gen.n
public_key2 = secret_key2 * G
address2 = PublicKey.from_point(public_key2).address(net='test', compressed=True)

print("Our second Bitcoin identity:")
print("1. secret key: ", secret_key2)
print("2. public key: ", (public_key2.x, public_key2.y))
print("3. Bitcoin address: ", address2)


# トランザクション作成
@dataclass
class TxIn:
    prev_tx: bytes
    prev_index: int
    script_sig: Script = None
    sequence: int = 0xffffffff

tx_in = TxIn(
    prev_tx = bytes.fromhex('fcc71f72c4db58d03cdd51978773d0e33010034102c442346cbb4523cc402b49'),
    prev_index = 1,
    script_sig = None,
)

@dataclass
class TxOut:
    amount: int
    script_pubkey: Script = None

tx_out1 = TxOut(
    amount = 50000
)
tx_out2 = TxOut(
    amount = 47500
)

def encode_int(i, nbytes, encoding='little'):
    return i.to_bytes(nbytes, encoding)

def encode_varint(i):
    """ encode a (possibly but rarely large) integer into bytes with a super simple compression scheme """
    if i < 0xfd:
        return bytes([i])
    elif i < 0x10000:
        return b'\xfd' + encode_int(i, 2)
    elif i < 0x100000000:
        return b'\xfe' + encode_int(i, 4)
    elif i < 0x10000000000000000:
        return b'\xff' + encode_int(i, 8)
    else:
        raise ValueError("integer too large: %d" % (i, ))
    
@dataclass
class Script:
    cmds: List[Union[int, bytes]]

    def encode(self):
        out = []
        for cmd in self.cmds:
            if isinstance(cmd, int):
                out += [encode_int(cmd, 1)]
            elif isinstance(cmd, bytes):
                length = len(cmd)
                assert length < 75

                out += [encode_int(length, 1), cmd]

        ret = b''.join(out)
        return encode_varint(len(ret)) + ret
    
out1_pkb_hash = PublicKey.from_point(public_key2).encode(compressed=True, hash160=True)
out1_script = Script([118, 169, out1_pkb_hash, 136, 172]) # アウトプット1: 2nd walletに送る分

out2_pkb_hash = PublicKey.from_point(public_key).encode(compressed=True, hash160=True)
out2_script = Script([118, 169, out2_pkb_hash, 136, 172]) # アウトプット2: 自分に送り返す分

tx_out1.script_pubkey = out1_script
tx_out2.script_pubkey = out2_script

# 作成したトランザクションのエンコード(署名用)
@dataclass
class Tx:
    version: int
    tx_ins: List[TxIn]
    tx_outs: List[TxOut]
    locktime: int = 0

    def encode(self, sig_index=-1) -> bytes:
        out = []

        out += [encode_int(self.version, 4)]

        out += [encode_varint(len(self.tx_ins))]
        if sig_index == -1:
            out += [tx_in.encode() for tx_in in self.tx_ins]
        else:
            out += [tx_in.encode(script_override=(sig_index == i))
                    for i, tx_in in enumerate(self.tx_ins)]
        
        out += [encode_varint(len(self.tx_outs))]
        out += [tx_out.encode() for tx_out in self.tx_outs]

        out += [encode_int(self.locktime, 4)]
        out += [encode_int(1, 4) if sig_index != -1 else b'']
        return b''.join(out)

def txin_encode(self, script_override=None):
    out = []
    out += [self.prev_tx[::-1]]
    out += [encode_int(self.prev_index, 4)]

    if script_override is None:
        out += [self.script_sig.encode()]
    elif script_override is True:
        out += [self.prev_tx_script_pubkey.encode()]
    elif script_override is False:
        out += [Script([]).encode()]
    else:
        raise ValueError("script_override must be one of None|True|False")
    
    out += [encode_int(self.sequence, 4)]
    return b''.join(out)

TxIn.encode = txin_encode

def txout_encode(self):
    out = []
    out += [encode_int(self.amount, 8)]
    out += [self.script_pubkey.encode()]
    return b''.join(out)

TxOut.encode = txout_encode

tx = Tx(
    version = 1,
    tx_ins = [tx_in],
    tx_outs = [tx_out1, tx_out2],
)

source_script = Script([118, 169, out2_pkb_hash, 136, 172])
# print("recall out2_pkb_hash is just raw bytes of the hash of public_key: ", out2_pkb_hash.hex())
# print(source_script.encode().hex()) # we can get the bytes of the script_pubkey now

tx_in.prev_tx_script_pubkey = source_script

message = tx.encode(sig_index = 0)
message.hex()


# デジタル署名
@dataclass
class Signature:
    r: int
    s: int

def sign(secret_key: int, message) -> Signature:
    n = bitcoin_gen.n

    z = int.from_bytes(sha256(sha256(message)), 'big')

    sk = random.randrange(1, n)
    P = sk * bitcoin_gen.G

    r = P.x
    s = inv(sk, n) * (z + secret_key * r) % n
    if s > n / 2:
        s = n - s
    
    sig = Signature(r, s)
    return sig

def verify(public_key: Point, message: bytes, sig: Signature) -> bool:
    pass

random.seed(int.from_bytes(sha256(message)), 'big')
sig = sign(secret_key, message)
# print(sig)



# ブロードキャスト
def signature_encode(self) -> bytes:
    """DERエンコーディング"""
    def dern(n):
        nb = n.to_bytes(32, byteorder='big')
        nb = nb.lstrip(b'\x00')
        nb = (b'\x00' if nb[0] >= 0x80 else b'') + nb
        return nb
    
    rb = dern(self.r)
    sb = dern(self.s)
    content = b''.join([bytes([0x02, len(rb)]), rb, bytes([0x02, len(sb)]), sb])
    frame = b''.join([bytes([0x30, len(content)]), content])
    return frame

Signature.encode = signature_encode
sig_bytes = sig.encode()
# sig_bytes.hex()
sig_bytes_and_type = sig_bytes + b'\x01'

pubkey_bytes = PublicKey.from_point(public_key).encode(compressed=True, hash160=False)

script_sig = Script([sig_bytes_and_type, pubkey_bytes])
tx_in.script_sig = script_sig

def tx_id(self) -> str:
    return sha256(sha256(self.encode()))[::-1].hex()
Tx.id = tx_id

rawtx_hex = tx.encode().hex() # これをhttps://blockstream.info/testnet/tx/push に貼り付け



# トランザクションの確認
raw = bytes.fromhex(tx.encode().hex())
import hashlib
def dsha(b): return hashlib.sha256(hashlib.sha256(b).digest()).digest()
txid = dsha(raw)[::-1].hex() # このアドレスをhttps://blockstream.info/testnet/ で確認
print(txid)


# 