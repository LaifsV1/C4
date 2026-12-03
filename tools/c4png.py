"""C4 to PNG and back, one pixel per command as a 3-bit colour (black pads).
    python3 c4png.py prog.c4 [scale] > prog.png
    python3 c4png.py prog.png > prog.c4"""
import sys, zlib, struct, math
C = ' >+-[].,'


def chunk(k, d):
    return struct.pack('>I', len(d)) + k + d + struct.pack('>I', zlib.crc32(k + d))


def encode(src, s):
    p = [C.index(c) for c in src if c in C[1:]]
    w = max(1, math.ceil(len(p) ** .5)); p += [0] * (-len(p) % w)
    px = lambda c: bytes(255 * (c >> i & 1) for i in (2, 1, 0)) * s
    rows = b''.join((b'\0' + b''.join(map(px, p[y:y + w]))) * s for y in range(0, len(p), w))
    head = struct.pack('>IIBBBBB', w * s, len(p) // w * s, 8, 2, 0, 0, 0)
    return (b'\x89PNG\r\n\x1a\n' + chunk(b'IHDR', head) + chunk(b'tEXt', b'c4scale\0%d' % s)
            + chunk(b'IDAT', zlib.compress(rows, 9)) + chunk(b'IEND', b''))


def decode(png):
    w, i, d, s = struct.unpack('>I', png[16:20])[0], 8, b'', 1
    while i < len(png):
        n, = struct.unpack('>I', png[i:i + 4])
        k, b = png[i + 4:i + 8], png[i + 8:i + 8 + n]; i += 12 + n
        if k == b'IDAT': d += b
        if k == b'tEXt' and b[:8] == b'c4scale\0': s = int(b[8:])
    raw, r = zlib.decompress(d), 1 + 3 * w
    return ''.join(C[sum((raw[y * r + 1 + 3 * x + j] > 127) << 2 - j for j in range(3))]
                   for y in range(0, len(raw) // r, s) for x in range(0, w, s)).replace(' ', '')


f = open(sys.argv[1], 'rb').read()
if f[:4] == b'\x89PNG': print(decode(f))
else: sys.stdout.buffer.write(encode(f.decode(), int((sys.argv[2:] or [1])[0])))
