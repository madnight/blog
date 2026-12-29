"""Stage pinned browser compilers. Only Init is required by Sluice."""
import gzip
import hashlib
import io
from pathlib import Path
import subprocess
import tarfile

root = Path(__file__).resolve().parents[1]
dest = root / 'source/js/sluice/tools'
dest.mkdir(exist_ok=True)
cache = root / 'cache/sluice'
cache.mkdir(parents=True, exist_ok=True)
raw = 'https://raw.githubusercontent.com/'
llvm = raw + 'binji/wasm-clang/648c4a89997a351eef75cdaec3ef5b89d4937dec/'
lean = raw + 'leanprover/lean4/38f3c0c45b8df6da2652faff6dcaa15afb5a6981/'


def fetch(url, sha):
    path = cache / sha
    if not path.exists() or hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        subprocess.run(['curl', '-fsSL', '--retry', '3', url, '-o', path], check=True)
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise ValueError(f'Checksum mismatch: {url}')
    return path


def pack(name, data):
    (dest / (name + '.gz')).write_bytes(gzip.compress(data, compresslevel=5, mtime=0))


bundle = fetch('https://registry.npmjs.org/lean4-wasm/-/lean4-wasm-0.0.0.tgz',
               '3657f4dce75f011e34594bd9d02ad16fba68b38d57219ddc6ec0d12d90ba5921')
with tarfile.open(bundle) as npm:
    for name in ['lean.js', 'lean.wasm']:
        data = npm.extractfile('package/' + name).read()
        if name == 'lean.js':
            # Emscripten scans the entire export table on each dlsym.
            # The compiler loads no side modules, so its symbol order is fixed.
            data = data.replace(b'Object.keys(lib.exports).indexOf(symbol)',
                                b'(lib.symIndex??=new Map(Object.keys(lib.exports).map((s,i)=>[s,i]))).get(symbol)??-1')
            data = data.replace(b'Object.keys(symDict)[symbolIndex]',
                                b'(lib.symNames??=Object.keys(symDict))[symbolIndex]')
        pack(name, data)
    library = npm.extractfile('package/lean-lib.tar.gz').read()

# Each entry has a length-prefixed UTF-8 path and length-prefixed contents.
archive = bytearray()
with tarfile.open(fileobj=io.BytesIO(library), mode='r|gz') as files:
    for entry in files:
        name = entry.name.removeprefix('./')
        if not (name == 'Init.olean' or name.startswith('Init/')):
            continue
        if not name.endswith('.olean') or '/._' in name:
            continue
        for field in [name.encode(), files.extractfile(entry).read()]:
            archive.extend(len(field).to_bytes(4, 'little'))
            archive.extend(field)
pack('init', archive)

tools = {
    'clang': '2a466f0e990329d3230b869d04fc20803eae96a7feb3a3f6c93e25a77b8aed1d',
    'lld': '36419ed202011765222098d7701218378b67f634d50f0a4625059ae2c9860f48',
    'memfs': '2c72ee42bd9430029dda8c6bafc9f37143f6fe88d5f1ea950a70259ab748bcfe',
    'shared.js': '4de0be862bda1a7571c1f0632abe3c62c47a56e734cc6b703155805a4b160b1c',
    'sysroot.tar': '2435a7b549af30c2be7ec249c405bc2e911ab0c6003012f0909ec3c131bff867',
    'LICENSE': 'cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30',
    'LICENSE.llvm': 'ebcd9bbf783a73d05c53ba4d586b8d5813dcdf3bbec50265860ccc885e606f47',
}
for name, sha in tools.items():
    data = fetch(llvm + name, sha).read_bytes()
    if name.startswith('LICENSE') or name == 'shared.js':
        (dest / name).write_bytes(data)
    else:
        pack(name, data)

for name, url, sha in [
    ('lean.h', lean + 'src/include/lean/lean.h',
     '42255d180910bb063d97c87cfb2a61550009ca9ceb6f495069c56bfaa6c92e13'),
    ('LICENSES', lean + 'LICENSES',
     '7a26b58fa2b7867bf6b19ef7555b8ccfa4fd8ec737f0d64da3bd1d06e14f5e18'),
    ('stdatomic.h', raw + 'llvm/llvm-project/llvmorg-8.0.1/clang/lib/Headers/stdatomic.h',
     '2dc6138390507e4dae260ad397b92d1c609201b2991e891b7a7f7b454fdd5a2c'),
]:
    (dest / name).write_bytes(fetch(url, sha).read_bytes())

size = sum(path.stat().st_size for path in dest.parent.rglob('*') if path.is_file())
print(f'Sluice compiler assets: {size:,} bytes')
if size >= 99_000_000:
    raise ValueError('Browser compiler exceeds download budget')
