"""Run with the official Lean 4.10.0 Linux distribution on PATH."""
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
post = (root / 'source/_posts/lean-sluice.md').read_text()
blocks = re.findall(r'{% vimhl lean true %}\n(.*?)\n{% endvimhl %}', post, re.S)
source = ('\n\n'.join(blocks) + '\n').encode()
prefix = Path(subprocess.check_output(['lean', '--print-prefix'], text=True).strip())
include = prefix / 'include'


def length(n):
    """Unsigned LEB128 length for a WebAssembly section or string."""
    return bytes([n]) if n < 128 else bytes([128 | (n & 127)]) + length(n >> 7)


with tempfile.TemporaryDirectory() as tmp:
    def run(tool, *args):
        subprocess.run([prefix / 'bin' / tool, *args], cwd=tmp, check=True)

    (Path(tmp) / 'Sluice.lean').write_bytes(source)
    run('lean', '-c', 'Sluice.c', 'Sluice.lean')
    # A freestanding module has no Lean runtime to initialize lifted constants.
    if '___closed__' in (Path(tmp) / 'Sluice.c').read_text():
        raise RuntimeError('Generated code requires Lean module initialization')
    run('clang', '-target', 'wasm32', '-ffreestanding', '-DNDEBUG', '-O3',
        '-I', include, '-isystem', include / 'clang', '-c', 'Sluice.c')
    exports = re.findall(r'@\[export (\w+)\]', post)
    run('ld.lld', '-flavor', 'wasm', '--no-entry', '--strip-all',
        *('--export=' + name for name in exports), 'Sluice.o', '-o', 'game.wasm')
    wasm = (Path(tmp) / 'game.wasm').read_bytes()

name = b'Sluice.lean'
section = length(len(name)) + name + source
(root / 'source/js/sluice.wasm').write_bytes(wasm + b'\0' + length(len(section)) + section)
