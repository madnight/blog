// Populate Hexo's static assets with the pinned Apache-2.0 Mesmer Heart v3 bundle.
// This runs at site build time; visitors fetch the staged assets from the blog.
import { createHash } from 'node:crypto';
import { execFile } from 'node:child_process';
import { mkdir, readFile, rename, rm } from 'node:fs/promises';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import { promisify } from 'node:util';

const revision = '40a3b2aa25ac9f1eea64b7ecb1da39891590820e';
const upstream = `https://huggingface.co/mesmertech/mesm-tts/resolve/${revision}/`;
const dest = fileURLToPath(new URL('../source/js/mesmer-heart-v3/', import.meta.url));
const files = [
  ['web/v3/engine/pdn_r.wasm', 'cc76ad216722eb2f55b50e3407a2ff1263b4e6c94f7f1f2beb6a00bea5acbe12'],
  ['web/v3/engine/pdn.mjs', '0d48f1ccecc514cdd37fd8b2893b780838a2e19156b34555cca451ab1cc1d3fe'],
  ['web/v3/engine/pdn.wasm', '365dd49e1199b20abb84dfafbc1239d1685d005fd6cac9c3ed8b2d3b8d25f609'],
  ['web/v3/frontend/espeak_chain.mjs', '5d2c1c339329c3fa9276e0e00b620ccfed1c6c36fcce001b0513b872a5798593'],
  ['web/v3/frontend/misaki_lite.mjs', '0972110a5a89eda1f73f25ae0c0e8f070443cdf5be6f1daa3e2f68e2caa3f300'],
  ['web/v3/frontend/misaki.js', '84072f9db03f1139448044ca2549271de1e29d9e7b43da09607cd2cc413a5e39'],
  ['web/v3/frontend/plx2_nn.wasm', '9c4e8ce5d0f93888e975ed70cf116e28c64f90a0896e5d49fa3d024000c88081'],
  ['web/v3/frontend/plx2.mjs', '396892e5b8fc1756d41603dc9387ea3106fd6046a7cd87fd02cb99207f91d8f2'],
  ['web/v3/frontend/tokenizer.json', '77a02c8e164413299b4b4c403b14f8e0e1c1b727db4d46a09d6327b861060a34'],
  ['web/v3/frontend/tokenizer.mjs', 'f01427283e594601308c188902ac6bc132c964ab049e78dcfa9c4c57b34a0192'],
  ['web/v3/frontend/us.plx2', 'a3e44ebb3d2c72cd6ac8cbd5b41382bfab169346486e1a44fc782718adee25ab'],
  ['web/v3/LICENSES.md', 'fdc4d432acbf0ee83bec0f7ac3c2b887cb70c8ddf507c0aafa3c51be91cab771'],
  ['web/v3/models/v3.pdn', 'b851978ac240b355025d6d5279e84a2c96d3e1c052eec6d5bac17241ec8e91a0'],
  ['web/v3/paradee.mjs', '6b964570039a01d72b3fa2fc1a3ca4d17e9ee0b0907cafb5343647797d982216'],
  ['LICENSE', 'cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30'],
  ['NOTICE', '1df35dd3f7517ba2932c6c56e837ed55c8bc59a4173966b341e95bc5d39c545d'],
];
const run = promisify(execFile);

async function matches(path, expected) {
  try {
    return createHash('sha256').update(await readFile(path)).digest('hex') === expected;
  } catch (error) {
    if (error.code === 'ENOENT') return false;
    throw error;
  }
}

await Promise.all(files.map(async ([upstreamPath, sha]) => {
  const path = join(dest, upstreamPath.replace(/^web\/v3\//, ''));
  if (await matches(path, sha)) return;
  const temp = path + '.' + process.pid + '.tmp';
  await mkdir(dirname(path), { recursive: true });
  try {
    await run('curl', ['--fail', '--silent', '--show-error', '--location', '--retry', '2',
      '--max-time', '60', '--output', temp, upstream + upstreamPath]);
    if (!(await matches(temp, sha))) throw new Error(`Mesmer checksum mismatch: ${upstreamPath}`);
    await rename(temp, path);
  } finally {
    await rm(temp, { force: true });
  }
}));
