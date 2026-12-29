# Personal Blog

Based on [Hexo](https://hexo.io).

### Install

Use Node.js 22, Yarn Classic, Python 3.9+ and curl.

```bash
git submodule update --init --recursive
yarn install --frozen-lockfile
```

### Develop

```bash
npm run dev
```

### Article Audio

The shared post layout provides one narration button on every post. The build
stages a checksum-pinned [Mesmer Heart v3](https://huggingface.co/mesmertech/mesm-tts)
bundle, including its license and notices. This requires network access on the
first build. Readers download the same-origin assets on first play; the worker
synthesizes audio on the CPU without sending article text to any service.

### Sluice

The first build fetches pinned Lean and LLVM assets with `ci/stage-sluice.py`.
The editor at `/js/sluice/` needs HTTPS or localhost. Its service worker
sets isolation headers only for that directory. The ordinary article loads
only the small prebuilt game. The editor loads the compiler on Compile & Run.

After editing the Lean blocks, put the official Lean 4.10.0 Linux release
on PATH and run `python3 ci/build-sluice.py` followed by
`node ci/check-sluice.mjs`. Commit the updated `source/js/sluice.wasm`.
Test browser compilation by changing `n * n` to `10 * n` in the editor.
The compiled module should award 20 points for two rows. The browser uses
Lean 4.28.0-pre and can produce a different binary.

### Deploy

GitHub Actions builds the site on pull requests targeting `master`. A successful
build on `master` can publish the generated `public/` directory directly to
GitHub Pages. Pull requests cannot deploy.

To switch from branch-based publishing, merge the workflow, then select
**GitHub Actions** under **Settings → Pages → Build and deployment → Source**.
Keep `beuke.org` as the custom domain. From the **Actions** tab, run **Build and
deploy blog** on `master` for the first deployment. No personal deploy token is
required.

Until the publishing source is switched, the existing manual method remains
available: run `npm run deploy` from an authenticated `master` checkout to
build the site and push the generated files to `gh-pages`.
