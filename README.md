# Personal Blog

Based on [Hexo](https://hexo.io).

### Install

Use Node.js 22, Yarn Classic, and curl:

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
