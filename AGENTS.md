# Beuke.org Repository Instructions

These instructions apply to the entire repository. Beuke.org is a personal technical blog, primarily about computer science and theoretical physics. Preserve its established editorial voice and rendering conventions. For new work, use the conventions below rather than copying inconsistencies from older articles. Do not normalize unrelated posts as a side effect of another change.

## Before Making Changes

- Read the relevant article sources in `source/_posts/` and inspect the nearest examples by subject and article type. For rendering changes, also read `_config.yml`, `package.json`, the theme, and `.github/workflows/pages.yml` as applicable.
- Treat the author's current request as the article-specific brief. Do not invent personal experiences, opinions, results, or commitments on the author's behalf.
- Keep article edits separate from infrastructure changes unless the latter are necessary and in scope. Preserve existing permalinks, publication dates, citation targets, code, mathematical notation, images, and audio unless the task calls for changing them.
- Never include credentials, private information, unpublished drafts, or unrelated material in a public pull request.

## Article Metadata and Structure

Published articles live in `source/_posts/<slug>.md`; unpublished drafts belong in `source/_drafts/`. Use a short, descriptive, lowercase hyphen-separated filename and the existing permalink scheme (`/<slug>/`). Do not rename a published post merely to improve its title.

Use YAML front matter with a concise title, publication date (`YYYY-MM-DD`), relevant tags, a descriptive subtitle, and an existing category. Reuse existing tag spellings where suitable. The established categories include `Computer Science`, `Theoretical Physics`, `Finance`, and `Other`. Do not invent a publication date or change an existing date without a reason. Quote YAML scalars when necessary (e.g. a title consisting of digits or containing a colon).

Example:

```yaml
---
title: Example Topic
date: 2026-12-20
tags: ["formal verification", "rust"]
subtitle: A Precise Description of the Technical Subject
categories:
  - Computer Science
---
```

- Keep the title short and put the technical scope in the subtitle. Do not duplicate the title or subtitle in the article body: the theme already renders the title as an H1.
- Begin with a substantive introduction: define the subject, explain its motivation, or state the central finding. A separate `## Introduction` is optional.
- Use unnumbered `##` headings for main sections and `###` for subsections; use deeper levels only for a genuine hierarchy. Use blank lines around headings and keep headings descriptive. Avoid numbered sections, bold markup inside ordinary headings, and skipped heading levels in new articles.
- Develop the subject logically, often from definition and motivation through background, mechanism, examples, limitations, and implications. This is a useful pattern, not a mandatory outline. Use a concise conclusion when it adds synthesis; do not repeat the introduction. For cited new articles, finish with `## References`.
- Match the requested depth and scope rather than imposing a fixed length or section count. Short tutorials and personal reports need not follow a research-survey outline.

## Capitalization and Typography

- Use English Title Case for all new titles, subtitles, section headings, and subsection headings. Apply the same rule to headings specifically revised in existing articles.
- Capitalize the first and last words, the first word after a colon, and principal words (nouns, pronouns, verbs, adjectives, adverbs, and subordinating conjunctions). Capitalize short verbs such as `Is` and `Are` and pronouns such as `It`. Keep interior articles, coordinating conjunctions, prepositions, and infinitival `to` lowercase, including `a`, `an`, `the`, `and`, `or`, `but`, `of`, `in`, `for`, `from`, `with`, `without`, and `as` when used as a preposition. In hyphenated compounds, capitalize principal components but not connecting function words.
- Preserve official names, acronyms, mathematical symbols, case-sensitive identifiers, and established technical spelling, even when they are exceptions to ordinary title case (e.g. `physlock`, `AnTT`, `AdS/CFT`, `ΛCDM`, `Lean 4`, `GitHub`, `WebGPU`). Never title-case a code identifier or URL.
- Correct: `Local Measurements and the Cosmic Distance Ladder`, `Early-Universe Inference from the CMB and ΛCDM`, `Software with Stronger Correctness Guarantees`, `The Limits of End-to-End Verification`, `Architecture: An Extensible Frontend and a Small Kernel`.
- Incorrect: `Local measurements and the cosmic distance ladder`, `Software With Stronger Correctness Guarantees`, `WHY LEAN MATTERS FOR AI`.
- Use sentence case in ordinary prose, captions, and table cells. Do not change capitalization inside source titles or quotations merely to fit house style.
- Use standard English punctuation and the ASCII hyphen (`-`) rather than em dashes in authored prose. Use ordinary quotation marks consistently; preserve exact source quotations, Unicode mathematical symbols, and punctuation that is syntactically significant in code or formulas.

## Editorial Voice and Technical Depth

- Write in precise, neutral, technically literate English, similar to a well-sourced technical encyclopedia or research overview. Assume the reader is comfortable with computer science and mathematical terminology; define unfamiliar or overloaded concepts at their first use without diluting the technical substance.
- Prefer direct declarative sentences and coherent paragraphs, each with a clear purpose. Explain mechanisms and causal relationships, not just features or benefits. Use domain-specific terminology accurately and distinguish related concepts.
- When helpful, connect formal definitions to a concrete example, a small worked calculation, an intuitive analogy, or a practical implementation. Explain what an example establishes and what it does not. Do not substitute analogies for definitions or proofs.
- Favor substantive, continuous prose over a succession of bullet lists, generic takeaways, and excessive bold emphasis. Use lists for genuinely enumerated items or procedures, tables for structured comparisons and measured results, and emphasis sparingly for important terms or results.
- Avoid promotional language, dramatic claims, rhetorical filler, generic AI-style opening phrases, and repeated conclusions. Do not use formulaic contrasts or superlatives when a precise explanation is sufficient.
- Use first person where the author is reporting a real experiment, motivation, personal experience, or opinion (e.g. `my-locker-is-correct.md` and `terminal-latency.md`). For technical surveys and research overviews, prefer neutral exposition. Do not insert fictional first-person experiences or repeatedly frame factual paragraphs as the author's opinion.
- Separate established results from hypotheses, interpretations, research goals, predictions, and personal hopes. State important assumptions and limitations near the claims they qualify. Distinguish a mathematical construction from empirical confirmation, memory safety from functional correctness, and a verified model from guarantees about a deployed system.
- For benchmarks or comparisons, identify the dataset, environment, versions, methodology, units, and relevant uncertainty or limitations where available. Distinguish independently reproduced results from author-reported results and targets. Never invent measurements or claim a test or proof was executed when it was not.

## References and Internal Links

The blog uses numbered Markdown footnotes rendered by `hexo-reference`. For new research and technical articles, cite material factual claims close to the relevant sentence or paragraph. Use a single `## References` section at the end and ordinary Markdown footnote definitions, not an inline author-year bibliography, a list of bare URLs in the prose, or provider-specific citation markup.

```markdown
The verifier checks proofs independently of their construction.[^1]

A proof still depends on the specified claim and accepted assumptions.[^1][^2]

## References

[^1]: Lean Developers. [Lean 4 Language Reference](https://lean-lang.org/doc/reference/latest/).
[^2]: Lean Developers. [Axioms](https://lean-lang.org/doc/reference/latest/Axioms/).
```

- Assign numeric footnotes starting at 1 for new articles, preferably in first-use order. Reuse the same number for repeated citations of the same source. Place citations directly after the supported sentence or clause, with no unnecessary intervening whitespace. Check that each citation resolves to one definition and that definitions are actually cited. Retain existing reference numbers during targeted edits unless renumbering is necessary.
- Prefer primary sources: original papers, official specifications, project documentation, repositories, datasets, and institutional publications. Include author or organization, title, year/date, publication or venue when relevant, and a stable link (DOI, arXiv, official document, or pinned repository revision where appropriate). Verify the actual source, its claim, and the URL. Do not fabricate bibliographic details or add tracking parameters. Cite secondary sources for context when useful; identify self-reported evidence.
- Link related existing posts contextually, using root-relative URLs with trailing slash (e.g. `[Google Anneal](/google-anneal/)`, `[AdS/CFT correspondence](/ads-cft/)`). Search the archive for relevant posts before drafting and verify the actual slug. Add links when they clarify or extend the discussion, not for an arbitrary link count. A link to another post is not a substitute for primary evidence.
- Direct links to a named project, tool, or dataset can coexist with footnotes. Keep citations, link destinations, and source titles intact when performing style-only edits. Preserve the existing footnote ID and return-link handling in `scripts/unique-footnote-reference-ids.js`.

## Mathematics, Code, Tables, and Media

- Use the site's existing Markdown/KaTeX conventions: `$...$` for inline math and `$$...$$` on separate lines for display math. Define variables and assumptions in adjacent prose; preserve operators, escaping, alignment, and mathematical meaning. For older MathJax/Xy-pic diagrams, preserve the existing configuration unless a rendering migration is explicitly requested. Do not add a separate math renderer to a new article.
- Use inline backticks for literal identifiers, commands, paths, and code. Use the existing Hexo Vim highlighting tags for block code, e.g. `{% vimhl rs true %}` for Rust and `{% vimhl lean true %}` for Lean, closed by `{% endvimhl %}`. Other languages should use the existing corresponding language identifiers. CI applies the Hybrid Vim palette for Rust and Lean. Do not replace these blocks with ordinary fenced Markdown or add a new highlighter without a rendering requirement.
- Keep code examples focused and technically correct. Include enough context to understand or reproduce them, use real APIs and language syntax, and identify simplified models or pseudocode as such. Verify examples when feasible; distinguish a checked example from an illustrative one.
- Use Markdown tables for genuinely comparable data, explicit headers and units, and numeric alignment where useful. Keep tables readable on mobile; rely on the existing table-wrapper behavior rather than adding ad hoc styling.
- Put article images in `source/images/` and reference them with `/images/<filename>`. Use meaningful alt text and captions where appropriate. Prefer explanatory diagrams and data plots over decoration. Preserve provenance and licenses, and keep source scripts for reproducible plots where appropriate (see `source/python/`).
- For new long-form research posts, reuse the existing optional browser-side `Listen to the article` control where appropriate; copy the established markup and `/js/anneal-listen.mjs` include from `google-anneal.md`, `lean-4.md`, or `anthropic-rattle.md`. Retain the Mesmer CPU WebAssembly worker and accessible labels. Do not require WebGPU, add remote narration services, or duplicate the implementation. Preserve existing MP3 players in older posts unless explicitly changing audio.

## Build, Review, and Pull Requests

The site uses Hexo 8, Node.js 22, Yarn Classic, the `simple-css` theme, and GitHub Pages. Source files, not generated HTML, are the canonical editing surface.

- Follow `README.md` and `.github/workflows/pages.yml`: initialize recursive submodules, install with `yarn install --frozen-lockfile`, and use the workflow's pinned Hybrid Vim setup when testing syntax highlighting. Use `npm run dev` for local preview and `npm run build` for a production build. Do not modify the lockfile or add dependencies for an article-only change.
- Run the existing checks after building, with `VIMINIT` and `ANNEAL_VIM_THEME` configured as in CI. The current workflow checks `public/index.html`, runs `node ci/check-anneal-highlighting.cjs`, and runs `node --test ci/check-article-audio.cjs ci/check-lean-format.cjs`. Use the workflow as the source of truth if these commands change.
- Review the generated page when possible: exactly one article H1, correct subtitle and heading hierarchy, working internal links and heading anchors, footnote targets and backlinks, math rendered as math, syntax-highlighted code, usable tables, and audio controls where present. Check desktop/mobile and light/dark presentation for layout changes.
- Before submitting, inspect the diff for scope, title case, metadata, citation consistency, factual accuracy, and accidental edits to code or formatting. Do not commit generated `public/`, caches, dependencies, or temporary files.
- Use a focused branch and a pull request targeting `master`. Include a concise summary and the validation actually performed. If local execution is unavailable, state that explicitly and check the GitHub Actions result rather than claiming success prematurely. Do not deploy, merge, or push directly to `master` unless explicitly requested.

## Reference Articles

Use these existing sources as concrete examples, while applying the current rules above:

| Article source | Useful pattern |
| --- | --- |
| `source/_posts/hubble-tension.md` | Neutral scientific exposition, Title Case headings, observational evidence versus interpretation. |
| `source/_posts/ads-cft.md` and `source/_posts/compactification.md` | Technical definitions, physical intuition, research context, and numbered references. |
| `source/_posts/lean-4.md` | Modern heading hierarchy, formal claim, concise verified-programming examples, references, and audio. |
| `source/_posts/google-anneal.md` and `source/_posts/anthropic-rattle.md` | Systems architecture, formal verification, explicit limitations, and technical source citations. |
| `source/_posts/chess-engine-draws.md` and `source/_posts/terminal-latency.md` | Dataset, methodology, quantitative results, and interpretation. |
| `source/_posts/my-locker-is-correct.md` | Focused first-person engineering report with scoped verification claims. |
| `source/_posts/2027.md` | Brief personal framing followed by neutral prose, conditional statements, and relevant internal cross-links. |

These conventions guide agents and reviewers; they do not themselves enforce compliance. Preserve and use the existing automated checks and treat any new enforcement mechanism as a separate, explicitly scoped change.
