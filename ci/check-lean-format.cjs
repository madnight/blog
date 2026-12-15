const assert = require('node:assert/strict');
const { readFileSync } = require('node:fs');
const { test } = require('node:test');

const article = readFileSync('public/lean-4/index.html', 'utf8');
const home = readFileSync('public/index.html', 'utf8');

test('Lean article has one H1 and peer-level introduction and references', () => {
    assert.equal((article.match(/<h1(?:\s|>)/gi) || []).length, 1);
    assert.match(article, /<h1 class="post-title">\s*Lean 4\s*<\/h1>/);
    assert.match(article, /<h2\b[^>]*\bid="introduction"[^>]*>/);
    assert.match(article, /<h2\b[^>]*\bid="references"[^>]*>/);
    assert.doesNotMatch(article, /## Introduction/);
    assert.match(article, /href="#fn:1"/);
    assert.match(article, /id="fn:1"/);
    assert.match(article, /href="#fnref:1"/);
    assert.equal((article.match(/id="fnref:1"/g) || []).length, 1);
    assert.match(article, /id="fnref:1-2"/);
    assert.match(article, /<div class="post-subtitle">\s*[^<]+<\/div>/);
});

test('article content is wrapped and the masthead is inside the body', () => {
    assert.match(article, /<body>\s*<header>/);
    assert.match(article, /<div class="content">[\s\S]*?<div data-anneal-listen\b/);
    assert.match(home, /<h1(?:\s[^>]*)?>beuke\.org<\/h1>/);
});

test('the correctness claim is rendered as display math', () => {
    const claim = article.split('A typical correctness claim has the form:')[1]?.split('For every input satisfying the precondition')[0] || '';
    assert.ok(claim.includes('class="katex-display"'));
    assert.match(claim, /<math [^>]*display="block"/);
    assert.match(claim, />∀<.*>Pre<.*>⇒<.*>Post</);
    assert.ok(!claim.includes('<p>['));
});

test('both Lean examples use the blog’s Vim Hybrid syntax colors', () => {
    const blocks = [...article.matchAll(/<figure\b[^>]*\bclass=["'][^"']*\bhighlight\b[^"']*["'][^>]*>([\s\S]*?)<\/figure>/gi)].map(match => match[1]);
    const palette = new Set(['cc6666', 'de935f', 'f0c674', 'b5bd68', '8abeb7', '81a2be', 'b294bb']);
    for (const marker of ['swapConj', 'cap_le']) {
        const block = blocks.find(block => block.replace(/<[^>]*>/g, '').includes(marker));
        assert.ok(block, `${marker}: expected a Vim-highlighted code block`);
        const colors = new Set([...block.matchAll(/\bcolor\s*[:=]\s*["']?#([\da-f]{6})\b/gi)]
            .map(match => match[1].toLowerCase()).filter(color => palette.has(color)));
        assert.ok(colors.size >= 2, `${marker}: expected distinct Hybrid token colors`);
    }
});
