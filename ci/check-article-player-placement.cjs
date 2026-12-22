const assert = require('node:assert/strict');
const { readFileSync, readdirSync } = require('node:fs');
const { test } = require('node:test');
const { join } = require('node:path');
const posts = readdirSync('source/_posts').filter(name => name.endsWith('.md'));
const script = /<script\b[^>]*\bsrc="\/js\/anneal-listen\.mjs"/g;

test('all generated posts have one narration button and no old audio or loading bar', () => {
    assert.ok(posts.length > 0);
    for (const post of posts) {
        const html = readFileSync(join('public', post.slice(0, -3), 'index.html'), 'utf8');
        assert.equal((html.match(/<div data-anneal-listen\b/g) || []).length, 1, post);
        assert.equal((html.match(script) || []).length, 1, post);
        const player = html.match(/<div data-anneal-listen\b[^>]*>([\s\S]*?)<\/div>/)?.[1];
        assert.match(player, /<button\b[^>]*>[^<]*Listen to the article<\/button>/);
        assert.doesNotMatch(player, /<progress\b/i, post);
        assert.doesNotMatch(html, /<audio\b|(?:src|href)="\/audio\/[^"]+\.mp3"/i, post);
    }
});

test('navigation and listing pages do not load article audio', () => {
    for (const url of ['', 'about', 'archive', 'categories', 'tags']) {
        const html = readFileSync(join('public', url, 'index.html'), 'utf8');
        assert.doesNotMatch(html, /<div data-anneal-listen\b/, url);
        assert.equal((html.match(script) || []).length, 0, url);
    }
});
