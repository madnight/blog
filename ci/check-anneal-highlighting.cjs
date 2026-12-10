const fs = require('node:fs');
const assert = require('node:assert/strict');

const html = fs.readFileSync(process.argv[2] || 'public/google-anneal/index.html', 'utf8');
const blocks = [...html.matchAll(/<figure\b[^>]*\bclass=["'][^"']*\bhighlight\b[^"']*["'][^>]*>([\s\S]*?)<\/figure>/gi)].map(match => match[1]);
const palette = new Set(['cc6666', 'de935f', 'f0c674', 'b5bd68', '8abeb7', '81a2be', 'b294bb']);
for (const [language, marker] of [['Rust', 'unchecked_add'], ['Lean', 'increment_safe']]) {
  const block = blocks.find(block => block.replace(/<[^>]*>/g, '').includes(marker));
  assert.ok(block, `${language}: expected a Vim-highlighted code block`);
  const colors = new Set([...block.matchAll(/\bcolor\s*[:=]\s*["']?#([\da-f]{6})\b/gi)]
    .map(match => match[1].toLowerCase()).filter(color => palette.has(color)));
  assert.ok(colors.size >= 2, `${language}: expected distinct Hybrid token colors, got ${[...colors]}`);
}
console.log('Rust and Lean use distinct Hybrid token colors.');
