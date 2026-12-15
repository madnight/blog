// hexo-reference reuses the same id when a footnote is cited more than once.
// Keep the first id as the target of the bibliography's existing return link.
hexo.extend.filter.register('after_post_render', function (post) {
    const occurrences = new Map();
    post.content = post.content.replace(/<sup id="fnref:(\d+)">/g, (tag, number) => {
        const count = (occurrences.get(number) || 0) + 1;
        occurrences.set(number, count);
        return count === 1 ? tag : `<sup id="fnref:${number}-${count}">`;
    });
    return post;
});
