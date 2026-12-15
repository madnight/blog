" Keep Vim's defaults for existing posts. Opt into Hybrid for Rust and Lean.
source $VIMRUNTIME/defaults.vim
execute 'set runtimepath^=' . fnameescape(expand('<sfile>:p:h'))

function! s:UseHybrid() abort
  execute 'set runtimepath^=' . fnameescape($ANNEAL_VIM_THEME)
  set background=dark termguicolors
  colorscheme hybrid
  syntax enable
endfunction

augroup anneal_blog_highlighting
  autocmd!
  autocmd BufRead,BufNewFile *.rs,*.lean call s:UseHybrid()
  autocmd BufRead,BufNewFile *.lean setfiletype lean
augroup END
