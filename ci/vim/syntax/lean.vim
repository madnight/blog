" Lean 4 syntax for the blog's Vim exporter (no editor plugins required).
if exists('b:current_syntax')
  finish
endif

syntax keyword leanDeclaration theorem lemma def abbrev example inductive structure
syntax keyword leanKeyword by let in fun match with if then else
syntax keyword leanType Nat Int Bool Prop Type Sort
syntax match leanNumber /\<\d\+\>/
syntax match leanOperator /:=\|[+*^<>=]\|→\|∀\|∃/
syntax match leanLineComment /--.*/
syntax region leanBlockComment start=+/-+ end=+-/+ contains=leanBlockComment
syntax region leanString start=/"/ skip=/\\./ end=/"/

highlight default link leanDeclaration Statement
highlight default link leanKeyword Keyword
highlight default link leanType Type
highlight default link leanNumber Number
highlight default link leanOperator Operator
highlight default link leanLineComment Comment
highlight default link leanBlockComment Comment
highlight default link leanString String

let b:current_syntax = 'lean'
