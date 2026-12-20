---
title: Anthropic Rattle
date: 2026-12-20
tags: ["rust", "formal verification", "compilers", "artificial intelligence"]
subtitle: AI-Native Systems Programming and Verified Compilation
categories:
  - Computer Science
---

<div data-anneal-listen hidden aria-label="Article audio" role="group">
  <button type="button" aria-label="Listen to the article">▶ Listen to the article</button>
  <progress max="100" aria-label="Preparing neural text-to-speech engine" hidden></progress>
  <span role="status" aria-live="polite"></span>
</div>
<script type="module" src="/js/anneal-listen.mjs"></script>

## Introduction

On December 17, 2026, Anthropic published Rattle, an experimental Rust-like systems programming language that combines deductive program verification with a formally specified compiler backend. Its design addresses a fundamental problem in AI-assisted software engineering: how can increasingly autonomous agents produce complex, high-performance programs without requiring humans to trust every line of generated code?[^1]

The conventional response to this problem is to improve the reliability of code generation, static analysis and testing. Rattle investigates a different architecture. Implementations and mathematical proofs can be generated together, while a proof checker determines whether the implementation satisfies a formal specification. A verified compilation pipeline then aims to preserve those properties in the executable.

This approach is not entirely new. The CompCert verified C compiler, CakeML and systems such as Verus already demonstrate important parts of it. Rattle's distinguishing characteristic is the integration of Rust-style ownership, mutable systems programming, dependent type theory and native code generation in one experimental toolchain.

## Rattle and AnTT

The repository contains two closely integrated languages. Rattle is the executable systems language, with a syntax and programming model resembling Rust. AnTT is a proof assistant based on predicative Cartesian cubical type theory, inspired by Cubical Agda and cooltt.[^2]

This distinction is important. Rattle does not simply extend every ordinary Rust runtime type with arbitrary dependent types. Instead, its executable definitions are connected to mathematical specifications expressed in AnTT. These specifications describe program behavior, including the abstract contents of data structures, the relationship between initial and final states, and obligations associated with unsafe operations.

AnTT supports dependent function types, indexed inductive types, higher inductive types and computational univalence. Under the Curry-Howard correspondence, proving a proposition amounts to constructing a term inhabiting its associated type. The kernel checks that term independently of the algorithm or agent that produced it.

Its automation is designed around predictable elaboration and checking behavior. Definitions are opaque by default, unfolding is explicitly controlled, and proof checking is cached and parallelized at declaration granularity. These design choices are particularly relevant to large verification projects where agents may repeatedly modify proofs and implementations.[^2]

Rattle's program logic combines preconditions, postconditions, separation logic and ownership reasoning. Mutable references have logical representations that describe values before and after an operation. Ghost state records mathematical information required by proofs without adding corresponding runtime fields. The resulting abstraction makes it possible to reason about mutable arrays, heap-allocated structures and concurrent programs using mathematical models of their behavior.[^3]

## From Memory Safety to Functional Correctness

Rust already uses ownership and borrowing to establish substantial safety guarantees. However, the borrow checker does not prove that a sorting algorithm preserves its input elements, that a binary search returns the correct insertion position, or that a parser implements a particular grammar.

Rattle allows these properties to be stated as contracts. The following function is taken from the repository's verification examples:[^4]

{% vimhl rs true %}
#[inline]
#[total]
pub fn max(x: u8, y: u8) -> u8
    ensures { result ≡ specs.larger x y }
{
    if x < y { y } else { x }
}
{% endvimhl %}

The postcondition relates the executable result to a mathematical definition of the larger of two values. Its associated AnTT proof splits on the branch condition and uses the tactic `grind_qf` to discharge both cases. The tactic searches for evidence; the kernel is responsible for accepting the resulting proof term.

A more representative example comes from the standard library's sorting interface:[^5]

{% vimhl rs true %}
impl<'a, T> MutSlice<'a, T> {
    pub fn sort_unstable(self)
    where
        T: Ord,
        ensures permutes { specs.sort.Permutes self }
        ensures moves { specs.sort.Moves self }
        ensures sorts { specs.cmp.IsSorted T-Ord.cmp self.new }
    {
        unstable_sort(self, ByOrd);
    }
}
{% endvimhl %}

The contracts specify different aspects of the result. Sortedness establishes the ordering of the final slice. The permutation property relates its contents to the initial slice, including the multiplicity of each element. The moves property supplies a dependent permutation relation that also captures how elements are transferred.

These distinctions matter because an algorithm that replaces every element with the same value might establish sortedness while destroying the input. A complete functional specification must exclude such implementations.

The repository also contains a binary search implementation whose range-safety guarantee is unconditional, while its search-correctness guarantee depends on the input being sorted. This illustrates how an interface can distinguish safety from functional correctness without imposing stronger preconditions than necessary.[^5]

## Compiler Architecture

A proof about source-level behavior is insufficient if an optimizing compiler can subsequently introduce an error. Rattle addresses this problem through a backend whose formal correctness statements relate middle-level intermediate representation (MIR) to the bytes of an executable.

The frontend parses and resolves source code, checks types and lowers functions into MIR. Program verification establishes properties of this representation. The backend then transforms MIR, generates x86-64 instructions, constructs object data and links an executable.[^6]

| Stage | Responsibility |
|---|---|
| Frontend | Translate Rattle source into MIR |
| Program logic | Establish contracts and safety for MIR |
| MIR optimization | Specialize, inline and transform functions |
| Native code generation | Lower to machine instructions and assign registers |
| Linking and refinement | Construct executable bytes and relate their behavior to MIR |

The backend includes three code generators. The baseline generator is designed for relatively simple, one-pass compilation. The default development generator specializes functions and assigns values to registers. The O3 optimizing generator introduces additional intermediate representations and more extensive optimization passes. All three share an ABI and a common backend theorem.[^6]

For example, the optimizing backend contains explicit validation of register allocation. The correctness obligation is not merely that the allocator returns a structurally valid mapping, but that accepted allocations satisfy a formal relation used by subsequent compilation proofs.[^7]

An incremental query engine supports fast rebuilds using dependency tracking and red-green invalidation: a recomputed query whose result has not changed need not invalidate downstream work. This is a plausible architectural route toward low compilation latency, although incremental compilation and incremental verification are distinct performance problems.[^8]

## The Limits of End-to-End Verification

The most consequential qualification concerns the point at which Rattle's verification begins. The released frontend does not have a formal surface-language semantics sufficient to prove that its translation into MIR preserves the programmer's intended source-level behavior. That translation remains trusted.

The backend theorem instead starts with verified MIR and relates executable behavior to a formal x86-64 and Linux model. The correspondence between that model and physical processors and an actual operating system is supported by empirical validation and environmental assumptions, rather than a proof about real hardware.[^9]

The ordinary bootstrapped compiler executable also contains trusted components. Rattle provides a separate verdict-rechecking procedure that uses AnTT and a smaller backend to check the proved MIR and construct an executable. This reduces dependence on the compiler that originally produced the proof, but currently supports only restricted proof levels and programs without certain features, including foreign functions, assembly functions and asynchronous code.[^10]

AnTT itself has a fast checking kernel and a slower kernel. The project reports a consistency result for the slow kernel's translated, axiom-free rules, obtained through Aeneas and Lean. The proof is unpublished in this snapshot and does not cover the surrounding implementation or arbitrary additional axioms.[^11]

A second limitation is particularly relevant to systems engineering: the backend theorem permits resource-exhaustion aborts, including stack exhaustion at a function call. An executable that immediately exhausts its stack can therefore satisfy the theorem without performing useful work. Similarly, totality of an asynchronous function concerns individual polls rather than eventual completion of the future.[^9]

Functional correctness, memory safety, termination and operational availability are different properties. Verification of one must not be interpreted as verification of all four.

The repository explicitly documents known soundness gaps and warns against using the preview for production or verifying untrusted code. Its research status matters as much as its mathematical architecture.

## Performance

Rattle's stated goals include debug builds ten times faster than Rust, incremental compilation below 100 milliseconds, and optimized execution competitive with LLVM O3. The first two figures are design targets, not demonstrated general comparative results in the published snapshot.[^1]

The most informative application benchmark is the repository's zlib implementation. Several Rattle variants implement compression and decompression against related formal specifications. Anthropic compares them with established libraries, including libdeflate, ISA-L, zlib-ng and zlib-rs.

The table shows published decompression throughput for the `rattle-faster` variant relative to libdeflate on an AMD EPYC Zen 5 system.[^12]

| Workload | Relative throughput |
|---|---:|
| Held-out corpus, warm | 1.51× |
| Held-out corpus, fresh | 1.28× |
| 32 KiB pieces, warm | 1.42× |
| 32 KiB pieces, fresh | 0.76× |
| 4 KiB pieces, warm | 1.01× |
| 4 KiB pieces, fresh | 0.35× |

Higher is better. Fresh-process measurements exclude process startup but include the costs incurred by the codec call itself, such as touching output pages and allocating state.

These preliminary results are workload-dependent. Rattle's implementation performs competitively on larger inputs, but small inputs in fresh processes favor the established library. The benchmark includes pinned dependencies, output validation, randomized execution order and repeated measurements, although the reported runs used shared machines. Some held-out inputs were also measured before final implementation changes.

Other repository examples include a parallel SIMD ray tracer and a small expression compiler that generates executable bytes.[^13] The ray-tracer comparison used an earlier Rattle compiler and the benchmark harness is not included in the public snapshot.

These are substantial demonstrations of proof-oriented systems programming, not evidence that Rattle universally outperforms Rust or LLVM. The performance figures are author-reported; no independent benchmark reproduction is claimed here.

## Implications for AI-Generated Software

Anthropic explicitly identifies increasingly capable language models as a motivation for Rattle. Its design suggests a shift from implementation-centered to specification-centered software development.

A conventional coding agent operates primarily against natural-language requirements, tests and compiler diagnostics. Those signals constrain its output, but usually leave an enormous space of incorrect implementations that still pass the available tests. Formal verification can substantially narrow that space.

A specification-centered development process could separate responsibilities as follows:

1. Humans and domain experts establish requirements and review their formalization.
2. AI agents generate implementations, mathematical models and proof terms.
3. An independent checker validates the proofs against the accepted specifications.
4. A verified compiler preserves the relevant guarantees through executable construction.
5. Tests, benchmarks and runtime monitoring evaluate environmental assumptions and operational requirements outside the formal model.

The critical element is the separation between proof construction and proof acceptance. A model does not have to be inherently reliable to produce a valid mathematical proof. It must produce evidence that a sufficiently trustworthy checker accepts.

This also makes verification feedback potentially valuable for automated search and reinforcement learning. A failed proof obligation provides a more structured signal than a generic test failure. A successful proof supplies a precise acceptance criterion for the property being checked.

There is nevertheless a fundamental specification problem. If an agent is allowed to modify the contract, imported mathematical definitions, axioms or checker configuration while attempting to prove the program, it may achieve a formally valid result that no longer corresponds to the original requirement. Even without malicious intent, an underspecified postcondition can permit an implementation that always returns an error.

A credible autonomous development pipeline must therefore control the specification and its dependencies independently of implementation generation. It must also establish that the artifact being checked is the artifact actually deployed.

The economic implication is conditional but important. If proof construction becomes substantially cheaper through AI assistance, more engineering effort may shift from implementation details toward semantic modeling, requirements analysis and the design of reusable mathematical abstractions. The hard part would increasingly be determining what should be proved.

## Conclusion

Rattle is an early prototype of a software engineering model in which implementations are replaceable beneath stable mathematical contracts. Its integration of systems programming, foundational proof checking and verified native compilation provides a concrete research direction beyond conventional AI-generated code.

It is not a production-ready solution. The frontend remains trusted, the verification infrastructure has disclosed soundness limitations, the compiler's formal model does not automatically establish operational availability, and the initial release carries no maintenance commitment.

What makes the project technically significant is the possibility of reducing reliance on the correctness of the code-generating agent itself. Instead of trusting an implementation because it was written by a particular human or model, software could increasingly be accepted because it carries independently checkable evidence for an explicitly reviewed specification.

The remaining challenge is to make the entire chain from human intent to mathematical specification, proof, compilation and execution sufficiently trustworthy and practical at industrial scale.

### References

[^1]: Anthropic (2026). [Rattle - initial public release](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/README.md).
[^2]: Anthropic (2026). [AnTT proof assistant](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/README.md) and [technical overview](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/overview.md).
[^3]: Anthropic (2026). [Rattle program logic](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/logic/README.md).
[^4]: Anthropic (2026). [Maximum function](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/separate/a/src/lib.rt#L23-L29) and [associated AnTT proof](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/separate/a/proofs/Lib.antt#L21-L22).
[^5]: Anthropic (2026). [Sorting interface](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/core/src/slice/sort.rt#L31-L40), [sorting specifications](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/core/specs/Sequences/Sort.antt) and [binary search implementation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/library/core/src/third_party/bisection/loops.rt).
[^6]: Anthropic (2026). [Compiler backend architecture](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/README.md) and [optimizing code generation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/codegen/optimizing/README.md).
[^7]: Anthropic (2026). [Register allocation validation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/codegen/optimizing/passes/check_alloc/src/lib.rt).
[^8]: Anthropic (2026). [Incremental query engine](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/engine/src/lib.rt).
[^9]: Anthropic (2026). [Backend refinement theorem](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md), [threat model](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/THREAT_MODEL.md) and [language reference](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/docs/REFERENCE.md).
[^10]: Anthropic (2026). [Independent verdict rechecking](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/bootstrap/recheck/README.md).
[^11]: Anthropic (2026). [Scope of the slow-kernel proof](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/kernel/proved.md).
[^12]: Anthropic (2026). [zlib benchmark methodology and preliminary results](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/zlib/benchmark/README.md).
[^13]: Anthropic (2026). [Ray tracer](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/ray_tracer/README.md) and [expression compiler](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/examples/exprc/README.md).
