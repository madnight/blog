---
title: Lean 4
date: 2026-12-15
tags: ["lean", "formal verification", "theorem proving"]
subtitle: Mathematical Formalization and Program Verification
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

Lean 4 is a dependently typed functional programming language and an interactive theorem prover. It allows mathematical statements, executable functions, and proofs about those functions to be expressed within one system. Its central contribution is a mechanism for constructing explicit evidence that a precisely stated claim follows from accepted definitions and assumptions.[^1]

This makes Lean relevant to mathematics, software verification, and AI-assisted reasoning. A human or an automated system can propose a proof; Lean checks the resulting formal evidence. Understanding this separation between proof construction and proof checking explains both the system's capabilities and the boundaries of its guarantees.

## Motivation: making correctness explicit

Software testing normally examines selected executions. Formal verification can establish a property for every input and execution admitted by a mathematical model, under its stated assumptions. The difference matters when a defect appears only under unusual combinations of state, input, or execution history.

Consider a sorting algorithm. Checking that its output is ordered is insufficient: a function that always returns an empty list satisfies that condition. A useful specification also requires preservation of the input elements, including their multiplicities. Formalization makes both obligations explicit and exposes what a seemingly straightforward requirement leaves unspecified.

The same reasoning applies to authorization rules, parsers, and protocol implementations. Before proving that a program is correct, its intended behavior must be expressed precisely enough to distinguish acceptable executions from failures.

Lean supports this process by representing specifications and proofs in a common language. For AI-generated software, this suggests a practical division of responsibilities: generative models propose implementations and proofs, while a verifier checks whether the evidence establishes the specified property. The specification itself still requires scrutiny.

## History and background

Leonardo de Moura started Lean at Microsoft Research in 2013. Lean 3, released in 2017, attracted a mathematical community that developed Mathlib, a shared library of formal definitions and proofs. This community became an important influence on the system's requirements and development.[^2]

Lean 4 was a substantial architectural redesign. De Moura and Sebastian Ullrich described it in their 2021 system paper; the official Lean 4.0 release followed in September 2023. Much of the implementation moved into Lean itself, making the language suitable for implementing its own elaborator, automation, and supporting infrastructure. Efficient compilation and extensibility were central objectives.[^1][^2]

The Lean Focused Research Organization, established in July 2023 under Convergent Research, provides dedicated engineering support. Alongside it, the wider community maintains libraries and tools. Mathlib supplies reusable material across algebra, analysis, topology, number theory, and other fields. This accumulated infrastructure matters because substantial proofs depend on extensive prior formalization, just as substantial software depends on libraries.[^3][^4]

## The foundation: propositions as types

Lean's logical foundation is dependent type theory. Under the Curry-Howard correspondence, a proposition is represented as a type, and a proof is a term inhabiting that type. If `P` is a proposition, `h : P` expresses that `h` provides evidence for `P`. An implication `P → Q` corresponds to a function transforming evidence for `P` into evidence for `Q`.[^5]

Dependent types extend this relationship by allowing types to depend on values. A vector type can include its length, so a function accepting a vector of length `n` can return one whose type records length `n + 1`. Some correctness requirements can therefore appear directly in function signatures.[^6]

Inductive definitions connect data and reasoning. Defining natural numbers or lists also supplies principles for proving properties by induction. Recursive definitions in Lean's total logical fragment require termination arguments, preventing unrestricted recursion from being treated as valid logical evidence. Separate programming facilities support partial computations.[^6]

Lean also distinguishes definitional equality, established through its built-in conversion rules, from propositional equality, which requires a proof. For example, `2 + 2` and `4` compute to the same natural number. A general theorem about an algorithm may instead require induction over its inputs. Computation can support checking while more general properties require additional reasoning. Lean's foundations include a hierarchy of universes, proof irrelevance for propositions, and quotient types. Classical reasoning is available through additional principles, including choice. These choices support conventional mathematics while making foundational assumptions inspectable.[^6][^7]

A conjunction provides a small example of a proof term. Given `h : p ∧ q`, the projections `h.left` and `h.right` are proofs of `p` and `q`. Placing them in the reverse order constructs a proof of `q ∧ p`.

{% vimhl lean true %}
theorem swapConj (p q : Prop) : p ∧ q → q ∧ p :=
  fun h => ⟨h.right, h.left⟩
{% endvimhl %}

## Architecture: an extensible frontend and a small kernel

Lean's surface language provides notation, implicit arguments, type classes, macros, and tactics. The elaborator resolves this convenient syntax into explicit expressions in the core language. The kernel then checks those expressions against the rules of the type theory.[^8]

This separation permits sophisticated automation without requiring every proof-search algorithm to be trusted for logical correctness. Under the ordinary proof-checking model, a defective tactic may fail, loop, or construct an invalid candidate, but the kernel rejects a candidate that does not establish its claimed proposition. This guarantee assumes a correct checker and an uncompromised checking process.[^8][^11]

Lean 4 is also designed to execute programs efficiently. Its compiler produces native executables through a compilation pipeline, while the runtime uses reference counting. When an object is uniquely owned, operations can reuse its storage while preserving the observable behavior of a functional program. This supports computationally intensive automation written in Lean itself.[^1][^9]

Proofs inhabiting `Prop` are erased during compilation, so a correctness proof does not normally become an additional computation in the running program. The remaining executable still needs to implement the behavior described by the verified definition.[^7]

Self-hosting does not establish implementation correctness: a compiler written in Lean is not thereby a verified compiler. Likewise, checking a theorem about a function and establishing that its compiled executable preserves that function's semantics are separate obligations.

## Automation without hiding the proof

Most users construct proofs through tactics rather than writing every proof term manually. `simp` rewrites expressions using established lemmas; `omega` handles many linear arithmetic obligations over integers and natural numbers. `grind` combines cooperating reasoning procedures, including congruence closure, case analysis, and arithmetic. These tools construct evidence that Lean can check.[^10]

Automation remains limited by the problem and available resources. A search procedure's failure does not establish that the proposition is false. Complex developments still require suitable definitions, intermediate lemmas, and careful decomposition.

There is also a consequential distinction between ordinary proof checking and native evaluation. Techniques such as `native_decide` use compiled computation to discharge obligations, expanding trust to the compiler and relevant execution machinery. They can provide substantial performance advantages, but their results rely on additional assumptions. An assurance argument should record which verification mechanisms were used.[^11]

## From mathematical models to software guarantees

A typical correctness claim has the form:

$$
\forall x,\quad \operatorname{Pre}(x)
\Rightarrow \operatorname{Post}(x,f(x)).
$$

For every input satisfying the precondition, the function's result satisfies the postcondition. Stateful systems require a corresponding model of transitions. An invariant can be established by proving that it holds initially and that every permitted transition preserves it. Induction then extends the result to all modeled execution traces.

For a small executable example, `cap` returns the smaller of an input and a limit. The theorem states that the result never exceeds that limit. Unfolding the function reduces the goal to an existing theorem about `min`.

{% vimhl lean true %}
def cap (limit x : Nat) : Nat :=
  min x limit

theorem cap_le (limit x : Nat) : cap limit x ≤ limit := by
  unfold cap
  exact Nat.min_le_right x limit
{% endvimhl %}

For example, an authentication model might require successful password validation and an enabled account before entering an authenticated state. A preservation proof can establish that every modeled transition respects this rule. Its practical significance depends on whether all relevant authentication paths are represented and whether the model reflects the deployed implementation.

A safety invariant rules out particular bad states. It does not by itself establish that an operation eventually succeeds, that a service remains available, or that execution finishes within a resource bound. Those properties require their own specifications and arguments.

This is the specification gap. A perfectly valid proof can establish an incomplete requirement. An authorization theorem that omits tenant isolation cannot establish tenant isolation, and a functional correctness proof that ignores execution time cannot establish resistance to timing attacks.

External implementations add another boundary. Proving a property of a Lean model of Rust or C requires a justified connection between that model and the actual program. Google's experimental Anneal addresses Rust verification using Lean, linking programs, specifications, and proofs. Its documentation identifies additional trusted components, including the translation of compiler representations and the modeled program semantics, and explicitly describes the project as alpha-quality.[^12]

## Security and the limits of trust

Successful compilation alone is insufficient evidence of a completed proof. Lean permits explicit axioms and the development placeholder `sorry`. A theorem may depend on such assumptions indirectly through imported results. The command `#print axioms theoremName` exposes its transitive axiom dependencies, allowing reviewers to distinguish accepted foundations from unfinished or unjustified assumptions.[^7]

Logical trust and operational security are also distinct. Lean metaprograms and build tooling can execute code. Processing an unfamiliar project therefore requires the precautions appropriate to executing unfamiliar software. The official validation guidance describes sandboxed construction followed by exported-proof checking, including checking with independent kernel implementations.[^11]

Independent checkers reduce reliance on one implementation, but assumptions remain: the formal logic, checker implementations, validation tooling, and interpretation of the theorem statement. For software, the compiler, runtime, operating environment, and foreign code may introduce further dependencies. A useful verification claim identifies these boundaries explicitly instead of compressing them into the word "verified."

## Why Lean matters for artificial intelligence

Formal theorem proving gives AI systems a structured feedback mechanism. A model proposes proof steps, observes the resulting goals or errors, and searches for a completed proof. Accepted proofs can provide training examples and reinforcement-learning rewards, subject to controls over theorem statements, permitted axioms, and the checking environment.[^13][^14]

LeanDojo's 2023 research introduced tooling for interacting programmatically with Lean and retrieving relevant premises from large libraries. DeepSeek-Prover-V2, described in 2025, combines subgoal decomposition, synthetic proof data, and reinforcement learning. These projects address different obstacles in proof discovery: finding useful existing facts and organizing difficult arguments into manageable components.[^13][^14]

Google DeepMind's AlphaProof demonstrated this approach on difficult competition mathematics. In the 2024 International Mathematical Olympiad evaluation, AlphaProof solved three problems and AlphaGeometry 2 solved another. Their combined score reached the silver-medal standard. The problems were manually formalized, and some solutions required up to three days, so the result should be interpreted within those conditions.[^15]

The broader significance is that proof generation and proof acceptance can have different reliability requirements. A model may generate many unsuccessful candidates; a successful candidate must still establish the designated theorem under the verifier's rules.

Autoformalization remains a separate difficulty. Translating an informal requirement into Lean can alter quantifiers, omit assumptions, or encode the wrong concept. A checked proof validates the resulting formal statement. Assessing whether that statement expresses the intended requirement remains essential.

## Practical adoption and remaining costs

Lean's development environment supports interactive inspection of goals and errors, while Lake manages builds and dependencies. These tools make proof development an incremental engineering activity. Pinning toolchains and dependency revisions helps preserve reproducibility as libraries evolve.[^8][^16]

The remaining costs include specification design, library discovery, proof maintenance, and the connection to external systems. As an engineering strategy, a bounded component with a precise contract offers a tractable starting point. Authorization decisions, parsers, or algorithmic kernels can provide useful targets when the consequences of failure justify the additional work. Broader adoption depends on making these workflows economical while preserving their assurance boundaries.

Maintenance must distinguish a changed specification from a changed proof script. A library update can break automation even when the mathematical result remains valid. Stable abstractions and explicit intermediate lemmas can make these changes easier to diagnose and repair.

## Conclusion

Lean 4 brings programming, formal specification, and proof checking into one extensible environment. Its architecture allows sophisticated automation and AI systems to construct proofs while a comparatively small kernel checks the resulting evidence. Reusable libraries and efficient metaprogramming make that architecture practically useful.

Its guarantees remain precise and conditional. They concern particular formal statements, definitions, and assumptions; applying them to deployed software requires an explicit account of compilation, execution, and model fidelity.

AI-assisted proof construction could reduce the effort required to obtain this evidence. That prospect strengthens the case for careful specifications and independent validation. Lean's enduring value is the ability to make correctness claims explicit, inspectable, and mechanically checkable.

## References

[^1]: De Moura, L., and Ullrich, S. (2021). [The Lean 4 Theorem Prover and Programming Language](https://lean-lang.org/papers/lean4.pdf). CADE 28. [DOI: 10.1007/978-3-030-79876-5_37](https://doi.org/10.1007/978-3-030-79876-5_37).
[^2]: Lean Developers. [Lean Language Reference: History](https://lean-lang.org/doc/reference/latest/Introduction/).
[^3]: Lean FRO. [About and project history](https://lean-lang.org/fro/about/).
[^4]: Mathlib community. [Mathematics in Mathlib](https://mathlib.org/mathlib-overview.html).
[^5]: Avigad, J., de Moura, L., Kong, S., and Ullrich, S. [Theorem Proving in Lean 4: Propositions and Proofs](https://lean-lang.org/theorem_proving_in_lean4/Propositions-and-Proofs/).
[^6]: Lean Developers. [The Type System](https://lean-lang.org/doc/reference/latest/The-Type-System/) and [Recursive Definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/).
[^7]: Lean Developers. [Axioms](https://lean-lang.org/doc/reference/latest/Axioms/).
[^8]: Lean Developers. [Elaboration and Compilation](https://lean-lang.org/doc/reference/latest/Elaboration-and-Compilation/).
[^9]: Lean Developers. [Reference Counting](https://lean-lang.org/doc/reference/latest/Run-Time-Code/Reference-Counting/).
[^10]: Lean Developers. [Tactic Reference](https://lean-lang.org/doc/reference/latest/Tactic-Proofs/Tactic-Reference/) and [The grind Tactic](https://lean-lang.org/doc/reference/latest/The--grind--tactic/).
[^11]: Lean Developers. [Validating a Lean Proof](https://lean-lang.org/doc/reference/latest/ValidatingProofs/).
[^12]: Google. [Anneal: Formal verification for Rust programs in Lean 4](https://github.com/google/anneal).
[^13]: Yang, K., et al. (2023). [LeanDojo: Theorem Proving with Retrieval-Augmented Language Models](https://proceedings.neurips.cc/paper_files/paper/2023/hash/4441469427094f8873d0fecb0c4e1cee-Abstract-Datasets_and_Benchmarks.html). NeurIPS 2023.
[^14]: Ren, Z. Z., et al. (2025). [DeepSeek-Prover-V2](https://arxiv.org/abs/2504.21801). Research preprint. DOI: 10.48550/arXiv.2504.21801.
[^15]: Google DeepMind (25 July 2024). [AI achieves silver-medal standard solving International Mathematical Olympiad problems](https://deepmind.google/blog/ai-solves-imo-problems-at-silver-medal-level/).
[^16]: Lean Developers. [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
