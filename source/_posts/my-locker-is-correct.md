---
title: My Locker Is Correct
date: 2026-12-09
tags: ["linux", "rust", "lean", "formal verification", "security"]
subtitle: Formal Verification of Key Security Properties of a Linux VT Locker Using Google’s Lean 4-Based Rust Verifier
categories:
  - Computer Science
---

Back at university, I noticed something on one of our campus Linux computers. Even when the Xorg desktop on TTY 7 was locked, I could still switch to the text consoles on TTY 1 through TTY 6. I made a habit of checking, and every so often I’d find a shell where someone had forgotten to log out. When that happened, I left a short note in the user’s home directory reminding them to log out of their text-console sessions before walking away. Then I logged out of the shell.

Wayland came along later, but the same gap remained. A Wayland screen locker locks the graphical session. By itself, it doesn’t lock shells on other TTYs or prevent you from switching to them. I wanted one lock action that would keep those sessions out of reach, too.

## From physlock to Lockdelve

That led me to [physlock](https://github.com/xyb3rt/physlock), a small C program that switches to a password prompt on a separate Linux virtual terminal and blocks switching to the others. It works at the virtual-terminal layer, without having to lock Xorg or Wayland itself. Its upstream repository is archived, and I didn’t want to rely on unmaintained code for a security-sensitive tool.

I used GPT-6.2 Sol to help port it from C to Rust and add tests. The first version worked in my initial test. I called the tool [Lockdelve](https://github.com/madnight/lockdelve). Getting it to run was the starting point. I also wanted a way to check a few specific claims about what it would and wouldn’t do.

## What I wanted to prove

I’d previously dabbled with Coq, now called [Rocq](https://rocq-prover.org/releases/9.0), and written a few simple proofs. I’ve also long been interested in category theory and machine-checked proofs. Then I came across [Anneal](https://github.com/google/anneal), Google’s experimental verifier for Rust. Anneal captures the compiler’s intermediate representation of a Rust function and uses Lean 4 to check a proof against a specification you provide. I wanted to try it on three decisions that matter to a locker:

1. **Recovery requires a root caller.** Even if Lockdelve itself gains elevated privileges, an ordinary caller must not be allowed to use its manual controls to re-enable switching.
2. **Readiness requires both conditions.** Lockdelve must not report a successful lock before the password console is active and Linux has accepted the request to block switching.
3. **Normal release requires both PAM checks.** Lockdelve must only accept an unlock attempt when PAM accepts both the password and the account. The application supplies both results from the same attempt.

I wrote a separate specification for each decision. Anneal took the [Rust functions](https://github.com/madnight/lockdelve/blob/d951f7b216bd7c70b3ce5c0423e990388a8e997f/src/verification_policy.rs) as input, and Lean 4 checked that each function returned the result its specification called for, for every possible input. All three checks passed. The [Lean 4 proof](https://github.com/madnight/lockdelve/blob/d951f7b216bd7c70b3ce5c0423e990388a8e997f/verification/anneal/Proof.lean) and [expected results](https://github.com/madnight/lockdelve/blob/d951f7b216bd7c70b3ce5c0423e990388a8e997f/verification/anneal/policies.json) are in the repository.

The proofs cover those three Rust decisions.

## Where I think this is going

I expect to keep using Python and similar languages for quick prototypes. But as coding models make it easier to translate a working prototype, I expect more of the code that survives to be written in Rust, or written from the outset in languages and tools designed for formal verification. The hard part will still be deciding what the program must guarantee. With Lockdelve, that meant taking a vague idea of what “locked” should mean and turning it into three claims I could actually check.
