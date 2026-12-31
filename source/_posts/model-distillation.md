---
title: Model Distillation
date: 2026-12-31
tags: ["artificial intelligence", "machine learning", "large language models"]
subtitle: How Language Models Learn from Other Models
categories:
  - Computer Science
---

On December 30, 2026, reports that SpaceX had used Anthropic's Claude to help train Grok brought model distillation back into the news. Elon Musk responded by dismissing the significance of a "microscopic number of Anthropic coding examples." The public exchange leaves the precise training procedure and scale unclear.[^1]

But what really is distillation anyway?

For today's language models, the basic idea is straightforward: use one model to produce training material for another. Ask a capable model questions, collect its answers or worked solutions, and train a second model to reproduce useful aspects of those responses. The first is called the *teacher*, the second the *student*.

Often the student is smaller and cheaper to run, but size reduction is optional. A large model can also learn from another large model. What makes the process distillation is the use of an existing model as a source of supervision.

## Historical Context

A foundational contribution appeared in 2006, when Cristian Buciluǎ, Rich Caruana and Alexandru Niculescu-Mizil showed how to train a compact neural network to approximate a much larger ensemble. The ensemble generated predictions on additional inputs, giving the smaller network examples of the function it should learn.[^2]

Geoffrey Hinton, Oriol Vinyals and Jeff Dean developed the modern formulation in 2015. Their emphasis was on transferring probability distributions: the teacher's preferences among possible answers contain useful information beyond its single preferred answer.[^3]

The original motivation was economical deployment. With language models, this has expanded into transferring instruction following, coding strategies, reasoning traces and other observable behavior.

## From Answers to Probabilities

Two forms of distillation are especially relevant to large language models (LLMs).

In **response-based distillation**, the teacher generates text, which becomes training data for the student. Training increases the probability that the student produces those tokens in the same context. This is supervised fine-tuning on synthetic examples. It works through ordinary API access and accommodates different architectures and tokenizers, because the exchanged material is text. Sequence-level distillation has a history predating today's chat models.[^4]

In **distribution-based distillation**, the student learns from the teacher's probabilities over possible next tokens. A generated answer reveals one continuation; a probability distribution also reveals alternatives and their relative plausibility.

Suppose a teacher assigns similar probabilities to two valid continuations and almost none to an implausible third. Selecting one continuation discards that relationship. Matching the distribution lets the student learn it. Hinton and his co-authors describe this information as knowledge that is otherwise hidden in the less probable alternatives.[^3]

Temperature controls how strongly those alternatives appear:

$$
p_i^{(\tau)} = \frac{\exp(z_i/\tau)}{\sum_j \exp(z_j/\tau)}.
$$

Here, $z_i$ is a token's logit. Raising $\tau$ above one softens the distribution. A conventional training objective combines ordinary supervision with teacher matching:

$$
\mathcal{L} = (1-\alpha)\operatorname{CE}(y,p_S^{(1)})
+ \alpha\tau^2 D_{\mathrm{KL}}(p_T^{(\tau)}\Vert p_S^{(\tau)}).
$$

$T$ and $S$ denote teacher and student; $y$ is the target token. Cross-entropy rewards correct predictions, while KL divergence penalizes disagreement with the teacher. The coefficient $\alpha$ balances them, and $\tau^2$ approximately compensates for temperature's effect on gradient magnitude. For language models, the loss is averaged over token positions and training examples.[^3]

Both approaches are called distillation, but their information requirements differ. Complete probability matching requires more access than collecting answers. Different tokenizers also make direct token-level comparison difficult.

There is a further sequential complication: during deployment, the student continues from its own previous tokens. A small mistake changes the context of subsequent predictions. On-policy distillation addresses this by obtaining teacher feedback on student-generated continuations, exposing training to the situations the student actually encounters.[^5]

## Distilling Reasoning

A teacher can provide a final answer, a worked solution, or a collection of attempts from which successful solutions are selected. Reasoning distillation makes these intermediate trajectories part of the supervision.

This is particularly useful in mathematics and programming, where answers can often be checked. Tests can filter generated programs; proof assistants such as [Lean 4](/lean-4/) can verify formal proofs. Such filters improve training data, although passing a finite test suite does not establish general program correctness.

A useful interpretation is *amortized computation*. The teacher's policy may have been improved through reinforcement learning, and generating good solutions can require additional sampling or search. Student training then incorporates successful patterns into its parameters. The student may reach useful strategies more directly, although it can still require long reasoning traces.

DeepSeek-R1 illustrated this approach in 2025 by fine-tuning already pretrained models on teacher-generated examples. Its 32-billion-parameter Qwen student achieved 72.6% pass@1 on AIME 2024, compared with 79.8% for the R1 teacher under the authors' evaluation. That supports substantial transfer on a particular mathematics benchmark; it leaves broad equivalence untested. The student's pretraining also contributed capabilities, so its final performance cannot be attributed entirely to distillation.[^6]

The same interpretation extends beyond language. In diffusion models, distillation can replace a lengthy sampling procedure with fewer model evaluations. The compressed object can therefore be a computational procedure, even when the network itself is not substantially smaller.[^7]

## What Survives Compression

Distillation depends on three things: what the student can represent, what the teacher reveals, and which examples connect them.

**Capacity** constrains transfer. A smaller network may lack the resources to preserve every distinction made by its teacher. Even a more capable teacher can be harder to learn from: experiments have found that a large capacity gap can worsen student performance, with intermediate teachers sometimes helping. There is no universal compression ratio that preserves a fixed percentage of capability.[^8]

**Coverage** determines which capabilities receive supervision. A dataset dominated by common coding problems gives little direct instruction about rare languages, unusual scientific facts or long-context tasks. Generating more examples from the same narrow distribution may reinforce that imbalance. Teacher errors can also become student training targets.

**Evaluation** determines what a successful result establishes. Good performance on familiar benchmarks supports competence on those evaluations. Demonstrating more general reasoning requires testing unfamiliar problems, different solution strategies and resilience to misleading inputs.

Reasoning traces add another uncertainty. Research shows that models' explanations can omit influences that affected their answers. Learning to reproduce a teacher's explanations therefore does not establish that the student acquired the same internal computation. Useful behavioral generalization is measurable; identity of reasoning mechanisms is a stronger claim.[^9]

The practical consequence is that distillation should be evaluated against the intended workload, including its difficult and infrequent cases. Average benchmark retention alone is insufficient.

## The Economics of Distillation

Distillation moves expenditure into data generation and student training, with the expectation of reducing recurring inference costs. It becomes attractive when those savings exceed the costs of teacher queries, training, evaluation and subsequent updates.

Stable, frequently repeated workloads make this trade-off easier to justify. Rapidly changing requirements or low traffic make the initial investment harder to recover. Smaller models can also enable local deployment where a teacher would exceed available memory.

Parameter count is only one part of the calculation. Active computation, memory bandwidth, batching, context length and generated token count all affect serving costs. A student that produces much longer answers can surrender some of its per-token advantage.

Distillation also combines with quantization: the former changes what model is trained, while the latter reduces numerical precision. Their joint effect still needs measurement on the target hardware.

## Legal and Ethical Boundaries

Access permissions and copyright are separate questions. Anthropic's commercial terms restrict using its services to train competing models without express approval. Whether particular conduct breaches a contract depends on the applicable agreement and circumstances.[^10]

In the United States, the Copyright Office considers purely AI-generated material uncopyrightable. That does not extinguish rights in existing works reproduced within outputs or establish that every training use qualifies as fair use; its training analysis treats those questions as dependent on circumstances.[^11]

In the EU, providers of qualifying general-purpose models can face documentation, training-content transparency and copyright-policy obligations under the AI Act. Applicability depends on their role and the model. GDPR remains relevant when personal data is processed: synthetic generation does not establish anonymity.[^12][^13]

Ethically, distillation can broaden access to capable systems while raising questions about permission, attribution and who bears development costs. Safety also requires independent evaluation. Improved task performance does not establish that a student's safeguards, biases or failure modes match those of its teacher.

## Conclusion

Distillation is simultaneously a compression technique, a mechanism for transferring learned capabilities and a way to reuse expensive computation. Its strongest empirical achievement is that useful behavior can often be reproduced by a more economical model.

The limits remain consequential. Training transfers the information available through selected examples and supervision, subject to the student's capacity. It provides no general guarantee of preserving the teacher's complete knowledge or reasoning mechanisms.

Repeated cycles of search, verification and distillation offer a plausible route to more efficient systems. Their success depends on retaining reliable information and measuring what each transfer loses. The practical objective is to preserve the capabilities that matter where the student will actually operate.

## References

[^1]: Reuters (December 30, 2026). [Musk says he cut off Anthropic at SpaceX, Tesla over 'tainted data' dispute](https://uk.marketscreener.com/news/musk-says-he-cut-off-anthropic-at-spacex-tesla-over-tainted-data-dispute-ce7959d8d08ff324).
[^2]: Buciluǎ, C., Caruana, R., and Niculescu-Mizil, A. (2006). [Model Compression](https://www.cs.cornell.edu/~caruana/compression.kdd06.pdf). KDD 2006.
[^3]: Hinton, G., Vinyals, O., and Dean, J. (2015). [Distilling the Knowledge in a Neural Network](https://arxiv.org/abs/1503.02531).
[^4]: Kim, Y., and Rush, A. M. (2016). [Sequence-Level Knowledge Distillation](https://arxiv.org/abs/1606.07947). EMNLP 2016.
[^5]: Agarwal, R., et al. (2024). [On-Policy Distillation of Language Models: Learning from Self-Generated Mistakes](https://arxiv.org/abs/2306.13649). ICLR 2024.
[^6]: DeepSeek-AI (2025). [DeepSeek-R1: Models and evaluation results](https://github.com/deepseek-ai/DeepSeek-R1).
[^7]: Salimans, T., and Ho, J. (2022). [Progressive Distillation for Fast Sampling of Diffusion Models](https://arxiv.org/abs/2202.00512). ICLR 2022.
[^8]: Mirzadeh, S.-I., et al. (2020). [Improved Knowledge Distillation via Teacher Assistant](https://arxiv.org/abs/1902.03393). AAAI 2020.
[^9]: Chen, Y., et al. (2025). [Reasoning Models Don't Always Say What They Think](https://arxiv.org/abs/2505.05410).
[^10]: Anthropic. [Commercial Terms of Service](https://www.anthropic.com/legal/commercial-terms), section D.4. Accessed December 31, 2026.
[^11]: U.S. Copyright Office (2025). [Copyright and Artificial Intelligence](https://www.copyright.gov/policy/artificial-intelligence/), Parts 2 and 3.
[^12]: European Commission. [Guidelines on obligations for general-purpose AI providers](https://digital-strategy.ec.europa.eu/en/faqs/guidelines-obligations-general-purpose-ai-providers). Accessed December 31, 2026.
[^13]: European Data Protection Board (2024). [Opinion on AI models](https://www.edpb.europa.eu/news/edpb-opinion-on-ai-models-gdpr-principles-support-responsible-ai_en).
