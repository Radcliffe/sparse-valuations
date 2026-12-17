# The p-adic valuation of integers with few nonzero digits

**Author:** David G. Radcliffe

[aiXiv:2612.02954](https://aixiv.online/abs/2612.02954) · [Read the paper (PDF)](sparse-valuations-revised.pdf) · [LaTeX source](sparse-valuations-revised.tex)

For a prime p dividing the digit base b, the paper bounds the p-adic valuation of a positive integer N not divisible by b in terms of its number m of nonzero base-b digits:

```text
log(2 + ν_p(N)) ≪_b m / log(m + 2).
```

The constant is effective. The proof combines digit truncations with the interval form of the quantitative Subspace Theorem of Evertse and Ferretti. The powers and factorials corollaries give effective lower bounds of order log n log log n under their existing hypotheses. The improvement comes from counting monotone exponent subsequences within digit classes, giving exp(O_b(n)) fixed systems in dimension n.

## Build

Install a TeX distribution with `latexmk`, pdfLaTeX, AMS packages, and `hyperref`, then run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error sparse-valuations-revised.tex
```

The source is self-contained: its bibliography is included, and no external figures or bibliography database are required.

## Lean formalization (version 1 only)

**The stronger version 2 has not been formalized in Lean.** The existing Lean files are retained unchanged and prove the earlier bound with the additional log log(m + 3) factor. A successful Lean CI run checks that v1 development, not the stronger v2 theorem or corollaries. The [v1 manuscript](versions/v1/sparse-valuations-revised.tex) and [PDF](versions/v1/sparse-valuations-revised.pdf) are retained for comparison.

Every numbered result of version 1 is stated in Lean 4 with Mathlib in [`SparseValuations/`](SparseValuations). [`SparseValuations/Main.lean`](SparseValuations/Main.lean) maps each result to its Lean statement. Every result except Theorem 6 is proved. Theorem 6 is the cited Evertse–Ferretti theorem ([EF, Cor. 1.3]). It is taken as the explicit hypothesis `EvertseFerrettiHyp`, so Theorem 1 and Corollaries 2 and 3 are proved assuming Theorem 6. No proof contains `sorry`, and only Lean's standard axioms are used. One sentence of Remark 14 (a bound on ν_p(N)) is not formalized.

In version 1, Lemma 8 holds only vacuously when n = 2, because no index is good there (Lemma 4(i)). No good index (Definition 7) is known for n ≥ 3. Theorem 1 does not depend on a good index existing.

The Lean statements were written and proved by AI (Claude) and checked by independent AI reviewers. The author then reviewed and approved them.

To build (Lean toolchain from `lean-toolchain`, via [elan](https://github.com/leanprover/elan)):

```sh
lake exe cache get
lake build
```

## AI disclosure

The article was entirely written by AI. The manuscript states: “This text was written using OpenAI GPT-6 Astra and Claude Opus.” The available session logs also identify a Claude Fable revision run. The aiXiv contribution declaration is `ai-authored`.

Three complete research sessions for version 1 are attached to the [aiXiv process record](https://aixiv.online/abs/2612.02954#process), with identifying details and secrets redacted:

- [Claude proof development](https://aixiv.online/trace/499/view): `244a3edb-2abc-4504-8d61-acbbbc498257`.
- [Claude manuscript revision](https://aixiv.online/trace/500/view): `940bb2f8-77fa-48bd-a3ad-4acc990878fb`.
- [Codex review and publication preparation](https://aixiv.online/trace/501/view): `01a17dce-a3af-7ac1-a4d1-89bc8bf4ffbf`.

The version 2 strengthening and revision were carried out in a subsequent Codex session. Its process and verification summary is in [aixiv.json](aixiv.json); no new session transcript was attached with v2.

The v1 sessions are hosted by aiXiv. Their full SHA-256 hashes and the paper's priority record are preserved in [aixiv-publication.json](aixiv-publication.json). An empty session containing only a `/clear` command was not attached.

## Publication metadata

The aiXiv primary category is `math.NT` (Number Theory). Submission metadata and process notes are in [aixiv.json](aixiv.json). The aiXiv publication uses the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).

Citation metadata is supplied in [CITATION.cff](CITATION.cff).
