# The p-adic valuation of integers with few nonzero digits

**Author:** David G. Radcliffe

[aiXiv:2612.02954](https://aixiv.online/abs/2612.02954) · [Read the paper (PDF)](sparse-valuations-revised.pdf) · [LaTeX source](sparse-valuations-revised.tex)

For a prime p dividing the digit base b, the paper bounds the p-adic valuation of a positive integer N not divisible by b in terms of its number m of nonzero base-b digits:

```text
log(2 + ν_p(N)) ≪_b m log log(m + 3) / log(m + 2).
```

The constant is effective. The proof combines digit truncations with the interval form of the quantitative Subspace Theorem of Evertse and Ferretti. Applications give lower bounds for the number of nonzero digits of powers and factorials under the conditions stated in the paper.

## Build

Install a TeX distribution with `latexmk`, pdfLaTeX, AMS packages, and `hyperref`, then run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error sparse-valuations-revised.tex
```

The source is self-contained: its bibliography is included, and no external figures or bibliography database are required.

## AI disclosure

The article was entirely written by AI. The manuscript states: “This text was written using OpenAI GPT-6 Astra and Claude Opus.” The available session logs also identify a Claude Fable revision run. The aiXiv contribution declaration is `ai-authored`.

Three complete research sessions are attached to the [aiXiv process record](https://aixiv.online/abs/2612.02954#process), with identifying details and secrets redacted:

- [Claude proof development](https://aixiv.online/trace/499/view): `244a3edb-2abc-4504-8d61-acbbbc498257`.
- [Claude manuscript revision](https://aixiv.online/trace/500/view): `940bb2f8-77fa-48bd-a3ad-4acc990878fb`.
- [Codex review and publication preparation](https://aixiv.online/trace/501/view): `01a17dce-a3af-7ac1-a4d1-89bc8bf4ffbf`.

The sessions are hosted by aiXiv. Their full SHA-256 hashes and the paper's priority record are preserved in [aixiv-publication.json](aixiv-publication.json). An empty session containing only a `/clear` command was not attached.

## Publication metadata

The aiXiv primary category is `math.NT` (Number Theory). Submission metadata and process notes are in [aixiv.json](aixiv.json). The aiXiv publication uses the [Creative Commons Attribution 4.0 International license](https://creativecommons.org/licenses/by/4.0/).

Citation metadata is supplied in [CITATION.cff](CITATION.cff).
