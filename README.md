# Directed girth and acyclic sets

Shrish Premkrishna · December 22, 2026

[Paper (PDF, 8 pages)](paper/girth.pdf) · [LaTeX source](paper/girth.tex) · [Lean proof](lean/README.md)

How large a set without directed cycles must a digraph on N vertices contain if it has no short directed cycle?

- **Theorem 1.1.** Directed girth C log log N forces an acyclic set of size N^c. Directed girth (1 − o(1)) log log N / log log log N does not:
  there are digraphs in which every acyclic set has size N^o(1).
- **Theorem 1.2.** For fixed g ≥ 4, directed girth g forces an acyclic set of size exp(¼ (log N)^(1 − 1/⌊g/2⌋)), and there are digraphs with
  nothing larger than exp(C (log N)^(1 − 1/(g − 1))).

**What was known.** Hajebi ([arXiv:2612.06264](https://arxiv.org/abs/2612.06264)) constructed digraphs of directed girth 4 without acyclic sets of polynomial size. The construction here uses the method of that paper.
Keevash, Li, Mohar and Reed ([2013](https://doi.org/10.1137/120875892)) showed that directed girth of order log N log log N forces an acyclic set with half of the vertices.
For g = 4 the lower bound is due to Harutyunyan, McDiarmid and Puig i Surroca ([arXiv:2603.02947](https://arxiv.org/abs/2603.02947)), with a better constant.
A [note of December 6, 2026](https://github.com/Dugongue/MathProofs/blob/3b266bb0ac9f5de60b8683f2052ce3d954635e60/DecemberOverallProofs/ConvexShatteringAndDirectedGirth.md) by Dugongue
derives from Hajebi's theorem that the directed girth can tend to infinity, like (log log N)^(1/4), while all acyclic sets have size N^o(1), and gives the power 1 − 1/g for fixed g.
Gadouleau and Riis ([arXiv:1010.2619](https://arxiv.org/abs/1010.2619v2), Example 11) had shown that the strong powers of the directed g-cycle have directed girth g and largest acyclic sets of size N^(log(g − 1)/log g). Their lemma is a step of the construction here.
For g = 4 there is a better construction in the paper on the [directed Erdős–Hajnal problem](https://github.com/ShrishPremkrishna/erdos-hajnal-directed-multicolour).

**What is open.** The right power of log N for every fixed g ≥ 5, and whether the factor log log log N in Theorem 1.1 is needed.

**What is formal.** Lean proves the following. The statements are in two files without proofs, [Statement.lean](lean/DirectedGirth/Statement.lean) and [ConsequencesStatement.lean](lean/DirectedGirth/ConsequencesStatement.lean).

| Result in the paper | Lean theorem |
|---|---|
| Theorem 1.1 | `polynomialTheorem`, `constructionTheorem` |
| Theorem 1.2 | `lowerTheorem`, `fixedGirthTheorem` |
| Proposition 2.1, the inequalities behind the lower bounds | `exactLowerTheorem` |
| Every c < e^(−2/C) will do in Theorem 1.1(i) | `sharpPolynomialTheorem` |
| Dichromatic number N^o(1) if the directed girth is much larger than log log N | `dichromaticTheorem` |

Theorem 3.1, the construction with its constants, is the lemma `core'` in [Rates.lean](lean/DirectedGirth/Rates.lean). The better rate for fixed odd g is proved on paper only. It follows from Proposition 2.1 in a few lines.
More on the proof and how to check it: [lean/README.md](lean/README.md).

**Provenance.** AI systems (OpenAI Codex and Anthropic Claude) found the proofs, wrote the Lean formalization, searched the literature and wrote
the paper. No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). The code in `lean` is under the [MIT license](lean/LICENSE). [check.py](check.py) tests the inequalities between constants, and Proposition 2.1 on small digraphs.
