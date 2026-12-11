# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture Eighteen on the Stieltjes Fraction of Generalized Rueppel Series

## Original statement

    For a sequence of parameters indexed from zero, write
    $$
    \mathcal S(s(0),s(1),\ldots)
    =\cfrac{1}{1-\cfrac{s(0)x}{1-\cfrac{s(1)x}{1-\cdots}}}.
    $$
    Here the infinite fraction is the coefficientwise limit of its finite truncations. Prove that $r_{b,c}(x)=\mathcal S(s(0),s(1),\ldots)$ for the sequence specified, for every $n\ge 0$, by
    $$
    \begin{aligned}
    s(8n)=s(8n+5)&=c,\\
    s(8n+1)=s(8n+4)&=-c,\\
    s(8n+3)=-s(8n+2)&=(-1)^n\frac{b}{c^2},\\
    s(8n+7)=-s(8n+6)&=\frac{2P(n)-1}{b}.
    \end{aligned}
    $$

## Source or original work

    Paul Barry, Conjectures and results on some generalized Rueppel sequences, July 2021. Section Four, Conjecture Eighteen, page ten. The paper-folding sequence is identified at the top of page eleven.

## Definitions and assumptions

    Let $K$ be a field and let $b,c\in K$ be nonzero. In $K[[x]]$, set
    $$
    r_{b,c}(x)=1+cx+b\sum_{k\ge 2}x^{2^k-1}.
    $$
    Let $P$ be the regular paper-folding sequence (OEIS A014577), indexed from zero. For $n\ge 0$, $P(n)=1$ if the odd part of $n+1$ is congruent to $1$ modulo $4$, and $P(n)=0$ otherwise.
