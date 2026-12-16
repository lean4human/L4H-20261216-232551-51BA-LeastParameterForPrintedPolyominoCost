# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Growth of the least minimizing polyomino parameter

## Original statement

    Let $k_n$ be the smallest parameter attaining $U(n)$. Does $\sqrt{2k_n^3}/n$ tend to $1$ as $n$ tends to infinity?

## Source or original work

    Carolus states the numerical claim in an August 2011 comment. Alexander Soifer defines the strict integer rounding used in the expression. The wording of the computations and the cost formula are preserved in the quotation.

## Definitions and assumptions

    For $n\ge4$, minimize over integers $2\le k\le n-2$. Write $\lceil\!\lceil x\rceil\!\rceil$ for the least integer strictly greater than $x$. The minimized expression is $(n-k)^2+k^2+2\lceil\!\lceil (k+1)(n-k)(k^2-1)/(k^2+k-\sqrt{2k+2})\rceil\!\rceil$. This target uses the formula exactly as printed in comment 7011. Its reported computations disagree with that formula. For the printed cost, the least minimizing index is at least half the order from order nine onward. The displayed ratio therefore tends to positive infinity.
