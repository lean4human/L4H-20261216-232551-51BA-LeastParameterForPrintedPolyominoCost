# Growth of the least minimizing polyomino parameter

## Original statement

Let $k_n$ be the smallest parameter attaining $U(n)$. Does $\sqrt{2k_n^3}/n$ tend to $1$ as $n$ tends to infinity?

## Source or original work

Carolus states the numerical claim in an August 2011 comment. Alexander Soifer defines the strict integer rounding used in the expression. The wording of the computations and the cost formula are preserved in the quotation.

## Definitions and assumptions

For $n\ge4$, minimize over integers $2\le k\le n-2$. Write $\lceil\!\lceil x\rceil\!\rceil$ for the least integer strictly greater than $x$. The minimized expression is $(n-k)^2+k^2+2\lceil\!\lceil (k+1)(n-k)(k^2-1)/(k^2+k-\sqrt{2k+2})\rceil\!\rceil$. This target uses the formula exactly as printed in comment 7011. Its reported computations disagree with that formula. For the printed cost, the least minimizing index is at least half the order from order nine onward. The displayed ratio therefore tends to positive infinity.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Covering a square with unit squares

https://web.archive.org/web/20260608144240id_/https://www.openproblemgarden.org/op/covering_a_square_with_unit_squares

File SHA-256: 046dae8c2af764aa0dc8651da4d5a9a449ba53e6607f1825e37122be2aea612d

Open Problem Garden, node 37327, comment 7011, August 1, 2011, least minimizer

$(n-k)^2+k^2+2[[(k+1)(n-k)\frac{k^2-1}{k^2+k-\sqrt{2k+2}} ]]$
Denote by $U(n)$ the minimal value of this expression when varying $k$ from 2 to $n-2$ .
For growing $n$ (checked up to $2\times 10^9$), for the lowest optimal $k$, $\sqrt{2\times k^3}/n$ seems to converge to 1, and $(\ln(U(n)-n^2))/(\ln n)$ seems to converge to 3/4.
