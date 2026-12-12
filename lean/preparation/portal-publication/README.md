# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    An eventual quadratic upper bound for two-colour unit-fraction Rado numbers

## Original statement

    For each integer $k\ge 2$, let $U_k$ be the unit-fraction equation
    
    $$
    U_k\colon\qquad \sum_{i=1}^{k}\frac{1}{x_i}=\frac{1}{x_{k+1}}.
    $$
    
    Let $f_2(U_k)$ be the least positive integer $n$ such that every two-colouring of $\{1,\ldots,n\}$ contains a monochromatic solution to $U_k$.
    
    Do there exist a constant $C>0$ and an integer $k_0\ge 2$ such that
    
    $$
    f_2(U_k)\le Ck^2 \qquad\text{for every integer } k\ge k_0?
    $$
    
    Gaiser and Zavhorodko pose this question after citing Gaiser's cubic upper bound for all $k\ge 2$ and the lower bound $3k^2$ for all $k\ge 3$ due to Gaiser and Ramezanpour. They also record equality with that lower bound when $k=3\cdot 2^m$ for a positive integer $m$. An affirmative answer would determine the order of growth.

## Source or original work

    Collier Gaiser and Mykyta Zavhorodko, Off-diagonal Rado numbers for equations with unit fractions, arXiv preprint, first version, 2 December 2026. Section One, page two, last sentence of the opening paragraph. Definitions on page one.

## Definitions and assumptions

    A two-colouring is any map from $\{1,\ldots,n\}$ to two colours. All $k+1$ entries of a monochromatic solution lie in this interval and have the same colour. Entries may repeat, and the reciprocal equality is in the rationals.
    
    The number $f_2(U_k)$ exists for every $k\ge 2$. The Lean proposition takes $C$ to be a positive integer, since a positive real constant can be rounded up. For each $k\ge k_0$ it asks for a monochromatic solution in every two-colouring of $\{1,\ldots,Ck^2\}$. This is equivalent to the stated bound by minimality of the forcing threshold and restriction of colourings to smaller intervals.
