# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Near-maximal algebraic area of square-lattice walks

## Original statement

    For a walk $w$ on the square lattice starting at the origin, define its algebraic area by $A(w)=\int_w y\,dx$. A right step at height $y$ contributes $y$, a left step contributes $-y$, and a vertical step contributes zero. Let $T(L,a)$ count such walks of length $L$ with $A(w)=a$.
    
    Prove that for all $n,k\in\mathbb{Z}_{\ge 0}$ with $k<n$,
    
    $$
    \begin{aligned}
    T(2n,n^2-k)&=2\,\operatorname{A029552}(k),\\
    T(2n+1,n^2+n-k)&=4\,\operatorname{A098613}(k).
    \end{aligned}
    $$

## Source or original work

    OEIS A385672, FORMULA and COMMENTS. The entry credits Andrei Zabolotskii and is dated August 4, 2025. The conjecture line is unsigned.

## Definitions and assumptions

    Each step is one unit right, left, up, or down. The endpoint is unrestricted. Let $p(m)$ be the number of integer partitions of $m$, with $p(0)=1$. In partition-number form, the two OEIS coefficients are given by
    
    $$
    \begin{aligned}
    \operatorname{A029552}(k)
      &=p(k)+2\sum_{\substack{j\ge 1\\j^2\le k}}p(k-j^2),\\
    \operatorname{A098613}(k)
      &=\sum_{\substack{j\ge 1\\j^2-j\le k}}p\bigl(k-(j^2-j)\bigr).
    \end{aligned}
    $$
