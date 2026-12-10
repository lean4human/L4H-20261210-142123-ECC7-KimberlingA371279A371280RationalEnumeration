# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling’s rational enumeration conjecture (OEIS A371279 and A371280)

## Original statement

    Start with $g_1=U_1=(1)$. For each $n\ge 1$, write the cumulative list as $U_n=(x_1,\ldots,x_m)$. Append all values
    \[
    \frac{x_i}{1+x_j}\qquad (1\le i,j\le m)
    \]
    in increasing order of $i$ and, for each fixed $i$, in increasing order of $j$. Keep only the first occurrence of each rational value in the resulting list. Call the retained list $U_{n+1}$ and its new suffix $g_{n+1}$. Read the generations $g_1,g_2,\ldots$ in order to obtain $T$. OEIS A371279 and A371280 give the reduced numerators and denominators of the same rows.
    
    The conjecture is that every rational $r$ with $0<r\le 1$ occurs exactly once in $T$. Equivalently, for each such $r$ there is exactly one pair of positive integers $(n,k)$ with $1\le k\le |g_n|$ such that the $k$th entry of $g_n$ is $r$.

## Source or original work

    Clark Kimberling, The On-Line Encyclopedia of Integer Sequences, A371279 (2024). The first two paragraphs of COMMENTS give the generation rule and the conjecture. A371280 is the companion denominator array.

## Definitions and assumptions

    All operations and equality are over the exact rationals. The ordered pairs include $i=j$.
