# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Enumeration for the stack avoiding the vincular patterns 1-32 and 12-3

## Original statement

    Let $\sigma_1=1\underline{32}$ and $\sigma_2=\underline{12}3$. Zhao conjectures that for every positive integer $n$, the sorting class has cardinality
    
    $$\bigl|\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})\bigr| = 1+\sum_{i=1}^{n-1}(n-i)C_i.$$
    
    Here $C_i=\frac{1}{i+1}\binom{2i}{i}$ is the $i$th Catalan number. At $n=1$ the sum is empty. Table 4 pairs this formula with OEIS A294790.

## Source or original work

    William Zhao, Stack-Sorting with Stacks Avoiding Vincular Patterns, arXiv:2410.17057v1 (2024), Section 5, Table 4, p. 21.

## Definitions and assumptions

    Read the stack from top to bottom. An occurrence of $1\underline{32}$ is a triple at indices $a<b<c$ with $c=b+1$ and values $x_a<x_c<x_b$. An occurrence of $\underline{12}3$ is a triple at indices $a<b<c$ with $b=a+1$ and values $x_a<x_b<x_c$.
    
    The map $\mathrm{SC}_{\sigma_1,\sigma_2}$ reads a permutation of $\{1,\ldots,n\}$ from left to right and pushes the next entry whenever the resulting stack avoids both patterns. If the push is blocked, pop the top entry to the output and retry the same entry. After all input is read, pop the remaining stack to the output. The sorting class $\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})$ consists of the inputs whose output under this right-greedy map avoids classical $231$. Such an output has no triple at indices $a<b<c$ with $x_c<x_a<x_b$. Equivalently, applying West’s stack-sorting map $s$ to the output yields the identity.
