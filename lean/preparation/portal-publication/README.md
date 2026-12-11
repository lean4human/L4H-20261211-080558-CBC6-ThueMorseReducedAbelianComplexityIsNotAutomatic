# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonautomaticity of the reduced abelian complexity of the Thue–Morse word

## Original statement

    Let $\mathbf{t}=t_1t_2\cdots$ be the Thue–Morse word over $\{0,1\}$, where $t_i$ is the number of ones in the binary expansion of $i-1$, taken modulo two. For every positive integer $n$, take all length-$n$ factors $t_it_{i+1}\cdots t_{i+n-1}$ with $i\ge 1$. Reduce each factor by replacing each maximal run of identical letters with a single copy of that letter. Two length-$n$ factors are equivalent if their reductions have the same number of zeros and the same number of ones. Let $R(n)=\rho_{\mathbf{t}}^{\mathrm{ab},\mathrm{red}}(n)$ be the number of equivalence classes.
    
    Prove that for every integer base $k\ge 2$, the sequence $(R(n))_{n\ge 1}$ in Equation Ten of the source is not $k$-automatic.

## Source or original work

    John M. Campbell, James Currie, and Narad Rampersad. Reduced complexities for sequences over finite alphabets. arXiv 2509.16034, version one, September 19, 2025. Section Three, Conclusion, page fifteen, final sentence, referring to the positive-length sequence in Equation Ten on the same page.

## Definitions and assumptions

    The sequence is indexed by the positive integers. A sequence $(a(n))_{n\ge 1}$ is $k$-automatic if a deterministic finite automaton with an initial state and a natural-number output for each state reads the canonical base-$k$ digits of $n$ from most significant to least significant and outputs $a(n)$ for every $n\ge 1$. The canonical expansion has no leading zero.
