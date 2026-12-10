# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dębski et al., Finite and infinite barrycades, Conjecture 2(2) on the omitted element and first entry

## Original statement

    For each $i\ge2$, let $A_1(i)$ be the least positive integer omitted from the greedy row $\rho_i$ whenever such an integer exists, and let $A_2(i)=\rho_i(1)$ be its first entry. Prove or disprove the printed relation in Conjecture 2(2): for every integer $i\ge3$, whenever $A_1(i)$ is defined,
    
    $$A_2(i)=A_1(i)+1.$$
    
    The equation is asserted with the lower endpoint $i=3$ as printed in the conjecture. Conjecture 2(1), asserting exactly one omitted positive integer in every row after the first, is a separate assertion.

## Source or original work

    Michał Dębski, Jarosław Grytczuk, Paweł Naroski, Bartłomiej Pawlik, Jakub Przybyło, and Małgorzata Śleszyńska-Nowak, Finite and infinite barrycades, arXiv:2609.18476v1 (16 September 2026), DOI 10.48550/arXiv.2609.18476. §3.1, p. 6, Conjecture 2(2), as printed with i ≥ 3. The greedy construction and the definitions of A1 and A2 appear on pp. 5–6, and Algorithm 1 is on p. 11.

## Definitions and assumptions

    Let $\mathbb{N}_{>0}$ denote the positive integers. For a sequence $\mu=(a_1,a_2,\ldots)$, write $S_\mu=\{\sum_{j=1}^k a_j:k\ge1\}$. Construct the rows $\rho_1,\rho_2,\ldots$ of the greedy $\mathbb{N}$-quasi-barrycade in order. If the first $k-1$ entries of row $i$ have sum $s$, choose $\rho_i(k)$ to be the least positive integer $a$ that does not occur among those entries and satisfies $s+a\notin\bigcup_{j<i}S_{\rho_j}$.
