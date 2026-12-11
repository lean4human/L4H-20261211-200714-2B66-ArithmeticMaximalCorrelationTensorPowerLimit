# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tensor power limit of arithmetic quantum maximal correlation

## Original statement

    Does there exist a finite-dimensional bipartite quantum state $\rho_{AB}$ such that
    $$
    \mu_{\mathrm{AM}}(A:B)_{\rho}<1
    \qquad\text{and}\qquad
    \lim_{n\to\infty}\mu_{\mathrm{AM}}(A^{\otimes n}:B^{\otimes n})_{\rho_{AB}^{\otimes n}}=1?
    $$
    For each positive integer $n$, group the first parties of the $n$ copies together and the second parties together.

## Source or original work

    Ian George and Marco Tomamichel, A Unified Approach to Quantum Contraction and Correlation Coefficients, arXiv preprint 2505.15281, version three, 29 March 2026. Section Seven, Conclusion and Outlook, page sixty-six, second bullet.

## Definitions and assumptions

    The local spaces $A$ and $B$ are arbitrary finite-dimensional complex Hilbert spaces. A state $\omega_{AB}$ is a positive semidefinite operator of trace one on $A\otimes B$. Its marginals are $\omega_A=\operatorname{Tr}_B(\omega_{AB})$ and $\omega_B=\operatorname{Tr}_A(\omega_{AB})$. States and marginals may be singular.
    
    For a marginal state $\tau$, put $J_{\mathrm{AM},\tau}(Z)=\tfrac12(\tau Z+Z\tau)$. The coefficient $\mu_{\mathrm{AM}}(A:B)_\omega$ is the maximum of
    $$
    \left|\operatorname{Tr}\!\left[(X\otimes Y^\ast)\omega_{AB}\right]\right|
    $$
    over Hermitian operators $X$ on $A$ and $Y$ on $B$ satisfying
    $$
    \operatorname{Tr}(\omega_A X)=\operatorname{Tr}(\omega_B Y)=0,\qquad
    \operatorname{Tr}\!\left[X^\ast J_{\mathrm{AM},\omega_A}(X)\right]
    =\operatorname{Tr}\!\left[Y^\ast J_{\mathrm{AM},\omega_B}(Y)\right]=1.
    $$
    The coefficient is zero if the feasible set is empty. Apply this same definition on the grouped local spaces for every tensor power.
