# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Buniy–Feger–Kephart Conjecture III.4 on the length of tripartite maximally entangled states (lower bound, dimensions at least three)

## Original statement

    Write $D=(d_1,d_2,d_3)$ and let $v=(v_{ijk})$ be the coordinate array of a vector in $\mathbb C^{d_1}\otimes\mathbb C^{d_2}\otimes\mathbb C^{d_3}$. Define $n_1(v),n_2(v),n_3(v)$ as the dimensions of the kernels of the three complex-linear contractions
    
    $$x\mapsto\Bigl(\sum_i v_{ijk}x_i\Bigr)_{j,k},\qquad y\mapsto\Bigl(\sum_j v_{ijk}y_j\Bigr)_{i,k},\qquad w\mapsto\Bigl(\sum_k v_{ijk}w_k\Bigr)_{i,j}.$$
    
    Define $n_{1,2,3}(v)$ as the dimension of the space of complex arrays $z=(z_{ijk})$ satisfying all three families of equations
    
    $$\sum_{j,k} v_{ajk}z_{bjk}=0,\qquad \sum_{i,k} v_{iak}z_{ibk}=0,\qquad \sum_{i,j} v_{ija}z_{ijb}=0.$$
    
    In each family, $a$ and $b$ independently range over the indices of the factor being retained. The maximally entangled class $C_D$ consists of the vectors $v$ for which each of the four invariants is at most its corresponding value at every complex tensor of the same dimensions. Let $L(v)$ be the number of nonzero coordinates of $v$ in the chosen basis.
    
    Is the following bound valid for every $d_1,d_2,d_3\ge 3$ and every $v\in C_D$?
    
    $$L(v)\ge d_1+d_2+d_3-2.$$
    
    This is the lower-bound half of the third clause of Conjecture III.4, which predicts that the minimum length in $C_D$ is $d_1+d_2+d_3-2$.

## Source or original work

    Roman V. Buniy, Robert P. Feger, and Thomas W. Kephart, “Decoherence and the Classes of Maximally Entangled States,” arXiv:2210.07618v1 (2022), §III.C, p. 18, Conjecture III.4, third clause, the lower-bound implication of the displayed equality for all three dimensions at least 3.

## Definitions and assumptions

    The three local dimensions $d_1,d_2,d_3$ are integers at least $3$. All coordinates and kernel dimensions are over $\mathbb C$. The length uses a fixed product basis.
