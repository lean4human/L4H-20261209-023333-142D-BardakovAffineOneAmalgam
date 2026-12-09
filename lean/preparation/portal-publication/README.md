# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bardakov et al., Question 4.17(1) on 1-amalgams of affine simplex solutions

## Original statement

    Let $n,m>0$ be integers and let $K$ be a commutative ring. Suppose $A\colon K^{n+1}\to K^{n+1}$ and $B\colon K^{1+m}\to K^{1+m}$ are affine solutions of the $(n+1)$- and $(m+1)$-simplex equations, respectively. Suppose the two maps have a common one-coordinate overlap in the sense of Definition 4.6, so $A(x,y)=(f(x,y),h(y))$ and $B(y,z)=(h(y),g(y,z))$ for $x\in K^n$, $y\in K$, and $z\in K^m$. Must their $1$-amalgam $(A\mathbin{\#_1}B)(x,y,z)=(f(x,y),h(y),g(y,z))$ satisfy the $(n+1+m)$-simplex equation?

## Source or original work

    Bardakov et al., Set-theoretical solutions of simplex equations, arXiv:2206.08906v1, §4.3, Question 4.17(1), p. 21, restricted to $k=1$. Definition 4.6 gives the shared-coordinate condition. Theorem 4.7 gives the general compatibility criterion, and Example 4.9 writes it out for two Yang–Baxter solutions.

## Definitions and assumptions

    An affine map has the form $u\mapsto Mu+c$, with a scalar matrix and a constant vector over the common ring $K$. The last output of $A$ and the first output of $B$ depend solely on the shared input $y$ and both equal $h(y)$ for the same function $h\colon K\to K$. For a map on $K^d$, the $d$-simplex equation compares the two opposite orders of the $d+1$ vertex actions on the edge coordinates of a $d$-simplex. At each vertex the incident edges are ordered by their other endpoints, as in the rows of $MI_d$ in §3.1.
