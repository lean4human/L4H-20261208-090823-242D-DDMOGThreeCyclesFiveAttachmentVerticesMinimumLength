# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum common length of three directed cycles with five attachment vertices

## Original statement

    For $p=3$ and $s=5$ in Question 1.10, let $L\ge 3$ be the common length of three vertex-disjoint directed cycles. A length is feasible if the cycles form a five-node ornament on some finite difference distance magic oriented base under the unshifted weighted sum in Definitions 1.4–1.5. Prove that the minimum feasible length is $7$, including a witness at $L=7$ and a lower bound $L\ge 7$ for every feasible length.

## Source or original work

    Aceska, Lort, Ripperger and Wilcher, Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1, §1.2, Question 1.10. Definitions 1.4–1.5 and Theorem 1.7 specify the unshifted attachment and its balance condition.

## Definitions and assumptions

    The base is allowed to be edgeless. Its order $n$ is existential and its given DDM labeling is a bijection onto $\{1,\ldots,n\}$. The three cycles are consistently directed and together use one bijection $h$ onto $\{n+1,\ldots,n+3L\}$. Write $w(x)=h(\operatorname{pred}x)-h(\operatorname{succ}x)$ for the internal weight at a cycle vertex. In the weighted sum, $w(x)=a>0$ gives an arc from $x$ to the base vertex labeled $a$, and $w(x)=-a<0$ gives the reverse direction. The join retains both internal arc sets and both labelings. Exactly five distinct base vertices are incident to cross arcs and the combined labeling has weight zero at every vertex. Equivalently, the five distinct nonzero magnitudes $a=|w(x)|$ are at most $n$, and for each such $a$ the actual labels satisfy $\sum_{w(x)=a} h(x)=\sum_{w(x)=-a} h(x)$. The Lean target writes $h(x)=n+o(x)$ with offsets $o(x)$ ranging bijectively over $\{1,\ldots,3L\}$.
