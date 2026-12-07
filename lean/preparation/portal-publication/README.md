# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Pointwise Equality in Acharyya’s Conjecture 20 for Type B Set Partitions

## Original statement

    For every $n,k\in\mathbb N$ and every standard type B set partition $\pi\in S_B(\langle n\rangle,k)$, determine whether
    $$
    rcb_B(f(\pi))=ros_B(\pi)+k(k-1).
    $$
    
    Write $m_j=\min_{x\in S_j}|x|$ and $M_j=\max_{x\in S_j}|x|$ for the blocks of the partition on which a statistic is evaluated. Definition 12 counts the pairs $(s,S_j)$ with $s\in S_i$ for some $i<j$, using $s\ge m_j$ for $ros_B$ and $0<s\le M_j$ for $rcb_B$.
    
    The map $f$ first complements every letter as in Definition 13. It fixes $0$ and sends $i$ to $n+1-i$ and $-i$ to $-(n+1-i)$ for $1\le i\le n$. It then standardizes the complemented partition. Keep the zero block first, put the positive absolute minimum of each nonzero pair in its even-indexed block, and sort the pairs by increasing absolute minimum.

## Source or original work

    Amrita Acharyya, “Type B Set partitions, an analogue of restricted growth functions,” arXiv:2404.14439v1 (19 April 2024), §2, Conjecture 20, first sentence. The journal version labels the pointwise assertion Conjecture 3.16.

## Definitions and assumptions

    Let $\langle n\rangle=\{-n,-n+1,\ldots,n\}$. The ordered blocks $\pi=(S_0,\ldots,S_{2k})$ are nonempty, pairwise disjoint and cover $\langle n\rangle$. The zero block satisfies $0\in S_0$ and $S_0=-S_0$. For each $1\le r\le k$, $S_{2r}=-S_{2r-1}$ and $m_{2r}\in S_{2r}$, with $0=m_0<m_2<\cdots<m_{2k}$. Here $-S=\{-s:s\in S\}$, and the block indices start at zero.
