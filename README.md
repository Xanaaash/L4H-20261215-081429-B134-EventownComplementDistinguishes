# Complementary distinguishing sets for Eventown

## Original statement

Let $\mathcal F$ be an Eventown family and let $S$ be an inclusion-minimal set such that intersection with $S$ distinguishes all members. Then intersection with the complement of $S$ also distinguishes all members.

## Source or original work

Abisek Dewan gives a direct combinatorial proof in the cited edition, building on an earlier result about disjoint coordinate sets by Banerjee and Dewan.

## Definitions and assumptions

Every pair of family members has even intersection cardinality, including a repeated member. Two different members have different traces on the chosen set. Removing any element of that set loses this distinguishing property.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A Short Combinatorial Proof of the Eventown Theorem

https://arxiv.org/pdf/2612.16887v1

File SHA-256: e1c6fb1377a51ca544c01a0ab70ef51be0f692ae8391757cdaba0ca0973334c9

Section 2, complement of a minimal distinguishing set, page 2

Since [n] distinguishes F, we may choose an inclusion-minimal set S ⊆ [n] that distinguishes F. We claim that T = [n] \ S also distinguishes F.
