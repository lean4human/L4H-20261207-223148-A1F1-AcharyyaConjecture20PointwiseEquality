import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Sort

/-! Amrita Acharyya, arXiv:2404.14439v1, Conjecture 20, pointwise equality.
The definitions use Definitions 7, 12(1), 12(4), 13 and Lemma 19. -/

/-- An ordered list of signed blocks; admissibility is imposed by `Standard`. -/
private abbrev Blocks := List (Finset ℤ)

/-- Zero-based block access, with an empty default outside the list. -/
private def block (pi : Blocks) (i : ℕ) : Finset ℤ := pi[i]?.getD ∅

/-- The minimum of the absolute values; the empty-set default is irrelevant. -/
private def minAbs (S : Finset ℤ) : ℕ := (S.image Int.natAbs).min.untopD 0

/-- The maximum of the absolute values. -/
private def maxAbs (S : Finset ℤ) : ℕ := S.sup Int.natAbs

/-- Negate every signed letter of a block. -/
private def negate (S : Finset ℤ) : Finset ℤ := S.image fun z => -z

/-- All source conditions for membership in S_B(<n>,k), including standard order. -/
private def Standard (n k : ℕ) (pi : Blocks) : Prop :=
  pi.length = 2 * k + 1 ∧
  (∀ i ∈ Finset.range pi.length, (block pi i).Nonempty) ∧
  (∀ i ∈ Finset.range pi.length, ∀ j ∈ Finset.range pi.length,
    i ≠ j → Disjoint (block pi i) (block pi j)) ∧
  ((Finset.range pi.length).biUnion (block pi) = Finset.Icc (-(n : ℤ)) (n : ℤ)) ∧
  0 ∈ block pi 0 ∧ negate (block pi 0) = block pi 0 ∧
  (∀ r ∈ Finset.range k, block pi (2 * r + 2) = negate (block pi (2 * r + 1))) ∧
  (∀ r ∈ Finset.range k, (minAbs (block pi (2 * r + 2)) : ℤ) ∈
    block pi (2 * r + 2)) ∧
  minAbs (block pi 0) = 0 ∧
  (∀ r ∈ Finset.range (k + 1), ∀ t ∈ Finset.range (k + 1), r < t →
    minAbs (block pi (2 * r)) < minAbs (block pi (2 * t)))

/-- Definition 13: signed complement fixes zero and preserves the sign. -/
private def complementLetter (n : ℕ) (z : ℤ) : ℤ :=
  if z = 0 then 0 else if 0 < z then (n : ℤ) + 1 - z else -((n : ℤ) + 1 + z)

/-- Complement every letter, retaining the original block order. -/
private def complement (n : ℕ) (pi : Blocks) : Blocks :=
  pi.map fun S => S.image (complementLetter n)

/-- Orient a paired odd/even block so that its positive absolute minimum is even. -/
private def orient (A B : Finset ℤ) : Finset ℤ × Finset ℤ :=
  if (minAbs A : ℤ) ∈ A then (B, A) else (A, B)

/-- Full standardization: orient every pair, then sort pairs by their common minimum. -/
private def standardize (k : ℕ) (pi : Blocks) : Blocks :=
  let pairs := (List.range k).map fun r =>
    orient (block pi (2 * r + 1)) (block pi (2 * r + 2))
  let ordered := pairs.mergeSort fun p q => minAbs p.2 ≤ minAbs q.2
  block pi 0 :: ordered.flatMap (fun p => [p.1, p.2])

/-- Lemma 19's map on the entire original domain, with no witness-specific branch. -/
private def f (n k : ℕ) (pi : Blocks) : Blocks := standardize k (complement n pi)

/-- Every possible (signed letter, target-block index) pair. -/
private def candidates (pi : Blocks) : Finset (ℤ × ℕ) :=
  ((Finset.range pi.length).biUnion (block pi)).product (Finset.range pi.length)

/-- Definition 12(1), with a signed comparison and the inclusive lower bound. -/
private def rosPairs (pi : Blocks) : Finset (ℤ × ℕ) :=
  (candidates pi).filter fun p =>
    (∃ i ∈ Finset.range p.2, p.1 ∈ block pi i) ∧
      (minAbs (block pi p.2) : ℤ) ≤ p.1

/-- Definition 12(4), including positivity and the inclusive upper bound. -/
private def rcbPairs (pi : Blocks) : Finset (ℤ × ℕ) :=
  (candidates pi).filter fun p =>
    (∃ i ∈ Finset.range p.2, p.1 ∈ block pi i) ∧
      0 < p.1 ∧ p.1 ≤ (maxAbs (block pi p.2) : ℤ)

/-- The source right-opener-smaller statistic. -/
private def ros (pi : Blocks) : ℕ := (rosPairs pi).card

/-- The source right-closer-bigger statistic. -/
private def rcb (pi : Blocks) : ℕ := (rcbPairs pi).card

/-- The full original universal pointwise assertion, over all source parameters. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, ∀ pi : Blocks, Standard n k pi →
    rcb (f n k pi) = ros pi + k * (k - 1)
