module

public import SymPlGH.Even.Direct.EntranceVacuumCoupons
public import SymPlGH.Even.Direct.WordProjections
public import SymPlGH.Problem.Marked.MarkedRectangularAdjoint
public import SymPlGH.Problem.Marked.MarkedOperatorCup

/-!
# The vacua as sources: the flagged typed coupons

Lemma 14.13 (Section 14). A vacuum is
a source: it sends the ribbon of its current `N`, and a node reads the ribbons it sends flagged, as the
dual word with reversed indices. So the vacuum coupon is typed `([], [(N, true)])`: its entry is the
compression, by the coordinates of the dual letter, of the reflected conjugate of the placed vacuum
(the vacuum's cap, reflected to the reversed physical word). It is the dual vector of the vacuum, and it
is natural for the mate blocks of the opposite strand.

* `IsNaturalState.flag`: a state natural on `[(n, false)]` gives, conjugated, a state natural on
  `[(n, true)]` for the mate blocks.
* `exists_bankVacuumCoupon_flagged`: the flagged typed vacuum coupon of a bank current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator
open scoped BigOperators Matrix

/-- **The dual vector of a natural state is natural for the mates** (Theorem 14.1): if `t` is natural on
`[(m, false)]` for blocks that are self-adjoint at `m`, then `conj t` is natural on `[(m, true)]`, whose
blocks are the mates. -/
theorem IsNaturalState.flag {K : Type} [CommRing K] [StarRing K] {dim : ℕ → ℕ} {n : ℕ} {h : Blocks K} {m : ℕ}
    (selfAdjoint : ∀ j i a b, star (h (m, false) j i a b) = h (m, false) j i b a)
    (mate : ∀ j i a b, h (m, true) j i a b = h (m, false) i j b a)
    {t : List ℕ → K} (nat : IsNaturalState dim n h [(m, false)] t) :
    IsNaturalState dim n h [(m, true)] (fun l => star (t l)) := by
  intro i j hi hj y' vy'
  obtain ⟨a', rfl, ha'⟩ : ∃ a', y' = [a'] ∧ a' < dim m := by
    rcases vy' with _ | ⟨ha, rest⟩
    cases rest
    exact ⟨_, rfl, ha⟩
  have e := nat j i hj hi [a'] (List.Forall₂.cons ha' List.Forall₂.nil)
  simp only [sumOver, wordBlock_single, hj, hi, ite_true] at e ⊢
  simp only [mate]
  have conj := congrArg star e
  simp only [star_sum, star_mul', selfAdjoint] at conj
  rw [conj]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

variable {q : ℕ} [Nonempty (Fin q)] {P : Presentation q q} {R : ResiduePalette P} {embedC : P.field.K →+* ℂ}
  {side oppositeSide : Bool} {colour oppositeColour : Fin q ↪ Fin q ⊕ Fin q}
  {C : NativeUniformCodeModel R side colour embedC}

end SymPlGH.Record.Direct
