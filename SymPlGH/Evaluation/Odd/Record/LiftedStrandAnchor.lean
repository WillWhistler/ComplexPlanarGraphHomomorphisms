module

public import SymPlGH.Evaluation.Odd.Record.LiftedStrandLive
public import SymPlGH.Evaluation.Odd.Record.StrandNodeData

/-!
# Anchored turns from anchored strands at the lifts

Lemma 14.34 (every strand has one start, at an end or at a cut of a circle,
with a variable of the text; its position at a piece is the variable carried along the strand, moved across a branch of
the reference by the list of the branch), read in the labelled frame of Section 14.

A strand correspondence of a compressed expression at a right lift (`LiftedLetters.StrandCorrespondenceL`) places its
turn slots on the nodes of a strand graph and says that every tuple of turn slots compatible at the lift is read from
values at the nodes that are linked along every step by injective maps on both sides and fixed at the starts by the
text. When every turn node lies on a strand with a start, or on a strand through an internal slot, the compatible turn
tuple is unique (`LiftedLetters.anchoredCL_of_correspondence`): two compatible tuples have values agreeing at the
starts, hence along every strand, hence at every turn slot.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (CExpr CompressedExpansion WordProgram OExpr Letter Word dualLetter)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {d : ℕ} {code : RT.Perms ↪ Fin d} {act : H → RT.Perms → RT.Perms} {inProgram outP : CExpr R₀.signature → H}
  {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)]}
  {couponOutL : H → Fin R₀.signature.coupons → RT.Perms → TSel R₀.readerCount → TSel R₀.readerCount}
  {carries : Fin R₀.signature.coupons → Bool}
  {tabC : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → Prop}
  {tabF : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}

variable (T hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF) in
/-- **A strand correspondence of a compressed expression at a right lift** (Lemma 14.34, in the labelled frame of
Section 14) over a strand graph with nodes `N`, steps `Step` and starts `starts`: every turn slot is read, through a
map `slotMove`, from the value at its node; along every step the values at the two ends are linked by injective maps
on both sides (the moves of the branches crossed); at the starts the values are read from the text.
Every tuple of turn slots compatible
at the lift comes from such values. -/
structure StrandCorrespondenceL (ρ : H) (c : CExpr R₀.signature) {N : Type} (Step : N → N → Prop)
    (starts : List N) where
  /-- The node of every turn slot. -/
  node : ℕ → N
  /-- The turn slot read from the value at its node, at a text tuple. -/
  slotMove : List (Fin d) → ℕ → ℕ → ℕ
  /-- The map at the source of a step, at a text tuple. -/
  stepL : List (Fin d) → N → N → ℕ → ℕ
  /-- The map at the target of a step, at a text tuple. -/
  stepR : List (Fin d) → N → N → ℕ → ℕ
  stepL_injective : ∀ y p q, Step p q → Function.Injective (stepL y p q)
  stepR_injective : ∀ y p q, Step p q → Function.Injective (stepR y p q)
  /-- The value at a start, read from the text. -/
  startVal : List (Fin d) → N → ℕ
  /-- Every turn tuple compatible at the lift is read from linked values at the nodes. -/
  vals : ∀ y t : List (Fin d), t.length = (wordCoords ws X (turnCoords X letterCup ws) c).length →
    ReadsRange c y →
    T.StrandCompatibleCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c y t [] →
    ∃ val : N → ℕ, (∀ k (hk : k < t.length), (t.get ⟨k, hk⟩).val = slotMove y k (val (node k))) ∧
      (∀ p q, Step p q → stepL y p q (val p) = stepR y p q (val q)) ∧ (∀ s ∈ starts, val s = startVal y s)

/-- **Anchored strands give anchored turns at the lifts** (Lemma 14.34): when every turn node lies
on a strand containing
a start or an internal slot, at most one tuple of turn slots is compatible at the lift. -/
theorem anchoredCL_of_correspondence {ρ : H} {c : CExpr R₀.signature} {N : Type} {Step : N → N → Prop}
    {starts : List N}
    (corr : T.StrandCorrespondenceL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF ρ c Step
      starts)
    (intl : ℕ → Word → Word → List ℕ)
    (hinj : ∀ y, ∀ j ∈ internalIdx X ws letterCup intl c, Function.Injective (corr.slotMove y j))
    (hanch : ∀ k < (wordCoords ws X (turnCoords X letterCup ws) c).length,
      (∃ s ∈ starts, Relation.EqvGen Step (corr.node k) s) ∨
      (∃ j ∈ internalIdx X ws letterCup intl c, j < (wordCoords ws X (turnCoords X letterCup ws) c).length ∧
        Relation.EqvGen Step (corr.node k) (corr.node j))) :
    T.AnchoredCL hreaders code act inProgram outP X ws letterCup couponOutL carries tabC tabF intl ρ c := by
  intro y t t' ht ht' hy hc hc' hint
  obtain ⟨val, hk, hv, hs⟩ := corr.vals y t ht hy hc
  obtain ⟨val', hk', hv', hs'⟩ := corr.vals y t' ht' hy hc'
  refine List.ext_get (ht.trans ht'.symm) fun k h₁ h₂ => Fin.ext ?_
  have agree : ∀ {a b : N}, Relation.EqvGen Step a b → (val a = val' a ↔ val b = val' b) := fun h =>
    eqvGen_agree (corr.stepL y) (corr.stepR y) (corr.stepL_injective y) (corr.stepR_injective y) val val' hv hv' h
  rcases hanch k (ht ▸ h₁) with ⟨s, hsm, hrel⟩ | ⟨j, hj, hjl, hrel⟩
  · rw [hk k h₁, hk' k h₂, (agree hrel).mpr ((hs s hsm).trans (hs' s hsm).symm)]
  · have hj₁ : j < t.length := ht ▸ hjl
    have hj₂ : j < t'.length := ht' ▸ hjl
    have htj : t.get ⟨j, hj₁⟩ = t'.get ⟨j, hj₂⟩ := by
      have := hint j hj
      rw [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] at this
      exact Option.some.inj this
    have hvj : val (corr.node j) = val' (corr.node j) := by
      apply hinj y j hj
      rw [← hk j hj₁, ← hk' j hj₂, htj]
    rw [hk k h₁, hk' k h₂, (agree hrel).mpr hvj]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
