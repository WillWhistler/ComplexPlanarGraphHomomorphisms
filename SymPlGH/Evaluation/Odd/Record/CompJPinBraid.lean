module

public import SymPlGH.Evaluation.Odd.Record.CompJPinSums
public import SymPlGH.Evaluation.Odd.Fine.PairedCrossing
public import SymPlGH.Evaluation.Frames.CableBraid
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJPassSquare

/-!
# The braid relation of the codes with the pins and a letter (Lemma 15.17)

Lemma 15.17, Section 13 (the braid relations of the codes).

A half-braid of a code `Q` passing the codes of `P` and a carrier `X` makes the passage of `P` through `X` natural for
the passages of `Q` (`passBlock_natural_of_halfBraid`); a unitary natural map has a natural adjoint
(`adjoint_passBlock_natural`). The pins of an opened word are the joint code of the two outer codes; every code of the
opened family satisfies the half-braid with the pins through the carrier of a letter of charge `±1`: an outer code by
the braid relations of the outer codes, a new code by its half-braid with each outer code through the letter
(`OpenedCode.braid_letter`), joined over the two outer codes and inverted. So the passage of the pins through the letter
is natural for every code (`familyPin_pairPassage_natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces
open scoped Kronecker

section Generic

variable {P Q X : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype X] [DecidableEq X]

/-- **A half-braid makes the passage of a code through a carrier natural for the passages of another code**: the
code `Q` passing `X` and then the code `P`, then the passage of `P` through `X`, is the passage of `P` through `X`
followed by `Q` passing `P` and then `X`. -/
theorem passBlock_natural_of_halfBraid {T : Matrix (P × Q) (Q × P) ℂ} {R : Matrix (X × Q) (Q × X) ℂ}
    {Pi : Matrix (X × P) (P × X) ℂ} (hb : ProbeHalfBraid T R Pi) (a b : Q) :
    passageBlock (successiveCarrierPassage R T) a b * Pi = Pi * passageBlock (successiveCarrierPassage T R) a b := by
  ext ⟨y, x⟩ ⟨x', y'⟩
  have h := congrFun (congrFun (hb b a x' x) y) y'
  simp only [passageBlock_successiveCarrierPassage, Matrix.mul_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    passageBlock, Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul] at h ⊢
  calc (∑ y₁ : X, ∑ x₁ : P, (∑ h : Q, R (y, h) (b, y₁) * T (x, a) (h, x₁)) * Pi (y₁, x₁) (x', y'))
      = ∑ y₁ : X, ∑ x₁ : P, ∑ h : Q, T (x, a) (h, x₁) * (R (y, h) (b, y₁) * Pi (y₁, x₁) (x', y')) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ y₁ : X, ∑ h : Q, ∑ x₁ : P, T (x, a) (h, x₁) * (R (y, h) (b, y₁) * Pi (y₁, x₁) (x', y')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h : Q, ∑ y₁ : X, ∑ x₁ : P, T (x, a) (h, x₁) * (R (y, h) (b, y₁) * Pi (y₁, x₁) (x', y')) :=
        Finset.sum_comm
    _ = ∑ h : Q, ∑ x₁ : P, ∑ y₁ : X, T (x, a) (h, x₁) * (R (y, h) (b, y₁) * Pi (y₁, x₁) (x', y')) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ h : Q, ∑ x₁ : P, T (x, a) (h, x₁) * ∑ y₁ : X, R (y, h) (b, y₁) * Pi (y₁, x₁) (x', y') := by
        simp only [Finset.mul_sum]
    _ = ∑ x₂ : P, ∑ h : Q, T (x₂, h) (b, x') * ∑ y₂ : X, Pi (y, x) (x₂, y₂) * R (y₂, a) (h, y') := h
    _ = ∑ x₂ : P, ∑ y₂ : X, ∑ h : Q, Pi (y, x) (x₂, y₂) * (T (x₂, h) (b, x') * R (y₂, a) (h, y')) := by
        refine Finset.sum_congr rfl fun _ _ => ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ x₂ : P, ∑ y₂ : X, Pi (y, x) (x₂, y₂) * ∑ h : Q, T (x₂, h) (b, x') * R (y₂, a) (h, y') := by
        simp only [Finset.mul_sum]

/-- The adjoint of a unitary matrix is unitary. -/
theorem adjoint_unitary_of {Z W : Type} [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] {M : Matrix Z W ℂ}
    (h₁ : Mᴴ * M = 1) (h₂ : M * Mᴴ = 1) : Mᴴᴴ * Mᴴ = 1 ∧ Mᴴ * Mᴴᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact ⟨h₂, h₁⟩

/-- A matrix equal to an adjoint has that matrix as its adjoint. -/
theorem conjTranspose_eq_of_eq {Z W : Type} {A : Matrix Z W ℂ} {B : Matrix W Z ℂ} (h : A = Bᴴ) : Aᴴ = B := by
  rw [h, Matrix.conjTranspose_conjTranspose]

end Generic

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair}

section Cable

variable {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S) (L : CrossLaws Dt)

/-- The joint crossing of the pins through an outer code is the adjoint of the passage of the outer code through the
pins. -/
theorem jointPass_cross_eq (o : Bool) :
    Odd.Opened.jointPass (S.outer.cross false o) (S.outer.cross true o) = (familyPin Dt L (Sum.inl o))ᴴ := by
  ext ⟨x, p₁, p₂⟩ ⟨⟨r₁, r₂⟩, y⟩
  change _ = star (successiveCarrierPassage (S.outer.cross o false) (S.outer.cross o true) ((r₁, r₂), y)
    (x, (p₁, p₂)))
  rw [successiveCarrierPassage_apply, star_sum]
  change ∑ k, S.outer.cross false o (x, p₁) (r₁, k) * S.outer.cross true o (k, p₂) (r₂, y) = _
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [S.outer.opposite false o, S.outer.opposite true o]
  simp only [Matrix.conjTranspose_apply, star_mul', star_star]

/-- The joint passage of the outer codes through a new code is the adjoint of the passage of the new code through the
pins. -/
theorem jointPass_mix_eq (s : τ) :
    Odd.Opened.jointPass (oldMix S (Dt s).code (Dt s).word (Dt s).emb false)
      (oldMix S (Dt s).code (Dt s).word (Dt s).emb true) = (familyPin Dt L (Sum.inr s))ᴴ := by
  ext ⟨x, p₁, p₂⟩ ⟨⟨r₁, r₂⟩, y⟩
  change _ = star (successiveCarrierPassage (oldMix S (Dt s).code (Dt s).word (Dt s).emb false)ᴴ
    (oldMix S (Dt s).code (Dt s).word (Dt s).emb true)ᴴ ((r₁, r₂), y) (x, (p₁, p₂)))
  rw [successiveCarrierPassage_apply, star_sum]
  change ∑ k, oldMix S (Dt s).code (Dt s).word (Dt s).emb false (x, p₁) (r₁, k) *
    oldMix S (Dt s).code (Dt s).word (Dt s).emb true (k, p₂) (r₂, y) = _
  refine Finset.sum_congr rfl fun h _ => ?_
  simp only [Matrix.conjTranspose_apply, star_mul', star_star]

/-- The passages of the codes of the opened family through the pins are unitary. -/
theorem familyPin_unitary : ∀ t : Bool ⊕ τ, (familyPin Dt L t)ᴴ * familyPin Dt L t = 1 ∧
    familyPin Dt L t * (familyPin Dt L t)ᴴ = 1
  | Sum.inl o => (pinCarrier S).unitary o
  | Sum.inr s => successiveCarrierPassage_unitary _ _ ((Dt s).mix_laws_adj false).iso
      ((Dt s).mix_laws_adj false).coiso ((Dt s).mix_laws_adj true).iso ((Dt s).mix_laws_adj true).coiso

/-- **The passage of the pins through the letter `l(L, −1)` is natural for every code of the opened family**
(Lemma 15.17, the braid relations, Lemma 15.17): an outer code by the braid relations of the outer codes, a new code by
its half-braids with the outer codes through the letter. -/
theorem familyPin_pairPassage_natural (t : Bool ⊕ (openedNewCodes Dt L).τ)
    (a b : ((openedNewCodes Dt L).family.code t).H) :
    passageBlock (successiveCarrierPassage ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
        (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass t) (familyPin Dt L t)) a b *
      pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)) =
    pairPassage (chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)) *
      passageBlock (successiveCarrierPassage (familyPin Dt L t)
        ((chargedSel period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W'
          (Charged.chargeOf period (Charged.dletter period false Degree.negOne))).pass t)) a b := by
  cases t with
  | inl o =>
    have hj := SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass
      ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).braid false o)
      ((chargedDCarrier period S.V S.W (Charged.dletter period false Degree.negOne)).braid true o)
    have hC := jointPass_cross_eq Dt L o
    have hb := SymPlGH.Evaluation.Odd.Fine.ProbeHalfBraid.inverse_cross hj
      (by rw [hC]; exact (adjoint_unitary_of (familyPin_unitary Dt L (Sum.inl o)).1
        (familyPin_unitary Dt L (Sum.inl o)).2).1)
      (by rw [hC]; exact (adjoint_unitary_of (familyPin_unitary Dt L (Sum.inl o)).1
        (familyPin_unitary Dt L (Sum.inl o)).2).2)
    rw [conjTranspose_eq_of_eq hC] at hb
    rw [pairSecond_pass_inl L o]
    exact passBlock_natural_of_halfBraid hb a b
  | inr s =>
    have hj := SymPlGH.Evaluation.Frames.ProbeHalfBraid.jointPass
      ((Dt s).braid_letter (Charged.dletter period false Degree.negOne) (Charged.isKeptD_negOne period false) false)
      ((Dt s).braid_letter (Charged.dletter period false Degree.negOne) (Charged.isKeptD_negOne period false) true)
    have hC := jointPass_mix_eq Dt L s
    have hb := SymPlGH.Evaluation.Odd.Fine.ProbeHalfBraid.inverse_cross hj
      (by rw [hC]; exact (adjoint_unitary_of (familyPin_unitary Dt L (Sum.inr s)).1
        (familyPin_unitary Dt L (Sum.inr s)).2).1)
      (by rw [hC]; exact (adjoint_unitary_of (familyPin_unitary Dt L (Sum.inr s)).1
        (familyPin_unitary Dt L (Sum.inr s)).2).2)
    rw [conjTranspose_eq_of_eq hC, ← (Dt s).letterPass_kept] at hb
    rw [pairSecond_pass_inr L s]
    exact passBlock_natural_of_halfBraid hb a b

end Cable

end SymPlGH.Evaluation.Odd.Record
