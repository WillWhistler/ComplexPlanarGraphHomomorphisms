module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPairFirstRel
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedHeadCutsCopied
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedPointActual
public import SymPlGH.Evaluation.Odd.Record.Cell.CellMixCopied
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The head slices of the old codes lie in the image of the comparison slices (Lemma 15.17)

Lemma 15.17 (the relative units), Lemma 15.17 (the opened code is the whole bundle),
Lemma 15.17 (the heads `B_(r_o p) ⊗ 1` of the old codes at their copied points).

The passage of the one-slot algebra through a carrier of the outer codes is the cable of the passages of `O_L` and
`O_R`, `B_((a, b), (c, d)) = B^L_(a c) B^R_(b d)`, and the blocks of a row of each passage sum to the identity. So the
head block of one outer code at its copied point is the sum of the cable blocks over the other coordinate,
`B^L_(r_L p) = Σ_t B_((r_L, r_R), (p, t))` (`pairBlock_sum_right`, `pairBlock_sum_left`). At the whole bundle the
cable blocks beside the identity are the comparison slices at the relative units, so the head slices of both old
codes are combinations of the comparison slices (`heads_inImage_of`), on both fused letters: the first letter of the
pair passes the old codes as the carrier `W_(N−1)` at `j = 0` and `V_(N−1)` at `j = 1`
(`openedNewCodes_pairFirst_pass_inl`), and the relative units are natural from its pair passage
(`RNatCell.sortsLeftD_pairFirst_rel`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

section Cable

open Matrix SymPlGH.CopyPartition
open scoped Kronecker

variable {Y Z X₀ X₁ H : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype X₀]
  [Fintype X₁] [Fintype H]

/-- A sum of Kronecker products with the identity is the Kronecker product of the sum. -/
theorem sum_kronecker_one_right {ι : Type} [Fintype ι] (M : ι → Matrix Y Y ℂ) :
    ∑ i, M i ⊗ₖ (1 : Matrix Z Z ℂ) = (∑ i, M i) ⊗ₖ (1 : Matrix Z Z ℂ) := by
  ext ⟨x, z⟩ ⟨y, w⟩
  simp only [kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul]

/-- A block of the first passage of a cable is the sum of the cable blocks over the second coordinate, when the rows
of the second passage sum to the identity. -/
theorem pairBlock_sum_right (T₀ : Matrix (Y × X₀) (X₀ × Y) ℂ) (T₁ : Matrix (Y × X₁) (X₁ × Y) ℂ)
    (h₁ : ∀ a, ∑ x, passageBlock T₁ a x = 1) (r₀ p : X₀) (r₁ : X₁) :
    ∑ t, passageBlock (successiveCablePassage T₀ T₁) (r₀, r₁) (p, t) = passageBlock T₀ r₀ p := by
  simp only [passageBlock_successiveCablePassage]
  rw [← Finset.mul_sum, h₁, Matrix.mul_one]

/-- A block of the second passage of a cable is the sum of the cable blocks over the first coordinate, when the rows
of the first passage sum to the identity. -/
theorem pairBlock_sum_left (T₀ : Matrix (Y × X₀) (X₀ × Y) ℂ) (T₁ : Matrix (Y × X₁) (X₁ × Y) ℂ)
    (h₀ : ∀ a, ∑ x, passageBlock T₀ a x = 1) (r₀ : X₀) (r₁ p : X₁) :
    ∑ t, passageBlock (successiveCablePassage T₀ T₁) (r₀, r₁) (t, p) = passageBlock T₁ r₁ p := by
  simp only [passageBlock_successiveCablePassage]
  rw [← Finset.sum_mul, h₀, Matrix.one_mul]

/-- **The blocks of the two passages of a cable at a point lie in the span of a family** whose combinations give the
cable blocks of that point beside the identity: `Σ_x e_(x t) ρ_x = B_((r₀, r₁), t) ⊗ 1` for every `t` puts both
`B^0_(r₀ p) ⊗ 1` and `B^1_(r₁ p) ⊗ 1` in the span of `ρ`. -/
theorem cableBlocks_inSpan (T₀ : Matrix (Y × X₀) (X₀ × Y) ℂ) (T₁ : Matrix (Y × X₁) (X₁ × Y) ℂ)
    (h₀ : ∀ a, ∑ x, passageBlock T₀ a x = 1) (h₁ : ∀ a, ∑ x, passageBlock T₁ a x = 1)
    (ρ : H → Matrix (Y × Z) (Y × Z) ℂ) (e : H → X₀ × X₁ → ℂ) (r₀ : X₀) (r₁ : X₁)
    (he : ∀ t, ∑ x, e x t • ρ x = passageBlock (successiveCablePassage T₀ T₁) (r₀, r₁) t ⊗ₖ (1 : Matrix Z Z ℂ)) :
    (∀ p, ∃ u : H → ℂ, passageBlock T₀ r₀ p ⊗ₖ (1 : Matrix Z Z ℂ) = ∑ x, u x • ρ x) ∧
      (∀ p, ∃ u : H → ℂ, passageBlock T₁ r₁ p ⊗ₖ (1 : Matrix Z Z ℂ) = ∑ x, u x • ρ x) := by
  refine ⟨fun p => ⟨fun x => ∑ t, e x (p, t), ?_⟩, fun p => ⟨fun x => ∑ t, e x (t, p), ?_⟩⟩
  · rw [← pairBlock_sum_right T₀ T₁ h₁ r₀ p r₁, ← sum_kronecker_one_right]
    simp only [← he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_smul.symm
  · rw [← pairBlock_sum_left T₀ T₁ h₀ r₀ r₁ p, ← sum_kronecker_one_right]
    simp only [← he]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_smul.symm

end Cable

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes
open scoped Kronecker

section Letters

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}

/-- The first letter `l(R, 1)` of the pair `1` is carried by the right carrier of the last kept grade. -/
theorem chargedDCarrier_pairLetterE_one (S : ChargedSupportInputs D period pair) :
    chargedDCarrier period S.V S.W (pairLetterE period 1) = S.V (Charged.KeptGrade.last period).1 := by
  rw [chargedDCarrier_dletter]
  unfold chargedCarrier
  have hv : Charged.grade period ((ExpansionTable.pairDeg period true : Degree period).charge) =
      (Charged.KeptGrade.last period).1 := by
    show ((-(Degree.one : Degree period).charge : ZMod period)).val = period - 1
    rw [Degree.charge_one]
    exact Charged.negOne_val period
  rw [Charged.letterEquiv_letter]
  simp only [decide_true, ite_true]
  rw [hv]

variable {S : ChargedSupportInputs D period pair}

/-- The first letter of the pair passes an old code as the carrier of the old codes at that letter. -/
theorem openedNewCodes_pairFirst_pass_inl {τ : Type} [Fintype τ] [DecidableEq τ] (Dt : τ → OpenedCode S)
    (L : CrossLaws Dt) (j : Fin 2) (o : Bool) :
    (pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o) =
      (chargedDCarrier period S.V S.W (pairLetterE period j)).pass o :=
  ((openedNewCodes Dt L).chargedSel_pass_inl _ (Charged.isKeptD_pairDeg period (decide (j = 1))) o).trans
    (chargedSel_toFrob_pass period S.V S.W _ o)

/-- **The head slices of the old codes lie in the span of a family of slices** that gives the cable blocks of the
pair passage at the copied pair beside the identity: when `Σ_x e_(x t) ρ_x = B_((r_L, r_R), t) ⊗ 1` for the pair
passage `B` through the carrier of the old codes at the first letter, the head slice `B_(r_o p) ⊗ 1` of either old code
at its copied point is a combination of the `ρ_x`. -/
theorem heads_inImage_of (Dt : RNatSort → OpenedCode S) (L : CrossLaws Dt)
    (j : Fin 2) {H : Type} [Fintype H] (ρ : H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ)
    (e : H → S.outer.X false × S.outer.X true → ℂ)
    (he : ∀ t, ∑ x, e x t • ρ x = passageBlock (pairPassage (chargedDCarrier period S.V S.W (pairLetterE period j)))
      (copiedPt S false, copiedPt S true) t ⊗ₖ (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ))
    (o : Bool) (p : ((openedNewCodes Dt L).family.code (Sum.inl o)).H) :
    ∃ u : H → ℂ, placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o j) p =
      ∑ x, u x • ρ x := by
  have hs : placeSlice (ResolvedChargedData.headAction (Dt := Dt) (L := L) (copiedPt S) o j) p =
      passageBlock ((chargedDCarrier period S.V S.W (pairLetterE period j)).pass o) (copiedPt S o) p ⊗ₖ
        (1 : Matrix (Fin q × Unit) (Fin q × Unit) ℂ) := by
    refine (placeSlice_copyRowAction (Z := Fin q × Unit)
      ((pairFirstCarrier period (openedNewCodes Dt L).V' (openedNewCodes Dt L).W' j).pass (Sum.inl o))
      (copiedPt S o) p).trans ?_
    rw [openedNewCodes_pairFirst_pass_inl Dt L j o]
    rfl
  have hspan := cableBlocks_inSpan
    ((chargedDCarrier period S.V S.W (pairLetterE period j)).pass false)
    ((chargedDCarrier period S.V S.W (pairLetterE period j)).pass true)
    ((chargedDCarrier period S.V S.W (pairLetterE period j)).magic false).rowSum
    ((chargedDCarrier period S.V S.W (pairLetterE period j)).magic true).rowSum ρ e _ _ he
  cases o
  · obtain ⟨u, hu⟩ := hspan.1 p
    exact ⟨u, hs.trans hu⟩
  · obtain ⟨u, hu⟩ := hspan.2 p
    exact ⟨u, hs.trans hu⟩

end Letters

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (hper : 2 < period) (sc : RNatSort → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (sc (.comp j)).K (sc (.comp j)).Pw (kc j))
  (L : CrossLaws (cellCodes Y (Y.sortsLeftD hper sc kc Dd)))

open scoped Notation.NYD

/-- **The relative units of the comparison codes are natural from the pair passage through the carrier of the old codes
at the first letter of the pair**, on both fused letters (Lemma 15.17): `W_(N−1)` at `j = 0`, `V_(N−1)` at
`j = 1`. -/
theorem sortsLeftD_pairFirst_rel (j : Fin 2) :
    MatrixPassNatural (pairPassage (chargedDCarrier period S.V S.W (pairLetterE period j)))
      ((pairFirstCarrier period (NYD).V' (NYD).W' j).pass (Sum.inr (RNatSort.comp j)))
      (Y.sortsRelD hper sc kc Dd (RNatSort.comp j)) := by
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact Y.sortsLeftD_pairFirst_rel_zero hper sc kc Dd L (RNatSort.comp 0)
  · rw [chargedDCarrier_pairLetterE_one S]
    exact Y.sortsLeftD_pairFirst_rel_one hper sc kc Dd L 1

end RNatCell

end SymPlGH.Evaluation.Odd.Record
