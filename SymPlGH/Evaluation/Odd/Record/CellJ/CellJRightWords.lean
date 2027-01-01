module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellUnitLegPin
public import SymPlGH.Evaluation.Odd.Record.Cell.CellVacRows
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJUnitCutAt
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMap
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZCutPositionMapR
public import SymPlGH.Evaluation.Odd.Record.Cell.CellJZPushOld
public import SymPlGH.Evaluation.Odd.Record.CellPin.CellPinLegForm
public import SymPlGH.Evaluation.Odd.Record.CopiedPinRows
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyProbe
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastPairVacua
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The two unit legs of the host and the cut range on the wire twins (Lemma 15.17)

Lemma 15.17 (the two position maps; the cut range of the end cuts), Lemma 15.17.

Generic monoidal identities (`UnitLegWords`): the unit legs `ρ⁻¹ (1 ⊗ u)`, `λ⁻¹ (u ⊗ 1)` pass an isometry `i` with
left inverse `a` (`rightLeg_incl`, `rightLeg_adj`, ...), so a unit cut `d ≫ e = p ≫ d` on `A` becomes
`d_B ≫ (a ⊗ a) e (i ⊗ i) = (a p i) ≫ d_B` on `B` (`rightLeg_conj`, `leftLeg_conj`), and a position map
`z ρ⁻¹ (ι ⊗ u) e` followed by `i ⊗ i` is `(z ι i) d_B ((a ⊗ a) e (i ⊗ i))` (`rightLeg_pos_conj`, `leftLeg_pos_conj`).
Blocks at one pin of matrices on pins and coordinates (`pinBlkAt`, `pinBlkAt_mul`, `pinRows_absorb`, `pin_rows_mul`).

At the cell, with the realization of the two probes in their wire twins: the unit cuts of the comparison code
(`jCut_firstLeg_words`, `jCut_secondLeg_words`) give `d ≫ J_X = Π_X ≫ d` for the two unit legs on the wire twins, with
`J_X` the conjugate of the cut range and `Π_X = cellPzW` (`wireLegFirst_cut`, `wireLegSecond_cut`), and the two
position maps followed by the probe realization are `(e_Z I) d J_X` (`jzCutPos_wire`, `jzCutPosR_wire`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory MonoidalCategory

namespace SymPlGH.Evaluation.Odd.Record.UnitLegWords

variable {C : Type*} [Category C] [MonoidalCategory C] {A B H : C}

/-- The right unit leg commutes with an inclusion. -/
theorem rightLeg_incl (u : 𝟙_ C ⟶ A) (i : A ⟶ B) :
    ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ u)) ≫ (i ⊗ₘ i) = i ≫ (ρ_ B).inv ≫ (𝟙 B ⊗ₘ (u ≫ i)) := by
  rw [id_tensorHom, id_tensorHom, MonoidalCategory.tensorHom_def', Category.assoc, ← whiskerLeft_comp_assoc,
      whisker_exchange,
    ← rightUnitor_inv_naturality_assoc]

/-- The left unit leg commutes with an inclusion. -/
theorem leftLeg_incl (u : 𝟙_ C ⟶ A) (i : A ⟶ B) :
    ((λ_ A).inv ≫ (u ⊗ₘ 𝟙 A)) ≫ (i ⊗ₘ i) = i ≫ (λ_ B).inv ≫ ((u ≫ i) ⊗ₘ 𝟙 B) := by
  rw [tensorHom_id, tensorHom_id, MonoidalCategory.tensorHom_def, Category.assoc, ← comp_whiskerRight_assoc, ←
      whisker_exchange,
    ← leftUnitor_inv_naturality_assoc]

/-- If `i ≫ a = 𝟙`, the right unit leg of the included unit `u ≫ i`, followed by `a ⊗ a`, is `a`
    followed by the right unit leg of `u`. -/
theorem rightLeg_adj (u : 𝟙_ C ⟶ A) (i : A ⟶ B) (a : B ⟶ A) (hia : i ≫ a = 𝟙 A) :
    ((ρ_ B).inv ≫ (𝟙 B ⊗ₘ (u ≫ i))) ≫ (a ⊗ₘ a) = a ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ u) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, hia, Category.comp_id,
    MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc, id_tensorHom]

/-- If `i ≫ a = 𝟙`, the left unit leg of the included unit `u ≫ i`, followed by `a ⊗ a`, is `a`
    followed by the left unit leg of `u`. -/
theorem leftLeg_adj (u : 𝟙_ C ⟶ A) (i : A ⟶ B) (a : B ⟶ A) (hia : i ≫ a = 𝟙 A) :
    ((λ_ B).inv ≫ ((u ≫ i) ⊗ₘ 𝟙 B)) ≫ (a ⊗ₘ a) = a ≫ (λ_ A).inv ≫ (u ⊗ₘ 𝟙 A) := by
  rw [Category.assoc, tensorHom_comp_tensorHom, Category.id_comp, Category.assoc, hia, Category.comp_id,
    MonoidalCategory.tensorHom_def', ← leftUnitor_inv_naturality_assoc, tensorHom_id]

/-- `a ≫ (b ≫ c) ≫ d` equals `a ≫ b ≫ c ≫ d`. -/
theorem assoc_mid {W X Y' Z V : C} (a : W ⟶ X) (b : X ⟶ Y') (c : Y' ⟶ Z) (d : Z ⟶ V) :
    a ≫ (b ≫ c) ≫ d = a ≫ b ≫ c ≫ d := by
  simp only [Category.assoc]

variable (u : 𝟙_ C ⟶ A) (i : A ⟶ B) (a : B ⟶ A) (hia : i ≫ a = 𝟙 A) (e : A ⊗ A ⟶ A ⊗ A) (p : A ⟶ A)

include hia in
/-- If `e` carries the right unit leg of `u` to `p` followed by that leg, then the conjugate `(a ⊗
    a) ≫ e ≫ (i ⊗ i)` carries the right unit leg of `u ≫ i` to `a ≫ p ≫ i` followed by that leg. -/
theorem rightLeg_conj (h0 : ((ρ_ A).inv ≫ (𝟙 A ⊗ₘ u)) ≫ e = p ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ u)) :
    ((ρ_ B).inv ≫ (𝟙 B ⊗ₘ (u ≫ i))) ≫ ((a ⊗ₘ a) ≫ e ≫ (i ⊗ₘ i)) =
      (a ≫ p ≫ i) ≫ ((ρ_ B).inv ≫ (𝟙 B ⊗ₘ (u ≫ i))) := by
  rw [← Category.assoc, rightLeg_adj u i a hia, Category.assoc, ← Category.assoc _ e, h0, Category.assoc,
    Category.assoc, ← Category.assoc ((ρ_ A).inv), rightLeg_incl]
  simp only [Category.assoc]

include hia in
/-- If `e` carries the left unit leg of `u` to `p` followed by that leg, then the conjugate `(a ⊗
    a) ≫ e ≫ (i ⊗ i)` carries the left unit leg of `u ≫ i` to `a ≫ p ≫ i` followed by that leg. -/
theorem leftLeg_conj (h0 : ((λ_ A).inv ≫ (u ⊗ₘ 𝟙 A)) ≫ e = p ≫ (λ_ A).inv ≫ (u ⊗ₘ 𝟙 A)) :
    ((λ_ B).inv ≫ ((u ≫ i) ⊗ₘ 𝟙 B)) ≫ ((a ⊗ₘ a) ≫ e ≫ (i ⊗ₘ i)) =
      (a ≫ p ≫ i) ≫ ((λ_ B).inv ≫ ((u ≫ i) ⊗ₘ 𝟙 B)) := by
  rw [← Category.assoc, leftLeg_adj u i a hia, Category.assoc, ← Category.assoc _ e, h0, Category.assoc,
    Category.assoc, ← Category.assoc ((λ_ A).inv), leftLeg_incl]
  simp only [Category.assoc]

include hia in
/-- The right unit leg at a position `z ≫ ι`, through `e` and `i ⊗ i`, is `z ≫ ι ≫ i` followed by
    the right unit leg of `u ≫ i` and the conjugate of `e`. -/
theorem rightLeg_pos_conj {H' : C} (z : H' ⟶ H) (ι : H ⟶ A) :
    (z ≫ (ρ_ H).inv ≫ (ι ⊗ₘ u) ≫ e) ≫ (i ⊗ₘ i) =
      (z ≫ ι ≫ i) ≫ ((ρ_ B).inv ≫ (𝟙 B ⊗ₘ (u ≫ i))) ≫ ((a ⊗ₘ a) ≫ e ≫ (i ⊗ₘ i)) := by
  have e1 : (ρ_ H).inv ≫ (ι ⊗ₘ u) = ι ≫ (ρ_ A).inv ≫ (𝟙 A ⊗ₘ u) := by
    rw [MonoidalCategory.tensorHom_def, ← rightUnitor_inv_naturality_assoc, id_tensorHom]
  have e2 := rightLeg_adj u i a hia
  simp only [Category.assoc] at e2 ⊢
  rw [← Category.assoc ((ρ_ H).inv), e1, reassoc_of% e2, reassoc_of% hia]
  simp only [Category.assoc]

include hia in
/-- The left unit leg at a position `z ≫ ι`, through `e` and `i ⊗ i`, is `z ≫ ι ≫ i` followed by
    the left unit leg of `u ≫ i` and the conjugate of `e`. -/
theorem leftLeg_pos_conj {H' : C} (z : H' ⟶ H) (ι : H ⟶ A) :
    (z ≫ (λ_ H).inv ≫ (u ⊗ₘ ι) ≫ e) ≫ (i ⊗ₘ i) =
      (z ≫ ι ≫ i) ≫ ((λ_ B).inv ≫ ((u ≫ i) ⊗ₘ 𝟙 B)) ≫ ((a ⊗ₘ a) ≫ e ≫ (i ⊗ₘ i)) := by
  have e1 : (λ_ H).inv ≫ (u ⊗ₘ ι) = ι ≫ (λ_ A).inv ≫ (u ⊗ₘ 𝟙 A) := by
    rw [MonoidalCategory.tensorHom_def', ← leftUnitor_inv_naturality_assoc, tensorHom_id]
  have e2 := leftLeg_adj u i a hia
  simp only [Category.assoc] at e2 ⊢
  rw [← Category.assoc ((λ_ H).inv), e1, reassoc_of% e2, reassoc_of% hia]
  simp only [Category.assoc]

end SymPlGH.Evaluation.Odd.Record.UnitLegWords


namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open scoped Kronecker

section PinBlocks

variable {P α β γ : Type} [Fintype P] [DecidableEq P] [Fintype β]

/-- The block at one pin of a matrix on pairs of pins and coordinates. -/
def pinBlkAt (o : P) (M : Matrix (P × α) (P × β) ℂ) : Matrix α β ℂ := Matrix.of fun a b => M (o, a) (o, b)

/-- **The block at a pin of a product whose right factor is pin-diagonal into that pin is the product of the
blocks.** -/
theorem pinBlkAt_mul (o : P) (A : Matrix (P × α) (P × β) ℂ) (B : Matrix (P × β) (P × γ) ℂ)
    (hB : ∀ s, s ≠ o → ∀ c e, B (s, c) (o, e) = 0) : pinBlkAt o (A * B) = pinBlkAt o A * pinBlkAt o B := by
  ext a e
  simp only [pinBlkAt, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single o]
  · intro s _ hs
    exact Finset.sum_eq_zero fun c _ => by rw [hB s hs c e, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ o) hn

omit [Fintype β] in
/-- **The rows at a pin of an isometry absorb the block at that pin of its range projection**, when the range
projection vanishes between that pin and the others. -/
theorem pinRows_absorb {X H : Type} [Fintype X] [Fintype H] [DecidableEq H] (Es : Matrix (P × X) H ℂ) (hiso : Esᴴ *
    Es = 1) (o : P)
    (hoff : ∀ x t x', t ≠ o → (Es * Esᴴ) (o, x) (t, x') = 0) :
    (Matrix.of fun x y => Es (o, x) y)ᴴ * pinBlkAt o (Es * Esᴴ) = (Matrix.of fun x y => Es (o, x) y)ᴴ := by
  have hfull : Esᴴ * (Es * Esᴴ) = Esᴴ := by rw [← Matrix.mul_assoc, hiso, Matrix.one_mul]
  have hh : (Es * Esᴴ)ᴴ = Es * Esᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hoff' : ∀ t x x', t ≠ o → (Es * Esᴴ) (t, x) (o, x') = 0 := by
    intro t x x' ht
    have e1 := congrFun (congrFun hh (t, x)) (o, x')
    rw [Matrix.conjTranspose_apply] at e1
    rw [← e1, hoff x' t x ht, star_zero]
  ext y x'
  have e := congrFun (congrFun hfull y) (o, x')
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single o] at e
  · rw [Matrix.mul_apply]
    exact e
  · intro t _ ht
    exact Finset.sum_eq_zero fun x _ => by rw [hoff' t x x' ht, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

omit [Fintype P] [DecidableEq P] in
/-- Rows reindexed on the left commute with a product on the right. -/
theorem submatrix_left_mul {l m o : Type} (A : Matrix m β ℂ) (B : Matrix β o ℂ) (e : l → m) :
    A.submatrix e id * B = (A * B).submatrix e id := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

omit [Fintype P] [DecidableEq P] [Fintype β] in
/-- A compressed reading in the coordinates of two isometries with their ranges. -/
theorem compress_read_eq {m n r s : Type} [Fintype m] [Fintype n] [Fintype r]
    (A : Matrix m n ℂ) (B : Matrix n r ℂ) (M : Matrix m β ℂ) (C : Matrix β γ ℂ) (D : Matrix γ s ℂ) [Fintype γ]
    [Fintype β] : Bᴴ * (Aᴴ * M * C) * D = (A * B)ᴴ * M * (C * D) := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [Fintype P] [DecidableEq P] in
/-- A product absorbing a range on the right. -/
theorem mul_absorb_right {m r : Type} [Fintype m] [Fintype r] (A : Matrix m β ℂ) (M : Matrix β r ℂ)
    (B : Matrix r γ ℂ) (C : Matrix γ r ℂ) [Fintype γ] (h : M * (B * C) = M) : A * M * B * C = A * M := by
  simp only [Matrix.mul_assoc]
  rw [h]

omit [DecidableEq P] [Fintype β] in
/-- **A column of a product with rows indexed by pins, supported at one pin.** -/
theorem pin_rows_mul [DecidableEq P] {O A B H : Type} [Fintype O] [Fintype A] (σ : O ≃ P × A)
    (Em : Matrix O H ℂ) (Rh : Matrix O B ℂ) (o : P) (b : B) (hR : ∀ t a, t ≠ o → Rh (σ.symm (t, a)) b = 0)
    (y : H) : (Emᴴ * Rh) y b = ∑ a, star (Em (σ.symm (o, a)) y) * Rh (σ.symm (o, a)) b := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp σ.symm, Fintype.sum_prod_type, Finset.sum_eq_single o]
  · rfl
  · intro t _ ht
    exact Finset.sum_eq_zero fun a _ => by rw [hR t a ht, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

omit [Fintype P] [DecidableEq P] in
/-- Reassociation of a product of five matrices. -/
theorem mul5_assoc {l m o r u : Type} [Fintype m] [Fintype o] [Fintype r] (a : Matrix l m ℂ) (b : Matrix m o ℂ)
    (c : Matrix o β ℂ) (d : Matrix β r ℂ) (e : Matrix r u ℂ) : a * b * c * d * e = a * (b * c * d * e) := by
  simp only [Matrix.mul_assoc]

end PinBlocks

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.AlphY Notation.ExtCY_2 Notation.CBaseY Notation.EActY Notation.CRY
  Notation.CRc Notation.EDagY Notation.AWY Notation.PosEY Notation.UReal Notation.inclTF Notation.probeLetters
  Notation.XW Notation.CrossEY Notation.MuCY Notation.cSY Notation.ιP Notation.HostY Notation.LamY Notation.EvY
  Notation.VacY Notation.etaY Notation.CoY Notation.ReadsY


/-- The vacuum projection `E_v Λ` on the two probe letters, as a map of words. -/
abbrev probeVacProj : (probeLetters) ⟶ (probeLetters) := InducedCategory.homMk ((EvY) ≫ (LamY))

/-- The first unit leg `ρ⁻¹ (1 ⊗ η)` on the wire twins. -/
abbrev wireLegFirst : (XW) ⟶ (XW) ⊗ (XW) := (ρ_ (XW)).inv ≫ (𝟙 (XW) ⊗ₘ hostWireUnit Y)

/-- The second unit leg `λ⁻¹ (η ⊗ 1)` on the wire twins. -/
abbrev wireLegSecond : (XW) ⟶ (XW) ⊗ (XW) := (λ_ (XW)).inv ≫ (hostWireUnit Y ⊗ₘ 𝟙 (XW))

variable (Dm : (CoY) ⟶ (CoY)) (n : ℕ) (h : Y.JCutCodeLaws Dm n)

/-- The first leg of the cut range in words. -/
theorem jCut_firstLeg_words {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    ((ρ_ (probeLetters)).inv ≫ (𝟙 (probeLetters) ⊗ₘ hostLetterUnit (Y := Y))) ≫ (Y.jCutCode Dm n h).e =
      probeVacProj Y ≫ (ρ_ (probeLetters)).inv ≫ (𝟙 (probeLetters) ⊗ₘ hostLetterUnit (Y := Y)) :=
  InducedCategory.hom_ext (by kernel_exact Y.jCutCode_firstUnitLeg Dm n h hr hm)

/-- The second leg of the cut range in words. -/
theorem jCut_secondLeg_words {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    ((λ_ (probeLetters)).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ 𝟙 (probeLetters))) ≫ (Y.jCutCode Dm n h).e =
      probeVacProj Y ≫ (λ_ (probeLetters)).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ 𝟙 (probeLetters)) :=
  InducedCategory.hom_ext (by kernel_exact Y.jCutCode_secondUnitLeg Dm n h hr hm)

/-- The first position map at the end cut is the word code idempotent, the inverse right unitor,
    the inclusion beside the host unit, and the cut code idempotent. -/
theorem jzCutPos_words :
    Y.jzCutPos Dm n h = (zWordCode Y).eOf ≫ (ρ_ (HostY).obj).inv ≫ ((ιP) ⊗ₘ hostLetterUnit (Y := Y)) ≫
      (Y.jCutCode Dm n h).e :=
  InducedCategory.hom_ext (by kernel_refl)

/-- The second position map at the end cut is the word code idempotent, the inverse left unitor,
    the host unit beside the inclusion, and the cut code idempotent. -/
theorem jzCutPosR_words :
    Y.jzCutPosR Dm n h = (zWordCode Y).eOf ≫ (λ_ (HostY).obj).inv ≫ (hostLetterUnit (Y := Y) ⊗ₘ (ιP)) ≫
      (Y.jCutCode Dm n h).e :=
  InducedCategory.hom_ext (by kernel_refl)

/-- The first wire leg at the cut. -/
theorem wireLegFirst_cut {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    wireLegFirst Y ≫ probeConj Y (Y.jCutCode Dm n h).e = cellPzW Y ≫ wireLegFirst Y :=
  UnitLegWords.rightLeg_conj (hostLetterUnit (Y := Y)) (probeIncl Y) ((AWY).adjoint (probeIncl Y))
    (probeIncl_iso Y) (Y.jCutCode Dm n h).e (probeVacProj Y) (Y.jCut_firstLeg_words Dm n h hr hm)

/-- The second wire leg at the cut. -/
theorem wireLegSecond_cut {Dw : Y.jFineCut.strands.hostObj ⟶ Y.jFineCut.strands.hostObj}
    {Dc : Y.jFineCut.cHost ⟶ Y.jFineCut.cHost} (hr : ReadsY Dm Dw Dc) (hm : Y.jFineCut.vacuum.EndCutMaps Dw) :
    wireLegSecond Y ≫ probeConj Y (Y.jCutCode Dm n h).e = cellPzW Y ≫ wireLegSecond Y :=
  UnitLegWords.leftLeg_conj (hostLetterUnit (Y := Y)) (probeIncl Y) ((AWY).adjoint (probeIncl Y))
    (probeIncl_iso Y) (Y.jCutCode Dm n h).e (probeVacProj Y) (Y.jCut_secondLeg_words Dm n h hr hm)

/-- The first position map at the end cut, followed by the probe inclusions, is the vacuum
    inclusion, the first wire leg and the conjugated cut code idempotent. -/
theorem jzCutPos_wire :
    Y.jzCutPos Dm n h ≫ (probeIncl Y ⊗ₘ probeIncl Y) =
      ((zWordCode Y).eOf ≫ vacInclW Y) ≫ wireLegFirst Y ≫ probeConj Y (Y.jCutCode Dm n h).e := by
  have e := UnitLegWords.rightLeg_pos_conj (hostLetterUnit (Y := Y)) (probeIncl Y) ((AWY).adjoint (probeIncl Y))
    (probeIncl_iso Y) (Y.jCutCode Dm n h).e (zWordCode Y).eOf (ιP)
  exact (congrArg (· ≫ (probeIncl Y ⊗ₘ probeIncl Y)) (Y.jzCutPos_words Dm n h)).trans e

/-- The second position map at the end cut, followed by the probe inclusions, is the vacuum
    inclusion, the second wire leg and the conjugated cut code idempotent. -/
theorem jzCutPosR_wire :
    Y.jzCutPosR Dm n h ≫ (probeIncl Y ⊗ₘ probeIncl Y) =
      ((zWordCode Y).eOf ≫ vacInclW Y) ≫ wireLegSecond Y ≫ probeConj Y (Y.jCutCode Dm n h).e := by
  have e := UnitLegWords.leftLeg_pos_conj (hostLetterUnit (Y := Y)) (probeIncl Y) ((AWY).adjoint (probeIncl Y))
    (probeIncl_iso Y) (Y.jCutCode Dm n h).e (zWordCode Y).eOf (ιP)
  exact (congrArg (· ≫ (probeIncl Y ⊗ₘ probeIncl Y)) (Y.jzCutPosR_words Dm n h)).trans e


end RNatCell

end SymPlGH.Evaluation.Odd.Record
