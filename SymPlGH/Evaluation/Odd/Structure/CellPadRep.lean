module

public import SymPlGH.Evaluation.Odd.Structure.CellLabelTransfer
public import SymPlGH.Evaluation.Odd.Structure.CellCutRho

/-!
# The matching cut of a scalar-corner fine cut represented on the pad of a cell (Lemmas 15.17 and 15.16)

See Lemmas 15.17 and 15.16.

* `CutRepresentation.pullbackConj`: a cut representation of `B` pulled back along a multiple `L` of a unitary from the
  coordinates of `A`, when `s⁻¹ Lᴴ x L` lies in a grade of `B` for every graded `x` of `A`, is a cut representation
  of `A` with the same scale;
* `insertLeftUnit_mul_of_eq`: `(L b ⊗ 1) L = (L ⊗ L)(b ⊗ 1)`, so a multiplicative `L` intertwines the left
  multiplications (`leftAction_conj_of_mul`);
* `FineCut.cellPadRep`: at a scalar corner the matching cut of the fine cut is represented on the pad `S = z_c W` of
  a cell, through the opening of the labels and the cut-wire representation of the label algebra
  (`cellCutRepresentation`); `FineCut.cellPadCut`: the matching cut read on the pad.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.TwoSorted
open scoped Kronecker

namespace Selection.CutRepresentation

variable {A B : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation B κ)
  (L : Matrix A.ι B.ι ℂ) {s : ℝ} (hs : (s : ℂ) ≠ 0) (hiso : Lᴴ * L = (s : ℂ) • 1) (hco : L * Lᴴ = (s : ℂ) • 1)
  (hmem : ∀ (g : A.G) (x : Matrix A.ι A.ι ℂ), x ∈ A.part g → ∃ h : B.G, ((s : ℂ))⁻¹ • (Lᴴ * x * L) ∈ B.part h)

/-- The conjugation `x ↦ s⁻¹ Lᴴ x L`, as a linear map. -/
def conjLin {X Y : Type} [Fintype X] [Fintype Y] (L : Matrix X Y ℂ) (s : ℝ) :
    Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ where
  toFun x := ((s : ℂ))⁻¹ • (Lᴴ * x * L)
  map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
  map_smul' t x := by rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm]; rfl

theorem conjLin_apply {X Y : Type} [Fintype X] [Fintype Y] (L : Matrix X Y ℂ) (s : ℝ) (x : Matrix X X ℂ) :
    conjLin L s x = ((s : ℂ))⁻¹ • (Lᴴ * x * L) := rfl

include hs hco in
/-- The conjugation by a multiple of a unitary is multiplicative. -/
theorem pullbackConj_mul (x y : Matrix A.ι A.ι ℂ) :
    ((s : ℂ))⁻¹ • (Lᴴ * (x * y) * L) = (((s : ℂ))⁻¹ • (Lᴴ * x * L)) * (((s : ℂ))⁻¹ • (Lᴴ * y * L)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have e : Lᴴ * x * L * (Lᴴ * y * L) = (s : ℂ) • (Lᴴ * (x * y) * L) := by
    have : Lᴴ * x * L * (Lᴴ * y * L) = Lᴴ * x * (L * Lᴴ) * y * L := by simp only [Matrix.mul_assoc]
    rw [this, hco, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  rw [e, smul_smul]
  congr 1
  field_simp

include hs hiso hco hmem in
/-- **A cut representation pulled back along a multiple of a unitary.** -/
def pullbackConj : CutRepresentation A κ where
  ρ := R.ρ.comp (conjLin L s)
  map_one := by
    change R.ρ (((s : ℂ))⁻¹ • (Lᴴ * (1 : Matrix A.ι A.ι ℂ) * L)) = 1
    rw [Matrix.mul_one, hiso, smul_smul, inv_mul_cancel₀ hs, one_smul]
    exact R.map_one
  map_mul := by
    intro g h x y hx hy
    obtain ⟨g', hg'⟩ := hmem g x hx
    obtain ⟨h', hh'⟩ := hmem h y hy
    change R.ρ (((s : ℂ))⁻¹ • (Lᴴ * (x * y) * L)) =
      R.ρ (((s : ℂ))⁻¹ • (Lᴴ * x * L)) * R.ρ (((s : ℂ))⁻¹ • (Lᴴ * y * L))
    have e := pullbackConj_mul L hs hco x y
    rw [e]
    exact R.map_mul hg' hh'
  map_star := by
    intro g x hx
    obtain ⟨g', hg'⟩ := hmem g x hx
    change R.ρ (((s : ℂ))⁻¹ • (Lᴴ * xᴴ * L)) = (R.ρ (((s : ℂ))⁻¹ • (Lᴴ * x * L)))ᴴ
    rw [← R.map_star hg']
    congr 1
    rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, Matrix.mul_assoc]
  scale := R.scale
  scale_pos := R.scale_pos
  trace := by
    intro g x hx
    obtain ⟨g', hg'⟩ := hmem g x hx
    change (R.ρ (((s : ℂ))⁻¹ • (Lᴴ * x * L))).trace = (R.scale : ℂ) * x.trace
    have ht : (Lᴴ * x * L).trace = (s : ℂ) * x.trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hco, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
        smul_eq_mul]
    rw [R.trace hg', Matrix.trace_smul, ht, smul_eq_mul, ← mul_assoc ((s : ℂ))⁻¹, inv_mul_cancel₀ hs,
      one_mul]

theorem pullbackConj_ρ (x : Matrix A.ι A.ι ℂ) :
    (R.pullbackConj L hs hiso hco hmem).ρ x = R.ρ (((s : ℂ))⁻¹ • (Lᴴ * x * L)) := rfl

end Selection.CutRepresentation

/-- **A multiplicative map moves a unit inserted on the left**: `((L b) ⊗ 1) L = (L ⊗ L)(b ⊗ 1)`. -/
theorem insertLeftUnit_mul_of_eq {X Λ : Type} [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ]
    (L : Matrix X Λ ℂ) (b : Matrix Λ Unit ℂ) :
    insertLeftUnit (L * b) * L = (L ⊗ₖ L) * insertLeftUnit b := by
  ext ⟨x, y⟩ l
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Fintype.sum_prod_type, id_eq,
    Matrix.one_apply]
  simp
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **A multiplicative multiple of a unitary intertwines the left multiplications**:
`s⁻¹ Lᴴ L_a L = L_(s⁻¹ Lᴴ a)`. -/
theorem leftAction_conj_of_mul {X Λ : Type} [Fintype X] [DecidableEq X] [Fintype Λ] [DecidableEq Λ]
    {L : Matrix X Λ ℂ} {s : ℂ} (hs : s ≠ 0) (hiso : Lᴴ * L = s • 1) (hco : L * Lᴴ = s • 1)
    {μ : Matrix Λ (Λ × Λ) ℂ} {m : Matrix X (X × X) ℂ} (hm : L * μ = m * (L ⊗ₖ L)) (a : Matrix X Unit ℂ) :
    s⁻¹ • (Lᴴ * frobeniusLeftAction m a * L) = frobeniusLeftAction μ (s⁻¹ • (Lᴴ * a)) := by
  have ha : a = L * (s⁻¹ • (Lᴴ * a)) := by
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, hco, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hs,
      one_smul]
  unfold frobeniusLeftAction
  conv_lhs => rw [ha]
  rw [Matrix.mul_assoc Lᴴ, Matrix.mul_assoc m, insertLeftUnit_mul_of_eq, ← Matrix.mul_assoc m, ← hm,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hiso, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, smul_smul,
    inv_mul_cancel₀ hs, one_smul]

namespace OddSupportPair.ShoreMatrices

attribute [local instance] StrandComponent.positionGroup

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀}
  {period : ℕ} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite charts)
  {d : FineCodeData M.X charts.right charts.left} {c₀ : FineCut d}
  (hcard : Fintype.card (M.cutHostι d c₀) = Fintype.card (pair.leftSupport × pair.rightSupport))

/-- The opening of the labels, on the coordinates of the matching cuts. -/
abbrev padL₀ : Matrix c₀.cutAlg.ι d.labelUngraded.toMatchingCutAlgebra.ι ℂ := M.cutL₀ d c₀

theorem padL₀_iso : (M.padL₀ (c₀ := c₀))ᴴ * M.padL₀ =
    ((M.cutScale₀ d c₀ : ℝ) : ℂ) •
      (1 : Matrix d.labelUngraded.toMatchingCutAlgebra.ι d.labelUngraded.toMatchingCutAlgebra.ι ℂ) :=
  M.cutL₀_iso d c₀

include hcard in
theorem padL₀_coiso : M.padL₀ (c₀ := c₀) * (M.padL₀)ᴴ =
    ((M.cutScale₀ d c₀ : ℝ) : ℂ) • (1 : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ) :=
  M.cutL₀_coiso hcard

include hcard in
/-- **Every graded left multiplication of the fine cut is carried to a left multiplication of the labels.** -/
theorem cutAlg_conj_mem (g : c₀.cutAlg.G) (x : Matrix c₀.cutAlg.ι c₀.cutAlg.ι ℂ) (hx : x ∈ c₀.cutAlg.part g) :
    ∃ h : d.labelUngraded.toMatchingCutAlgebra.G,
      ((M.cutScale₀ d c₀ : ℂ))⁻¹ • ((M.padL₀ (c₀ := c₀))ᴴ * x * M.padL₀) ∈
        d.labelUngraded.toMatchingCutAlgebra.part h := by
  obtain ⟨a, _, rfl⟩ := (hostFlatGraded c₀.strands.host c₀.laws c₀.std).mem_part.mp hx
  refine ⟨(), ?_⟩
  have hm₀ := d.fineLabelOpening_mul c₀.R c₀.hV c₀.hp c₀.pass c₀.hk c₀.full c₀.vacR c₀.vacL c₀.hzR c₀.hzL c₀.hmin
  have e := leftAction_conj_of_mul (M.cutScale₀_ne hcard) (M.cutL₀_iso d c₀) (M.cutL₀_coiso hcard) hm₀
    (show Matrix (M.cutHostι d c₀) Unit ℂ from a)
  have hmem := d.labelUngraded.leftAction_mem_part (g := ())
    (a := ((M.cutScale₀ d c₀ : ℂ))⁻¹ • ((M.padL₀ (c₀ := c₀))ᴴ * (show Matrix c₀.cutAlg.ι Unit ℂ from a)))
    (Matrix.one_mul _)
  refine (congrArg (fun y => y ∈ d.labelUngraded.toMatchingCutAlgebra.part ()) ?_).mpr hmem
  exact e

variable (O : OuterOpening (outerCodeFamily _ _ M.hL M.hR)) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pDR : CPass O.res V M.DR) (pAL : CPass O.res V M.AL)
  (pR1 : CPass O.res V M.R1) (pRv : CPass O.res V M.Rv) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (c : Fin (M.outerFamily.slotCount O.sort false) × Fin (M.outerFamily.slotCount O.sort true))
  (pLv : CPass O.res V M.Lv) (hk : 0 < (cornerRefFrobenius hV).k)

/-- **The matching cut of a scalar-corner fine cut represented on the pad of a cell** (Lemma 15.17): the
cut-wire representation of the label algebra pulled back along the opening of the labels. -/
def cellPadRep :
    Selection.CutRepresentation c₀.cutAlg
      (Chains.BimCat.cutObj (M.cellPos O hV c) (M.cellPos_central O hV c)
        (carrierData O.res M.L1 hV hp pL1).letter (M.cellPos_mul_self O hV c) (M.cellPos_star O hV c)).bim.ι :=
  (M.cellCutRepresentation d O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk).pullbackConj (M.padL₀ (c₀ := c₀))
    (M.cutScale₀_ne hcard) M.padL₀_iso (M.padL₀_coiso hcard) (M.cutAlg_conj_mem hcard)

/-- **The matching cut of a scalar-corner fine cut read on the pad of a cell.** -/
abbrev cellPadCut : Selection.MatchingCutAlgebra :=
  c₀.cutAlg.transport (M.cellPadRep hcard O hV hp pDL pDR pAL pR1 pRv pAR pL1 c pLv hk)

end OddSupportPair.ShoreMatrices

end SymPlGH.Evaluation.Odd
