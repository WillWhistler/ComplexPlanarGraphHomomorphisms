module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeCross
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossActual
public import SymPlGH.Evaluation.Odd.Fine.RangeKaroubi
public import SymPlGH.Evaluation.Odd.Fine.TwistPairCable
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The grade code of the cell: the twisted product of the codes of the two probes (Section 15)

Lemma 15.17 (`C_0 = A_0 ⊗_τ D_0`, special with the product `s^(1/2) m` and the unit
`η / s^(1/2)`; the grades `G = G_R × G_L`), Lemma 15.16 (the middle interchange keeps the positions), Section 15 (the
twisted tensor product of two special algebras is special).

At an outer opening whose last two slots carry the cell `c₀ = (l₀, r₀)`, on the words with the projection letters,
with the corner data `hVe`, `hpe`, `hVz` of the cell:

* `cellGradeRF`: **the code of the probe of each shore as a range Frobenius algebra** on the square of the probe, with
  the product `r^(1/2) μ` and the unit `r^(-1/2) η m^*` (`RangeFrobenius.ofCut`);
* `cellGradeCable`: the joint crossing cabled over the two squares, `(P ⊗ P) ⊗ (Q ⊗ Q) → (Q ⊗ Q) ⊗ (P ⊗ P)`; it
  commutes with the two code projections (`cellCross_codeL`, `cellCross_codeR`) and passes the products and the units
  of both codes (`cellGradeCable_natR`, `_natL`, `_unitR`, `_unitL`);
* `cellGradeTwist`: **the restriction of the cable to the ranges is a twist of the two codes** (Section 15,
  `RangeFrobenius.twistPassage_of_cable`), so the twisted product of the two codes is a special dagger Frobenius
  algebra of the ranges (`cellGrade_laws`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.ComplexDagger
open scoped Kronecker

attribute [local instance] SymPlGH.karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] SymPlGH.CompactOpening.karoubi_monoidal_linear

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (O : OuterOpening S.outer) {r : ℕ} {V : Matrix (Fin O.k) (Fin r) ℂ}
  (hV : CornerData O.res.refAlg V) (hp : V * Vᴴ ∈ O.res.refAlg)
  (pDL : CPass O.res V M.DL) (pAR : CPass O.res V M.AR) (pL1 : CPass O.res V M.L1)
  (pLv : CPass O.res V M.Lv) (pAL : CPass O.res V M.AL) (pR1 : CPass O.res V M.R1)
  (pRv : CPass O.res V M.Rv) (pDR : CPass O.res V M.DR) (positive : 0 < q)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (d : FineCodeData M.X S.charts.right S.charts.left)
  (l₀ : Fin (M.outerFamily.slotCount O.sort false))
  (hl₀ : M.outerFamily.slotAt O.sort false l₀ = Fin.castSucc (Fin.last O.n))
  (r₀ : Fin (M.outerFamily.slotCount O.sort true))
  (hr₀ : M.outerFamily.slotAt O.sort true r₀ = Fin.last (O.n + 1))
  (hw : M.w ∈ (FramedCyclicPresentation.localPalette D period).currentCodeMapBank
      (shores (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (shores (leftWord D period 1))
      (currents (.empty : Word (Letter (FramedCyclicPresentation.localPalette D period))))
      (currents (leftWord D period 1)) (SymPlGH.Record.Direct.emptyChart q) (wordPinChart (leftWord D period 1)))

open scoped Notation.ExtC RNatCell.Notation.EDagC RNatCell.Notation.GE RNatCell.Notation.At RNatCell.Notation.EActC

/-! ### The trace of the atoms of each code -/

/-- **The common trace of uniform atoms is at most the dimension**: the atoms sum to the identity. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.UniformAtoms.r_le_card {I : Type} [Fintype I] [DecidableEq I]
    [Nonempty I] {Q : Matrix (I × I) (I × I) ℂ} (A : Fine.UniformAtoms I Q) : A.r ≤ Fintype.card I := by
  have h := congrArg Matrix.trace A.sum
  rw [Matrix.trace_sum, Matrix.trace_one] at h
  simp only [A.tr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hcard : Fintype.card A.G * A.r = Fintype.card I := by exact_mod_cast h
  have hG : 0 < Fintype.card A.G := by
    rcases Nat.eq_zero_or_pos (Fintype.card A.G) with h0 | h0
    · exact absurd (by rw [← hcard, h0, zero_mul]) (Fintype.card_ne_zero (α := I))
    · exact h0
  calc A.r ≤ Fintype.card A.G * A.r := Nat.le_mul_of_pos_left _ hG
    _ = Fintype.card I := hcard

/-- The common trace of the atoms of each code is at most `q`: the labels of a fine strand are colours. -/
theorem cellGradeAtoms_r_le (b : Bool) : ((At) b).r ≤ q := by
  cases b
  · have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport false) :=
      (inferInstance : Nonempty pair.rightSupport)
    refine ((d.uniformAtoms false).r_le_card).trans ?_
    change Fintype.card pair.rightSupport ≤ q
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin q).le
  · have : Nonempty (FineProbeLabel pair.rightSupport pair.leftSupport true) :=
      (inferInstance : Nonempty pair.leftSupport)
    refine ((d.starUniformAtoms true).r_le_card).trans ?_
    change Fintype.card pair.leftSupport ≤ q
    rw [Fintype.card_coe]
    exact (Finset.card_le_univ _).trans (Fintype.card_fin q).le

/-! ### The code of each probe as a range Frobenius algebra -/

/-- The scalar of the special law of each code, normalized by the square root of the common trace of its atoms. -/
theorem cellGradeScalar_norm (b : Bool) :
    ((Real.sqrt ((At) b).r : ℝ) : ℂ) * ((Real.sqrt ((At) b).r : ℝ) : ℂ) *
      cellGradeScalar M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d
        b = 1 := by
  have hpos : (0 : ℝ) < ((At) b).r := by exact_mod_cast ((At) b).pos
  have hs : ((Real.sqrt ((At) b).r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  unfold cellGradeScalar
  rw [map_inv₀, Complex.conj_ofReal]
  field_simp

/-- **The code of the probe of each shore as a range Frobenius algebra** on the square of the probe (Lemma 15.17):
the product `r^(1/2) μ` and the unit `r^(-1/2)` times the cup. -/
def cellGradeRF (b : Bool) :
    RangeFrobenius (EDagC) (((ExtC).side b).probe.obj ⊗ ((ExtC).side b).probe.obj) :=
  RangeFrobenius.ofCut
    (cellGrade_e_idem M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_e_adj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_mul_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_tensor_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_unit_proj M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_mul_assoc M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_unit_mul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_mul_unit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_special M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (cellGrade_frobenius M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b)
    (Real.sqrt ((At) b).r)
    (cellGradeScalar_norm M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)

open scoped RNatCell.Notation.RF

/-- The product of the probe of each shore read on the words with the projection letters is that of its side. -/
theorem cellProbeMul_eq (b : Bool) :
    cellProbeMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b =
      ((ExtC).side b).probe.mul := by
  cases b <;> rfl

/-- The unit of the probe of each shore read on the words with the projection letters is that of its side. -/
theorem cellProbeUnit_eq (b : Bool) :
    cellProbeUnit M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b =
      ((ExtC).side b).probe.unit := by
  cases b <;> rfl

/-! ### The joint crossing cabled over both squares passes the two codes -/

variable {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

open scoped RNatCell.Notation.TW_2 RNatCell.Notation.XG

set_option maxHeartbeats 8000000 in
/-- **The cable passes the product of the code of the mirror probe** in its slot. -/
theorem cellGradeCable_natR : PassNatural ((XG).cable (XG)) (XG) ((RF) true).mul := by
  have hE : PassNatural (TW).passage₂ (TW).passage₂ (GE true) :=
    cellCable_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz
  have hEE : PassNatural ((TW).passage₂.cable (TW).passage₂) ((TW).passage₂.cable (TW).passage₂)
      ((GE true) ⊗ₘ (GE true)) := by
    rw [MonoidalCategory.tensorHom_def]
    exact (PassNatural.whiskerRight hE (TW).passage₂).comp (PassNatural.whiskerLeft (TW).passage₂ hE)
  have hcomp := (TW).pairMulR_passNatural
  have hmul : PassNatural ((TW).passage₂.cable (TW).passage₂) (TW).passage₂ ((RF) true).mul :=
    passNatural_smul_of _ (hEE.comp (hcomp.comp hE))
  exact passNatural_congr (tensorLeft_cable_map _ _ _ _) rfl (passNatural_tensorLeft hmul hmul)

set_option maxHeartbeats 8000000 in
/-- **The cable passes the unit of the code of the mirror probe** in its slot. -/
theorem cellGradeCable_unitR :
    PassNatural (Passage.throughUnit (((ExtC).side false).probe.obj ⊗ ((ExtC).side false).probe.obj)) (XG)
      ((RF) true).unit := by
  have hu : PassNatural (Passage.throughUnit ((ExtC).side false).probe.obj) (TW).passage₂ ((RF) true).unit :=
    passNatural_smul_of _ (TW).cupR_passNatural
  exact passNatural_congr (tensorLeft_throughUnit_map _ _) rfl (passNatural_tensorLeft hu hu)

set_option maxHeartbeats 8000000 in
/-- **The cable passes the product of the code of the left probe** in its slot. -/
theorem cellGradeCable_natL : ObjNatural ((XG).tensorLeft (XG)) (XG) ((RF) false).mul := by
  have hE : ObjNatural (XG) (XG) (GE false) :=
    cellCross_codeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz
  exact objNatural_smul_of _ ((ObjNatural.tensor hE hE).comp ((TW).pairMulL_objNatural₂.comp hE))

set_option maxHeartbeats 8000000 in
/-- **The cable passes the unit of the code of the left probe** in its slot. -/
theorem cellGradeCable_unitL :
    ObjNatural (Passage.ofUnit (((ExtC).side true).probe.obj ⊗ ((ExtC).side true).probe.obj)) (XG)
      ((RF) false).unit :=
  objNatural_smul_of _ (TW).cupL_objNatural₂

/-! ### The twist of the two codes -/

set_option maxHeartbeats 8000000 in
/-- The cable commutes with the tensor of the two code projections. -/
theorem cellGradeCable_comm :
    (((RF) false).e ⊗ₘ ((RF) true).e) ≫ (XG).map = (XG).map ≫ (((RF) true).e ⊗ₘ ((RF) false).e) :=
  RangeFrobenius.cable_proj_comm ((RF) true) ((RF) false)
    (cellCross_codeL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
    (cellCross_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)

open scoped RNatCell.Notation.CC

set_option maxHeartbeats 8000000 in
/-- **The restriction of the cable to the ranges is a twist of the codes of the two probes** (Lemma 15.17). -/
theorem cellGradeTwist :
    Fine.TwistPassage ((RF) true).rFrob ((RF) false).rFrob (((RF) true).rangeTwist ((RF) false) (CC)) :=
  RangeFrobenius.twistPassage_of_cable ((RF) true) ((RF) false) (CC) (XG).unitary_right (XG).unitary_left
    (cellCross_codeR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
      hVz)
    (cellGradeCable_natR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)
    (by
      have h : (((RF) false).mul ▷ _) ≫ (XG).map = ((α_ _ _ _).hom ≫ (_ ◁ (XG).map) ≫ (α_ _ _ _).inv ≫
          ((XG).map ▷ _) ≫ (α_ _ _ _).hom) ≫ (_ ◁ ((RF) false).mul) :=
        cellGradeCable_natL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          hVe hpe hVz
      simp only [Category.assoc] at h ⊢
      exact h)
    (cellGradeCable_unitR M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      hVe hpe hVz)
    (by
      have h : (((RF) false).unit ▷ _) ≫ (XG).map = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ (_ ◁ ((RF) false).unit) :=
        cellGradeCable_unitL M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          hVe hpe hVz
      rw [Category.assoc] at h
      rw [Iso.inv_comp_eq]
      exact h)

/-! ### The grade code of the cell -/

set_option maxHeartbeats 8000000 in
/-- **The grade code of the cell in the dagger Karoubi envelope** (Lemma 15.17): the twisted product of
the codes of the two probes, a special dagger Frobenius algebra (`TwistPassage.laws`). -/
def cellGradeHostK : FrobeniusAlgebra (DaggerKaroubi.monoidalDagger (EDagC)) where
  obj := ((RF) true).rObj ⊗ ((RF) false).rObj
  mul := Fine.twistedMul ((RF) true).rFrob ((RF) false).rFrob (((RF) true).rangeTwist ((RF) false) (CC))
  unit := Fine.twistedUnit ((RF) true).rFrob ((RF) false).rFrob
  mul_assoc := (cellGradeTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz).laws.1
  unit_mul := (cellGradeTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz).laws.2.1
  mul_unit := (cellGradeTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz).laws.2.2.1
  special := (cellGradeTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz).laws.2.2.2.1
  frobenius := (cellGradeTwist M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz).laws.2.2.2.2

set_option maxHeartbeats 8000000 in
/-- **The grade code of the cell** on the squares of the two probes (Lemma 15.17): the range Frobenius
algebra of the twisted product of the two codes, with the projection `e_R ⊗ e_L`. -/
def cellGradeHost : RangeFrobenius (EDagC)
    ((((ExtC).side true).probe.obj ⊗ ((ExtC).side true).probe.obj) ⊗
      (((ExtC).side false).probe.obj ⊗ ((ExtC).side false).probe.obj)) :=
  RangeFrobenius.ofKaroubi (cellGradeHostK M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw hVe hpe hVz)

/-! ### The grade code is actual -/

/-- The products of the probes are actual. -/
theorem cellProbeMul_actual (b : Bool) : ((ExtC).side b).probe.mul ∈ (EActC).actual := by
  cases b
  · exact (ExtC).P_mul_actual
  · exact (ExtC).Q_mul_actual

/-- The units of the probes are actual. -/
theorem cellProbeUnit_actual (b : Bool) : ((ExtC).side b).probe.unit ∈ (EActC).actual := by
  cases b
  · exact (ExtC).P_unit_actual
  · exact (ExtC).Q_unit_actual

/-- The code projection of each probe on its square is actual. -/
theorem cellGradeE_actual (b : Bool) : (GE b) ∈ (EActC).actual :=
  (EActC).comp_mem ((EActC).whiskerLeft_mem _ (ActualClass.rightUnitor_inv_mem (act := EActC) _))
    ((EActC).comp_mem
      (cellCodeProj_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b)
      ((EActC).whiskerLeft_mem _ ((EActC).rightUnitor_mem _)))

set_option maxHeartbeats 8000000 in
/-- The cap `m η^*` of each probe is actual. -/
theorem cellGradeCap_actual (b : Bool) :
    cellGradeCap M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b ∈
      (EActC).actual := by
  rw [cellGradeCap, cellProbeMul_eq, cellProbeUnit_eq]
  exact (EActC).comp_mem (cellProbeMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw b) ((EActC).adjoint_mem (cellProbeUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l₀ hl₀ r₀ hr₀ hw b))

/-- The product of the grade code of each probe is actual. -/
theorem cellGradeMul_actual (b : Bool) :
    cellGradeMul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw d b ∈
      (EActC).actual := by
  have hE := cellGradeE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw b
  have hc := cellGradeCap_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw b
  have hcomp : cellGradeComp M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      b ∈ (EActC).actual := by
    unfold cellGradeComp Record.NestedPair.pairMul
    exact (EActC).comp_mem ((EActC).associator_mem _ _ _) ((EActC).comp_mem
      ((EActC).whiskerLeft_mem _ (ActualClass.associator_inv_mem (act := EActC) _ _ _))
      ((EActC).comp_mem ((EActC).whiskerLeft_mem _ ((EActC).whiskerRight_mem _ hc))
        ((EActC).whiskerLeft_mem _ ((EActC).leftUnitor_mem _))))
  exact (EActC).comp_mem (Alpha.actual_tensorHom (EActC) hE hE) ((EActC).comp_mem hcomp hE)

set_option maxHeartbeats 8000000 in
/-- The cup `η m^*` of each probe is actual. -/
theorem cellGradeCup_actual (b : Bool) :
    cellGradeCup M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw b ∈
      (EActC).actual := by
  rw [cellGradeCup, cellProbeMul_eq, cellProbeUnit_eq]
  exact (EActC).comp_mem (cellProbeUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots
    l₀ hl₀ r₀ hr₀ hw b) ((EActC).adjoint_mem (cellProbeMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots l₀ hl₀ r₀ hr₀ hw b))

/-- The square root of the trace of the atoms of each code is a value of a nonzero element of the field. -/
theorem cellGradeSqrt_field (b : Bool) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧
      D.presentation.field.complexEmbedding t = ((Real.sqrt ((At) b).r : ℝ) : ℂ) := by
  obtain ⟨t, ht⟩ := roots ((At) b).r (cellGradeAtoms_r_le M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw b)
  have hpos : (0 : ℝ) < ((At) b).r := by exact_mod_cast ((At) b).pos
  have hne : ((Real.sqrt ((At) b).r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpos).ne'
  have ht' : D.presentation.field.complexEmbedding t = ((Real.sqrt ((At) b).r : ℝ) : ℂ) := ht
  refine ⟨t, fun h0 => hne ?_, ht'⟩
  rw [← ht', h0, map_zero]

set_option maxHeartbeats 8000000 in
/-- **The product and the unit of the code of each probe, normalized, are actual**: the normalizations are values of
the field. -/
theorem cellGradeRF_actual (b : Bool) :
    ((RF) b).e ∈ (EActC).actual ∧ ((RF) b).mul ∈ (EActC).actual ∧ ((RF) b).unit ∈ (EActC).actual := by
  obtain ⟨t, ht0, ht⟩ := cellGradeSqrt_field M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw b
  have hm := cellExtAct_fieldSmul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw t ht0 (cellGradeMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw b)
  have hu := cellExtAct_fieldSmul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw t⁻¹ (inv_ne_zero ht0) (cellGradeCup_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep
      roots l₀ hl₀ r₀ hr₀ hw b)
  rw [ht] at hm
  rw [map_inv₀, ht] at hu
  exact ⟨cellGradeE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b,
    hm, hu⟩

/-- **The joint crossing cabled over the two squares is actual** (`cellLastCross_actual`). -/
theorem cellGradeCable_actual : (XG).map ∈ (EActC).actual := by
  have hC := cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have h2 : (TW).passage₂.map ∈ (EActC).actual := Detectors.cable_actual hC hC
  exact ChainData.tensorLeft_actual h2 h2

set_option maxHeartbeats 8000000 in
/-- **The projection, the product and the unit of the grade code are actual.** -/
theorem cellGradeHost_actual :
    (cellGradeHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).e ∈ (EActC).actual ∧
      (cellGradeHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).mul ∈ (EActC).actual ∧
      (cellGradeHost M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hVe hpe
        hVz).unit ∈ (EActC).actual := by
  obtain ⟨heR, hmR, huR⟩ := cellGradeRF_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw true
  obtain ⟨heL, hmL, huL⟩ := cellGradeRF_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d
    l₀ hl₀ r₀ hr₀ hw false
  refine ⟨Alpha.actual_tensorHom (EActC) heR heL, ?_, ?_⟩
  · exact RangeFrobenius.twistedMul_actual ((RF) true) ((RF) false) (CC) (EActC) heR heL hmR hmL
      (cellGradeCable_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
        hVe hpe hVz)
  · exact RangeFrobenius.twistedUnit_actual ((RF) true) ((RF) false) (EActC) huR huL

end SymPlGH.Evaluation.Odd.Record
