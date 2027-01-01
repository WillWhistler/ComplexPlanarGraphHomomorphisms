module

public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLambdaLoop
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordCodeFrobenius
public import SymPlGH.Evaluation.Odd.Record.R.RNatCellLetterCodes
public import SymPlGH.Evaluation.Odd.Record.Cell.CellGradeWord
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison code at the cell as a code of the cell (Lemma 15.17)

Lemma 15.17 (with the product and the unscaled unit `ι ⊗ ι / d_B`, J is an algebra;
v, the product, has Gram `v v^* = n I`), Lemma 15.17 (with the product `v / n^(1/2)` and the unit
`n^(1/2) ι ⊗ ι / d_B`, J is an actual even braided-commutative special dagger Frobenius algebra), Lemma 15.17 (a code
of the cell given on a word by a projection, a product and a unit before scaling).

* `RangeFrobenius.ofGram`: an algebra on the range of a projection whose product has Gram `n e` and satisfies the
  Frobenius identity is, with the product `v / n^(1/2)` and the unit `n^(1/2) u`, a range Frobenius algebra;
* `FineCut.cJRange_idem`, `FineCut.adj_cJRange`: the range `J′` on the carriers of a fine cut is a self-adjoint
  idempotent;
* `cellJLambda_reads`, `cellJLambda_coord`: the reading of `Λ` from the readings of the passages of the vacuum lifts as
  the compressed exchanges of the conjugate-mirror datum (`CellJVacReads`), and its coordinates, the loop projection
  of the carriers;
* `cJRange_idem_cell`, `cJRange_adjoint_cell`, `cJMul_supp_cell`: at the cell the range `J′` is a self-adjoint
  idempotent and the product is supported on it, read from the carriers;
* `CellJCable`: the reading of the passage of `X_t ⊗ X_f` through the host whose compression is the compressed host
  cable;
* `cellJRangeFrob`: **the comparison code at the cell as a range Frobenius algebra on two host letters**, from the
  Gram identity and the Frobenius identity of its product.
* the actuality of the parts: `cellJHostMul_actual`, `cellJIncl_actual`, `cellLambda_actual`, `cJRange_actual`,
  `cJMulRaw_actual`.

At the cell of a support pair (`RNatCell`):

* `jWord`: the word `(P_R P_L)(P_R P_L)` of two host letters over the alphabet of the cell;
* `JCodeLaws`: the readings at the cell, the Gram identity and the Frobenius identity of the product;
* `jFrob`, `jCode`: **the comparison code on the word**; `jScale`, `jMul₀`, `jUnit₀`: the product between the
  range projections and the unit `ι ⊗ ι` before scaling, actual (`jMul₀_actual`, `jUnit₀_actual`), with the scale
  `n^(-1/2) d_B k²` in the field (`jScale_field`);
* `jWordCode`, `jSortCode`: **the comparison code as a code on the word** (`CellWordCode`) **and as a code of the
  cell** (`CellSortCode`), with the passages of its word through the letters and the data at its opened word.
-/

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

open CategoryTheory MonoidalCategory

section Gram

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C]

/-- The square root of a positive count is a nonzero complex scale. -/
theorem sqrtScale_ne {n : ℕ} (hn : 0 < n) : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
  have h : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  exact_mod_cast h.ne'

/-- The inverse square root of a count, twice with one conjugate, cancels the count. -/
theorem sqrtScale_special {n : ℕ} (hn : 0 < n) :
    (starRingEnd ℂ) (((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((Real.sqrt n : ℝ) : ℂ))⁻¹ * (n : ℂ) = 1 := by
  rw [map_inv₀, Complex.conj_ofReal]
  have h0 := sqrtScale_ne hn
  have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  rw [← hsq]
  field_simp

/-- A product supported on the range of a projection, scaled, stays supported on the range. -/
theorem rangeMul_supp {H : C} {e : H ⟶ H} (he : e ≫ e = e) (r : H ⊗ H ⟶ H) (s : ℂ) :
    (e ⊗ₘ e) ≫ (s • ((e ⊗ₘ e) ≫ r ≫ e)) ≫ e = s • ((e ⊗ₘ e) ≫ r ≫ e) := by
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, he]
  rw [← Category.assoc (e ⊗ₘ e) (e ⊗ₘ e), tensorHom_comp_tensorHom, he]

without_info_trees
variable (D : MonoidalDagger C)

/-- **An algebra on the range of a projection whose product has Gram `n e` and satisfies the Frobenius identity is a
range Frobenius algebra** with the product `v / n^(1/2)` and the unit `n^(1/2) u` (Lemma 15.17). -/
def ofGram {H : C} (e : H ⟶ H) (m : H ⊗ H ⟶ H) (u : 𝟙_ C ⟶ H) (n : ℕ) (hn : 0 < n) (he : e ≫ e = e)
    (hea : D.adjoint e = e) (hm : (e ⊗ₘ e) ≫ m ≫ e = m) (hu : u ≫ e = u)
    (hassoc : (m ▷ H) ≫ m = (α_ H H H).hom ≫ (H ◁ m) ≫ m)
    (hum : (λ_ H).inv ≫ (u ▷ H) ≫ m = e) (hmu : (ρ_ H).inv ≫ (H ◁ u) ≫ m = e)
    (hgram : D.adjoint m ≫ m = (n : ℂ) • e)
    (hfrob : (H ◁ D.adjoint m) ≫ (α_ H H H).inv ≫ (m ▷ H) = m ≫ D.adjoint m) : RangeFrobenius D H where
  e := e
  e_idem := he
  e_adj := hea
  mul := (((Real.sqrt n : ℝ) : ℂ))⁻¹ • m
  mul_supp := by rw [Linear.smul_comp, Linear.comp_smul, hm]
  unit := ((Real.sqrt n : ℝ) : ℂ) • u
  unit_supp := by rw [Linear.smul_comp, hu]
  mul_assoc := by
    rw [(Fine.assoc_smul m _).1, (Fine.assoc_smul m _).2, hassoc]
  unit_mul := by
    rw [Fine.whiskerRight_smul_comp, Linear.comp_smul, inv_mul_cancel₀ (sqrtScale_ne hn), one_smul, hum]
  mul_unit := by
    rw [Fine.whiskerLeft_smul_comp, Linear.comp_smul, inv_mul_cancel₀ (sqrtScale_ne hn), one_smul, hmu]
  special := by
    rw [LinearMap.map_smulₛₗ, Linear.smul_comp, Linear.comp_smul, hgram, smul_smul, smul_smul,
      sqrtScale_special hn, one_smul]
  frobenius := by
    rw [LinearMap.map_smulₛₗ, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
      Linear.comp_smul, Linear.comp_smul, Linear.smul_comp, Linear.comp_smul, hfrob, smul_smul, smul_smul, mul_comm]

end Gram

end SymPlGH.Evaluation.Odd.Structure.RangeFrobenius

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record

without_info_trees
variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

without_info_trees
variable {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The range `J′` is idempotent on the carriers.** -/
theorem cJRange_idem : c.cJRange ≫ c.cJRange = c.cJRange :=
  Opens.eq c.r_pos (c.opens_jUncutRange.comp c.opens_jUncutRange) c.opens_jUncutRange c.vacuum.jUncutRange_idem

/-- **The range `J′` is self-adjoint on the carriers.** -/
theorem adj_cJRange : PassedCarrier.adj c.cJRange = c.cJRange :=
  Opens.eq c.r_pos c.opens_jUncutRange.adjoint c.opens_jUncutRange c.vacuum.jUncutRange_adjoint

end FineCut

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure

section Actual

without_info_trees
variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {dg : MonoidalDagger C} (act : ActualClass dg)

/-- **The twist through an actual map is actual.** -/
theorem twist_actual {A B X Y X' Y' : C} {φ : X ⊗ Y ⟶ Y' ⊗ X'} (hφ : φ ∈ act.actual) :
    twist A B φ ∈ act.actual :=
  act.comp_mem (act.associator_mem _ _ _) (act.comp_mem (Detectors.Alpha.actual_tensorHom act (act.id_mem _)
    (act.comp_mem (ActualClass.associator_inv_mem (act := act) _ _ _) (act.comp_mem
      (Detectors.Alpha.actual_tensorHom act hφ (act.id_mem _)) (act.associator_mem _ _ _))))
    (ActualClass.associator_inv_mem (act := act) _ _ _))

/-- **The twisted product of two actual products through an actual twist is actual.** -/
theorem twistedMul_actual' (AR AL : FrobeniusAlgebra dg) {τ : AL.obj ⊗ AR.obj ⟶ AR.obj ⊗ AL.obj}
    (hR : AR.mul ∈ act.actual) (hL : AL.mul ∈ act.actual) (hτ : τ ∈ act.actual) :
    twistedMul AR AL τ ∈ act.actual :=
  act.comp_mem (twist_actual act hτ) (Detectors.Alpha.actual_tensorHom act hR hL)

/-- **The twisted unit of two actual units is actual.** -/
theorem twistedUnit_actual' (AR AL : FrobeniusAlgebra dg) (hR : AR.unit ∈ act.actual)
    (hL : AL.unit ∈ act.actual) : twistedUnit AR AL ∈ act.actual :=
  act.comp_mem (ActualClass.leftUnitor_inv_mem (act := act) _) (Detectors.Alpha.actual_tensorHom act hR hL)

/-- **The core of the loop shape of actual maps is actual.** -/
theorem lambdaCore_actual {X : C} {η : 𝟙_ C ⟶ X} {e : X ⟶ X} {μ : X ⊗ X ⟶ X} {δ : X ⟶ X ⊗ X} {v : X ⊗ X ⟶ X ⊗ X}
    (hη : η ∈ act.actual) (he : e ∈ act.actual) (hμ : μ ∈ act.actual) (hδ : δ ∈ act.actual) (hv : v ∈ act.actual) :
    ((λ_ X).inv ≫ ((η ≫ e ≫ δ ≫ (e ⊗ₘ e)) ▷ X) ≫ (α_ X X X).hom ≫ (X ◁ (v ≫ (X ◁ e) ≫ μ)) ≫ (e ▷ X) ≫ μ) ∈
      act.actual :=
  act.comp_mem (ActualClass.leftUnitor_inv_mem (act := act) _) (act.comp_mem (act.whiskerRight_mem _
    (act.comp_mem hη (act.comp_mem he (act.comp_mem hδ (Detectors.Alpha.actual_tensorHom act he he)))))
    (act.comp_mem (act.associator_mem _ _ _) (act.comp_mem (act.whiskerLeft_mem _ (act.comp_mem hv
      (act.comp_mem (act.whiskerLeft_mem _ he) hμ))) (act.comp_mem (act.whiskerRight_mem _ he) hμ))))

/-- Scales cancelled by the inverse of their product. -/
theorem inv_smul_smul_smul {X Y : C} (x y : ℂ) (f : X ⟶ Y) (h : x * y ≠ 0) : (x * y)⁻¹ • (x • (y • f)) = f := by
  rw [smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ h, one_smul]

/-- Scales `σ⁻¹ s`, `σ` and `s'` with `s s' = 1` cancel. -/
theorem smul_smul_smul_of_mul_eq_one {X Y : C} {σ s s' : ℂ} (f : X ⟶ Y) (hσ : σ ≠ 0) (h : s * s' = 1) :
    (σ⁻¹ * s) • (σ • (s' • f)) = f := by
  have e : σ⁻¹ * s * σ * s' = 1 := by rw [mul_comm σ⁻¹ s, mul_assoc s, inv_mul_cancel₀ hσ, mul_one, h]
  rw [smul_smul, smul_smul, e, one_smul]

end Actual

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

section Corner


without_info_trees
open scoped Notation.Shc

without_info_trees
open scoped Notation.actc

without_info_trees
open scoped Notation.ExtC

without_info_trees
open scoped Notation.PJ

without_info_trees
open scoped Notation.EDagC

without_info_trees
open scoped Notation.Co

without_info_trees
open scoped Notation.UF

without_info_trees
open scoped Notation.UT

without_info_trees
open scoped Notation.Φτ

without_info_trees
open scoped Notation.Φi

without_info_trees
open scoped Notation.QCn

without_info_trees
open scoped Notation.LamC

without_info_trees
open scoped Notation.LPt

without_info_trees
open scoped Notation.LPf

without_info_trees
open scoped Notation.LPn

without_info_trees
open scoped Notation.Rg

without_info_trees
open scoped Notation.JMul

without_info_trees
open scoped Notation.JUnit

without_info_trees
open scoped Notation.Law

without_info_trees
open scoped Notation.VPf

without_info_trees
open scoped Notation.VPt

without_info_trees
open scoped Notation.VFam

without_info_trees
open scoped Notation.adjC

without_info_trees
open scoped Notation.uT

without_info_trees
open scoped Notation.uF

without_info_trees
open scoped Notation.RR

without_info_trees
open scoped Notation.ΦL

without_info_trees
open scoped Notation.hLr

without_info_trees
open scoped Notation.hLc

without_info_trees
open scoped Notation.EActC

without_info_trees
open scoped Notation.CrossE

without_info_trees
open scoped Notation.muC

without_info_trees
open scoped Notation.etaC

without_info_trees
open scoped Notation.Lifts_cellJ

without_info_trees
open scoped Notation.PLift

without_info_trees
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
  (h_vv : V * Vᴴ = 1) (lxfer : LocalToFine D period M.X hl hr)
  {r' : ℕ} {Ve : Matrix (Fin r) (Fin r') ℂ} (hVe : CornerData (cornerAlg hV) Ve)
  (hpe : Ve * Veᴴ ∈ cornerAlg hV) (hVz : Ve * Veᴴ = (M.cellPos O hV (l₀, r₀) : Matrix (Fin r) (Fin r) ℂ))

/-! ### The reading of `Λ` -/

/-- **The readings of the passages of the vacuum lifts through the probes as the compressed exchanges of the
conjugate-mirror datum** (Section 15). -/
structure CellJVacReads : Prop where
  tt : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ true))
    (Detectors.PaddingPresentations.tensor (PJ true) (VPt)) ((VFam).letters true (.inr (.inl true))).map
    (RR true true (uT))
  tf : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPt) (PJ false))
    (Detectors.PaddingPresentations.tensor (PJ false) (VPt)) ((VFam).letters true (.inr (.inl false))).map
    (RR true false (uT))
  ft : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ true))
    (Detectors.PaddingPresentations.tensor (PJ true) (VPf)) ((VFam).letters false (.inr (.inl true))).map
    (RR false true (uF))
  ff : Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (VPf) (PJ false))
    (Detectors.PaddingPresentations.tensor (PJ false) (VPf)) ((VFam).letters false (.inr (.inl false))).map
    (RR false false (uF))

/-- **`Λ` is read** from the readings of the passages of the vacuum lifts as the compressed exchanges (Lemma 15.17). -/
theorem cellJLambda_reads
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer) :
    Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) (ΦL) :=
  cellLambda_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
    lxfer hVe hpe hVz hv.tt hv.tf hv.ft hv.ff

/-- **The coordinates of the reading of `Λ` are the loop projection of the carriers** of any fine cut of the
conjugate-mirror datum (Lemma 15.17). -/
theorem cellJLambda_coord (c : FineCut d.conjMirror) :
    SymPlGH.Evaluation.Frames.Coord.mat (ΦL) = PassedCarrier.mat c.cLoop :=
  (congrArg SymPlGH.Evaluation.Frames.Coord.mat (cellLambdaΦ_eq_cLoop M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
    positive conj keep roots d l₀ hl₀ r₀ hr₀ hw c rfl rfl rfl rfl)).trans (SymPlGH.Evaluation.Frames.Coord.mat_ofMat _)

/-! ### The range and the support of the product -/

/-- **The range `J′` is idempotent at the cell**, read from the carriers of any fine cut of the conjugate-mirror
datum. -/
theorem cJRange_idem_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop) :
    (Rg) ≫ (Rg) = (Rg) := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hRR := Detectors.PaddingPresentations.readsL₂_comp hR hR
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  exact readsL₂_eq_of_reading_eq hRR hR
    (((SymPlGH.Evaluation.Frames.Coord.mat_comp _ _).trans (congrArg₂ HMul.hMul hjW hjW)).trans
      (((PassedCarrier.mat_comp _ _).symm.trans (congrArg PassedCarrier.mat c.cJRange_idem)).trans hjW.symm))

/-- **The range `J′` is self-adjoint at the cell**, read from the carriers of any fine cut of the conjugate-mirror
datum. -/
theorem cJRange_adjoint_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop) :
    (EDagC).adjoint (Rg) = (Rg) := by
  have hR := cJRange_reads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz hΛr
  have hA := Detectors.PaddingPresentations.readsL₂_adjoint hR
  have hjW := cJRange_coord M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      d.conjMirror_exch_ft (d.conjMirror_totalZeroPair true) (d.conjMirror_totalZeroPair false) c hΛ
  have hadj : (PassedCarrier.mat c.cJRange)ᴴ = PassedCarrier.mat c.cJRange :=
    congrArg PassedCarrier.mat c.adj_cJRange
  exact readsL₂_eq_of_reading_eq hA hR ((congrArg Matrix.conjTranspose hjW).trans (hadj.trans hjW.symm))

/-- **The product of the comparison code is supported on the range at the cell.** -/
theorem cJMul_supp_cell (c : FineCut d.conjMirror) {ΦΛ : ((PJ true).Xo ⊗ (PJ false).Xo) ⟶ ((PJ true).Xo ⊗ (PJ
    false).Xo)}
    (hΛr : Detectors.PaddingPresentations.ReadsL₂ (QCn) (QCn) (LamC) ΦΛ)
    (hΛ : SymPlGH.Evaluation.Frames.Coord.mat ΦΛ = PassedCarrier.mat c.cLoop) :
    ((Rg) ⊗ₘ (Rg)) ≫ (JMul) ≫ (Rg) = (JMul) := by
  delta cJMul
  exact RangeFrobenius.rangeMul_supp (cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj
    keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c hΛr hΛ) _ _

/-! ### The comparison code as a range Frobenius algebra -/

/-- **The passage of `X_t ⊗ X_f` through the host is read with the compressed host cable as its compression**
(Section 15): a reading `T` of the passage whose compression by the coordinate inclusion of `X_t ⊗ X_f` is the host
cable of the carriers of the fine cut compressed to the total-zero range. -/
def CellJCable (c : FineCut d.conjMirror) : Prop :=
  ∃ T : (LPn).Xo ⊗ (QCn).Xo ⟶ (QCn).Xo ⊗ (LPn).Xo,
    Detectors.PaddingPresentations.ReadsL₂ (Detectors.PaddingPresentations.tensor (LPn) (QCn))
      (Detectors.PaddingPresentations.tensor (QCn) (LPn)) (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR
      positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer).map T ∧
    SymPlGH.Evaluation.Frames.Coord.mat ((SymPlGH.Evaluation.Frames.Coord.dagger.adjoint (Φi) ▷ (QCn).Xo) ≫ T ≫
        ((QCn).Xo ◁ (Φi))) =
      PassedCarrier.mat ((c.cTotalZero ▷ c.cHost) ≫ c.cHostCable3 ≫ (c.cHost ◁ c.cTotalZero))

set_option maxHeartbeats 650000 in
/-- **The comparison code at the cell as a range Frobenius algebra on two host letters** (Lemma 15.17): the range
`J′`, the product `v / n^(1/2)` and the unit `n^(1/2) ι ⊗ ι / d_B`, from the readings at the cell (a fine cut of the
conjugate-mirror datum, the passages of the vacuum lifts, the passage of `X_t ⊗ X_f` through the host), the Gram
identity `v^* v = n J′` and the Frobenius identity of the product. -/
def cellJRangeFrob (c : FineCut d.conjMirror)
    (hv : CellJVacReads M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer)
    (hc : CellJCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer c)
    (n : ℕ) (hn : 0 < n) (hgram : (EDagC).adjoint (JMul) ≫ (JMul) = (n : ℂ) • (Rg))
    (hfrob : (((Co) ⊗ (Co)) ◁ (EDagC).adjoint (JMul)) ≫ (α_ ((Co) ⊗ (Co)) ((Co) ⊗ (Co)) ((Co) ⊗ (Co))).inv ≫
      ((JMul) ▷ ((Co) ⊗ (Co))) = (JMul) ≫ (EDagC).adjoint (JMul)) :
    RangeFrobenius (EDagC) ((Co) ⊗ (Co)) :=
  RangeFrobenius.ofGram (EDagC) (Rg) (JMul) (JUnit) n hn
    (cJRange_idem_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c (hLr hv) (hLc c))
    (cJRange_adjoint_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c))
    (cJMul_supp_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c (hLr hv) (hLc c))
    (cJUnit_range_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz c (hLr hv) (hLc c))
    (hc.elim fun _ h => cJMul_assoc_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2)
    (hc.elim fun _ h => cJUnit_mul_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2)
    (hc.elim fun _ h => mul_cJUnit_cell M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
      hl₀ r₀ hr₀ hw h_vv lxfer hVe hpe hVz c (hLr hv) (hLc c) h.1 h.2)
    hgram hfrob

/-! ### Actuality -/

/-- The host product at the cell is actual. -/
theorem cellJHostMul_actual : (muC) ∈ (EActC).actual :=
  Fine.twistedMul_actual' (EActC) _ _
    (cellProbeMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellProbeMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw false)
    (cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe
      hpe hVz)

/-- The host unit at the cell is actual. -/
theorem cellJHostUnit_actual : (etaC) ∈ (EActC).actual :=
  Fine.twistedUnit_actual' (EActC) _ _
    (cellProbeUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw true)
    (cellProbeUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw
      false)

/-- The inclusion of `X_t ⊗ X_f` into the pair of host letters is actual. -/
theorem cellJIncl_actual : cellJIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
    r₀ hr₀ hw hVe hpe hVz ∈ (EActC).actual := by
  have hs : ∀ b, cellJSq M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw b ∈
      (EActC).actual := fun b =>
    (EActC).comp_mem ((PLift) b).incl_actual ((EActC).whiskerLeft_mem _ ((EActC).rightUnitor_mem _))
  exact (EActC).comp_mem (Detectors.Alpha.actual_tensorHom (EActC) (hs true) (hs false))
    ((EActC).adjoint_mem (Fine.twist_actual (EActC) (cellLastCross_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv
      pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw hVe hpe hVz)))

/-- The passage of the vacuum through the host, written on the host, is actual. -/
theorem cellJVacPass_actual : cellJVacPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀
    hl₀ r₀ hr₀ hw h_vv lxfer ∈ (EActC).actual := by
  have hi : cellJVacIncl M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw ∈
      (EActC).actual :=
    Detectors.Alpha.actual_tensorHom (EActC)
      ((EActC).comp_mem ((Lifts) true).incl_actual ((EActC).rightUnitor_mem _))
      ((EActC).comp_mem ((Lifts) false).incl_actual ((EActC).rightUnitor_mem _))
  have hc : (cellJVacCable M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
      h_vv lxfer).map ∈ (EActC).actual := by
    unfold cellJVacCable
    exact ChainData.tensorLeft_actual
      (Detectors.cable_actual (Detectors.Alpha.DetectorFamily.letters_actual (F := (cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law))) true (Sum.inr (Sum.inl true)))
        (Detectors.Alpha.DetectorFamily.letters_actual (F := (cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law))) true (Sum.inr (Sum.inl false))))
      (Detectors.cable_actual (Detectors.Alpha.DetectorFamily.letters_actual (F := (cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law))) false (Sum.inr (Sum.inl true)))
        (Detectors.Alpha.DetectorFamily.letters_actual (F := (cellLastFamily M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw (Law))) false (Sum.inr (Sum.inl false))))
  exact (EActC).comp_mem ((EActC).whiskerRight_mem _ ((EActC).adjoint_mem hi))
    ((EActC).comp_mem hc ((EActC).whiskerLeft_mem _ hi))

/-- The square of the scale of the actions of the vacuum is the value of a nonzero natural number of the field. -/
theorem cellJk_sq_field : ∃ t : D.presentation.field.K, t ≠ 0 ∧
    D.presentation.field.complexEmbedding t = cellJk M d * cellJk M d := by
  obtain ⟨c⟩ := FineCut.nonempty d
  have he : D.presentation.field.complexEmbedding ((c.strands.KR.s * c.strands.KL.s : ℕ) : D.presentation.field.K) =
      cellJk M d * cellJk M d := by
    rw [map_natCast, ← pow_two, cellJk_sq M d c, Nat.cast_mul]
  refine ⟨_, fun h0 => ?_, he⟩
  have hne : (c.strands.KR.s : ℂ) * (c.strands.KL.s : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr c.strands.KR.s_pos.ne') (Nat.cast_ne_zero.mpr c.strands.KL.s_pos.ne')
  rw [h0, map_zero, ← pow_two, cellJk_sq M d c] at he
  exact hne he.symm

/-- **The projection `Λ` onto the crossed commutant of the host is actual.** -/
theorem cellLambda_actual : (LamC) ∈ (EActC).actual := by
  have hm := cellJHostMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hu := cellJHostUnit_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw
  have he : cellJVacE M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw ∈
      (EActC).actual :=
    Detectors.Alpha.actual_tensorHom (EActC)
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw true)
      (cellVacE_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw false)
  have hp' := cellJVacPass_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer
  refine (cellJk_sq_field M d).elim fun t ht => ?_
  have hsm : ∀ {X Y : ReadWords.Words (ReadWords.extRead (actc) (Shc).read)} {g : X ⟶ Y}, g ∈ (EActC).actual →
      (cellJk M d * cellJk M d) • g ∈ (EActC).actual := fun hg => by
    rw [← ht.2]
    exact cellExtAct_fieldSmul M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
      hw t ht.1 hg
  exact hsm (Fine.lambdaCore_actual (EActC) hu he hm ((EActC).adjoint_mem hm) hp')

/-- **The range `J′` of the comparison code at the cell is actual.** -/
theorem cJRange_actual : (Rg) ∈ (EActC).actual := by
  have hi := cellJIncl_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hl := cellLambda_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw h_vv lxfer hVe hpe hVz
  exact (EActC).comp_mem ((EActC).adjoint_mem hi) ((EActC).comp_mem ((EActC).comp_mem hi ((EActC).comp_mem
    (Detectors.Alpha.actual_tensorHom (EActC) hl hl) ((EActC).adjoint_mem hi))) hi)

/-- **The product before scaling at the cell is actual.** -/
theorem cJMulRaw_actual : cJMulRaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw h_vv lxfer hVe hpe hVz ∈ (EActC).actual := by
  have hi := cellJIncl_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
    hVe hpe hVz
  have hm := cellJHostMul_actual M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
    hw hVe hpe hVz
  have hc : (cellJPass M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer).map ∈ (EActC).actual := by
    unfold cellJPass
    exact ChainData.tensorLeft_actual
      (Detectors.cable_actual (Detectors.Alpha.DetectorFamily.letters_actual (F := (Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).toReal) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).retract) (PLift) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).unit_retract) (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer))) true (Sum.inr (Sum.inl true)))
        (Detectors.Alpha.DetectorFamily.letters_actual (F := (Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).toReal) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).retract) (PLift) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).unit_retract) (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer))) true (Sum.inr (Sum.inl false))))
      (Detectors.cable_actual (Detectors.Alpha.DetectorFamily.letters_actual (F := (Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).toReal) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).retract) (PLift) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).unit_retract) (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer))) false (Sum.inr (Sum.inl true)))
        (Detectors.Alpha.DetectorFamily.letters_actual (F := (Detectors.Alpha.liftFamily (D := ExtC) (S := (ExtC).side) (side := id) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).toReal) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).retract) (PLift) (fun k => ((cellUnitReal M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) k).unit_retract) (cellPDDLift_fix M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw) (cellHut M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀ hw) (cellPDDLift_anchorLaw M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv lxfer))) false (Sum.inr (Sum.inl false))))
  have h3 : cellJPair3 M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw h_vv
      lxfer hVe hpe hVz ∈ (EActC).actual :=
    (EActC).comp_mem ((EActC).whiskerRight_mem _ ((EActC).adjoint_mem hi)) ((EActC).comp_mem hc
      ((EActC).whiskerLeft_mem _ hi))
  unfold cJMulRaw
  exact (EActC).comp_mem (ActualClass.associator_inv_mem (act := EActC) _ _ _) ((EActC).comp_mem
    ((EActC).whiskerRight_mem _ h3) ((EActC).comp_mem ((EActC).associator_mem _ _ _) ((EActC).comp_mem
      ((EActC).whiskerLeft_mem _ ((EActC).associator_mem _ _ _)) ((EActC).comp_mem
        (ActualClass.associator_inv_mem (act := EActC) _ _ _) (Detectors.Alpha.actual_tensorHom (EActC) hm hm)))))

end Corner

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors

namespace RNatCell


without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.JVacY

without_info_trees
open scoped Notation.JCabY

without_info_trees
open scoped Notation.JMulY

without_info_trees
open scoped Notation.JRgY

without_info_trees
open scoped SymPlGH.Evaluation.Odd.Record.Notation.dBY

without_info_trees
open scoped Notation.HY

without_info_trees
open scoped Notation.RawY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.etaY

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

/-! ### The comparison code on the word of two host letters -/

/-- **The word of two host letters**, `(P_R P_L)(P_R P_L)`, over the alphabet of the cell. -/
abbrev jWord : Detectors.Alpha.AWords (LObjY) :=
  (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false))) ⊗
    (FreeMonoidalCategory.of (Sum.inr (Sum.inl true)) ⊗ FreeMonoidalCategory.of (Sum.inr (Sum.inl false)))

/-- **The laws from which the comparison code at the cell is assembled** (Lemma 15.17), at a fine cut `c` of the
conjugate-mirror datum and a number `n` of grades: the passages of the vacuum lifts are read as the compressed
exchanges (`CellJVacReads`), the passage of `X_t ⊗ X_f` through the host is read with the compressed host cable
(`CellJCable`), `n` is positive, and the product has Gram `v^* v = n J′` and satisfies the Frobenius identity. -/
def JCodeLaws (c : FineCut Y.d.conjMirror) (n : ℕ) : Prop :=
  JVacY ∧ JCabY c ∧ 0 < n ∧ (EDagY).adjoint (JMulY) ≫ (JMulY) = (n : ℂ) • (JRgY) ∧
    ((HY) ◁ (EDagY).adjoint (JMulY)) ≫ (α_ (HY) (HY) (HY)).inv ≫ ((JMulY) ▷ (HY)) =
      (JMulY) ≫ (EDagY).adjoint (JMulY)

without_info_trees
variable {Y} in
/-- The number `n` in the laws of the comparison code is positive. -/
theorem JCodeLaws.n_pos {c : FineCut Y.d.conjMirror} {n : ℕ} (h : Y.JCodeLaws c n) : 0 < n := h.2.2.1

set_option maxHeartbeats 430000 in
set_option maxRecDepth 8000 in
/-- **The comparison code at the cell as a range Frobenius algebra on two host letters** (Lemma 15.17). -/
def jFrob (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) : RangeFrobenius (EDagY) (HY) :=
  cellJRangeFrob Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
    c h.1 h.2.1 n h.2.2.1 h.2.2.2.1 h.2.2.2.2

/-- **The comparison code on the word of two host letters** (Lemma 15.17). -/
def jCode (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) : RangeFrobenius (AWY) Y.jWord :=
  RangeFrobenius.toAWords Y.jWord (Y.jFrob c n h)

/-- **The scale of the product of the comparison code**: `n^(-1/2) d_B k²`, from the product between the range
projections before scaling. -/
def jScale (n : ℕ) : ℂ :=
  (((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((dBY : ℝ) : ℂ) * cellJk Y.M Y.d ^ 2)

/-- The comparison scale is nonzero. -/
theorem jScale_ne {n : ℕ} (hn : 0 < n) : Y.jScale n ≠ 0 :=
  mul_ne_zero (inv_ne_zero (RangeFrobenius.sqrtScale_ne hn))
    (left_ne_zero_of_mul_eq_one (cellJScale_mul Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer))

/-- The comparison scale times its inverse is `1`. -/
theorem jScale_mul_inv {n : ℕ} (hn : 0 < n) : Y.jScale n * (Y.jScale n)⁻¹ = 1 := mul_inv_cancel₀ (Y.jScale_ne hn)

/-- The product of the comparison code before scaling: the product between the range projections. -/
def jMul₀ (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) : Y.jWord ⊗ Y.jWord ⟶ Y.jWord :=
  (Y.jScale n)⁻¹ • (Y.jCode c n h).mul

/-- The unit of the comparison code before scaling: `ι ⊗ ι` with `ι = η`. -/
def jUnit₀ (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ Y.jWord :=
  Y.jScale n • (Y.jCode c n h).unit

/-- The multiplication of the comparison code is the scaled base multiplication. -/
theorem jCode_mul (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jCode c n h).mul = Y.jScale n • Y.jMul₀ c n h :=
  (smul_inv_smul₀ (Y.jScale_ne h.n_pos) _).symm

/-- The unit of the comparison code is the inversely scaled base unit. -/
theorem jCode_unit (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jCode c n h).unit = (Y.jScale n)⁻¹ • Y.jUnit₀ c n h :=
  (inv_smul_smul₀ (Y.jScale_ne h.n_pos) _).symm

/-- The block dimension of the host of the cell is a natural number. -/
theorem jdB_nat : ∃ m : ℕ, (dBY : ℝ) = m := ⟨_, rfl⟩

/-- **The scale of the product of the comparison code is the value of a nonzero element of the field** when the
field has the square roots `√m`, `m ≤ q²`, and the number of grades is at most `q²` (Section 15): `n^(1/2)` is the value
of a root of the field, `d_B` and `k² = s_R s_L` are natural numbers. -/
theorem jScale_field
    (roots₂ : ∀ m ≤ q ^ 2, ∃ root : D.presentation.field.K,
      D.presentation.field.complexEmbedding root = balancedCopyScale m)
    {n : ℕ} (hn : 0 < n) (hnq : n ≤ q ^ 2) :
    ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n := by
  obtain ⟨r, hr⟩ := roots₂ n hnq
  obtain ⟨tk, htk0, htk⟩ := cellJk_sq_field Y.M Y.d
  obtain ⟨m, hm⟩ := Y.jdB_nat
  have hm0 : m ≠ 0 := by
    have h := (Structure.RangeCentre.dB_pos (cellHostRange Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm))
    intro h0
    have h' : (dBY : ℝ) = 0 := by rw [hm, h0, Nat.cast_zero]
    exact absurd h' h.ne'
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hr
    exact RangeFrobenius.sqrtScale_ne hn hr.symm
  have hmK : ((m : D.presentation.field.K)) ≠ 0 := by
    intro h0
    have h := congrArg D.presentation.field.complexEmbedding h0
    rw [map_natCast, map_zero] at h
    exact hm0 (by exact_mod_cast h)
  refine ⟨r⁻¹ * ((m : D.presentation.field.K) * tk), mul_ne_zero (inv_ne_zero hr0) (mul_ne_zero hmK htk0), ?_⟩
  rw [map_mul, map_mul, map_inv₀, hr, map_natCast, htk]
  show _ = (((Real.sqrt n : ℝ) : ℂ))⁻¹ * (((dBY : ℝ) : ℂ) * cellJk Y.M Y.d ^ 2)
  rw [hm, Complex.ofReal_natCast, pow_two]

/-! ### The maps of the comparison code before scaling -/

set_option maxRecDepth 8000 in
/-- **The product of the comparison code before scaling is the product between the range projections.** -/
theorem jMul₀_hom (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jMul₀ c n h).hom = ((JRgY) ⊗ₘ (JRgY)) ≫ (RawY) ≫ (JRgY) := by
  have e := Fine.inv_smul_smul_smul (((Real.sqrt n : ℝ) : ℂ))⁻¹ (((dBY : ℝ) : ℂ) * cellJk Y.M Y.d ^ 2)
    (((JRgY) ⊗ₘ (JRgY)) ≫ (RawY) ≫ (JRgY)) (Y.jScale_ne h.n_pos)
  exact e

/-- **The unit of the comparison code before scaling is `ι ⊗ ι`**, `ι = η` the unit of the host. -/
theorem jUnit₀_hom (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jUnit₀ c n h).hom = (λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)) := by
  have e := Fine.smul_smul_smul_of_mul_eq_one ((λ_ (𝟙_ _)).inv ≫ ((etaY) ⊗ₘ (etaY)))
    (RangeFrobenius.sqrtScale_ne h.n_pos) (cellJScale_mul Y.M Y.xfer Y.O (corner_one Y.O.res)
      (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
      (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
      (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
      Y.roots Y.d Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer)
  exact e

/-- **The range of the comparison code is actual.** -/
theorem jCode_e_actual (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jCode c n h).e.hom ∈ (EActY).actual :=
  cJRange_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos

/-- **The product of the comparison code before scaling is actual.** -/
theorem jMul₀_actual (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jMul₀ c n h).hom ∈ (EActY).actual := by
  rw [Y.jMul₀_hom c n h]
  have hR := cJRange_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos
  exact (EActY).comp_mem (Detectors.Alpha.actual_tensorHom (EActY) hR hR) ((EActY).comp_mem
    (cJMulRaw_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv Y.lxfer Y.gradeVe_corner Y.gradeVe_mem Y.gradeVe_pos) hR)

/-- **The unit of the comparison code before scaling is actual.** -/
theorem jUnit₀_actual (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n) :
    (Y.jUnit₀ c n h).hom ∈ (EActY).actual := by
  rw [Y.jUnit₀_hom c n h]
  have hu := cellJHostUnit_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw
  exact (EActY).comp_mem (ActualClass.leftUnitor_inv_mem (act := EActY) _)
    (Detectors.Alpha.actual_tensorHom (EActY) hu hu)

/-! ### The comparison code as a code of the cell -/

/-- **The comparison code as a code on the word of two host letters** (Lemma 15.17): the range `J′`
with the product between the range projections and the unit `ι ⊗ ι` before scaling, when the scale
`n^(-1/2) d_B k²` of the product is the value of a nonzero element of the field (Section 15). -/
def jWordCode (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n) :
    CellWordCode Y Y.jWord (Y.jCode c n h).e (Y.jMul₀ c n h) (Y.jUnit₀ c n h) :=
  CellWordCode.ofRangeFrobenius Y (Y.jCode c n h) (Y.jCode_mul c n h) (Y.jCode_unit c n h)
    (Y.jScale_mul_inv h.n_pos) (Y.jCode_e_actual c n h) (Y.jMul₀_actual c n h) (Y.jUnit₀_actual c n h) hs
    (hs.elim fun t ht => ⟨t⁻¹, inv_ne_zero ht.1, by rw [map_inv₀, ht.2]⟩)

/-- **The comparison code as a code of the cell** (Lemma 15.17): on the word of two host letters,
with the passages of the word through `W` and `Wᵛ` and the data of the code at its opened word. -/
def jSortCode (c : FineCut Y.d.conjMirror) (n : ℕ) (h : Y.JCodeLaws c n)
    (hs : ∃ t : D.presentation.field.K, t ≠ 0 ∧ D.presentation.field.complexEmbedding t = Y.jScale n)
    (Pw : LetterPasses (AlphY) Y.jWord (Y.jCode c n h).e.hom (Y.jCode c n h).e.hom (Y.jMul₀ c n h).hom
      (Y.jUnit₀ c n h).hom)
    (Hd : CellLetterData Y (Y.jWordCode c n h hs) Pw) : CellSortCode Y where
  U := Y.jWord
  e := (Y.jCode c n h).e
  mu := Y.jMul₀ c n h
  u := Y.jUnit₀ c n h
  K := Y.jWordCode c n h hs
  Pi := (Y.jCode c n h).e.hom
  Pw := Pw
  Hd := Hd

end RNatCell

end SymPlGH.Evaluation.Odd.Record
