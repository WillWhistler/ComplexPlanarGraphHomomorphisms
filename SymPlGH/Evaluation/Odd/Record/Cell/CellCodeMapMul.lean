module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellPassWcTwoWords
public import SymPlGH.Evaluation.Odd.Codes.BundleCodeHom
public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# A multiplicative map of words reads as a multiplicative map of two codes of the cell on their ranges (Lemma 15.17)

Lemma 15.17 (the position map of the code of the centre into the comparison code carries
the product and the unit up to scalars), Lemma 15.17 (the reading at the cell: composites to products,
the tensor rule), Lemma 13.25.

For codes `K`, `K'` of the cell on words `U`, `U'` and an actual map `f : U → U'` absorbing their projections:

* `codeReadR_mul_of_cell`: if `μ f = c₀ (f ⊗ f) μ'` at the cell (with `c₀ (f ⊗ f) μ'` actual), the compressed reading
  `R = v'ᴴ f̂ v` satisfies `R m_K = (a / (a' c₀⁻¹)) m_K' (R ⊗ R)` for the codes on the ranges;
* `codeReadR_unit_of_cell`: if `u f = c₀' u'` (with `c₀' u'` actual), `R η_K = (b c₀' / b') η_K'`;
* `codeReadR_mul_exists`, `codeReadR_unit_exists`: the same with nonzero scalars `∃ c ≠ 0`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open SymPlGH.OrderedCoordinateMatrix (ofEquiv)
open scoped Kronecker

/-- **A permutation of the second factor beside an identity moves across a product with a reindexed matrix.** -/
theorem mul_one_kronecker_ofEquiv_mul_submatrix {T Z A B A' B' : Type} [Fintype T] [DecidableEq T] [Fintype A]
    [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (M : Matrix Z (T × A) ℂ) (N : Matrix (T × A) (T × B) ℂ) (g : A' ≃ A) (h : B' ≃ B) :
    (M * ((1 : Matrix T T ℂ) ⊗ₖ ofEquiv g)) * N.submatrix (Prod.map id g) (Prod.map id h) =
      (M * N) * ((1 : Matrix T T ℂ) ⊗ₖ ofEquiv h) := by
  rw [mul_one_kronecker_ofEquiv, mul_one_kronecker_ofEquiv]
  exact (Matrix.submatrix_mul M N id (Prod.map id g) (Prod.map id h)
    (Function.Bijective.prodMap Function.bijective_id g.bijective)).symm

namespace RNatCell

open SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Codes
  SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Detectors.Alpha

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.LObjY Notation.EActY Notation.AlphY Notation.CRLY Notation.CBaseY
set_option hygiene false in
local notation "CRC" => cellRead Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
  (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR)
  Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw

variable {U U' : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {e' : U' ⟶ U'} {mu' : U' ⊗ U' ⟶ U'} {u' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
  (K' : CellWordCode Y U' e' mu' u')

/-- The reading at the cell of an actual map commutes with the left multiplications of the tuples. -/
theorem cellLastRead_copyLeft {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (s : S.outer.Tup (Fine.lastTwo Y.O.sort)) :
    (CRLY) f * (Record.leftMulR (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) (Pi.single s 1) ⊗ₖ
        (1 : Matrix (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U))
          (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U)) ℂ)) =
      (Record.leftMulR (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) (Pi.single s 1) ⊗ₖ
        (1 : Matrix (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U'))
          (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U')) ℂ)) *
        (CRLY) f :=
  cellRead_frameLeft Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
    (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
    (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
    (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
    Y.lastSlotR_spec Y.hw (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hf) s

/-- The reading at the cell of an actual map commutes with the right actions of the tuples through the passages of
the two codes. -/
theorem cellLastRead_copyRight {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual)
    (z : S.outer.Tup (Fine.lastTwo Y.O.sort) → ℂ) :
    (CRLY) f * Record.passRightAct (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) K.reads.PT z =
      Record.passRightAct (copyReg (S.outer.Tup (Fine.lastTwo Y.O.sort))) K'.reads.PT z * (CRLY) f := by
  have h := cellRead_frameRight Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hf) z
  have hU : K.reads.PT = cellPointPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw _ := rfl
  have hU' : K'.reads.PT = cellPointPass Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL)
      (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv)
      (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv)
      (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR
      Y.lastSlotR_spec Y.hw _ := rfl
  rw [hU, hU']
  exact h

/-- The reading at the cell of a multiple of an actual map, when the multiple is actual. -/
theorem cellLastRead_smul {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual) {c : ℂ}
    (hcg : (c • g).hom ∈ (EActY).actual) : (CRLY) (c • g) = c • (CRLY) g := by
  have hr : (AlphY).realize (c • g).hom = c • (AlphY).realize g.hom := realize_smul_alpha (AlphY) c g.hom
  have hcg' : c • (AlphY).realize g.hom ∈ (EActY).actual := by
    rw [← hr]
    exact Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hcg
  have k := cellRead_smul_of_actual Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg) hcg'
  exact (congrArg (CRC) hr).trans k

include K K' in
/-- The reading of a map of words absorbing the projection of the target code lies in its range. -/
theorem reads_E_mul_cellLastRead {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (hfe : e ≫ f = f) (hef : f ≫ e' = f) :
    K'.reads.E * (CRLY) f = (CRLY) f := by
  have h2 := (codeRead_absorb Y K K' hf hfe hef).2
  rw [K'.rangeIso_range] at h2
  exact h2

/-- The passage of the reads of a code is the passage of the frame past the base word of its word. -/
theorem codeReads_T_eq : K'.reads.T = S.outer.framePassage (wordCar (baseCar (shoreCharged Y.M (mirrorR1 Y.M)
    (mirrorRv Y.M)) (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer))) ((CBaseY) U')) (Fine.lastTwo Y.O.sort) := rfl

include K K' in
/-- The tensor rule of the reading at the cell, with the products of the reads. -/
theorem cellLastRead_mul_tensor {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hact : (c₀ • ((f ⊗ₘ f) ≫ mu')).hom ∈ (EActY).actual) (h : mu ≫ f = c₀ • ((f ⊗ₘ f) ≫ mu')) :
    (CRLY) mu' * (CRLY) (f ⊗ₘ f) = c₀⁻¹ • ((CRLY) f * (CRLY) mu) := by
  have hff : (f ⊗ₘ f).hom ∈ (EActY).actual := actual_tensorHom_cell Y hf hf
  have hfm : ((f ⊗ₘ f) ≫ mu').hom ∈ (EActY).actual := (EActY).comp_mem hff K'.hmu
  have hc1 := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv hff K'.hmu
  have hc2 := cellLastRead_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.h_vv K.hmu hf
  have hs := cellLastRead_smul Y hfm hact
  have e1 : (CRLY) (mu ≫ f) = c₀ • (CRLY) ((f ⊗ₘ f) ≫ mu') := (congrArg (CRLY) h).trans hs
  calc (CRLY) mu' * (CRLY) (f ⊗ₘ f) = (CRLY) ((f ⊗ₘ f) ≫ mu') := hc1.symm
    _ = c₀⁻¹ • (c₀ • (CRLY) ((f ⊗ₘ f) ≫ mu')) := (inv_smul_smul₀ hc₀ _).symm
    _ = c₀⁻¹ • (CRLY) (mu ≫ f) := congrArg (c₀⁻¹ • ·) e1.symm
    _ = c₀⁻¹ • ((CRLY) f * (CRLY) mu) := congrArg (c₀⁻¹ • ·) hc2

include K K' in
/-- **The tensor rule carries the product of the reads**: from `μ f = c₀ (f ⊗ f) μ'` at the cell,
`M' (ltensor f̂) (rtensor f̂) = c₀⁻¹ f̂ M` for the reads of the two codes. -/
theorem reads_mul_of_cell {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) {c₀ : ℂ} (hc₀ : c₀ ≠ 0)
    (hact : (c₀ • ((f ⊗ₘ f) ≫ mu')).hom ∈ (EActY).actual) (h : mu ≫ f = c₀ • ((f ⊗ₘ f) ≫ mu')) :
    K'.reads.M * (ltensorMat K'.reads.T ((CRLY) f) *
      rtensorMat ((CRLY) f) (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
        ((CBaseY) U))) = c₀⁻¹ • ((CRLY) f * K.reads.M) := by
  have hX := cellLastRead_mul_tensor Y K K' hf hc₀ hact h
  have hT := cellLastReadY_tensorHom Y hf hf
  have hT'' := (congrArg (fun T => ltensorMat T ((CRLY) f) *
    rtensorMat ((CRLY) f) (Fine.wordTy (baseY ShoreCharged (shoreFine Y.M Y.xfer (rightFine Y.M Y.xfer)))
      ((CBaseY) U))) (codeReads_T_eq Y K')).trans hT.symm
  have h3 := mul_one_kronecker_ofEquiv_mul_submatrix ((CRLY) mu') ((CRLY) (f ⊗ₘ f))
    (cellAppendEquiv Y U' U').symm (cellAppendEquiv Y U U).symm
  exact ((congrArg₂ (· * ·) K'.reads_M hT'').trans h3).trans
    ((congrArg (· * _) hX).trans ((Matrix.smul_mul _ _ _).trans
      (congrArg (c₀⁻¹ • ·) ((Matrix.mul_assoc _ _ _).trans (congrArg ((CRLY) f * ·) K.reads_M.symm)))))

include K' in
/-- **A map of words carrying the product up to a scalar reads as a map of the codes on their ranges carrying the
product up to a scalar** (Lemma 15.17): from `μ f = c₀ (f ⊗ f) μ'`, the compressed reading `R = v'ᴴ f̂ v` satisfies
`R m_K = (a / (a' c₀⁻¹)) m_K' (R ⊗ R)`. -/
theorem codeReadR_mul_of_cell {f : U ⟶ U'} (hf : f.hom ∈ (EActY).actual) (hfe : e ≫ f = f) (hef : f ≫ e' = f)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) (hact : (c₀ • ((f ⊗ₘ f) ≫ mu')).hom ∈ (EActY).actual)
    (h : mu ≫ f = c₀ • ((f ⊗ₘ f) ≫ mu')) :
    HMul.hMul (codeReadR Y K K' f) K.codeR.m =
      (K.a * (K'.a * c₀⁻¹)⁻¹) • HMul.hMul K'.codeR.m (codeReadR Y K K' f ⊗ₖ codeReadR Y K K' f) := by
  have hE := reads_E_mul_cellLastRead Y K K' hf hfe hef
  have hM := reads_mul_of_cell Y K K' hf hc₀ hact h
  have key := BundleCodeReads.compress_mul_of_reads K.reads K'.reads K.hab K.hs K'.hab K'.hs K.rangeIso
    K.rangeIso_iso K.rangeIso_range K'.rangeIso K'.rangeIso_iso K'.rangeIso_range ((CRLY) f)
    (fun s => cellLastRead_copyLeft Y hf s) (fun z => cellLastRead_copyRight Y K K' hf z) hE (inv_ne_zero hc₀) hM
  exact key

end RNatCell

end SymPlGH.Evaluation.Odd.Record
