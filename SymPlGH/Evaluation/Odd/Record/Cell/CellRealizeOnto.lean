module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealize
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadFull
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellJ.Notation

/-!
# The maps over the alphabet of the cell read from the members of the opened bank (Lemmas 15.16 and 15.17)

Lemma 15.17 (in its proof, the base change: the realisation of a lift at the first pair of slots is
`F_B(U X)`; and: `F_R(X_)` is the direct sum of the transported `X^c`), Lemma 15.16 (every structural map lifts to
the transported objects), Section 15 (an opened map is actual when it is a composite of openings of
actual maps of the palette that are natural for the passages of the reference; a supported actual map is the
restriction of an actual map to the ranges of actual orthogonal projections), Lemma 13.19.

A member `x` of the opened bank of the cell (a compression of a regular member of the whole bank, a bimodule matrix)
is the transport of a map over the alphabet of the two vacuum lifts:

* `frameAct_mem_of_compress`: the map of the readings of the base words whose transport is the opening `F(x)` is
  actual over the whole bank;
* `cellExtOfCompress`, `cellExtOfCompress_actual`: **its restriction `J_u F(x) J_wᴴ` to the words with the projection
  letters is a supported map over the whole bank** (`cellExtFullAct`), for the isometries `J` of the words into their
  base words;
* `extHom_cellExtOfCompress`: its transport back to the base words is the opening of `x`, at words whose isometries
  into their base words are unitary;
* `cellLiftOfExt`, `realize_cellLiftOfExt`, `cellTransport_cellLiftOfExt_smul`: **the map over the alphabet of the cell
  with a given realization, and the transport of the map realized by `t J_u F(x) J_wᴴ` is `t F(x)`**, at words whose
  inclusions into their realization words and isometries into their base words are unitary (the wire words: the
  inclusion of a wire word is a coherence isomorphism and its isometry is the identity on its letters);
* `smul_conj_iso_idem`, `cellExtOfCompress_smul_idem`: the realization `t J_u F(x) J_uᴴ` is idempotent when `t x`
  is;
* `cellRule_of_compress`: **a matrix satisfying the rule for the maps over the alphabet whose realizations the passage
  of a vacuum lift is natural for satisfies the rule for `t F(x)`**, for `t x` idempotent (Section 15).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Frame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))

/-- **The opening of a member of the opened bank is actual** (Lemma 15.16): the map of the readings of the base words
whose transport to the openings is `F(x)`. -/
theorem frameAct_mem_of_compress (B : FrameBank (sort := sort) (Y := Y) P) {u v : Word L}
    {x : Matrix (Fin k × wordTy Y v) (Fin k × wordTy Y u) ℂ}
    (hx : x ∈ (FrameBank.compress R hV hp P pass B).mem u v) :
    (InducedCategory.homMk ((wordIso R hV hp P pass u).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
        (wordIso R hV hp P pass v).inv) : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v) ∈
      (frameAct R hV hp P pass B).actual := by
  refine ⟨x, hx, ?_⟩
  change (wordIso R hV hp P pass u).inv ≫ ((wordIso R hV hp P pass u).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
      (wordIso R hV hp P pass v).inv) ≫ (wordIso R hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

end Frame

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

/-- **A conjugate of a scaled idempotent is a scaled idempotent**: for a left inverse `j'` of `j` and an isomorphism
`i`, the map `t (j i c i⁻¹ j')` is idempotent when `t c` is. -/
theorem smul_conj_iso_idem {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] {P Q R : 𝒞} (j : P ⟶ Q)
    (j' : Q ⟶ P) (hj : j' ≫ j = 𝟙 Q) (i : Q ≅ R) (c : R ⟶ R) (t : ℂ) (hc : (t • c) ≫ (t • c) = t • c) :
    (t • (j ≫ (i.hom ≫ c ≫ i.inv) ≫ j')) ≫ (t • (j ≫ (i.hom ≫ c ≫ i.inv) ≫ j')) =
      t • (j ≫ (i.hom ≫ c ≫ i.inv) ≫ j') := by
  rw [Linear.smul_comp, Linear.comp_smul] at hc
  calc _ = j ≫ i.hom ≫ (t • t • (c ≫ c)) ≫ i.inv ≫ j' := by
        simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hj, Iso.inv_hom_id_assoc]
    _ = _ := by
        rw [hc]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]

section Onto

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

open scoped Notation.ExtC RNatCell.Notation.Rng RNatCell.Notation.EDagC_jC RNatCell.Notation.LObj_2
  RNatCell.Notation.Alph RNatCell.Notation.YB_3 RNatCell.Notation.CBase RNatCell.Notation.Pc RNatCell.Notation.passc
  RNatCell.Notation.BB_3

/-- **The map of the words of the cell with the projection letters read from a member of the opened bank**:
`J_u ι F(x) ι⁻¹ J_wᴴ`, for the isometries `J` of the words into their base words and the identifications `ι` of the
readings of the base words with their openings. -/
def cellExtOfCompress {U W : Detectors.Alpha.AWords (LObj)}
    {x : Matrix (Fin O.k × Fine.wordTy (YB) ((CBase) W)) (Fin O.k × Fine.wordTy (YB) ((CBase) U)) ℂ}
    (hx : x ∈ (FrameBank.compress O.res hV hp (Pc) (passc) (BB)).mem ((CBase) U) ((CBase) W)) :
    (ExtC).wordObj ((Alph).rword U) ⟶ (ExtC).wordObj ((Alph).rword W) :=
  InducedCategory.homMk (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U)) ≫
    ((Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
      (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv) ≫
    (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W))))

/-- **The map read from a member of the opened bank is a supported map over the whole bank** (Lemma 15.16). -/
theorem cellExtOfCompress_actual {U W : Detectors.Alpha.AWords (LObj)}
    {x : Matrix (Fin O.k × Fine.wordTy (YB) ((CBase) W)) (Fin O.k × Fine.wordTy (YB) ((CBase) U)) ℂ}
    (hx : x ∈ (FrameBank.compress O.res hV hp (Pc) (passc) (BB)).mem ((CBase) U) ((CBase) W)) :
    cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw hx ∈
      (cellExtFullAct M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots l₀ hl₀ r₀ hr₀
        hw).actual :=
  ⟨_, Fine.frameAct_mem_of_compress O.res hV hp (Pc) (passc) (BB) hx, rfl⟩

set_option maxHeartbeats 800000 in
/-- **The transport of the map read from a member of the opened bank to the base words is the opening of the member**,
when the isometries of the two words into their base words are unitary. -/
theorem extHom_cellExtOfCompress {U W : Detectors.Alpha.AWords (LObj)}
    {x : Matrix (Fin O.k × Fine.wordTy (YB) ((CBase) W)) (Fin O.k × Fine.wordTy (YB) ((CBase) U)) ℂ}
    (hx : x ∈ (FrameBank.compress O.res hV hp (Pc) (passc) (BB)).mem ((CBase) U) ((CBase) W))
    (hJU : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U))) ≫
      ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U)) = 𝟙 _)
    (hJW : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W))) ≫
      ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W)) = 𝟙 _) :
    ReadWords.extHom (jC)
        (cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          hx) =
      InducedCategory.homMk ((Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫
        OpenedCarrierData.cmpHom x hx.1 ≫ (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv) := by
  apply InducedCategory.hom_ext
  change (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
      (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U))) ≫
    (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U)) ≫
      ((Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
        (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv) ≫
      (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W)))) ≫
    ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W)) =
      (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
        (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv
  simp only [Category.assoc]
  rw [reassoc_of% hJU, hJW, Category.comp_id]

/-- **The map over the alphabet of the cell with a given realization `A`**: `ι_U A ι_Wᴴ`, through the inclusions `ι`
of the two words into their realization words. -/
def cellLiftOfExt {U W : Detectors.Alpha.AWords (LObj)}
    (A : (ExtC).wordObj ((Alph).rword U) ⟶ (ExtC).wordObj ((Alph).rword W)) : U ⟶ W :=
  InducedCategory.homMk ((Alph).rincl U ≫ A ≫ (EDagC).adjoint ((Alph).rincl W))

/-- **The realization of the map with a given realization is that realization**, at words whose inclusions into
their realization words are unitary. -/
theorem realize_cellLiftOfExt {U W : Detectors.Alpha.AWords (LObj)}
    (A : (ExtC).wordObj ((Alph).rword U) ⟶ (ExtC).wordObj ((Alph).rword W))
    (hU : (EDagC).adjoint ((Alph).rincl U) ≫ (Alph).rincl U = 𝟙 _)
    (hW : (EDagC).adjoint ((Alph).rincl W) ≫ (Alph).rincl W = 𝟙 _) :
    (Alph).realize (cellLiftOfExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
      hr₀ hw A).hom = A := by
  change (EDagC).adjoint ((Alph).rincl U) ≫ ((Alph).rincl U ≫ A ≫ (EDagC).adjoint ((Alph).rincl W)) ≫
    (Alph).rincl W = A
  simp only [Category.assoc]
  rw [reassoc_of% hU, hW, Category.comp_id]

set_option maxHeartbeats 800000 in
/-- **The transport of a scaled map read from a member `x` of the opened bank** is the scaled opening of `x`, at words
whose inclusions into their realization words and isometries into their base words are unitary. -/
theorem cellTransport_cellLiftOfExt_smul {U W : Detectors.Alpha.AWords (LObj)}
    {x : Matrix (Fin O.k × Fine.wordTy (YB) ((CBase) W)) (Fin O.k × Fine.wordTy (YB) ((CBase) U)) ℂ}
    (hx : x ∈ (FrameBank.compress O.res hV hp (Pc) (passc) (BB)).mem ((CBase) U) ((CBase) W)) (t : ℂ)
    (hU : (EDagC).adjoint ((Alph).rincl U) ≫ (Alph).rincl U = 𝟙 _)
    (hW : (EDagC).adjoint ((Alph).rincl W) ≫ (Alph).rincl W = 𝟙 _)
    (hJU : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U))) ≫
      ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U)) = 𝟙 _)
    (hJW : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W))) ≫
      ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword W)) = 𝟙 _) :
    cellTransport M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        (cellLiftOfExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          (t • cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
            hr₀ hw hx)) =
      (t • BimCat.mat (OpenedCarrierData.cmpHom (D₁ := Fine.wordData O.res hV hp (Pc) (passc) ((CBase) U))
        (D₂ := Fine.wordData O.res hV hp (Pc) (passc) ((CBase) W)) x hx.1) :
        Matrix (Fin r × Fine.wordTy (YB) ((CBase) W)) (Fin r × Fine.wordTy (YB) ((CBase) U)) ℂ) := by
  unfold cellTransport
  rw [realize_cellLiftOfExt M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
    hw _ hU hW]
  have eS : ReadWords.extHom (jC)
      (t • cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀
        hw hx) =
      t • ReadWords.extHom (jC)
        (cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
          hx) := by
    apply InducedCategory.hom_ext
    simp only [ReadWords.extHom, InducedCategory.homMk_hom, ReadWords.smul_hom, Linear.smul_comp,
      Linear.comp_smul]
  rw [eS, extHom_cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀
    hr₀ hw hx hJU hJW]
  have e : Fine.wordTransport O.res hV hp (Pc) (passc)
      (t • ((Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
        (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv)) = t • OpenedCarrierData.cmpHom x hx.1 := by
    unfold Fine.wordTransport
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  change BimCat.mat (Fine.wordTransport O.res hV hp (Pc) (passc)
    (t • ((Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) U)).hom ≫ OpenedCarrierData.cmpHom x hx.1 ≫
      (Fine.wordIso O.res hV hp (Pc) (passc) ((CBase) W)).inv))) = _
  rw [e, BimCat.mat_smul]

set_option hygiene false in
local notation "DUU" => Fine.wordData O.res hV hp (Pc) (passc) ((CBase) U)

/-- **The scaled map read from a member of the opened bank is idempotent when the scaled member is**, at a word whose
isometry into its base word is unitary. -/
theorem cellExtOfCompress_smul_idem {U : Detectors.Alpha.AWords (LObj)}
    {x : Matrix (Fin O.k × Fine.wordTy (YB) ((CBase) U)) (Fin O.k × Fine.wordTy (YB) ((CBase) U)) ℂ}
    (hx : x ∈ (FrameBank.compress O.res hV hp (Pc) (passc) (BB)).mem ((CBase) U) ((CBase) U)) (t : ℂ)
    (hidem : (t • x) * (t • x) = t • x)
    (hJU : (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV)).adjoint
        (ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U))) ≫
      ReadWords.extJ (jC) ((ExtC).wordObj ((Alph).rword U)) = 𝟙 _) :
    (t • cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        hx) ≫ (t • cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀
        r₀ hr₀ hw hx) =
      t • cellExtOfCompress M xfer O hV hp pDL pAR pL1 pLv pAL pR1 pRv pDR positive conj keep roots d l₀ hl₀ r₀ hr₀ hw
        hx := by
  have hsm : ∀ (c : ℂ) {g : Matrix (Fin O.k × (DUU).Y) (Fin O.k × (DUU).Y) ℂ},
      OpenedCarrierData.IsBimMat (DUU) (DUU) g → OpenedCarrierData.IsBimMat (DUU) (DUU) (c • g) := fun c g hg =>
    ⟨fun A hA => by rw [Matrix.smul_mul, hg.1 A hA, Matrix.mul_smul],
      fun T hT => by rw [Matrix.smul_mul, hg.2 T hT, Matrix.mul_smul]⟩
  have hlin : ∀ (c : ℂ) {g : Matrix (Fin O.k × (DUU).Y) (Fin O.k × (DUU).Y) ℂ}
      (hg : OpenedCarrierData.IsBimMat (DUU) (DUU) g),
      OpenedCarrierData.cmpHom (c • g) (hsm c hg) = c • OpenedCarrierData.cmpHom g hg := fun c g hg => by
    apply BimCat.mat_injective
    rw [BimCat.mat_smul, OpenedCarrierData.mat_cmpHom, OpenedCarrierData.mat_cmpHom, Matrix.mul_smul,
      Matrix.smul_mul]
    rfl
  have e' : (t * t) • (x * x) = t • x := by
    rw [← hidem, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hF : (t • OpenedCarrierData.cmpHom (D₁ := DUU) (D₂ := DUU) x hx.1) ≫
      (t • OpenedCarrierData.cmpHom (D₁ := DUU) (D₂ := DUU) x hx.1) =
      t • OpenedCarrierData.cmpHom (D₁ := DUU) (D₂ := DUU) x hx.1 := by
    rw [Linear.smul_comp, Linear.comp_smul, smul_smul, OpenedCarrierData.cmpHom_comp hx.1 hx.1,
      ← hlin (t * t) (hx.1.comp hx.1), ← hlin t hx.1]
    exact OpenedCarrierData.cmpHom_congr e' _ _
  apply InducedCategory.hom_ext
  exact smul_conj_iso_idem _ _ hJU _ _ t hF

open scoped Notation.Lifts_cellJ

end Onto

end SymPlGH.Evaluation.Odd.Record
