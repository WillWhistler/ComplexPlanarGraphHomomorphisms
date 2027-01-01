module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutStarInd
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The star form of the cut from the cell-level cut, and at the empty list (Lemma 15.17)

See Lemmas 15.17 and 13.19.

* `star_unassemble` (matrix algebra): the converse of `star_assemble` when the passage of the old frame beside the
  word is an isometry;
* `RNatCell.star_of_cutCell`: **the cell-level cut at `ts`, `cs` gives its star form**; `strandStar_of_cutCell`: the
  same at a cut strand;
* `RNatCell.copyCutStar_nil`: **the star form at the empty list** (`cutCell_nil`), the premise `hnil` of
  `copyCutStar_all`.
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
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker


section StarUnassemble

variable {R0 R1 R2 R3 R4 R5 C0 : Type} [Fintype R0] [Fintype R1] [Fintype R2] [Fintype R3] [DecidableEq R3]
  [Fintype R4] [Fintype R5]

/-- The star form from the assembled cut, when the passage of the old frame beside the word is an isometry (the
converse of `star_assemble`). -/
theorem star_unassemble (L : Matrix R0 R1 ℂ) (Bw : Matrix R1 R2 ℂ) (Bc : Matrix R0 R3 ℂ) (Mm : Matrix R3 R2 ℂ)
    (Pr : Matrix R1 R4 ℂ) (V : Matrix R4 C0 ℂ) (K : Matrix R3 R5 ℂ) (M1 : Matrix R5 R4 ℂ)
    (OC : Matrix R5 R5 ℂ) (P : Matrix R4 R4 ℂ) (Λ1 : Matrix R4 C0 ℂ) (J1 : Matrix R5 C0 ℂ)
    (hs : L * Bw = Bc * Mm) (hbu : Bw * (Bwᴴ * Pr) = Pr) (hV : V = P * Λ1) (hBc : Bcᴴ * Bc = 1)
    (HL : L * Pr * V = Bc * K * (OC * J1)) (hM : M1 * P = OC * M1) (hJ : J1 = M1 * Λ1) :
    Mm * (Bwᴴ * Pr) * V = K * (M1 * V) := by
  have e : L * Pr = Bc * (Mm * (Bwᴴ * Pr)) := by
    rw [← Matrix.mul_assoc Bc, ← hs, Matrix.mul_assoc L, hbu]
  have e2 : OC * J1 = M1 * V := by
    rw [hJ, hV, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc]
  have h := congrArg (fun M => Bcᴴ * M) HL
  simp only [e, e2] at h
  calc Mm * (Bwᴴ * Pr) * V = Bcᴴ * Bc * (Mm * (Bwᴴ * Pr)) * V := by rw [hBc, Matrix.one_mul]
    _ = Bcᴴ * (Bc * (Mm * (Bwᴴ * Pr)) * V) := by rw [Matrix.mul_assoc Bcᴴ Bc, Matrix.mul_assoc Bcᴴ]
    _ = Bcᴴ * (Bc * K * (M1 * V)) := h
    _ = K * (M1 * V) := by rw [Matrix.mul_assoc Bc, ← Matrix.mul_assoc Bcᴴ Bc, hBc, Matrix.one_mul]

end StarUnassemble

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY

section StarNil

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)

open scoped Notation.XC Notation.ONEX_2 Notation.WOf_VOf_etc

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

set_option hygiene false in
local notation "KOfA[" us ", " ds "]" => (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N us ds)))).submatrix
  (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))
  (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N us ds)) eZ (pairsEquiv Y N Sw us ds))

set_option hygiene false in
local notation "VOfA[" us "]" => strandListPresentProj Y N Sw e us * (listCodesIncl Y N Sw eI emb us ⊗ₖ ONEA)

set_option hygiene false in
local notation "STARA[" us ", " ds "]" =>
  (((mergeCoordOn S.outer Y.O (List.length us) ds)ᴴ ⊗ₖ ONEA) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ)).submatrix
      (Equiv.prodAssoc _ _ _).symm id *
      ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ strandListRelPass Y N Sw eI A Q us).submatrix relRows relCols *
      (VOfA[us]) =
    KOfA[us, ds] * ((((mergeCoordOn S.outer Y.O (List.length us) ds) ⊗ₖ (1 : Matrix WOf[us] WOf[us] ℂ))ᴴ ⊗ₖ ONEA) *
      (VOfA[us]))


/-- **The star form of the cut from the cell-level cut, at a cut strand** (Lemma 15.17): the passage of the old frame
beside the cell word is an isometry, so the cut at `ts`, `cs` gives back its star form (the converse of
`cutCell_of_star`). -/
theorem strandStar_of_cutCell {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O)
    (HL : (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        strandListPresentedPass Y N Sw eI A Q ts * (VOfA[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOfA[ts, cs] *
        (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA))) :
    STARA[ts, cs] := by
  have hadj := adjoinedPass_adjoint_merge S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))
    ts.length cs
  have hA : (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs)ᴴ) *
      adjoinedPass S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A)) ts.length =
      S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι *
        ((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEA) := by
    have h := congrArg Matrix.conjTranspose hadj
    simpa only [conjTranspose_mul, conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] using h
  have hs := cutStar_left (W := WOf[ts]) _ _ _ hA
  have hu := (adjoinedPass_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))
    ts.length).2
  have hbu := besideW_mul_adjoint (W := WOf[ts]) _ hu (strandListPresentedPass Y N Sw eI A Q ts)
  have hM := strandListMerge_presentProj Y N Sw e ts cs
  have hJ : listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA =
      ((mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ ⊗ₖ ONEA) *
        (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA) := by
    rw [← mul_kronecker_mul, Matrix.mul_one]
  have hBc := besideCable_adj_mul (W := WOf[ts])
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
    (compPass_old_unitary S.outer Y.O (Fine.wordCar (PcY) ((CBaseY) A))).1
  have H := star_unassemble _ _ _ _ _ _ _ _ _ _ _ _ hs hbu rfl hBc HL hM hJ
  have hrel := strandListPresentedPass_rel Y N Sw eI A Q ts
  exact (congrArg (fun M => (((mergeCoordOn S.outer Y.O ts.length cs)ᴴ ⊗ₖ ONEA) ⊗ₖ
      (1 : Matrix WOf[ts] WOf[ts] ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id * M * (VOfA[ts])) hrel).symm.trans H


/-- **The star form of the cut from the cell-level cut** (Lemma 15.17): the passage of the old frame beside the cell
word is an isometry, so the cut at `ts`, `cs` gives back its star form (the converse of `cutCell_of_star`). -/
theorem star_of_cutCell (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O)
    (HL : (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ (1 : Matrix WOf[ts] WOf[ts] ℂ))ᴴ) *
        listPresentedPass Y N Sw eI x Q ts * (VOf[ts]) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (WOf[ts]) * KOf[ts, cs] *
        (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX))) :
    STAR[ts, cs] := by
  kernel_exact strandStar_of_cutCell Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassFAdj Y x) Q ts cs HL

/-- **The star form of the cut at the empty list of codes, at a cut strand** (Lemma 15.17, base case), from the
cell-level cut at the empty list (`strandCutCell_nil`): `e` idempotent with self-adjoint transport, the cut `e'` of the
carried word read as `e`, the transports of `κ` the adjoints of those of `p`, and the passage through the empty word
the cut `e'`. -/
theorem strandCopyCutStar_nil {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (he : e ≫ e = e)
    (hdag : ((CTY) e)ᴴ = (CTY) e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (e' : Z ⟶ Z)
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ (Detectors.Alpha.AWords (FObjY))) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (cs : Fin ([] : List N.τ).length → PositionPair S.outer Y.O) :
    STARA[([] : List N.τ), cs] :=
  strandStar_of_cutCell Y N Sw eI emb e Z eZ κ Q [] cs
    (strandCutCell_nil Y N Sw eI emb e he hdag Z eZ p κ e' copyCut_reads copyAdj_transport copyPass_unit Q cs)

/-- **The star form of the cut at the empty list of codes** (Lemma 15.17, base case), from the cell-level cut at the
empty list (`cutCell_nil`). -/
theorem copyCutStar_nil (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (cs : Fin ([] : List N.τ).length → PositionPair S.outer Y.O) :
    STAR[([] : List N.τ), cs] :=
  star_of_cutCell Y N Sw eI emb x Q [] cs (cutCell_nil Y N Sw eI emb x Q cs)

end StarNil

end RNatCell

end SymPlGH.Evaluation.Odd.Record
