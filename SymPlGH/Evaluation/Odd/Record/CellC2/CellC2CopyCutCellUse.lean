module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCell
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut at a point from the list form

The cut by the transported copy at a point `c` is read as the list form of the cut at the new codes at the pairs of
their places: the presented passage, the merge beside the cell word and the columns of the cut agree with their list
versions through the numbering of the pairs by the places. This gives the premise `hCut` of the merge condition
(Section 15).
-/

@[expose] public section



noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false
namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker


namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.CBaseY Notation.CTY Notation.FExtY Notation.FSidesY Notation.FVacY
  Notation.FObjY Notation.LObjY Notation.EActY


section ReixAlgebra

variable {A B B' C C' E : Type} [Fintype B] [Fintype B'] [Fintype C] [Fintype C']

/-- Products read through bijections of the inner coordinates are the products. -/
theorem reix_four (σ : B' ≃ B) (ρ : C' ≃ C) (L : Matrix A B ℂ) (M : Matrix B C ℂ) (P : Matrix C C ℂ)
    (R : Matrix C E ℂ) :
    L.submatrix id σ * M.submatrix σ ρ * (P.submatrix ρ ρ * R.submatrix ρ id) = L * M * (P * R) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

/-- Products read through a bijection of the inner coordinates are the products. -/
theorem reix_three (ρ : C' ≃ C) (L : Matrix A C ℂ) (P : Matrix C C ℂ) (R : Matrix C E ℂ) :
    L.submatrix id ρ * (P.submatrix ρ ρ * R.submatrix ρ id) = L * (P * R) := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

end ReixAlgebra

section Frame

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders) (Sw : N.τ → FreeMonoidalCategory (Bool ⊕ (Bool ⊕ Bool))) {I : N.τ → Type}
  [∀ t, Fintype (I t)] [∀ t, DecidableEq (I t)]
  (eI : ∀ t, I t ≃ (S.outer.X false × S.outer.X true) × Fine.wordTy (YB) ((CBaseY) (Sw t)))
  (emb : ∀ t, Matrix (I t) (N.G.code t).H ℂ)




/-- The cut by the transported copy along an equality of lists of codes at pairs and two identifications agreeing
along it, on any columns. -/
theorem strandCutK_congr (A : Detectors.Alpha.AWords (LObjY)) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U)
    {ps ps' : List (N.τ × PositionPair S.outer Y.O)} (h : ps = ps') {Wt : Type}
    [Fintype Wt] [DecidableEq Wt]
    (e : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps)) ≃ Wt)
    (e' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps')) ≃ Wt)
    (he : ∀ y y', HEq y y' → e y = e' y') {Col : Type} [Fintype Col]
    (Vm : Matrix ((Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) A)) Col ℂ)
    (Rh : Matrix (Fine.wordTy (YB) ((CBaseY) A) × (Fin Y.O.k × Wt)) Col ℂ)
    (Hc : besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι) Wt *
        (copyTransport Y (κ (copyCellWord Y Sw ps'))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw ps') eZ e')
          (copyColsAt Y Z (copyCellWord Y Sw ps') eZ e') * Vm = Rh) :
    besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι) Wt *
        (copyTransport Y (κ (copyCellWord Y Sw ps))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw ps) eZ e)
          (copyColsAt Y Z (copyCellWord Y Sw ps) eZ e) * Vm = Rh := by
  cases h
  have e2 : e = e' := Equiv.ext fun y => he y y HEq.rfl
  cases e2
  exact Hc

/-- The cut by the transported copy along an equality of lists of codes at pairs and two identifications agreeing
along it, on any columns. -/
theorem cutK_congr (x : Bool) {ps ps' : List (N.τ × PositionPair S.outer Y.O)} (h : ps = ps') {Wt : Type}
    [Fintype Wt] [DecidableEq Wt]
    (e : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps)) ≃ Wt)
    (e' : Fine.wordTy (YB) (copyBase Y (copyCellWord Y Sw ps')) ≃ Wt)
    (he : ∀ y y', HEq y y' → e y = e' y') {Col : Type} [Fintype Col]
    (Vm : Matrix ((Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) Col ℂ)
    (Rh : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × (Fin Y.O.k × Wt)) Col ℂ)
    (Hc : besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι) Wt *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw ps'))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw ps') (liftBaseEquiv Y x) e')
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw ps') (liftBaseEquiv Y x) e') * Vm = Rh) :
    besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι) Wt *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw ps))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw ps) (liftBaseEquiv Y x) e)
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw ps) (liftBaseEquiv Y x) e) * Vm = Rh :=
  strandCutK_congr Y N Sw (cellLiftLetter Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassFAdj Y x) h e e'
    he Vm Rh Hc

/-- The presented passage of the new codes is the list passage at the new codes, read through the numbering of the
pairs by the places. -/
theorem strandPresentedPass_eq_list (A : Detectors.Alpha.AWords (LObjY))
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) :
    FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
        (Fine.wordCar (PcY) ((CBaseY) A)) Q =
      (strandListPresentedPass Y N Sw eI A Q (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
        ((Equiv.refl _).prodCongr ((newPlacesPairs Y N).prodCongr (Equiv.refl _)))
        (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) := by
  ext ⟨z, ⟨a, f⟩, w⟩ ⟨⟨⟨b, g⟩, w'⟩, z'⟩
  rfl

/-- The presented passage of the new codes is the list passage at the new codes, read through the numbering of the
pairs by the places. -/
theorem presentedPass_eq_list (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) :
    FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
        (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q =
      (listPresentedPass Y N Sw eI x Q (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
        ((Equiv.refl _).prodCongr ((newPlacesPairs Y N).prodCongr (Equiv.refl _)))
        (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) :=
  strandPresentedPass_eq_list Y N Sw eI (cellLiftLetter Y x) Q

/-- The merge at the new points beside the cell word is the merge at the places of the new codes, read through the
numbering of the pairs by the places. -/
theorem mergeBeside_eq_list (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ (1 : Matrix (Fine.wordTy (YB)
        (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB)
        (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ) =
      (mergeCoordOn S.outer Y.O (FrameChain.newSorts S.outer N.G N.mixed Cd).length
          (fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i)) ⊗ₖ (1 : Matrix (Fine.wordTy (YB)
          (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB)
          (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ)).submatrix
        ((newPlacesPairs Y N).prodCongr (Equiv.refl _)) id := by
  ext ⟨⟨a, f⟩, w⟩ ⟨b, w'⟩
  simp only [kroneckerMap_apply, Matrix.submatrix_apply]
  rw [mergeCoord_apply_places]
  rfl


set_option hygiene false in
local notation "NSY" => FrameChain.newSorts S.outer N.G N.mixed Cd

set_option hygiene false in
local notation "CSY" => fun i => c (FrameChain.newPlaces S.outer N.G N.mixed Cd i)

open scoped Notation.ONEX

set_option hygiene false in
local notation "ONEW" => (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
  (fun t => (CBaseY) (Sw t)))) (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
  (fun t => (CBaseY) (Sw t)))) ℂ)

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

/-- **The columns of the cut at `c` are the list columns at the new codes**: the merge at `c` after the realized
projection of the lift on the coordinates of the codes is the identity of the lift passed back through the cell word
after the copy at the places. -/
theorem strandCut_eq_list {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    strandMergeAdjBeside Y N Sw A c * strandCutCols Y N Sw eI emb e =
      strandListOldConj Y N Sw e (NSY) * (listCopyJ Y N Sw eI emb (NSY) (CSY) ⊗ₖ ONEA) := by
  have hm := mergeBeside_eq_list Y N Sw c
  have hP := strandPresentProj_eq_list (Cd := Cd) Y N Sw e
  have hL := cellCodesIncl_eq_list (Cd := Cd) Y N Sw eI emb
  have h1 : strandMergeAdjBeside Y N Sw A c =
      ((mergeCoordOn S.outer Y.O (NSY).length (CSY) ⊗ₖ ONEW)ᴴ ⊗ₖ ONEA).submatrix id
        (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) := by
    rw [strandMergeAdjBeside, hm]
    ext ⟨⟨a, w⟩, z⟩ ⟨⟨⟨b, f⟩, w'⟩, z'⟩
    rfl
  have h2 : cellCodesIncl Y N Sw eI emb ⊗ₖ ONEA =
      (listCodesIncl Y N Sw eI emb (NSY) ⊗ₖ ONEA).submatrix
        (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) id := by
    rw [hL]
    ext ⟨⟨⟨a, f⟩, w⟩, z⟩ ⟨⟨b, g⟩, z'⟩
    rfl
  have h3 := strandListMerge_presentProj Y N Sw e (NSY) (CSY)
  rw [strandCutCols, h1, hP, h2]
  refine (reix_three _ _ _ _).trans ?_
  rw [← Matrix.mul_assoc, h3, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]

/-- **The columns of the cut at `c` are the list columns at the new codes**: the merge at `c` after the realized
projection of the lift on the coordinates of the codes is the identity of the lift passed back through the cell word
after the copy at the places. -/
theorem cellCut_eq_list (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O) :
    cellMergeAdjBeside Y N Sw x c * cellCutCols Y N Sw eI emb x =
      listOldConj Y N Sw x (NSY) * (listCopyJ Y N Sw eI emb (NSY) (CSY) ⊗ₖ ONEX) :=
  strandCut_eq_list Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) c

/-- **The left side of the cut at `c` is the list left side at the new codes.** -/
theorem strandCutL_eq_list {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ) :
    (ONEA ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ ONEW)ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) A)) Q * strandCutCols Y N Sw eI emb e =
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O (NSY).length (CSY) ⊗ₖ ONEW)ᴴ) *
        strandListPresentedPass Y N Sw eI A Q (NSY) *
        (strandListPresentProj Y N Sw e (NSY) * (listCodesIncl Y N Sw eI emb (NSY) ⊗ₖ ONEA)) := by
  have hm := mergeBeside_eq_list Y N Sw c
  have hP := strandPresentProj_eq_list (Cd := Cd) Y N Sw e
  have hL := cellCodesIncl_eq_list (Cd := Cd) Y N Sw eI emb
  have hQ := strandPresentedPass_eq_list (Cd := Cd) Y N Sw eI A Q
  have h1 : ONEA ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ ONEW)ᴴ =
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O (NSY).length (CSY) ⊗ₖ ONEW)ᴴ).submatrix id
        ((Equiv.refl _).prodCongr ((newPlacesPairs Y N).prodCongr (Equiv.refl _))) := by
    rw [hm]
    ext ⟨z, a, w⟩ ⟨z', ⟨b, f⟩, w'⟩
    rfl
  have h2 : cellCodesIncl Y N Sw eI emb ⊗ₖ ONEA =
      (listCodesIncl Y N Sw eI emb (NSY) ⊗ₖ ONEA).submatrix
        (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) id := by
    rw [hL]
    ext ⟨⟨⟨a, f⟩, w⟩, z⟩ ⟨⟨b, g⟩, z'⟩
    rfl
  rw [strandCutCols, h1, hQ, hP, h2]
  exact reix_four _ _ _ _ _ _

/-- **The left side of the cut at `c` is the list left side at the new codes.** -/
theorem cellCutL_eq_list (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ) :
    (ONEX ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ ONEW)ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q * cellCutCols Y N Sw eI emb x =
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O (NSY).length (CSY) ⊗ₖ ONEW)ᴴ) *
        listPresentedPass Y N Sw eI x Q (NSY) *
        (listPresentProj Y N Sw x (NSY) * (listCodesIncl Y N Sw eI emb (NSY) ⊗ₖ ONEX)) :=
  strandCutL_eq_list Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) c Q

/-- **The cut at `c` from the list form** (Section 15): the premise `hCut` of
`cellCopy_presentE_of_cut` follows from the cut of every list of codes `ts` at every list of pairs `cs`: the merge
at `cs` after the presented passage of the lift through the old frame and the codes, on the realized projection of
the lift read on the codes, is the passage of the old frame beside the cell word after the transported copy, on the
identity of the lift passed back through the cell word after the copy at `cs`. -/
theorem strandCopy_hCut_of_list {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) (κ : ∀ U, U ⊗ Z ⟶ Z ⊗ U)
    (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (HLc : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          strandListPresentedPass Y N Sw eI A Q ts *
          (strandListPresentProj Y N Sw e ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEA)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N ts cs)) eZ
              (pairsEquiv Y N Sw ts cs)) *
          (strandListOldConj Y N Sw e ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEA))) :
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY)
        A)) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) A)) Q *
        strandCutCols Y N Sw eI emb e) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c)) *
        (strandMergeAdjBeside Y N Sw A c * strandCutCols Y N Sw eI emb e : Matrix _ _ ℂ) := by
  have h := HLc (NSY) (CSY)
  have hL := strandCutL_eq_list Y N Sw eI emb e c Q
  have hR := strandCut_eq_list Y N Sw eI emb e c
  have hK := strandCutK_congr Y N Sw A Z eZ κ (newPairs_eq_codesAtPairs Y N c) _ _ (cellCopyEquiv_eq_pairsEquiv Y N Sw c) _ _ h.symm
  have hV := congrArg (fun V =>
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
      (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (κ (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y Z (copyCellWord Y Sw (newPairs Y N c)) eZ
            (cellCopyEquiv Y N Sw c)) * V) hR.symm
  exact hL.trans (hK.symm.trans hV)

/-- **The cut at `c` from the list form** (Section 15): the premise `hCut` of
`cellCopy_presentE_of_cut` follows from the cut of every list of codes `ts` at every list of pairs `cs`: the merge
at `cs` after the presented passage of the lift through the old frame and the codes, on the realized projection of
the lift read on the codes, is the passage of the old frame beside the cell word after the transported copy, on the
identity of the lift passed back through the cell word after the copy at `cs`. -/
theorem cellCopy_hCut_of_list (x : Bool) (c : (Σ t, Cd.X (Sum.inr t)) → PositionPair S.outer Y.O)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (HLc : ∀ (ts : List N.τ) (cs : Fin ts.length → PositionPair S.outer Y.O),
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O ts.length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ))ᴴ) *
          listPresentedPass Y N Sw eI x Q ts *
          (listPresentProj Y N Sw x ts * (listCodesIncl Y N Sw eI emb ts ⊗ₖ ONEX)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) *
          (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N ts cs)))).submatrix
            (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs))
            (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N ts cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw ts cs)) *
          (listOldConj Y N Sw x ts * (listCopyJ Y N Sw eI emb ts cs ⊗ₖ ONEX))) :
    (((1 : Matrix (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) (Fine.wordTy (YB) ((CBaseY)
        (cellLiftLetter Y x))) ℂ) ⊗ₖ (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum c ⊗ₖ
          (1 : Matrix (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t))))
            (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) ℂ))ᴴ) *
        FrameChain.presentedPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) eI
          (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Q *
        cellCutCols Y N Sw eI emb x) =
      besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
        (Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) *
        (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (newPairs Y N c)))).submatrix
          (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c))
          (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (newPairs Y N c)) (liftBaseEquiv Y x)
            (cellCopyEquiv Y N Sw c)) *
        (cellMergeAdjBeside Y N Sw x c * cellCutCols Y N Sw eI emb x : Matrix _ _ ℂ) :=
  strandCopy_hCut_of_list Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (copyLiftLetter Y x) (liftBaseEquiv Y x)
    (copyStrandPassFAdj Y x) c Q HLc

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
