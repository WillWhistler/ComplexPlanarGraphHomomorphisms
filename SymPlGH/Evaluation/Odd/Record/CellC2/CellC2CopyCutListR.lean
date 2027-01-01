module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutList
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyOff
public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutNil
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The projection of the lift read on a list of codes

The coordinates `Λ_ts` of the codes beside the old frame, the passage `Π′_ts` of the frame through the cell word of
`ts`, the realized projection `P_R,ts` of the lift beside that word, and the projection `P′_ts = (Λ_tsᴴ ⊗ 1) P_R,ts
(Λ_ts ⊗ 1)` read on the codes. Each agrees at the new points with its list version through the numbering of the pairs
by the places, and at the empty list with the projection beside the empty word; this gives the
projection law at `presentOld` with
the list projection and the cut naturality at the empty list.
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

section NilProjAlgebra

variable {T Z Xc : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Unique Z] [Fintype Xc]
  [DecidableEq Xc]

end NilProjAlgebra

section ReindexAlgebra

variable {K K' W Xc G : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] [Fintype W] [DecidableEq W]
  [Fintype Xc] [DecidableEq Xc] [Fintype G] [DecidableEq G]

/-- **A conjugation by a passage beside a map, along a bijection of the frame**: if `Π′` and `M′` are `Π` and `M`
read through `e`, the conjugate `Π′ᴴ (1 ⊗ M′) Π′` is the conjugate `Πᴴ (1 ⊗ M) Π` read through `e`. -/
theorem conj_reindex (e : K' ≃ K) (Wc : Matrix (W × K) (K × W) ℂ) (Wc' : Matrix (W × K') (K' × W) ℂ)
    (hW : ∀ p q, Wc' p q = Wc (p.1, e p.2) (e q.1, q.2)) (MM : Matrix (K × Xc) (K × Xc) ℂ)
    (MM' : Matrix (K' × Xc) (K' × Xc) ℂ) (hM : ∀ p q, MM' p q = MM (e p.1, p.2) (e q.1, q.2)) :
    ((Wc' ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ *
        ((1 : Matrix W W ℂ) ⊗ₖ MM') * (Wc' ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id =
      (((Wc ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ *
        ((1 : Matrix W W ℂ) ⊗ₖ MM) * (Wc ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id).submatrix
        ((e.prodCongr (Equiv.refl W)).prodCongr (Equiv.refl Xc))
        ((e.prodCongr (Equiv.refl W)).prodCongr (Equiv.refl Xc)) := by
  have hA : (Wc' ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc W K' Xc).symm id =
      ((Wc ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc W K Xc).symm id).submatrix
        ((Equiv.refl W).prodCongr (e.prodCongr (Equiv.refl Xc)))
        ((e.prodCongr (Equiv.refl W)).prodCongr (Equiv.refl Xc)) := by
    ext ⟨w, k, z⟩ ⟨⟨k', w'⟩, z'⟩
    simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_symm_apply, id, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map, hW]
  have hB : ((1 : Matrix W W ℂ) ⊗ₖ MM') = ((1 : Matrix W W ℂ) ⊗ₖ MM).submatrix
      ((Equiv.refl W).prodCongr (e.prodCongr (Equiv.refl Xc)))
      ((Equiv.refl W).prodCongr (e.prodCongr (Equiv.refl Xc))) := by
    ext ⟨w, k, z⟩ ⟨w', k', z'⟩
    simp only [Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, hM]
  rw [hA, hB, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

end ReindexAlgebra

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

/-- **The coordinates of the codes `ts` beside the old frame** (`Λ_ts`): the regrouped isometries of the codes. -/
abbrev listCodesIncl (ts : List N.τ) :
    Matrix ((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) (Fin Y.O.k × N.G.word ts) ℂ :=
  ((1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ
    (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ts * FrameChain.listEmb emb ts)).submatrix
    (Equiv.prodAssoc _ _ _) id

/-- **The passage of the old frame with the pairs of `ts` through the cell word of `ts`** (`Π′_ts`). -/
abbrev listCellPass (ts : List N.τ) :
    Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts) ×
        (Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)))
      ((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ :=
  successiveCablePassage
    (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) Y.O.sort Y.O.res.ι)
    (slotPairsPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ts.length)

/-- **The realized cut of a strand beside the cell word of `ts`** (`P_R,ts`): the merged copies of the
transported cut `e`, passed back through the cell word. -/
abbrev strandListPresentProj {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ts : List N.τ) :
    Matrix (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) A))
      (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((listCellPass Y N Sw ts ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id)ᴴ *
    ((1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts))
        (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ℂ) ⊗ₖ
      mergedMap (mergeCoordOn S.outer Y.O ts.length) ((CTY) e)) *
    (listCellPass Y N Sw ts ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A)) ℂ)).submatrix (Equiv.prodAssoc _ _ _).symm id

/-- **The cut of a strand read on the codes `ts`** (`P′_ts = (Λ_tsᴴ ⊗ 1) P_R,ts (Λ_ts ⊗ 1)`). -/
abbrev strandListOldProjR {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (ts : List N.τ) :
    Matrix ((Fin Y.O.k × N.G.word ts) × Fine.wordTy (YB) ((CBaseY) A))
      ((Fin Y.O.k × N.G.word ts) × Fine.wordTy (YB) ((CBaseY) A)) ℂ :=
  ((listCodesIncl Y N Sw eI emb ts)ᴴ ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A)) ℂ)) * strandListPresentProj Y N Sw e ts *
    (listCodesIncl Y N Sw eI emb ts ⊗ₖ (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A))
      (Fine.wordTy (YB) ((CBaseY) A)) ℂ))

/-- **The realized projection of the lift beside the cell word of `ts`** (`P_R,ts`): the merged copies of the
transported identity of the lift, passed back through the cell word. -/
abbrev listPresentProj (x : Bool) (ts : List N.τ) :
    Matrix (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (((Fin Y.O.k × (Fin ts.length → S.outer.X false × S.outer.X true)) ×
        Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ts)) ×
        Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListPresentProj Y N Sw (𝟙 (cellLiftLetter Y x)) ts

/-- **The projection of the lift read on the codes `ts`** (`P′_ts = (Λ_tsᴴ ⊗ 1) P_R,ts (Λ_ts ⊗ 1)`). -/
abbrev listOldProjR (x : Bool) (ts : List N.τ) :
    Matrix ((Fin Y.O.k × N.G.word ts) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((Fin Y.O.k × N.G.word ts) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ :=
  strandListOldProjR Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) ts

/-- The coordinates of no codes are those of the old frame. -/
theorem listCodesIncl_nil_apply (p : (Fin Y.O.k × (Fin ([] : List N.τ).length → S.outer.X false × S.outer.X true)) ×
      Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ([] : List N.τ)))
    (q : Fin Y.O.k × N.G.word ([] : List N.τ)) :
    listCodesIncl Y N Sw eI emb ([] : List N.τ) p q = if p.1.1 = q.1 then 1 else 0 := by
  have hc : Fintype.card (wordOf I ([] : List N.τ)) = 1 := Fintype.card_unit
  simp only [listCodesIncl, Matrix.submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, id, regroupMat,
    FrameChain.listEmb, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, hc,
    one_smul, Matrix.one_apply]

/-- The passage of the old frame through the empty cell word is the identity. -/
theorem listCellPass_nil_apply (p : Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ([] : List N.τ)) ×
      (Fin Y.O.k × (Fin ([] : List N.τ).length → S.outer.X false × S.outer.X true)))
    (q : (Fin Y.O.k × (Fin ([] : List N.τ).length → S.outer.X false × S.outer.X true)) ×
      Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) ([] : List N.τ))) :
    listCellPass Y N Sw ([] : List N.τ) p q = if p.2.1 = q.1.1 then 1 else 0 := by
  obtain ⟨⟨⟩, v, f⟩ := p
  obtain ⟨⟨x, g⟩, ⟨⟩⟩ := q
  have h := compPass_unitC_apply Y.O.res v x
  show ∑ w : Unit, S.outer.compPass (CodeFamily.Carrier.unitC S.outer) Y.O.sort Y.O.res.ι ((), v) (x, w) *
    slotPairsPass (CodeFamily.Carrier.unitC S.outer) 0 (w, f) (g, ()) = _
  rw [Fintype.sum_unique]
  show S.outer.compPass (CodeFamily.Carrier.unitC S.outer) Y.O.sort Y.O.res.ι ((), v) (x, ()) *
    (if () = () then (1 : ℂ) else 0) = _
  rw [h]
  simp

set_option linter.unusedSimpArgs false in
/-- The merged copies at no pairs of a map are the map. -/
theorem mergedMap_zero_apply {Zc : Type} [Fintype Zc] [DecidableEq Zc] (f : Matrix (Fin Y.O.k × Zc) (Fin Y.O.k × Zc) ℂ)
    (p q : (Fin Y.O.k × (Fin 0 → S.outer.X false × S.outer.X true)) × Zc) :
    mergedMap (mergeCoordOn S.outer Y.O 0) f p q = f (p.1.1, p.2) (q.1.1, q.2) := by
  obtain ⟨⟨a, u⟩, z⟩ := p
  obtain ⟨⟨b, v⟩, z'⟩ := q
  simp only [mergedMap, Matrix.sum_apply, Fintype.sum_unique, Matrix.mul_apply, kroneckerMap_apply,
    conjTranspose_apply, Fintype.sum_prod_type, mergeCoordOn_zero_apply, Matrix.one_apply]
  simp [apply_ite (starRingEnd ℂ), Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite, eq_comm, ite_and]

/-- The numbering of the pairs of the new points by the places of the new codes. -/
abbrev newPlacesPairs : Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true) ≃
    Fin Y.O.k × (Fin (FrameChain.newSorts S.outer N.G N.mixed Cd).length → S.outer.X false × S.outer.X true) :=
  (Equiv.refl (Fin Y.O.k)).prodCongr ((FrameChain.newPlaces S.outer N.G N.mixed Cd).symm.arrowCongr (Equiv.refl _))

/-- **The passage of the cell word of the new points is the list passage at the new codes**, read through the
numbering of the pairs by the places. -/
theorem cellWordPass_eq_list (p : Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd
      (fun t => (CBaseY) (Sw t))) × (Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)))
    (q : (Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) ×
      Fine.wordTy (YB) (FrameChain.newCellWord S.outer N.G N.mixed Cd (fun t => (CBaseY) (Sw t)))) :
    FrameChain.cellWordPass S.outer N.G N.mixed Cd Y.O (PcY) (fun t => (CBaseY) (Sw t)) p q =
      listCellPass Y N Sw (FrameChain.newSorts S.outer N.G N.mixed Cd) (p.1, newPlacesPairs Y N p.2)
        (newPlacesPairs Y N q.1, q.2) := by
  obtain ⟨w, a, f⟩ := p
  obtain ⟨⟨b, g⟩, w'⟩ := q
  have h := slotPairsPass_cast (Fine.wordCar (PcY) (FrameChain.newCellWord S.outer N.G N.mixed Cd
    (fun t => (CBaseY) (Sw t)))) (List.length_ofFn (f := fun i => (FrameChain.newPoint S.outer N.G N.mixed Cd i).1))
  simp only [FrameChain.cellWordPass, listCellPass, Matrix.submatrix_apply, successiveCablePassage, passageBlock,
    Matrix.mul_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
  refine Finset.sum_congr rfl fun y _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact (h y _ _ w').symm

/-- **The merged copies at the new points are the merged copies at the places of the new codes**, read through the
numbering of the pairs by the places. -/
theorem mergedMap_mergeCoord_places {Zc : Type} [Fintype Zc] [DecidableEq Zc]
    (f : Matrix (Fin Y.O.k × Zc) (Fin Y.O.k × Zc) ℂ)
    (p q : (Fin Y.O.k × ((Σ t, Cd.X (Sum.inr t)) → S.outer.X false × S.outer.X true)) × Zc) :
    mergedMap (mergeCoord S.outer Y.O (Σ t, Cd.X (Sum.inr t)) (Cd).newEnum) f p q =
      mergedMap (mergeCoordOn S.outer Y.O (FrameChain.newSorts S.outer N.G N.mixed Cd).length) f
        (newPlacesPairs Y N p.1, p.2) (newPlacesPairs Y N q.1, q.2) := by
  unfold mergedMap
  rw [Matrix.sum_apply, Matrix.sum_apply, ← Equiv.sum_comp
    ((FrameChain.newPlaces S.outer N.G N.mixed Cd).symm.arrowCongr (Equiv.refl (PositionPair S.outer Y.O)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨⟨a, u⟩, z⟩ := p
  obtain ⟨⟨b, v⟩, z'⟩ := q
  simp only [Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, Fintype.sum_prod_type,
    mergeCoord_apply_places Y N c, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map]
  rfl

/-- **The cut of a strand beside the cell word of the new points is the list projection at the new codes**,
read through the numbering of the pairs by the places. -/
theorem strandPresentProj_eq_list {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) :
    strandPresentProj Y N Sw e = (strandListPresentProj Y N Sw e (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
      (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
      (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) :=
  conj_reindex (newPlacesPairs Y N) _ _ (fun p q => cellWordPass_eq_list Y N Sw p q) _ _
    (fun p q => mergedMap_mergeCoord_places Y N _ p q)

/-- **The projection of the lift beside the cell word of the new points is the list projection at the new codes**,
read through the numbering of the pairs by the places. -/
theorem cellPresentProj_eq_list (x : Bool) :
    cellPresentProj Y N Sw x = (listPresentProj Y N Sw x (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
      (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
      (((newPlacesPairs Y N).prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)) :=
  strandPresentProj_eq_list Y N Sw (𝟙 (cellLiftLetter Y x))

/-- The coordinates of the codes beside the old frame are the list coordinates at the new codes, read through the
numbering of the pairs by the places. -/
theorem cellCodesIncl_eq_list :
    cellCodesIncl Y N Sw eI emb = (listCodesIncl Y N Sw eI emb (FrameChain.newSorts S.outer N.G N.mixed Cd)).submatrix
      ((newPlacesPairs Y N).prodCongr (Equiv.refl _)) id := by
  ext ⟨⟨a, f⟩, w⟩ ⟨b, g⟩
  rfl

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
