module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutCellUse
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cell-level cut at the empty list of codes

The base case of the cell-level cut of the copy (Lemma 15.17): with no codes the opened and
presented passages reduce to the passage of the old frame, the realized projection beside the empty cell word is the
projection itself, and the cut holds as an identity of matrices.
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


section CellNilAlgebra

variable {T Z Xc : Type} [Fintype T] [DecidableEq T] [Fintype Z] [DecidableEq Z] [Unique Z] [Fintype Xc]
  [DecidableEq Xc]

set_option linter.unusedSimpArgs false in
/-- The opened passage through no codes, regrouped, is the passage through no cable. -/
theorem nilOpened_apply (R : Matrix (Z × Unit) Unit ℂ) (hR : ∀ p q, R p q = 1)
    (p : Xc × (Z × Unit)) (q : (Z × Unit) × Xc) :
    (((1 : Matrix Xc Xc ℂ) ⊗ₖ R) * Codes.unitPass (Y := Xc) * (R ⊗ₖ (1 : Matrix Xc Xc ℂ))ᴴ) p q =
      if p.1 = q.2 then 1 else 0 := by
  obtain ⟨z, f, u⟩ := p
  obtain ⟨⟨g, v⟩, z'⟩ := q
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, hR, Codes.unitPass,
    Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite, apply_ite (starRingEnd ℂ)]
  split_ifs <;> simp

set_option linter.unusedSimpArgs false in
/-- The presented passage through no codes is the passage of the old frame. -/
theorem nilPresented_apply (Pi : Matrix (Xc × T) (T × Xc) ℂ) (X : Matrix (Xc × (Z × Unit)) ((Z × Unit) × Xc) ℂ)
    (hX : ∀ p q, X p q = if p.1 = q.2 then 1 else 0) (p : Xc × ((T × Z) × Unit)) (q : ((T × Z) × Unit) × Xc) :
    (successiveCablePassage Pi X).submatrix ((Equiv.refl Xc).prodCongr (Equiv.prodAssoc T Z Unit))
      ((Equiv.prodAssoc T Z Unit).prodCongr (Equiv.refl Xc)) p q = Pi (p.1, p.2.1.1) (q.1.1.1, q.2) := by
  obtain ⟨z, ⟨a, f⟩, u⟩ := p
  obtain ⟨⟨⟨b, g⟩, v⟩, z'⟩ := q
  simp [Matrix.submatrix_apply, successiveCablePassage, passageBlock, Matrix.mul_apply, hX,
    Finset.sum_ite_eq, Finset.sum_ite_eq']

set_option linter.unusedSimpArgs false in
/-- The realized projection beside the empty cell word, through the passage of no pairs, is the projection. -/
theorem nilPresentProj_apply (Pp : Matrix (Unit × (T × Z)) ((T × Z) × Unit) ℂ)
    (hPp : ∀ p q, Pp p q = if p.2.1 = q.1.1 then 1 else 0) (MM : Matrix ((T × Z) × Xc) ((T × Z) × Xc) ℂ)
    (Q : Matrix (T × Xc) (T × Xc) ℂ) (hM : ∀ p q, MM p q = Q (p.1.1, p.2) (q.1.1, q.2))
    (p q : ((T × Z) × Unit) × Xc) :
    (((Pp ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ Xc).symm id)ᴴ *
        ((1 : Matrix Unit Unit ℂ) ⊗ₖ MM) * (Pp ⊗ₖ (1 : Matrix Xc Xc ℂ)).submatrix (Equiv.prodAssoc _ _ Xc).symm id)
      p q = Q (p.1.1.1, p.2) (q.1.1.1, q.2) := by
  obtain ⟨⟨⟨a, f⟩, u⟩, z⟩ := p
  obtain ⟨⟨⟨b, g⟩, v⟩, z'⟩ := q
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, Matrix.submatrix_apply,
    hPp, hM, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite, apply_ite (starRingEnd ℂ),
    Equiv.prodAssoc_symm_apply]

set_option linter.unusedSimpArgs false in
/-- The projection beside the empty word passed back through it is the projection. -/
theorem nilOldConj_apply (Pc : Matrix (Unit × T) (T × Unit) ℂ) (hPc : ∀ p q, Pc p q = if p.2 = q.1 then 1 else 0)
    (Q : Matrix (T × Xc) (T × Xc) ℂ) (p q : (T × Unit) × Xc) :
    ((besideStrand Xc Pc)ᴴ * ((1 : Matrix Unit Unit ℂ) ⊗ₖ Q) * besideStrand Xc Pc) p q =
      Q (p.1.1, p.2) (q.1.1, q.2) := by
  obtain ⟨⟨a, u⟩, z⟩ := p
  obtain ⟨⟨b, v⟩, z'⟩ := q
  simp [besideStrand, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Matrix.submatrix_apply, hPc, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_mul, mul_ite,
    apply_ite (starRingEnd ℂ), Equiv.prodAssoc_symm_apply]

set_option linter.unusedSimpArgs false in
/-- **The cell-level cut at the empty list of codes, as matrix algebra.** -/
theorem cellNil_algebra (Pi : Matrix (Xc × T) (T × Xc) ℂ) (Q : Matrix (T × Xc) (T × Xc) ℂ) (hQ : Q * Q = Q)
    (m : Matrix (T × Z) T ℂ) (hm : ∀ a f b, m (a, f) b = if a = b then 1 else 0)
    (PR : Matrix (Xc × ((T × Z) × Unit)) (((T × Z) × Unit) × Xc) ℂ)
    (hPR : ∀ p q, PR p q = Pi (p.1, p.2.1.1) (q.1.1.1, q.2))
    (PP : Matrix (((T × Z) × Unit) × Xc) (((T × Z) × Unit) × Xc) ℂ)
    (hPP : ∀ p q, PP p q = Q (p.1.1.1, p.2) (q.1.1.1, q.2))
    (Λ : Matrix ((T × Z) × Unit) (T × Unit) ℂ) (hΛ : ∀ p q, Λ p q = if p.1.1 = q.1 then 1 else 0)
    (K : Matrix (T × (Xc × Unit)) ((T × Unit) × Xc) ℂ) (hK : ∀ r c, K r c = Q (r.1, r.2.1) (c.1.1, c.2))
    (OC : Matrix ((T × Unit) × Xc) ((T × Unit) × Xc) ℂ) (hOC : ∀ p q, OC p q = Q (p.1.1, p.2) (q.1.1, q.2))
    (J : Matrix (T × Unit) (T × Unit) ℂ) (hJ : ∀ p q, J p q = if p.1 = q.1 then 1 else 0) :
    ((1 : Matrix Xc Xc ℂ) ⊗ₖ (m ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ) * PR * (PP * (Λ ⊗ₖ (1 : Matrix Xc Xc ℂ))) =
      besideCable Pi Unit * K * (OC * (J ⊗ₖ (1 : Matrix Xc Xc ℂ))) := by
  ext ⟨z, a, u⟩ ⟨⟨b, v⟩, z'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply, besideCable,
    Matrix.submatrix_apply, hm, hPR, hPP, hΛ, hK, hOC, hJ, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
    ite_mul, mul_ite, apply_ite (starRingEnd ℂ), Equiv.prodAssoc_symm_apply, Finset.mul_sum, Finset.sum_mul]
  have h2 : ((Pi * Q) * Q) (z, a) (b, z') = (Pi * Q) (z, a) (b, z') := by rw [Matrix.mul_assoc, hQ]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul] at h2
  exact h2.symm

end CellNilAlgebra

section StrandNil

/-- **The transported adjoint passage of a cut strand through the empty word** is the adjoint of the transported cut
`e'` of the carried word, read through the coordinates of the unit: the passage through the empty word is the cut
between the unitors. -/
theorem strandCopyTransport_strandAdj_nil (Z : Detectors.Alpha.AWords (FObjY))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (e' : Z ⟶ Z) (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ (Detectors.Alpha.AWords (FObjY))) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv) :
    copyTransport Y (κ (𝟙_ (Detectors.Alpha.AWords (FObjY)))) =
      ((copyTransport Y e').submatrix id ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y Z)).symm)ᴴ := by
  have s := copyAdj_transport (𝟙_ (Detectors.Alpha.AWords (FObjY)))
  have a : copyTransport Y (p (𝟙_ (Detectors.Alpha.AWords (FObjY)))) =
      copyTransport Y (((ρ_ Z).hom ≫ e') ≫ (λ_ Z).inv) := by
    rw [copyPass_unit, Category.assoc]
  have b := copyTransport_comp_leftUnitor_inv Y Z (Z ⊗ 𝟙_ (Detectors.Alpha.AWords (FObjY))) ((ρ_ Z).hom ≫ e')
  have d := copyTransport_rightUnitor_hom_comp Y Z Z e'
  exact s.trans (congrArg conjTranspose (a.trans (b.trans d)))

/-- The entries of the adjoint of a matrix on the coordinates of a carried word read through the coordinates of the
word beside the empty word, when the matrix read on the cell is a self-adjoint `Q`. -/
theorem strandUnit_entry_of_conj {A : Detectors.Alpha.AWords (LObjY)} (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A)) {Wt : Type} [Fintype Wt] [DecidableEq Wt]
    (eU : Fine.wordTy (YB) (copyBase Y (𝟙_ (Detectors.Alpha.AWords (FObjY)))) ≃ Wt)
    (M : Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y Z)) (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y Z)) ℂ)
    (Q : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) A)) (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) A)) ℂ)
    (h1 : M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = Q)
    (h2 : Qᴴ = Q) (r : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) A) × Wt))
    (c : (Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) A)) :
    ((M.submatrix id ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y Z)).symm)ᴴ).submatrix
        (copyRowsAt Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))) eZ eU)
        (copyColsAt Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))) eZ eU) r c =
      Q (r.1, r.2.1) (c.1.1, c.2) := by
  have key : ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y Z)).symm
      (copyRowsAt Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))) eZ eU r) = (r.1, eZ.symm r.2.1) := by
    obtain ⟨k, a, w⟩ := r
    show (k, ((copyAppendEquiv Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))))
      ((copyAppendEquiv Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY)))).symm (eZ.symm a, eU.symm w))).1) = (k, eZ.symm a)
    rw [Equiv.apply_symm_apply]
  have h3 := congrFun (congrFun h2 (r.1, r.2.1)) (c.1.1, c.2)
  subst h1
  rw [← h3, Matrix.submatrix_apply, conjTranspose_apply, Matrix.submatrix_apply, key]
  rfl

/-- **The transported adjoint passage of a cut strand through a word equal to the empty word**, entrywise: the
transported cut of the strand on the coordinates of the cell. -/
theorem strandCopyTransport_strandAdj_unit_apply {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A)
    (hdag : ((CTY) e)ᴴ = (CTY) e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (e' : Z ⟶ Z)
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ (Detectors.Alpha.AWords (FObjY))) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (U : Detectors.Alpha.AWords (FObjY)) (hU : U = 𝟙_ (Detectors.Alpha.AWords (FObjY))) {Wt : Type} [Fintype Wt]
    [DecidableEq Wt] (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt)
    (r : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) A) × Wt))
    (c : (Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) A)) :
    (copyTransport Y (κ U)).submatrix (copyRowsAt Y Z U eZ eU) (copyColsAt Y Z U eZ eU) r c =
      (CTY) e (r.1, r.2.1) (c.1.1, c.2) := by
  subst hU
  have b := congrArg (fun M => M.submatrix
    (copyRowsAt Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))) eZ eU)
    (copyColsAt Y Z (𝟙_ (Detectors.Alpha.AWords (FObjY))) eZ eU) r c)
    (strandCopyTransport_strandAdj_nil Y Z p κ e' copyAdj_transport copyPass_unit)
  have u := strandUnit_entry_of_conj Y Z eZ eU _ _ copyCut_reads hdag r c
  exact b.trans u

end StrandNil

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





set_option hygiene false in
local notation "NILT" => ([] : List N.τ)

open scoped Notation.ONEX

set_option hygiene false in
local notation "ONEA" => (1 : Matrix (Fine.wordTy (YB) ((CBaseY) A)) (Fine.wordTy (YB) ((CBaseY) A)) ℂ)

/-- **The cell-level cut at the empty list of codes, for a cut strand** (Lemma 15.17, base case): with no codes the
presented passage is the passage of the old frame, the realized cut and its passage back through the empty word are the
transported cut of the strand, the transported copy is that cut, and the copy is the identity. -/
theorem strandCutCell_nil {A : Detectors.Alpha.AWords (LObjY)} (e : A ⟶ A) (he : e ≫ e = e)
    (hdag : ((CTY) e)ᴴ = (CTY) e) (Z : Detectors.Alpha.AWords (FObjY))
    (eZ : Fine.wordTy (YB) (copyBase Y Z) ≃ Fine.wordTy (YB) ((CBaseY) A))
    (p : ∀ U : Detectors.Alpha.AWords (FObjY), Z ⊗ U ⟶ U ⊗ Z) (κ : ∀ U : Detectors.Alpha.AWords (FObjY), U ⊗ Z ⟶ Z ⊗ U)
    (e' : Z ⟶ Z)
    (copyCut_reads : (copyTransport Y e').submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr eZ.symm) = (CTY) e)
    (copyAdj_transport : ∀ U, copyTransport Y (κ U) = (copyTransport Y (p U))ᴴ)
    (copyPass_unit : p (𝟙_ (Detectors.Alpha.AWords (FObjY))) = (ρ_ Z).hom ≫ e' ≫ (λ_ Z).inv)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) A)) × I t) (I t × (Fine.wordTy (YB) ((CBaseY) A))) ℂ)
    (cs : Fin (NILT).length → PositionPair S.outer Y.O) :
      (ONEA ⊗ₖ (mergeCoordOn S.outer Y.O (NILT).length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT)) ℂ))ᴴ) *
          strandListPresentedPass Y N Sw eI A Q NILT *
          (strandListPresentProj Y N Sw e NILT * (listCodesIncl Y N Sw eI emb NILT ⊗ₖ ONEA)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT)) *
          (copyTransport Y (κ (copyCellWord Y Sw (codesAtPairs Y N NILT cs)))).submatrix
            (copyRowsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N NILT cs)) eZ (pairsEquiv Y N Sw NILT cs))
            (copyColsAt Y Z (copyCellWord Y Sw (codesAtPairs Y N NILT cs)) eZ (pairsEquiv Y N Sw NILT cs)) *
          (strandListOldConj Y N Sw e NILT * (listCopyJ Y N Sw eI emb NILT cs ⊗ₖ ONEA)) := by
  have hK := strandCopyTransport_strandAdj_unit_apply Y e hdag Z eZ p κ e' copyCut_reads copyAdj_transport
    copyPass_unit (copyCellWord Y Sw (codesAtPairs Y N NILT cs)) rfl (pairsEquiv Y N Sw NILT cs)
  have hJ : ∀ p q, listCopyJ Y N Sw eI emb NILT cs p q = if p.1 = q.1 then 1 else 0 := fun p q => by
    rw [listCopyJ_nil]
    rfl
  have hPR := nilPresented_apply (Z := Fin 0 → S.outer.X false × S.outer.X true)
    (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) A)) Y.O.sort
    Y.O.res.ι) _ (nilOpened_apply (Z := Fin 0 → S.outer.X false × S.outer.X true)
      (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI NILT) (fun _ _ => rfl))
  have hPP := nilPresentProj_apply (Z := Fin 0 → S.outer.X false × S.outer.X true) _
    (listCellPass_nil_apply Y N Sw) _ ((CTY) e) (mergedMap_zero_apply Y _)
  have hOC := nilOldConj_apply (S.outer.compPass (Fine.wordCar (PcY) (regroupWord (fun t => (CBaseY) (Sw t))
    NILT)) Y.O.sort Y.O.res.ι) (fun p q => compPass_unitC_apply Y.O.res p.2 q.1) ((CTY) e)
  have hΛ := listCodesIncl_nil_apply Y N Sw eI emb
  have hm := mergeCoordOn_zero_apply S.outer Y.O cs
  have hQ : (CTY) e * (CTY) e = (CTY) e := by rw [← cellTransport_comp, he]
  exact cellNil_algebra (Z := Fin 0 → S.outer.X false × S.outer.X true) _ _ hQ _ hm _ hPR _ hPP _ hΛ _ hK _ hOC _ hJ

/-- **The cell-level cut at the empty list of codes** (Lemma 15.17, base case): with no codes the presented passage
is the passage of the old frame, the realized projection and its passage back through the empty word are the
transported identity of the lift, the transported copy is that identity, and the copy is the identity. -/
theorem cutCell_nil (x : Bool)
    (Q : ∀ t, Matrix ((Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) × I t)
      (I t × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))) ℂ)
    (cs : Fin (NILT).length → PositionPair S.outer Y.O) :
      (ONEX ⊗ₖ (mergeCoordOn S.outer Y.O (NILT).length cs ⊗ₖ
        (1 : Matrix (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT))
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT)) ℂ))ᴴ) *
          listPresentedPass Y N Sw eI x Q NILT *
          (listPresentProj Y N Sw x NILT * (listCodesIncl Y N Sw eI emb NILT ⊗ₖ ONEX)) =
        besideCable (S.outer.compPass (Fine.wordCar (PcY) ((CBaseY) (cellLiftLetter Y x))) Y.O.sort Y.O.res.ι)
          (Fine.wordTy (YB) (regroupWord (fun t => (CBaseY) (Sw t)) NILT)) *
          (copyTransport Y (copyStrandPassFAdj Y x (copyCellWord Y Sw (codesAtPairs Y N NILT cs)))).submatrix
            (copyRowsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N NILT cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw NILT cs))
            (copyColsAt Y (copyLiftLetter Y x) (copyCellWord Y Sw (codesAtPairs Y N NILT cs)) (liftBaseEquiv Y x)
              (pairsEquiv Y N Sw NILT cs)) *
          (listOldConj Y N Sw x NILT * (listCopyJ Y N Sw eI emb NILT cs ⊗ₖ ONEX)) := by
  have h1 : (copyTransport Y (𝟙 (copyLiftLetter Y x))).submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (liftBaseEquiv Y x).symm) ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm) =
      (CTY) (𝟙 (cellLiftLetter Y x)) := by
    kernel_exact copyTransport_id_liftLetter Y x
  have h2 : ∀ U, copyTransport Y (copyStrandPassFAdj Y x U) = (copyTransport Y (copyStrandPassF Y x U))ᴴ := by
    kernel_exact copyTransport_strandAdj Y x
  have h3 : copyStrandPassF Y x (𝟙_ (Detectors.Alpha.AWords (FObjY))) =
      (ρ_ (copyLiftLetter Y x)).hom ≫ 𝟙 (copyLiftLetter Y x) ≫ (λ_ (copyLiftLetter Y x)).inv := by
    rw [copyStrandPassF_nil_hom, Category.id_comp]
  kernel_exact strandCutCell_nil Y N Sw eI emb (𝟙 (cellLiftLetter Y x)) (Category.id_comp _)
    (cellTransport_id_liftLetter_conj Y x) (copyLiftLetter Y x) (liftBaseEquiv Y x) (copyStrandPassF Y x)
    (copyStrandPassFAdj Y x) (𝟙 (copyLiftLetter Y x)) h1 h2 h3 Q cs

end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
