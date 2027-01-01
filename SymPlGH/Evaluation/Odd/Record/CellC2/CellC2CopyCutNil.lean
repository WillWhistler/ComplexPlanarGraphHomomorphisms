module

public import SymPlGH.Evaluation.Odd.Record.CellC2.CellC2CopyCutList
public import SymPlGH.Evaluation.Odd.Record.CellCopy.CellCopyStrandNil
public import SymPlGH.Evaluation.Odd.Structure.OuterMergeZero
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The cut at the empty list of codes

The base case of the cut naturality of the copy (Lemma 15.17): the copy of no codes is the
identity of the old coordinates, its copy word is the empty word, and the transported adjoint passage of the lift
through the empty word is the transported identity of the lift read through the coordinates of the unit.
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


section NilAlgebra

variable {Xc T : Type} [Fintype Xc] [DecidableEq Xc] [Fintype T] [DecidableEq T]

/-- The copy of no codes is the identity of the old coordinates, as matrix algebra. -/
theorem copyJ_nil_algebra {Z : Type} [Fintype Z] [DecidableEq Z] [Unique Z]
    (m : Matrix (T × Z) T ℂ) (hm : ∀ a f b, m (a, f) b = if a = b then 1 else 0)
    (R : Matrix (Z × Unit) Unit ℂ) (hR : ∀ f u v, R (f, u) v = 1) :
    (m ⊗ₖ (1 : Matrix Unit Unit ℂ))ᴴ * ((1 : Matrix T T ℂ) ⊗ₖ R).submatrix (Equiv.prodAssoc _ _ _) id =
      Matrix.of fun p q => if p.1 = q.1 then 1 else 0 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, kroneckerMap_apply, Matrix.submatrix_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Fintype.sum_unique, Fintype.univ_unit, Finset.sum_singleton, hm, hR,
    Matrix.one_apply_eq, Equiv.prodAssoc_apply, id, Matrix.one_apply, mul_one]
  simp [eq_comm]

end NilAlgebra

/-- The transported identity of the lift is self-adjoint. -/
theorem cellTransport_id_liftLetter_conj (x : Bool) :
    ((CTY) (𝟙 (cellLiftLetter Y x)))ᴴ = (CTY) (𝟙 (cellLiftLetter Y x)) := by
  have e := cellTransport_adjoint Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
    (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
    (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
    (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
    Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw (𝟙 (cellLiftLetter Y x))
  rw [(Detectors.Alpha.AWords.dagger _ _).adjoint_id] at e
  exact e.symm


/-- The transported adjoint passage of the strand through the empty word, with the transported identity of the lift
in the category of the copy words. -/
theorem copyTransport_strandAdj_nil_id (x : Bool) :
    copyTransport Y (copyStrandPassFAdj Y x (𝟙_ (Detectors.Alpha.AWords (FObjY)))) =
      ((copyTransport Y (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))).submatrix id
        ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y (copyLiftLetter Y x))).symm)ᴴ := by
  have e := copyTransport_congr_hom Y
    (f := (ρ_ (copyLiftLetter Y x)).hom ≫ @CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))
    (g := (ρ_ (copyLiftLetter Y x)).hom) (Category.comp_id _)
  have d := copyTransport_rightUnitor_hom_comp Y (copyLiftLetter Y x) (copyLiftLetter Y x)
    (@CategoryStruct.id (CopyWords Y) _ (copyLiftLetter Y x))
  have a := copyTransport_strandPass_nil_unitors Y x
  have b := copyTransport_rightUnitor_leftInv Y x
  have s := copyTransport_strandAdj Y x (𝟙_ (Detectors.Alpha.AWords (FObjY)))
  exact s.trans (congrArg conjTranspose (a.trans (b.trans (e.symm.trans d))))

/-- The entries of the adjoint of a matrix on the coordinates of the lift read through the coordinates of the lift
beside the empty word, when the matrix read on the cell is a self-adjoint `Q`. -/
theorem unit_entry_of_conj (x : Bool) {Wt : Type} [Fintype Wt] [DecidableEq Wt]
    (eU : Fine.wordTy (YB) (copyBase Y (𝟙_ (Detectors.Alpha.AWords (FObjY)))) ≃ Wt)
    (M : Matrix (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x)))
      (Fin Y.O.k × Fine.wordTy (YB) (copyBase Y (copyLiftLetter Y x))) ℂ)
    (Q : Matrix (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      (Fin Y.O.k × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ℂ)
    (h1 : M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm)
      ((Equiv.refl (Fin Y.O.k)).prodCongr (liftBaseEquiv Y x).symm) = Q) (h2 : Qᴴ = Q)
    (r : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × Wt))
    (c : (Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) :
    ((M.submatrix id ((Equiv.refl (Fin Y.O.k)).prodCongr (copyUnitCoords Y (copyLiftLetter Y x))).symm)ᴴ).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) (𝟙_ (Detectors.Alpha.AWords (FObjY))) (liftBaseEquiv Y x) eU)
        (copyColsAt Y (copyLiftLetter Y x) (𝟙_ (Detectors.Alpha.AWords (FObjY))) (liftBaseEquiv Y x) eU) r c =
      Q (r.1, r.2.1) (c.1.1, c.2) := by
  subst h1
  exact congrFun (congrFun h2 (r.1, r.2.1)) (c.1.1, c.2)

/-- **The transported adjoint passage of the lift through a word equal to the empty word**, entrywise: the
transported identity of the lift on the coordinates of the cell. -/
theorem copyTransport_strandAdj_unit_apply (x : Bool) (U : Detectors.Alpha.AWords (FObjY))
    (hU : U = 𝟙_ (Detectors.Alpha.AWords (FObjY))) {Wt : Type} [Fintype Wt] [DecidableEq Wt]
    (eU : Fine.wordTy (YB) (copyBase Y U) ≃ Wt)
    (r : Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)) × Wt))
    (c : (Fin Y.O.k × Wt) × Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) :
    (copyTransport Y (copyStrandPassFAdj Y x U)).submatrix
        (copyRowsAt Y (copyLiftLetter Y x) U (liftBaseEquiv Y x) eU)
        (copyColsAt Y (copyLiftLetter Y x) U (liftBaseEquiv Y x) eU) r c =
      (CTY) (𝟙 (cellLiftLetter Y x)) (r.1, r.2.1) (c.1.1, c.2) := by
  subst hU
  have b := congrArg (fun A => A.submatrix
    (copyRowsAt Y (copyLiftLetter Y x) (𝟙_ (Detectors.Alpha.AWords (FObjY))) (liftBaseEquiv Y x) eU)
    (copyColsAt Y (copyLiftLetter Y x) (𝟙_ (Detectors.Alpha.AWords (FObjY))) (liftBaseEquiv Y x) eU) r c)
    (copyTransport_strandAdj_nil_id Y x)
  have u := unit_entry_of_conj Y x eU _ _ (copyTransport_id_liftLetter Y x) (cellTransport_id_liftLetter_conj Y x) r c
  exact b.trans u

/-- **The copy of the empty list of codes** is the identity of the old coordinates. -/
theorem listCopyJ_nil (cs : Fin ([] : List N.τ).length → PositionPair S.outer Y.O) :
    listCopyJ Y N Sw eI emb ([] : List N.τ) cs = Matrix.of fun p q => if p.1 = q.1 then 1 else 0 := by
  have hc : Fintype.card (wordOf I ([] : List N.τ)) = 1 := Fintype.card_unit
  have hR : ∀ f u v, (regroupMat (PcY) I (fun t => (CBaseY) (Sw t)) eI ([] : List N.τ) *
      FrameChain.listEmb emb ([] : List N.τ)) (f, u) v = 1 := by
    intro f u v
    simp only [regroupMat, FrameChain.listEmb, Matrix.mul_apply, Matrix.of_apply, mul_one, Finset.sum_const,
      Finset.card_univ, hc, one_smul]
  exact copyJ_nil_algebra _ (fun a f b => mergeCoordOn_zero_apply S.outer Y.O cs a f b) _ hR


end Frame

end RNatCell

end SymPlGH.Evaluation.Odd.Record
