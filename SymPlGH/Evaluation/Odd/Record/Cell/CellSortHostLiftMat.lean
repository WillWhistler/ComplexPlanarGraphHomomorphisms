module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortCutLift
public import SymPlGH.Evaluation.Odd.Record.Cell.CellStrandPairs
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostRealizeWire
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The transported host cable of a code with lift data after its projection, in the coordinates of the code beside
the lift (Lemma 15.17)

See Lemma 15.17.

For a code `c` of the cell with lift data `L`, in the coordinates of the word of the code beside the letter of the
vacuum lift `x` (the reindexing of the transported host cable `sortG1` used for the merged relative passage):

* `form_mul_of` (matrix algebra): an equation `M₁ P = M₂ P` read through a reindexing whose square reads `P` as `A`;
* `sortG1_lift_tr`: the transported `sortG1_lift`;
* `sortProj_tr`, `sortProjT_tr`, `cellWireAppend_cast`: the transported projection of the code on the word of its
  realization list beside the realization word of `x`;
* `sortProjT_read`: **read in the coordinates of the code beside the lift, it is the transported projection of the
  code beside the lift**, `openWhiskerRight (CTY e)`;
* `sortG1_lift_mat`: **the reindexed transported host cable after the transported projection of the code beside the
  lift is the reindexed transported passage `L.U` of the lift word after it** (`G A = H A` at the pair of the cell).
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
  SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

section Algebra

/-- **An equation after a factor, read through a reindexing**: `M₁ P = M₂ P` and `P` read through `S R` as `A` give
the equation after `A` of the reindexings `((Mᴴ)_(R, C))ᴴ_(id, S)`. -/
theorem form_mul_of {m n a b o : Type} [Fintype n] [DecidableEq n] [Fintype b] [DecidableEq b] [Fintype o]
    [DecidableEq o] (M₁ M₂ : Matrix m n ℂ) (Pm : Matrix n n ℂ) (R : b ≃ n) (C : a → m) (S : o ≃ b)
    (A : Matrix o o ℂ) (h : M₁ * Pm = M₂ * Pm) (hA : Pm.submatrix (S.trans R) (S.trans R) = A) :
    ((M₁ᴴ.submatrix R C)ᴴ.submatrix id S) * A = ((M₂ᴴ.submatrix R C)ᴴ.submatrix id S) * A := by
  have key : ∀ M : Matrix m n ℂ, ((Mᴴ.submatrix R C)ᴴ.submatrix id S) * Pm.submatrix (S.trans R) (S.trans R) =
      (M * Pm).submatrix C (S.trans R) := fun M => by
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_conjTranspose, Matrix.submatrix_submatrix]
    exact Matrix.submatrix_mul_equiv M Pm C (S.trans R) (S.trans R)
  rw [← hA, key, key, h]

/-- A reassociation of a composite of seven maps. -/
theorem reassoc_five {𝒞 : Type*} [Category 𝒞] {A B C' D' E' F' G' H' : 𝒞} (a : A ⟶ B) (b : B ⟶ C') (x : C' ⟶ D')
    (e : D' ⟶ E') (y : E' ⟶ F') (c : F' ⟶ G') (d : G' ⟶ H') :
    a ≫ (((b ≫ x) ≫ e ≫ (y ≫ c)) ≫ d) = a ≫ ((b ≫ (x ≫ e ≫ y) ≫ c) ≫ d) := by
  simp only [Category.assoc]

/-- **A map beside a spectator read through bijections of the factors** is the map read through the bijections
beside the reindexed spectator. -/
theorem openWhiskerRight_submatrix {X Z Y T Z' Y' T' : Type} [DecidableEq T] [DecidableEq T']
    (f : Matrix (X × Z) (X × Y) ℂ)
    (ez : Z' ≃ Z) (ey : Y' ≃ Y) (et : T' ≃ T) :
    (openWhiskerRight T f).submatrix (Prod.map id (Prod.map ez et)) (Prod.map id (Prod.map ey et)) =
      openWhiskerRight T' (f.submatrix (Prod.map id ez) (Prod.map id ey)) := by
  ext ⟨a, z, t⟩ ⟨a', y, t'⟩
  simp only [openWhiskerRight, Matrix.submatrix_apply, Matrix.of_apply, Prod.map_apply, id_eq, et.injective.eq_iff]

end Algebra

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY

variable {c : Y.CellSortCode} (L : Y.CellLiftData c)

open scoped Notation.TT Notation.TxW

/-- `sortG1_lift` with the projection whiskered on the words of the alphabet. -/
theorem sortG1_lift_words (x : Bool) :
    ((Y.sortProj c).hom ▷ (TxW x)) ≫ Y.sortG1 c x = ((Y.sortProj c).hom ▷ (TxW x)) ≫ (L.U (TT x)).hom :=
  sortG1_lift Y L x

set_option maxHeartbeats 800000 in
/-- **The transported projection of a code on the word of its realization list** is the transported projection of
the code, read along the identifications of the base words. -/
theorem sortProj_tr :
    (CTY) (Y.sortProj c).hom = reix
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) c.e) := by
  have e0 : (AlphY).realize (Y.sortProj c).hom.hom =
      (EDagY).adjoint ((AlphY).rincl ((RY).wire (Y.sortList c)).obj) ≫
        (((EDagY).adjoint ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) ≫ c.e.hom ≫
          ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ (AlphY).rincl ((RY).wire (Y.sortList c)).obj) := rfl
  have hl : (EDagY).adjoint ((AlphY).rincl ((RY).wire (Y.sortList c)).obj) = eqToHom (Y.sortWire_rword c).symm :=
    (congrArg (EDagY).adjoint (Y.rincl_sortWire c)).trans (Fine.adjoint_eqToHom (EDagY).toComplexDagger _)
  have hm : (EDagY).adjoint ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) =
      eqToHom (Y.sortWire_aread c).symm ≫ (EDagY).adjoint ((AlphY).rincl c.U) :=
    ((EDagY).adjoint_comp _ _).trans (congrArg (· ≫ _) (Fine.adjoint_eqToHom (EDagY).toComplexDagger _))
  have e1 := e0.trans (congrArg₂ (fun A B => A ≫ ((((EDagY).adjoint ((AlphY).rincl c.U ≫
      eqToHom (Y.sortWire_aread c))) ≫ c.e.hom ≫ ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ B))
    hl (Y.rincl_sortWire c))
  have e2 := e1.trans (congrArg (fun A => eqToHom (Y.sortWire_rword c).symm ≫ ((A ≫ c.e.hom ≫
      ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ eqToHom (Y.sortWire_rword c))) hm)
  have e3 := e2.trans (reassoc_five _ _ _ _ _ _ _)
  exact (congrArg (cellTransportE Y) e3).trans (cellTransportE_eqToHom_conj Y _ _ _ _ _)

/-- The coordinates of the code beside the lift, read in the base word of the realization lists, are the casts of
the coordinates of the factors. -/
theorem wireAppend_cast_equiv {T T' Lw Lw' : List Bool} (e₁ : T = T') (e₂ : Lw = Lw') (h : T ++ Lw = T' ++ Lw') :
    ((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) h)).symm.trans ((WAY) T Lw)).symm =
      ((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) e₁)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
            e₂))).trans ((WAY) T' Lw').symm := by
  subst e₁ e₂
  ext y
  simp

/-- `cellTransport_whiskerRight_reix` at the projection of a code beside the realization word of `x`. -/
theorem sortProjT_tr (x : Bool) :
    (CTY) ((Y.sortProj c).hom ▷ (TxW x)) = reix ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
        ((AlphY).rword (TxW x))) ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x)))
      (openWhiskerRight _ ((CTY) (Y.sortProj c).hom)) :=
  cellTransport_whiskerRight_reix Y (Y.sortProj c).hom (TxW x) (cellTransport_id_wire Y ((RY).evalTree (TT x)).property)

open scoped Notation.RR

set_option maxHeartbeats 1600000 in
/-- **The transported projection of a code on the word of its realization list beside the realization word of `x`,
read in the coordinates of the code beside the lift, is the transported projection of the code beside the lift.** -/
theorem sortProjT_read (x : Bool) :
    ((CTY) ((Y.sortProj c).hom ▷ (TxW x))).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RR x))
        ((Equiv.prodAssoc _ _ _).symm.trans (RR x)) =
      openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) c.e) := by
  have hE := wireAppend_cast_equiv Y (Y.sortList_rword c).symm (Y.liftWire_rword x).symm (Y.rword_sortL c x)
  have hρ : (Equiv.prodAssoc _ _ _).symm.trans (RR x) = (Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm) := by
    rw [← hE]
    rfl
  have h1 := congrArg (fun r => ((CTY) ((Y.sortProj c).hom ▷ (TxW x))).submatrix r r) (congrArg DFunLike.coe hρ)
  have h2 := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))) (sortProjT_tr Y x)
  have h3 := Matrix.submatrix_submatrix (openWhiskerRight _ ((CTY) (Y.sortProj c).hom))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))))
    ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))))
    ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))
    ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))
  have hf : ((Equiv.refl (Fin Y.O.k)).prodCongr ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
      ((AlphY).rword (TxW x)))) ∘ ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm)) =
      Prod.map id (Prod.map (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
        (Y.sortList_rword c).symm)) (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.liftWire_rword x).symm))) := by
    funext ⟨a, u, b⟩
    simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_refl, id_eq, Equiv.trans_apply,
      Equiv.apply_symm_apply]
  have h4 := congrArg (fun f => (openWhiskerRight _ ((CTY) (Y.sortProj c).hom)).submatrix f f) hf
  have h5 := openWhiskerRight_submatrix ((CTY) (Y.sortProj c).hom)
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))
  have h6 := congrArg (fun M => openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
    (M.submatrix (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
      (Y.sortList_rword c).symm))) (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
        ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))))) (sortProj_tr Y)
  have h7 : openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((reix (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) c.e)).submatrix
        (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm))) (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
            ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm)))) =
      openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) c.e) := by
    congr 1
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [Equiv.cast_apply]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

set_option hygiene false in
local notation "CC" x:max => (Equiv.refl (Fin Y.O.k)).prodCongr ((Equiv.cast (congrArg (fun Z : EWY => WTY Z)
    (congrArg (ExtCY).wordObj (Y.rword_sortR c x)))).symm.trans (cellAppendEquiv Y (cellLiftLetter Y x) c.U)).symm

set_option maxHeartbeats 1600000 in
/-- **The host cable of a code after its projection, in the coordinates of the code beside the lift** (Lemma 15.17;
`G A = H A` at the pair of the cell): the reindexed transported host cable `sortG1` after the
transported projection of the code beside the lift is the reindexed transported passage `L.U` of the lift word
after it. -/
theorem sortG1_lift_mat (x : Bool) :
    (((CTY) (Y.sortG1 c x))ᴴ.submatrix (RR x) (CC x))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
        openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) c.e) =
      (((CTY) ((L.U (TT x)).hom))ᴴ.submatrix (RR x) (CC x))ᴴ.submatrix id (Equiv.prodAssoc _ _ _).symm *
        openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) c.e) := by
  have k1 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ (TxW x)) (Y.sortG1 c x)
  have k2 := cellTransport_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((Y.sortProj c).hom ▷ (TxW x)) (L.U (TT x)).hom
  have h := k1.symm.trans ((congrArg (CTY) (sortG1_lift_words Y L x)).trans k2)
  exact form_mul_of _ _ _ _ _ _ _ h (sortProjT_read Y x)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
