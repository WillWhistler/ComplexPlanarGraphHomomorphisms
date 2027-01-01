module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCrossSortsJ
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The host comparison of lift data from its strand form (Lemma 15.17)

See Lemma 15.17.

* `sortConjW`, `sortConj_tr`, `sortConjT_read`: the conjugate `ιᴴ e ι` of an endomorphism `e` of the word of a code
  by the realization of the word in the word of its realization list, its transport, and its transport beside the
  realization word of a lift read on the coordinates of the code beside the lift: `openWhiskerRight (CTY e)`;
* `liftQ_conj`: the range of the lift word of lift data whose realization factors through the realization of the
  word of the code is such a conjugate;
* `strandK_range`: on the range of the lift word beside the lift, the strand passage is the cable;
* `hostCable_of_strand`: **the host comparison of such lift data from its strand form**
  `K (A_Q D) = H (A_Q D)`.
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

namespace RNatCell

open SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.LObjY Notation.AlphY Notation.CTY Notation.CBaseY Notation.ExtCY_2
  Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.StrandY_2 Notation.BraidedY Notation.FamY
  Notation.EDagY Notation.AWY Notation.RY Notation.HostY Notation.RngY Notation.BWY Notation.EWY Notation.WTY
  Notation.EActY Notation.CRdY Notation.CRY Notation.WAY Notation.TT Notation.TxW Notation.RRc Notation.CCc Notation.BXc

variable {c c' : Y.CellSortCode}

open scoped Notation.WuC Notation.ALc Notation.ARc Notation.RHc Notation.FullCY Notation.HFc Notation.LtSc Notation.AXd
  Notation.GAc Notation.HAc Notation.AAc Notation.AQc Notation.CBc Notation.TDc Notation.KXc

variable {c : Y.CellSortCode}

/-- **The conjugate of an endomorphism of the word of a code by the realization of the word in the word of its
realization list**, `ιᴴ e ι`. -/
def sortConjW (c : Y.CellSortCode) (e : c.U ⟶ c.U) : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c) :=
  ObjectProperty.homMk ((AWY).adjoint (Y.sortIota c) ≫ e ≫ Y.sortIota c)

section Conj

variable (e : c.U ⟶ c.U)

set_option maxHeartbeats 800000 in
/-- **The transported projection of a code on the word of its realization list** is the transported projection of
the code, read along the identifications of the base words. -/
theorem sortConj_tr :
    (CTY) (Y.sortConjW c e).hom = reix
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) e) := by
  have e0 : (AlphY).realize (Y.sortConjW c e).hom.hom =
      (EDagY).adjoint ((AlphY).rincl ((RY).wire (Y.sortList c)).obj) ≫
        (((EDagY).adjoint ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) ≫ e.hom ≫
          ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ (AlphY).rincl ((RY).wire (Y.sortList c)).obj) := rfl
  have hl : (EDagY).adjoint ((AlphY).rincl ((RY).wire (Y.sortList c)).obj) = eqToHom (Y.sortWire_rword c).symm :=
    (congrArg (EDagY).adjoint (Y.rincl_sortWire c)).trans (Fine.adjoint_eqToHom (EDagY).toComplexDagger _)
  have hm : (EDagY).adjoint ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c)) =
      eqToHom (Y.sortWire_aread c).symm ≫ (EDagY).adjoint ((AlphY).rincl c.U) :=
    ((EDagY).adjoint_comp _ _).trans (congrArg (· ≫ _) (Fine.adjoint_eqToHom (EDagY).toComplexDagger _))
  have e1 := e0.trans (congrArg₂ (fun A B => A ≫ ((((EDagY).adjoint ((AlphY).rincl c.U ≫
      eqToHom (Y.sortWire_aread c))) ≫ e.hom ≫ ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ B))
    hl (Y.rincl_sortWire c))
  have e2 := e1.trans (congrArg (fun A => eqToHom (Y.sortWire_rword c).symm ≫ ((A ≫ e.hom ≫
      ((AlphY).rincl c.U ≫ eqToHom (Y.sortWire_aread c))) ≫ eqToHom (Y.sortWire_rword c))) hm)
  have e3 := e2.trans (reassoc_five _ _ _ _ _ _ _)
  exact (congrArg (cellTransportE Y) e3).trans (cellTransportE_eqToHom_conj Y _ _ _ _ _)

/-- `cellTransport_whiskerRight_reix` at the projection of a code beside the realization word of `x`. -/
theorem sortConjT_tr (x : Bool) :
    (CTY) ((Y.sortConjW c e).hom ▷ (TxW x)) = reix ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj)
        ((AlphY).rword (TxW x))) ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x)))
      (openWhiskerRight _ ((CTY) (Y.sortConjW c e).hom)) :=
  cellTransport_whiskerRight_reix Y (Y.sortConjW c e).hom (TxW x)
    (cellTransport_id_wire Y ((RY).evalTree (TT x)).property)

open scoped Notation.RR

set_option maxHeartbeats 1600000 in
/-- **The transported projection of a code on the word of its realization list beside the realization word of `x`,
read in the coordinates of the code beside the lift, is the transported projection of the code beside the lift.** -/
theorem sortConjT_read (x : Bool) :
    ((CTY) ((Y.sortConjW c e).hom ▷ (TxW x))).submatrix ((Equiv.prodAssoc _ _ _).symm.trans (RR x))
        ((Equiv.prodAssoc _ _ _).symm.trans (RR x)) =
      openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) e) := by
  have hE := wireAppend_cast_equiv Y (Y.sortList_rword c).symm (Y.liftWire_rword x).symm (Y.rword_sortL c x)
  have hρ : (Equiv.prodAssoc _ _ _).symm.trans (RR x) = (Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm) := by
    rw [← hE]
    rfl
  have h1 := congrArg (fun r => ((CTY) ((Y.sortConjW c e).hom ▷ (TxW x))).submatrix r r) (congrArg DFunLike.coe hρ)
  have h2 := congrArg (fun M => M.submatrix ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))
      ((Equiv.refl (Fin Y.O.k)).prodCongr
      (((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm)).prodCongr
        (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))).trans
        ((WAY) ((AlphY).rword ((RY).wire (Y.sortList c)).obj) ((AlphY).rword (TxW x))).symm))) (sortConjT_tr Y e x)
  have h3 := Matrix.submatrix_submatrix (openWhiskerRight _ ((CTY) (Y.sortConjW c e).hom))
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
  have h4 := congrArg (fun f => (openWhiskerRight _ ((CTY) (Y.sortConjW c e).hom)).submatrix f f) hf
  have h5 := openWhiskerRight_submatrix ((CTY) (Y.sortConjW c e).hom)
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))
    (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l))) (Y.liftWire_rword x).symm))
  have h6 := congrArg (fun M => openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
    (M.submatrix (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
      (Y.sortList_rword c).symm))) (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
        ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm))))) (sortConj_tr Y e)
  have h7 : openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x)))
      ((reix (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_rword c).symm.trans (Y.sortWire_aread c).symm)))
      (Equiv.cast (congrArg (fun w : EWY => Fine.wordTy (YB) ((BWY) w))
        ((Y.sortWire_aread c).trans (Y.sortWire_rword c)).symm)) ((CTY) e)).submatrix
        (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) ((BWY) ((ExtCY).wordObj l)))
          (Y.sortList_rword c).symm))) (Prod.map id (Equiv.cast (congrArg (fun l => Fine.wordTy (YB)
            ((BWY) ((ExtCY).wordObj l))) (Y.sortList_rword c).symm)))) =
      openWhiskerRight (Fine.wordTy (YB) ((CBaseY) (cellLiftLetter Y x))) ((CTY) e) := by
    congr 1
    ext ⟨a, u⟩ ⟨a', u'⟩
    simp [Equiv.cast_apply]
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

end Conj

set_option maxHeartbeats 400000 in
/-- **The range of the lift word of lift data realized through the realization of the word of the code** is the
conjugate of the range of the inclusion. -/
theorem liftQ_conj (L : Y.CellLiftData c) (j : Y.liftPairWord L.a L.b ⟶ Detectors.Alpha.aread (AlphY).obj c.U)
    (hK : L.K = j ≫ (Y.sortIota c).hom) :
    L.Q = Y.sortConjW c (InducedCategory.homMk ((EDagY).adjoint j ≫ j)) := by
  apply Y.homW_ext
  change (EDagY).adjoint L.K ≫ L.K =
    (EDagY).adjoint (Y.sortIota c).hom ≫ ((EDagY).adjoint j ≫ j) ≫ (Y.sortIota c).hom
  refine (congrArg (fun K => (EDagY).adjoint K ≫ K) hK).trans ?_
  refine (congrArg (· ≫ (j ≫ (Y.sortIota c).hom)) ((EDagY).adjoint_comp j (Y.sortIota c).hom)).trans ?_
  simp only [Category.assoc]
  rfl

set_option maxHeartbeats 1600000 in
/-- **On the range of the lift word beside the lift, the strand passage is the cable** (hK of the carried-code
comparison on `A_Q D`). -/
theorem strandK_range (x : Bool) (d : PositionPair S.outer Y.O) (L : Y.CellLiftData c)
    (j : Y.liftPairWord L.a L.b ⟶ Detectors.Alpha.aread (AlphY).obj c.U) (hK : L.K = j ≫ (Y.sortIota c).hom) :
    KXc c x d * (AQc (AXd d) L c x * TDc c x d) = CBc c x * (AQc (AXd d) L c x * TDc c x d) := by
  have hq := congrArg (fun Q : (RY).wire (Y.sortList c) ⟶ (RY).wire (Y.sortList c) =>
    ((CTY) (Q.hom ▷ TxW x)).submatrix (RHc c x) (RHc c x)) (Y.liftQ_conj L j hK)
  have hr := sortConjT_read Y (InducedCategory.homMk ((EDagY).adjoint j ≫ j)) x
  have hA := congrArg (fun M => (ALc (AXd d) (WuC c × BXc x)) * M * (ARc (AXd d) (WuC c × BXc x))) (hq.trans hr)
  have k := strandK_cable Y x d c.U (InducedCategory.homMk ((EDagY).adjoint j ≫ j)) (Y.sortList c) rfl
  have p := pairsRead_strand_adj Y x d c.U
  have b := cab_read Y x c
  calc KXc c x d * (AQc (AXd d) L c x * TDc c x d) = KXc c x d * AQc (AXd d) L c x * TDc c x d :=
        (Matrix.mul_assoc _ _ _).symm
    _ = _ := congrArg (fun M => KXc c x d * M * TDc c x d) hA
    _ = _ := (congrArg (fun M => M * _ * TDc c x d) p).trans k
    _ = _ := congrArg (fun M => M * _ * TDc c x d) b.symm
    _ = CBc c x * AQc (AXd d) L c x * TDc c x d := congrArg (fun M => CBc c x * M * TDc c x d) hA.symm
    _ = CBc c x * (AQc (AXd d) L c x * TDc c x d) := Matrix.mul_assoc _ _ _

/-- **The host comparison of lift data realized through the realization of the word of the code, from its strand
form** (Lemma 15.17): `K (A_Q D) = H (A_Q D)` at every lift and pair. -/
theorem hostCable_of_strand (L : Y.CellLiftData c)
    (j : Y.liftPairWord L.a L.b ⟶ Detectors.Alpha.aread (AlphY).obj c.U) (hK : L.K = j ≫ (Y.sortIota c).hom)
    (hS : ∀ (x : Bool) (d : PositionPair S.outer Y.O),
      KXc c x d * (AQc (AXd d) L c x * TDc c x d) = HAc (AXd d) L c x * (AQc (AXd d) L c x * TDc c x d)) :
    Y.CellHostCable c L :=
  ⟨fun x d => (Y.strandK_range x d L j hK).symm.trans (hS x d)⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
