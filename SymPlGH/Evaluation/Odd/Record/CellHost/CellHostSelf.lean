module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostBaseNat
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCabRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireBridge
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The self-crossing of the realized host induced through its realization (Lemma 15.16)

Lemma 15.16.

The host includes into the word of its realization list by its realization `j` (`hostIncl`), an isometry
(`hostIncl_comp_adjoint`) whose transport, composed with a map, is the transport of the map read along the
identification of the base words (`cellTransport_comp_hostIncl`, `cellTransport_adjoint_hostIncl_comp`). The cable of
the cut passages through the word of the realization list, carried along `j`, is the induced self-crossing
`S = (U ◁ j) ≫ cab ≫ (j† ▷ U)` (`hostSelfCab`). The record crossing of the realized host with itself, cut by the
projection on both sides, is the realization of `(e ⊗ e) ≫ S ≫ (e ⊗ e)` (`vcrossOf_cellHostE`): the projection
beside the host absorbs the change between the coordinates of the host and of the word of its realization list. A
crossing `c` of the host with itself into which the cable is carried along `j` is the induced self-crossing
(`hostSelfCab_eq`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


namespace RNatCell

open SymPlGH.Even.Record


without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
open scoped Notation.BBY

without_info_trees
open scoped Notation.PcY

without_info_trees
open scoped Notation.TPk

without_info_trees
open scoped Notation.CTcompY

without_info_trees
open scoped Notation.CTadjY

without_info_trees
open scoped Notation.AWY

without_info_trees
open scoped Notation.BWY

without_info_trees
set_option quotPrecheck false in
set_option hygiene false in
local notation "cP" => fun l : List Bool => S.outer.compPass (Fine.wordCar (PcY) (wireBase Y l)) Y.O.sort Y.O.res.ι

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- Reindexing along identities is the identity. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.reix_refl {X₁ Y₁ Z₁ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype Y₁]
    [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] (f : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ) :
    reix (Equiv.refl Y₁) (Equiv.refl Z₁) f = f := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- The adjoint of a reindexed map is the reindexed adjoint. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.conjTranspose_reix {X₁ Y₁ Z₁ Y₂ Z₂ : Type} [Fintype X₁]
    [DecidableEq X₁] [Fintype Y₁] [DecidableEq Y₁] [Fintype Z₁] [DecidableEq Z₁] [Fintype Y₂] [DecidableEq Y₂]
    [Fintype Z₂] [DecidableEq Z₂] (eu : Y₂ ≃ Y₁) (ev : Z₂ ≃ Z₁) (f : Matrix (X₁ × Z₁) (X₁ × Y₁) ℂ) :
    (reix eu ev f)ᴴ = reix ev eu fᴴ := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- The transport of a map followed by an identification of words is the transport reindexed at the target. -/
theorem cellTransportE_comp_eqToHom {u v v' : EWY} (f : u ⟶ v) (h : v = v') :
    cellTransportE Y (f ≫ eqToHom h) = reix (Equiv.refl _)
      (Equiv.cast (congrArg (fun w => Fine.wordTy (YB) ((BWY) w)) h.symm)) (cellTransportE Y f) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

/-- The right tensor rule with the identity of the base word of a list, along an identification of lists. -/
theorem openWhiskerRight_wireBase {l l' : List Bool} (h : l = l') {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] (M : Matrix (Fin Y.O.k × T₂) (Fin Y.O.k × T₁) ℂ) :
    openWhiskerRight (Fine.wordTy (YB) (wireBase Y l')) M =
      reix ((Equiv.refl T₁).prodCongr (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) h.symm)))
        ((Equiv.refl T₂).prodCongr (Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) h.symm)))
        (openWhiskerRight (Fine.wordTy (YB) (wireBase Y l)) M) := by
  subst h
  ext ⟨_, _, _⟩ ⟨_, _, _⟩
  rfl

/-- The left tensor rule through the passage of the base word of a list, along an identification of lists. -/
theorem openWhiskerLeft_wireBase {l l' : List Bool} (h : l = l') {T₁ T₂ : Type} [Fintype T₁] [DecidableEq T₁]
    [Fintype T₂] [DecidableEq T₂] (M : Matrix (Fin Y.O.k × T₂) (Fin Y.O.k × T₁) ℂ) :
    openWhiskerLeft ((cP) l') M =
      reix ((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) h.symm)).prodCongr (Equiv.refl T₁))
        ((Equiv.cast (congrArg (fun l => Fine.wordTy (YB) (wireBase Y l)) h.symm)).prodCongr (Equiv.refl T₂))
        (openWhiskerLeft ((cP) l) M) := by
  subst h
  ext ⟨_, _, _⟩ ⟨_, _, _⟩
  rfl

/-- The realization of a word equal to the word of a list is a coherence isomorphism. -/
theorem rincl_eq_of_wire (Z : Detectors.Alpha.AWords (LObjY)) (l : List Bool) (hZ : Z = wire (LObjY) l) :
    (AlphY).rincl Z = eqToHom (by subst hZ; exact Record.aread_wire_rword _ _ _ _ _ l) := by
  subst hZ
  exact rincl_wire Y l

/-- **The inclusion of a word into the word of its realization list** (Section 15): the realization of the word,
read on the word of the list. -/
def hostIncl (U : Detectors.Alpha.AWords (LObjY)) : U ⟶ wireListWord Y ((AlphY).rword U) :=
  InducedCategory.homMk ((AlphY).rincl U ≫ eqToHom (wire_aread Y ((AlphY).rword U)).symm)

/-- **The transport of a map followed by the inclusion into the word of the realization list** is the transport
read along the identification of the base words. -/
theorem cellTransport_comp_hostIncl {V : Detectors.Alpha.AWords (LObjY)} (g : V ⟶ U) :
    (CTY) (g ≫ hostIncl Y U) = reix (Equiv.refl _) (rwordCast Y U).symm ((CTY) g) := by
  have hW : wireListWord Y ((AlphY).rword U) = wire (LObjY) ((AlphY).rword U) :=
    wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _
  have e0 : (AlphY).realize (g ≫ hostIncl Y U).hom = (AlphY).realize g.hom ≫
      (eqToHom (wire_aread Y ((AlphY).rword U)).symm ≫ (AlphY).rincl (wireListWord Y ((AlphY).rword U))) := by
    simp only [Detectors.Alpha.Realized.realize, InducedCategory.comp_hom, hostIncl,
      InducedCategory.homMk_hom]
    exact (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans
      ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Category.assoc _ _ _))))
  have e1 := e0.trans (congrArg ((AlphY).realize g.hom ≫ ·)
    ((congrArg (eqToHom (wire_aread Y ((AlphY).rword U)).symm ≫ ·) (rincl_eq_of_wire Y _ _ hW)).trans
      (eqToHom_trans _ _)))
  exact (congrArg (cellTransportE Y) e1).trans (cellTransportE_comp_eqToHom Y _ _)

/-- The inclusion into the word of the realization list is actual. -/
theorem hostIncl_actual (U : Detectors.Alpha.AWords (LObjY)) : (hostIncl Y U).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual U) (ReadWords.eqToHom_mem (EActY) _)

/-- **The transport of the adjoint of the inclusion into the word of the realization list followed by a map** is
the transport read along the identification of the base words. -/
theorem cellTransport_adjoint_hostIncl_comp {V : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ V) :
    (CTY) ((AWY).adjoint (hostIncl Y U) ≫ g) = reix (rwordCast Y U).symm (Equiv.refl _) ((CTY) g) := by
  have h1 : (CTY) (hostIncl Y U) = reix (Equiv.refl _) (rwordCast Y U).symm ((CTY) (𝟙 U)) :=
    (congrArg (CTY) (Category.id_comp (hostIncl Y U)).symm).trans (cellTransport_comp_hostIncl Y (𝟙 U))
  have h2 : ((CTY) (𝟙 U))ᴴ = (CTY) (𝟙 U) :=
    ((CTadjY) (𝟙 U)).symm.trans (congrArg (CTY) ((AWY).adjoint_id _))
  have h3 : (CTY) ((AWY).adjoint (hostIncl Y U)) = reix (rwordCast Y U).symm (Equiv.refl _) ((CTY) (𝟙 U)) :=
    ((CTadjY) (hostIncl Y U)).trans ((congrArg (·ᴴ) h1).trans ((Fine.conjTranspose_reix _ _ _).trans
      (congrArg (reix _ _) h2)))
  refine ((CTcompY) _ g).trans ((congrArg ((CTY) g * ·) h3).trans ?_)
  refine (congrArg (· * _) (Fine.reix_refl ((CTY) g)).symm).trans ((Fine.reix_mul_reix _ _ _ _ _).trans ?_)
  exact congrArg (reix _ _) (((CTcompY) (𝟙 U) g).symm.trans (congrArg (CTY) (Category.id_comp g)))

/-- **The self-crossing of the host induced through its realization**: the cable of the cut passages through the
word of the realization list, carried along the inclusion of the host into that word (Section 15). -/
abbrev hostSelfCab : U ⊗ U ⟶ U ⊗ U :=
  (U ◁ hostIncl Y U) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U)) ≫ ((AWY).adjoint (hostIncl Y U) ▷ U)

include K in
/-- The induced self-crossing of the host is actual. -/
theorem hostSelfCab_actual : (hostSelfCab Y Pp).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerLeft_mem _ (hostIncl_actual Y U))
    ((EActY).comp_mem (hostCable_actual Y K Pp _)
      ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem (hostIncl_actual Y U))))

/-- The realization of an actual map depends only on the map. -/
theorem realNatAt_congr_map {V W : Detectors.Alpha.AWords (LObjY)} {g g' : V ⟶ W} (h : g = g')
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual) {x y : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) V))
    (ey : WordIdx (Rn).letterDim y ≃ Fine.wordTy (YB) ((CBaseY) W)) :
    realNatAt Y N R' X E hK hO g hg ex ey = realNatAt Y N R' X E hK hO g' hg' ex ey := by
  subst h
  rfl

/-- The pair matrix of the projection with itself, the right tensor rule of its transport after the left one. -/
abbrev hostEEMat : Matrix (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U)))
    (Fin Y.O.k × (Fine.wordTy (YB) ((CBaseY) U) × Fine.wordTy (YB) ((CBaseY) U))) ℂ :=
  openWhiskerRight (Fine.wordTy (YB) ((CBaseY) U)) ((CTY) e) * openWhiskerLeft ((cP) ((AlphY).rword U)) ((CTY) e)

include E hK hO K in
/-- The matrix of the self-crossing of the host has entries in the field of the record. -/
theorem hostEEMat_overL : MatOverL X.L (hostEEMat Y (e := e)) :=
  (RecordDatum.openWhiskerRight_overL (realNat_overL Y N R' X hO (CellWordCode.he K))).mul
    (RecordDatum.openWhiskerLeft_overL X.conj X.hconj (compPass_wireBase_overL Y N R' X E hK _)
      (realNat_overL Y N R' X hO (CellWordCode.he K)))

/-- The coordinates of the host juxtaposed with itself, read as pairs. -/
theorem jSrc_trans_WAY (V W : Detectors.Alpha.AWords (LObjY)) :
    (jSrc Y N R' X E V W).trans (((WAY) ((AlphY).rword V) ((AlphY).rword W)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) =
      RecordDatum.appendIdx (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W) :=
  Equiv.ext fun _ => congrArg ((Equiv.refl _).prodCongr (Equiv.refl _)) (Equiv.apply_symm_apply _ _)

include K in
/-- The projection beside the host, realized on the host beside itself, is the projection beside the host followed
by the inclusion of the second factor, realized into the coordinates of the word of the realization list. -/
theorem realNatAt_tensor_hostIncl :
    realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
        (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ (e ≫ hostIncl Y U))
        (actual_tensorHom_cell Y (CellWordCode.he K) ((EActY).comp_mem (CellWordCode.he K) (hostIncl_actual Y U)))
        (jSrc Y N R' X E U U) (twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) := by
  have hP := hostEEMat_overL Y N R' X E hK hO K
  have hm : (CTY) (e ⊗ₘ (e ≫ hostIncl Y U)) = reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) (twPairL Y (U := U) U) (hostEEMat Y (e := e)) := by
    refine (cellTransport_tensorHom Y e (e ≫ hostIncl Y U)).trans ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) e) * openWhiskerLeft ((cP) _) M))
      (cellTransport_comp_hostIncl Y e)) ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ ((CTY) e) * M))
      (Fine.openWhiskerLeft_reix _ _ _ _)) ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (M * _))
      (openWhiskerRight_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
    exact (congrArg (reix _ _) (Fine.reix_mul_reix _ _ _ _ _)).trans (Fine.reix_reix _ _ _ _ _)
  have hm' : (CTY) (e ⊗ₘ e) = reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) (hostEEMat Y (e := e)) :=
    cellTransport_tensorHom Y e e
  have l1 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (jSrc Y N R' X E U U) (jSrc Y N R' X E U U)
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _))) hP
    (fun _ _ => hP _ _)
  have l2 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (jSrc Y N R' X E U U)
    (twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U))
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
    (twPairL Y (U := U) U) hP
    (fun _ _ => hP _ _)
  have a1 : realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
      (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (jSrc Y N R' X E U U)
        (jSrc Y N R' X E U U) hK (oldUnitCol_overL Y N R' X hO)
        (f := reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (hostEEMat Y (e := e))) (fun _ _ => hP _ _) :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl rfl hm' _ _
  have b1 : realNatAt Y N R' X E hK hO (e ⊗ₘ (e ≫ hostIncl Y U))
      (actual_tensorHom_cell Y (CellWordCode.he K) ((EActY).comp_mem (CellWordCode.he K) (hostIncl_actual Y U)))
      (jSrc Y N R' X E U U) (twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (jSrc Y N R' X E U U)
        (twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) hK (oldUnitCol_overL Y N R' X hO)
        (f := reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (twPairL Y (U := U) U) (hostEEMat Y (e := e))) (fun _ _ => hP _ _) :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl rfl hm _ _
  have c : RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
      ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
        ((Equiv.refl _).prodCongr (Equiv.refl _))))
      ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
        ((Equiv.refl _).prodCongr (Equiv.refl _)))) hK (oldUnitCol_overL Y N R' X hO) hP =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
          ((Equiv.refl _).prodCongr (Equiv.refl _))))
        ((twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)).trans (twPairL Y (U := U) U)) hK
        (oldUnitCol_overL Y N R' X hO) hP :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl
      ((jSrc_trans_WAY Y N R' X E U U).trans (twPairL_coords Y N R' X E U (cellWord_wireListWord_rword Y N R' X E U)
        (cellWordEquiv Y N R' X E U) (cellWordEquiv_wireListWord_rword Y N R' X E U)).symm) rfl _ _
  exact a1.trans (l1.trans (c.trans (l2.symm.trans b1.symm)))

include K in
/-- The projection beside the host, realized on the host beside itself, is the adjoint of the inclusion of the first
factor followed by the projection beside the host, realized from the coordinates of the word of the realization
list. -/
theorem realNatAt_tensor_hostIncl_adjoint :
    realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
        (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) =
      realNatAt Y N R' X E hK hO (((AWY).adjoint (hostIncl Y U) ≫ e) ⊗ₘ e)
        (actual_tensorHom_cell Y ((EActY).comp_mem ((EActY).adjoint_mem (hostIncl_actual Y U)) (CellWordCode.he K))
          (CellWordCode.he K))
        (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) (jSrc Y N R' X E U U) := by
  have hP := hostEEMat_overL Y N R' X E hK hO K
  have hm : (CTY) (((AWY).adjoint (hostIncl Y U) ≫ e) ⊗ₘ e) = reix (twPairR Y (U := U) U)
      (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
      (hostEEMat Y (e := e)) := by
    refine (cellTransport_tensorHom Y ((AWY).adjoint (hostIncl Y U) ≫ e) e).trans ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (openWhiskerRight _ M * openWhiskerLeft _ ((CTY) e)))
      (cellTransport_adjoint_hostIncl_comp Y e)) ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (M * openWhiskerLeft _ ((CTY) e)))
      (Fine.openWhiskerRight_reix _ _ _)) ?_
    refine Eq.trans (congrArg (fun M => reix _ _ (_ * M))
      (openWhiskerLeft_wireBase Y (rword_wireListWord Y ((AlphY).rword U)).symm ((CTY) e))) ?_
    exact (congrArg (reix _ _) (Fine.reix_mul_reix _ _ _ _ _)).trans (Fine.reix_reix _ _ _ _ _)
  have hm' : (CTY) (e ⊗ₘ e) = reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
      ((Equiv.refl _).prodCongr (Equiv.refl _))) (hostEEMat Y (e := e)) :=
    cellTransport_tensorHom Y e e
  have l1 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (jSrc Y N R' X E U U) (jSrc Y N R' X E U U)
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _))) hP
    (fun _ _ => hP _ _)
  have l2 := RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
    (oldUnitCol_overL Y N R' X hO) (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U))
    (jSrc Y N R' X E U U) (twPairR Y (U := U) U)
    (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _))) hP
    (fun _ _ => hP _ _)
  have a1 : realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
      (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E) (jSrc Y N R' X E U U)
        (jSrc Y N R' X E U U) hK (oldUnitCol_overL Y N R' X hO)
        (f := reix (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (hostEEMat Y (e := e))) (fun _ _ => hP _ _) :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl rfl hm' _ _
  have b1 : realNatAt Y N R' X E hK hO (((AWY).adjoint (hostIncl Y U) ≫ e) ⊗ₘ e)
      (actual_tensorHom_cell Y ((EActY).comp_mem ((EActY).adjoint_mem (hostIncl_actual Y U)) (CellWordCode.he K))
        (CellWordCode.he K))
      (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) (jSrc Y N R' X E U U) =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) (jSrc Y N R' X E U U) hK
        (oldUnitCol_overL Y N R' X hO)
        (f := reix (twPairR Y (U := U) U)
          (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans ((Equiv.refl _).prodCongr (Equiv.refl _)))
          (hostEEMat Y (e := e))) (fun _ _ => hP _ _) :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) rfl rfl hm _ _
  have c : RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
      ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
        ((Equiv.refl _).prodCongr (Equiv.refl _))))
      ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
        ((Equiv.refl _).prodCongr (Equiv.refl _)))) hK (oldUnitCol_overL Y N R' X hO) hP =
      RecordDatum.recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
        ((twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)).trans (twPairR Y (U := U) U))
        ((jSrc Y N R' X E U U).trans (((WAY) ((AlphY).rword U) ((AlphY).rword U)).trans
          ((Equiv.refl _).prodCongr (Equiv.refl _)))) hK (oldUnitCol_overL Y N R' X hO) hP :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO)
      ((jSrc_trans_WAY Y N R' X E U U).trans (twPairR_coords Y N R' X E U (cellWord_wireListWord_rword Y N R' X E U)
        (cellWordEquiv Y N R' X E U) (cellWordEquiv_wireListWord_rword Y N R' X E U)).symm) rfl rfl _ _
  exact a1.trans (l1.trans (c.trans (l2.symm.trans b1.symm)))

include K in
/-- **The crossing of the realized host with itself is the realization of the self-crossing induced through the
realization, cut by the projection on both sides** (Lemma 15.16): the record crossing
`(e ⊗ e) · cab · (e ⊗ e)` of the host through its own word is the realization of `(e ⊗ e) ≫ S ≫ (e ⊗ e)` for
`S = (U ◁ j) ≫ cab ≫ (j† ▷ U)`, `j` the inclusion of the host into the word of its realization list and `cab` the
cable of the cut passages through that word. -/
theorem vcrossOf_cellHostE
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b) :
    RecordDatum.vcrossOf (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) pass =
      realNatAt Y N R' X E hK hO ((e ⊗ₘ e) ≫ hostSelfCab Y Pp ≫ (e ⊗ₘ e))
        ((EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
          ((EActY).comp_mem (hostSelfCab_actual Y K Pp)
            (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))))
        (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) := by
  have hEE : RecordDatum.otensor (RLaws) (cellHostE Y N R' X E hK hO K) (cellHostE Y N R' X E hK hO K) =
      realNatAt Y N R' X E hK hO (e ⊗ₘ e) (actual_tensorHom_cell Y (CellWordCode.he K) (CellWordCode.he K))
        (jSrc Y N R' X E U U) (jSrc Y N R' X E U U) :=
    otensor_realNat_eq_realNatAt Y N R' X E hK hO (CellWordCode.he K) (CellWordCode.he K)
  have hL := letterCable_host_of_eq Y N R' X E hK hO K Pp pass hpass U (cellWord_wireListWord_rword Y N R' X E U)
  have hj := (EActY).comp_mem (CellWordCode.he K) (hostIncl_actual Y U)
  have hj' := (EActY).comp_mem ((EActY).adjoint_mem (hostIncl_actual Y U)) (CellWordCode.he K)
  have i1 := ocomp_realNatAt Y N R' X E hK hO (actual_tensorHom_cell Y (CellWordCode.he K) hj)
    (hostCable_actual Y K Pp ((AlphY).rword U)) (jSrc Y N R' X E U U)
    (twJL Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U))
    (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U))
  have i2 := ocomp_realNatAt Y N R' X E hK hO
    ((EActY).comp_mem (actual_tensorHom_cell Y (CellWordCode.he K) hj) (hostCable_actual Y K Pp ((AlphY).rword U)))
    (actual_tensorHom_cell Y hj' (CellWordCode.he K)) (jSrc Y N R' X E U U)
    (twJR Y N R' X E (U := U) U (cellWord_wireListWord_rword Y N R' X E U)) (jSrc Y N R' X E U U)
  have hmap : ((e ⊗ₘ (e ≫ hostIncl Y U)) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U))) ≫
      (((AWY).adjoint (hostIncl Y U) ≫ e) ⊗ₘ e) = (e ⊗ₘ e) ≫ hostSelfCab Y Pp ≫ (e ⊗ₘ e) := by
    simp only [hostSelfCab, Category.assoc, ← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom_assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp]
  unfold RecordDatum.vcrossOf
  refine (congrArg₂ (RecordDatum.ocomp (RLaws)) (hEE.trans (realNatAt_tensor_hostIncl_adjoint Y N R' X E hK hO K))
    (congrArg₂ (RecordDatum.ocomp (RLaws)) hL (hEE.trans (realNatAt_tensor_hostIncl Y N R' X E hK hO K)))).trans ?_
  exact (congrArg (RecordDatum.ocomp (RLaws) _) i1).trans (i2.trans (realNatAt_congr_map Y N R' X E hK hO hmap _ _ _ _))

/-- An isometry followed by an identification of objects is an isometry. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.comp_eqToHom_isometry {Cc : Type*} [Category Cc] [Preadditive Cc]
    [Linear ℂ Cc] (d : SymPlGH.ComplexDagger Cc) {a b c : Cc} (f : a ⟶ b) (hf : f ≫ d.adjoint f = 𝟙 a)
    (h : b = c) : (f ≫ eqToHom h) ≫ d.adjoint (f ≫ eqToHom h) = 𝟙 a := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact hf

/-- **The inclusion into the word of the realization list is an isometry.** -/
theorem hostIncl_comp_adjoint : hostIncl Y U ≫ (AWY).adjoint (hostIncl Y U) = 𝟙 U :=
  InducedCategory.hom_ext (Fine.comp_eqToHom_isometry (EDagY).toComplexDagger _ ((AlphY).rincl_iso U) _)

/-- **The induced self-crossing is a crossing natural for the inclusion**: when the cable of the cut passages through
the word of the realization list is carried to a crossing `c` of the host with itself along the inclusion,
`(U ◁ j) ≫ cab = c ≫ (j ▷ U)`, the induced self-crossing is `c` (Section 15). -/
theorem hostSelfCab_eq {c : U ⊗ U ⟶ U ⊗ U}
    (hn : (U ◁ hostIncl Y U) ≫ treeHostCab Y Pp (WireTree.ofList ((AlphY).rword U)) = c ≫ (hostIncl Y U ▷ U)) :
    hostSelfCab Y Pp = c :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans ((Category.assoc _ _ _).trans
    ((congrArg (c ≫ ·) (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans
      ((congrArg (fun f => c ≫ (f ▷ U)) (hostIncl_comp_adjoint Y)).trans
        ((congrArg (c ≫ ·) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.comp_id _))))))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
