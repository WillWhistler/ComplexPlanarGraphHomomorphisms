module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeLists
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTreeHostCable
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCoherence
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.RealizeAssocTarget
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The cable of the realized host through the letters of the wire (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemma 15.16.

The cut passages of a code on a word through the letters `W`, `Wᵛ` cable to a map of words over the alphabet of the
cell from the word followed by the word of a list of letters to the reverse juxtaposition (`treeHostCab` on the
    tree of the list), an actual map
(`hostCable_actual`).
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


/-- The identity beside a permutation matrix, after a matrix, reindexes its rows. -/
theorem one_kron_ofEquiv_mul_eq_reix {K₀ T T' S₀ : Type} [Fintype K₀] [DecidableEq K₀] [Fintype T] [DecidableEq T]
    [Fintype T'] [DecidableEq T'] (τ : T ≃ T') (f : Matrix (K₀ × T) (K₀ × S₀) ℂ) :
    ((1 : Matrix K₀ K₀ ℂ) ⊗ₖ ofEquiv τ) * f = reix (Equiv.refl S₀) τ.symm f := by
  have h1 : ((1 : Matrix K₀ K₀ ℂ) ⊗ₖ ofEquiv τ) = ofEquiv ((Equiv.refl K₀).prodCongr τ) := by
    ext ⟨i, t⟩ ⟨j, s⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ofEquiv_apply, Equiv.prodCongr_apply, Prod.map,
      Equiv.refl_apply, Prod.mk.injEq]
    by_cases h : i = j <;> by_cases h' : t = τ s <;> simp [h, h']
  rw [h1, ofEquiv_mul]
  rfl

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
  (he : e.hom ∈ (EActY).actual)

include he in
/-- The cut passage of a projection through a letter of the wire is actual. -/
theorem cellPassMap_actual_of (b : Bool) : (cellPassMap Y Pp b).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ he) (Pp.pass_actual b)

include he in
/-- **The realized cut passage of an actual projection through a record letter of the wire.** -/
def hostWirePassOf (b : Bool) :
    (Rn).OMap (cellWord Y N R' X E U ++ cellWord Y N R' X E (wireLetterWord Y b))
      (cellWord Y N R' X E (wireLetterWord Y b) ++ cellWord Y N R' X E U) :=
  realNatAt Y N R' X E hK hO (cellPassMap Y Pp b) (cellPassMap_actual_of Y Pp he b)
    (passSrcIdx Y N R' X E U b) (passTgtIdx Y N R' X E U b)

/-- **The word of a list of the letters `W`, `Wᵛ`** over the alphabet of the cell: the word of the tree of the
list. -/
abbrev wireListWord (l : List Bool) : Detectors.Alpha.AWords (LObjY) :=
  ((onePairRead Y).evalTree (WireTree.ofList l)).obj

/-- The word of a list of the letters `W`, `Wᵛ` is a word in the wire. -/
theorem wireListWord_wire : ∀ l, cellWireWords Y (wireListWord Y l)
  | [] => trivial
  | _ :: l => ⟨rfl, wireListWord_wire l⟩

set_option maxHeartbeats 210000 in
include he in
/-- The cable of the cut passages is actual. -/
theorem hostCable_actual_of : ∀ l, (treeHostCab Y Pp (WireTree.ofList l)).hom ∈ (EActY).actual
  | [] => (EActY).comp_mem ((EActY).rightUnitor_mem _)
      ((EActY).comp_mem he (ChainData.leftUnitor_inv_actual (act := EActY) _))
  | b :: l => (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _)
      ((EActY).comp_mem ((EActY).whiskerRight_mem _ (cellPassMap_actual_of Y Pp he b))
        ((EActY).comp_mem ((EActY).associator_mem _ _ _)
          ((EActY).comp_mem ((EActY).whiskerLeft_mem _ (hostCable_actual_of l))
            (ChainData.associator_inv_actual (act := EActY) _ _ _))))

include K in
/-- The cable of the cut passages is actual. -/
theorem hostCable_actual : ∀ l, (treeHostCab Y Pp (WireTree.ofList l)).hom ∈ (EActY).actual :=
  hostCable_actual_of Y Pp (CellWordCode.he K)


/-- The coordinates of the juxtaposed record words of two words, on the base word of their tensor product. -/
abbrev jSrc (V W : Detectors.Alpha.AWords (LObjY)) :
    WordIdx (Rn).letterDim (cellWord Y N R' X E V ++ cellWord Y N R' X E W) ≃ Fine.wordTy (YB) ((CBaseY) (V ⊗ W)) :=
  (RecordDatum.appendIdx (cellWordEquiv Y N R' X E V) (cellWordEquiv Y N R' X E W)).trans
    ((WAY) ((AlphY).rword V) ((AlphY).rword W)).symm

/-- The coordinates of the juxtaposition of the empty word with a word are those of the word. -/
theorem jSrc_unit_left (V : Detectors.Alpha.AWords (LObjY)) :
    jSrc Y N R' X E (𝟙_ _) V = cellWordEquiv Y N R' X E V :=
  (appendIdx_cellWordEquiv Y N R' X E (𝟙_ _) V).trans (Equiv.ext fun _ => rfl)

set_option maxHeartbeats 210000 in
include he in
/-- **The cable through the empty list is the realized projection** along the identification with the empty word. -/
theorem letterCable_hostCable_nil_of
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U)) :
    RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [] =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList [])) (hostCable_actual_of Y Pp he []) (jSrc Y N R'
          X E U (𝟙_ _))
        (jSrc Y N R' X E (𝟙_ _) U) := by
  have hC : (ρ_ U).inv ≫ treeHostCab Y Pp (WireTree.ofList []) = e ≫ (λ_ U).inv := Iso.inv_hom_id_assoc _ _
  have hm : (e ≫ (λ_ U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem he (ChainData.leftUnitor_inv_actual (act := EActY) _)
  have hg' : ((ρ_ U).inv ≫ treeHostCab Y Pp (WireTree.ofList [])).hom ∈ (EActY).actual :=
    (congrArg (fun f : U ⟶ 𝟙_ _ ⊗ U => f.hom ∈ (EActY).actual) hC).mpr hm
  have r₀ := realNatAt_rightUnitor_inv Y N R' X E hK hO (hostCable_actual_of Y Pp he []) hg' (jSrc Y N R' X E (𝟙_ _) U)
  have hl : (CTY) (λ_ U).inv = (CTY) (𝟙 U) :=
    (cellTransport_eq_cellTransportE Y (λ_ U).inv).trans ((congrArg (cellTransportE Y)
      ((Detectors.Alpha.Realized.realize_leftUnitor_inv (AlphY) U).trans
        (Detectors.Alpha.Realized.realize_id (AlphY) U).symm)).trans
      (cellTransport_eq_cellTransportE Y (𝟙 U)).symm)
  have hT : (CTY) ((ρ_ U).inv ≫ treeHostCab Y Pp (WireTree.ofList [])) = (CTY) e :=
    (congrArg (CTY) hC).trans ((cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw e (λ_ U).inv).trans
      ((congrArg (· * (CTY) e) hl).trans ((cellTransport_comp Y.M Y.xfer Y.O (corner_one Y.O.res)
        (one_mem_refAlg' Y.O.res)
      (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
      (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
      (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
      Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw e (𝟙 U)).symm.trans
        (congrArg (CTY) (Category.comp_id e)))))
  have c1 : realNatAt Y N R' X E hK hO ((ρ_ U).inv ≫ treeHostCab Y Pp (WireTree.ofList [])) hg' (cellWordEquiv Y N
      R' X E U)
      (jSrc Y N R' X E (𝟙_ _) U) = realNat Y N R' X E hK hO e he :=
    RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
      rfl (jSrc_unit_left Y N R' X E U) hT (realNat_overL Y N R' X hO hg')
      (realNat_overL Y N R' X hO he)
  have r := r₀.trans c1
  calc RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass [] =
        RecordDatum.ocast (Rn) (List.append_nil _).symm rfl (realNat Y N R' X E hK hO e he) := rfl
    _ = RecordDatum.ocast (Rn) (List.append_nil _).symm rfl (RecordDatum.ocast (Rn) (List.append_nil _) rfl
          (realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList [])) (hostCable_actual_of Y Pp he []) (jSrc Y
              N R' X E U (𝟙_ _))
            (jSrc Y N R' X E (𝟙_ _) U))) :=
        congrArg (RecordDatum.ocast (Rn) (List.append_nil _).symm rfl) r.symm
    _ = _ := by rw [RecordDatum.ocast_ocast]; rfl

include K in
/-- **The cable through the empty list is the realized projection** along the identification with the empty word. -/
theorem letterCable_hostCable_nil
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U)) :
    RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass [] =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList [])) (hostCable_actual Y K Pp []) (jSrc Y N R'
          X E U (𝟙_ _))
        (jSrc Y N R' X E (𝟙_ _) U) :=
  letterCable_hostCable_nil_of Y N R' X E hK hO Pp (CellWordCode.he K) pass


/-- **The realization of a map whose realization is the realization of another map followed by a comparison of
words** transporting to the matrix of a bijection is the realization of the other map in the target coordinates moved
back by the bijection. -/
theorem realNatAt_comp_wordIso_target {U W W' : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} {g' : U ⟶ W'}
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual)
    (Ψ : (ExtCY).wordObj ((AlphY).rword W) ⟶ (ExtCY).wordObj ((AlphY).rword W'))
    (hr : (AlphY).realize g'.hom = (AlphY).realize g.hom ≫ Ψ)
    (τ : Fine.wordTy (YB) ((CBaseY) W) ≃ Fine.wordTy (YB) ((CBaseY) W'))
    (hΨ : cellTransportE Y Ψ = (1 : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ) ⊗ₖ ofEquiv τ) {x z : List (Fin (Rn).letters)}
    (ex : WordIdx (Rn).letterDim x ≃ Fine.wordTy (YB) ((CBaseY) U))
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) W')) :
    realNatAt Y N R' X E hK hO g' hg' ex ez = realNatAt Y N R' X E hK hO g hg ex (ez.trans τ.symm) := by
  have hCT : (CTY) g' = reix (Equiv.refl _) τ.symm ((CTY) g) := by
    have h1 : (CTY) g' = cellTransportE Y Ψ * (CTY) g :=
      (congrArg (cellTransportE Y) hr).trans (cellTransportE_comp Y _ Ψ)
    rw [h1, hΨ]
    exact one_kron_ofEquiv_mul_eq_reix τ _
  have hf' : MatOverL X.L (reix (Equiv.refl _) τ.symm ((CTY) g)) := hCT ▸ realNat_overL Y N R' X hO hg'
  unfold realNatAt
  exact (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
    rfl rfl hCT _ hf').trans ((RecordDatum.recordWordRealizeAtL_reix (RLaws) (Cfc) (realize_hm N R' X E) hK
      (oldUnitCol_overL Y N R' X hO) ex ez _ _ (realNat_overL Y N R' X hO hg) hf').trans
      (RecordDatum.recordWordRealizeAtL_congr (RLaws) (Cfc) (realize_hm N R' X E) hK (oldUnitCol_overL Y N R' X hO)
        (Equiv.trans_refl _) rfl rfl _ _))

/-- **The realization of a map followed by the inverse associator** is the realization of the map in the target
coordinates moved back by the comparison of the base words of `A (B C)` and `(A B) C`. -/
theorem realNatAt_comp_associator_inv {Zw A B C' : Detectors.Alpha.AWords (LObjY)} {g : Zw ⟶ A ⊗ (B ⊗ C')}
    (hg : g.hom ∈ (EActY).actual) (hg' : (g ≫ (α_ A B C').inv).hom ∈ (EActY).actual) {z t : List (Fin (Rn).letters)}
    (ez : WordIdx (Rn).letterDim z ≃ Fine.wordTy (YB) ((CBaseY) Zw))
    (et : WordIdx (Rn).letterDim t ≃ Fine.wordTy (YB) ((CBaseY) ((A ⊗ B) ⊗ C'))) :
    realNatAt Y N R' X E hK hO (g ≫ (α_ A B C').inv) hg' ez et =
      realNatAt Y N R' X E hK hO g hg ez (et.trans (((WAY) ((AlphY).rword A)
        ((AlphY).rword B ++ (AlphY).rword C')).trans
        (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword B) ((AlphY).rword C'))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
          ((((WAY) ((AlphY).rword A) ((AlphY).rword B)).symm.prodCongr (Equiv.refl _)).trans
            ((WAY) ((AlphY).rword A ++ (AlphY).rword B) ((AlphY).rword C')).symm)))).symm) :=
  realNatAt_comp_wordIso_target Y N R' X E hK hO hg hg'
    (Detectors.Alpha.Realized.assocWordIso (D := ExtCY) ((AlphY).rword A) ((AlphY).rword B) ((AlphY).rword C'))
    (Detectors.Alpha.Realized.realize_comp_associator_inv (AlphY) g.hom) _ (cellTransportE_assocWordIso Y _ _ _) ez et

/-- The coordinates of a letter of the wire followed by a word are those of the tensor product. -/
theorem jSrc_letter_left (b : Bool) (V : Detectors.Alpha.AWords (LObjY)) :
    jSrc Y N R' X E (wireLetterWord Y b) V = cellWordEquiv Y N R' X E (wireLetterWord Y b ⊗ V) :=
  (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) V).trans (Equiv.ext fun _ => rfl)

/-- The realization of the identity of the word of a list of letters of the wire is the opened identity. -/
theorem realNat_id_wireList (l : List Bool) :
    realNatAt Y N R' X E hK hO (𝟙 (wireListWord Y l)) ((EActY).id_mem _) (cellWordEquiv Y N R' X E (wireListWord Y l))
      (cellWordEquiv Y N R' X E (wireListWord Y l)) =
        RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y l)) :=
  have hT : (CTY) (𝟙 (wireListWord Y l)) = 1 :=
    (congrArg (cellTransportE Y) ((Detectors.Alpha.Realized.realize_id (AlphY) _).trans
      (rproj_wire Y (wireListWord_wire Y l)))).trans
      (cellTransportE_id_of_coiso Y (crWord ((AlphY).rword (wireListWord Y l))))
  (realMat_congr Y N R' X E hK hO hT _ MatOverL.one).trans
    (realMat_one Y N R' X E hK hO ((AlphY).rword (wireListWord Y l)))

set_option maxHeartbeats 440000 in
include he in
/-- **The cable through a letter followed by a list** is the realization of the cable of the cut passages, given the
cable through the list and the passage through the letter. -/
theorem letterCable_hostCable_cons_of
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U)) (b : Bool)
    (hpass : pass (cw b) = hostWirePassOf Y N R' X E hK hO Pp he b) (l : List Bool)
    (ih : RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList l)) (hostCable_actual_of Y Pp he l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U)) :
    RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
        (cellWord Y N R' X E (wireListWord Y (b :: l))) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList (b :: l))) (hostCable_actual_of Y Pp he (b :: l))
        (jSrc Y N R' X E U (wireListWord Y (b :: l))) (jSrc Y N R' X E (wireListWord Y (b :: l)) U) := by
  have hP := cellPassMap_actual_of Y Pp he b
  have hCl := hostCable_actual_of Y Pp he l
  have h1W : InducedCategory.Hom.hom (𝟙 (wireListWord Y l)) ∈ (EActY).actual := (EActY).id_mem _
  have h1w : InducedCategory.Hom.hom (𝟙 (wireLetterWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  have hPW : (cellPassMap Y Pp b ▷ wireListWord Y l).hom ∈ (EActY).actual := (EActY).whiskerRight_mem _ hP
  have hwC : (wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)).hom ∈ (EActY).actual :=
      (EActY).whiskerLeft_mem _ hCl
  have hG₃ : ((wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)) ≫
      (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem hwC (ChainData.associator_inv_actual (act := EActY) _ _ _)
  have hG₂ : ((α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫ (wireLetterWord Y b ◁ treeHostCab Y Pp
      (WireTree.ofList l)) ≫
      (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hG₃
  have hG : ((cellPassMap Y Pp b ▷ wireListWord Y l) ≫ (α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫
      (wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)) ≫ (α_ (wireLetterWord Y b) (wireListWord Y l)
          U).inv).hom ∈
        (EActY).actual := (EActY).comp_mem hPW hG₂
  have hG₃' : ((α_ (wireLetterWord Y b) U (wireListWord Y l)).inv ≫
      (α_ (wireLetterWord Y b) U (wireListWord Y l)).hom ≫ (wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)) ≫
        (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv).hom ∈ (EActY).actual :=
    (EActY).comp_mem (ChainData.associator_inv_actual (act := EActY) _ _ _) hG₂
  -- the passage beside the list
  have e3 : realNatAt Y N R' X E hK hO (cellPassMap Y Pp b ▷ wireListWord Y l) hPW
      ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm) =
      RecordDatum.otensor (RLaws) (pass (cw b))
        (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireListWord Y l))) := by
    have t₁ := realNatAt_congr Y N R' X E hK hO (MonoidalCategory.tensorHom_id (cellPassMap Y Pp b)
      (wireListWord Y l)).symm hPW (actual_tensorHom_cell Y hP h1W)
      ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
        (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)
    have t₂ := otensor_realNatAt_cast Y N R' X E hK hO hP h1W List.map_append.symm List.map_append.symm rfl rfl
      (appendIdx_cellWordEquiv Y N R' X E U (wireLetterWord Y b))
      (appendIdx_cellWordEquiv Y N R' X E (wireLetterWord Y b) U) (Equiv.ext fun _ => rfl)
      (Equiv.ext fun _ => rfl)
    have t₃ := congrArg₂ (RecordDatum.otensor (RLaws)) hpass.symm (realNat_id_wireList Y N R' X E hK hO l)
    exact t₁.trans (t₂.symm.trans t₃)
  -- the letter beside the cable through the list
  have e6 : realNatAt Y N R' X E hK hO (wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)) hwC
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E U (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm) =
      RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (cellWord Y N R' X E (wireLetterWord Y b)))
        (RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
          (cellWord Y N R' X E (wireListWord Y l))) := by
    have t₁ := realNatAt_congr Y N R' X E hK hO (MonoidalCategory.id_tensorHom (wireLetterWord Y b)
      (treeHostCab Y Pp (WireTree.ofList l))).symm hwC (actual_tensorHom_cell Y h1w hCl)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E U (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm)
    have t₂ := otensor_realNatAt_cast Y N R' X E hK hO h1w hCl rfl rfl List.map_append.symm List.map_append.symm
      (Equiv.ext fun _ => rfl) (Equiv.ext fun _ => rfl) (appendIdx_cellWordEquiv Y N R' X E U (wireListWord Y l))
      (appendIdx_cellWordEquiv Y N R' X E (wireListWord Y l) U)
    have t₃ := congrArg₂ (RecordDatum.otensor (RLaws)) (realNat_id_wireLetter Y N R' X E hK hO b h1w) ih.symm
    exact t₁.trans (t₂.symm.trans t₃)
  -- the coordinates after the inverse associator
  have key := appendEquiv_assoc_coords (dim := (Rn).letterDim) (cellWordEquiv Y N R' X E (wireLetterWord Y b))
    (cellWordEquiv Y N R' X E (wireListWord Y l)) (cellWordEquiv Y N R' X E U)
    ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l)))
    ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))
    ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U))
    ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U))
  have hco : (jSrc Y N R' X E (wireLetterWord Y b ⊗ wireListWord Y l) U).trans
      (((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).trans
        (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
            ((((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm.prodCongr
              (Equiv.refl _)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))
                ((AlphY).rword U)).symm)))).symm =
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
        (jSrc Y N R' X E (wireListWord Y l) U)).trans
        ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm := by
    have hY : (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
        (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
          (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm =
        ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
          (jSrc Y N R' X E (wireListWord Y l) U)).trans
          ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).symm).trans
        (((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l) ++ (AlphY).rword U)).trans
          (((Equiv.refl _).prodCongr ((WAY) ((AlphY).rword (wireListWord Y l)) ((AlphY).rword U))).trans
            ((Equiv.prodAssoc _ _ _).symm.trans
              ((((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm.prodCongr
                (Equiv.refl _)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
                  (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)))) :=
      (key.trans (Equiv.ext fun _ => rfl : (Equiv.cast _).trans ((RecordDatum.appendIdx
        (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l)) (cellWordEquiv Y N R' X E U)).trans
          ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm) =
        (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
            (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)).symm
    have hJ : jSrc Y N R' X E (wireLetterWord Y b ⊗ wireListWord Y l) U =
        (RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))
          (cellWordEquiv Y N R' X E U)).trans ((WAY) ((AlphY).rword (wireLetterWord Y b) ++
            (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm :=
      congrArg (fun e' => (RecordDatum.appendIdx e' (cellWordEquiv Y N R' X E U)).trans ((WAY)
        ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l)) ((AlphY).rword U)).symm)
        (jSrc_letter_left Y N R' X E b (wireListWord Y l)).symm
    exact (congrArg (fun e' => Equiv.trans e' _) hJ).trans ((congrArg (fun e' => Equiv.trans e' _) hY).trans
      ((Equiv.trans_assoc _ _ _).trans ((congrArg (Equiv.trans _) (Equiv.self_trans_symm _)).trans
        (Equiv.trans_refl _))))
  -- assemble
  have r1 := realNatAt_associator_inv Y N R' X E hK hO hG (hostCable_actual_of Y Pp he (b :: l))
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₀ := realNatAt_associator_inv Y N R' X E hK hO hG₂ hG₃' (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₁ := realNatAt_congr Y N R' X E hK hO (Iso.inv_hom_id_assoc (α_ (wireLetterWord Y b) U (wireListWord Y l))
    ((wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList l)) ≫ (α_ (wireLetterWord Y b) (wireListWord Y l) U).inv))
    hG₃' hG₃
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4₂ := realNatAt_comp_associator_inv Y N R' X E hK hO hwC hG₃
    ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E (wireLetterWord Y b))
      ((RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b)) ((AlphY).rword U ++ (AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have r4 := r4₂.symm.trans (r4₁.symm.trans r4₀)
  have hA : jSrc Y N R' X E U (wireLetterWord Y b ⊗ wireListWord Y l) =
      (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U)
        (jSrc Y N R' X E (wireLetterWord Y b) (wireListWord Y l))).trans
        ((WAY) ((AlphY).rword U) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))).symm :=
    congrArg (fun e' => (RecordDatum.appendIdx (cellWordEquiv Y N R' X E U) e').trans
      ((WAY) ((AlphY).rword U) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword (wireListWord Y l))).symm)
      (jSrc_letter_left Y N R' X E b (wireListWord Y l)).symm
  have q1 := (congrArg (fun e' => realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList (b :: l)))
    (hostCable_actual_of Y Pp he (b :: l)) e' (jSrc Y N R' X E (wireListWord Y (b :: l)) U)) hA).trans r1
  have q2 := ocomp_realNatAt Y N R' X E hK hO hPW hG₂
    ((RecordDatum.appendIdx (jSrc Y N R' X E U (wireLetterWord Y b))
      (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
      ((WAY) ((AlphY).rword U ++ (AlphY).rword (wireLetterWord Y b)) ((AlphY).rword (wireListWord Y l))).symm)
    ((RecordDatum.appendIdx (jSrc Y N R' X E (wireLetterWord Y b) U)
      (cellWordEquiv Y N R' X E (wireListWord Y l))).trans
      ((WAY) ((AlphY).rword (wireLetterWord Y b) ++ (AlphY).rword U) ((AlphY).rword (wireListWord Y l))).symm)
    (jSrc Y N R' X E (wireListWord Y (b :: l)) U)
  have q4 := (congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E (wireLetterWord Y b))
    (cellWord Y N R' X E U) (cellWord Y N R' X E (wireListWord Y l))).symm rfl)
      (e6.symm.trans ((congrArg (realNatAt Y N R' X E hK hO (wireLetterWord Y b ◁ treeHostCab Y Pp (WireTree.ofList
          l)) hwC _)
        hco).symm.trans r4))).trans (RecordDatum.ocast_ocast _ _ _ _ _)
  have chain := (RecordDatum.ocomp_ocast_target_rfl (RLaws)
    (List.append_assoc (cellWord Y N R' X E (wireLetterWord Y b))
    (cellWord Y N R' X E U) (cellWord Y N R' X E (wireListWord Y l))) _ _).trans
    ((congrArg₂ (RecordDatum.ocomp (RLaws)) q4 e3.symm).trans q2)
  exact (congrArg (RecordDatum.ocast (Rn) (List.append_assoc (cellWord Y N R' X E U)
    (cellWord Y N R' X E (wireLetterWord Y b)) (cellWord Y N R' X E (wireListWord Y l))) rfl) chain).trans q1.symm

include K in
/-- **The cable through a letter followed by a list** is the realization of the cable of the cut passages, given the
cable through the list and the passage through the letter. -/
theorem letterCable_hostCable_cons
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U)) (b : Bool)
    (hpass : pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b) (l : List Bool)
    (ih : RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList l)) (hostCable_actual Y K Pp l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U)) :
    RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        (cellWord Y N R' X E (wireListWord Y (b :: l))) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList (b :: l))) (hostCable_actual Y K Pp (b :: l))
        (jSrc Y N R' X E U (wireListWord Y (b :: l))) (jSrc Y N R' X E (wireListWord Y (b :: l)) U) :=
  letterCable_hostCable_cons_of Y N R' X E hK hO Pp (CellWordCode.he K) pass b hpass l ih



include he in
/-- **The cable of the realized passages of the host through the letters of a list is the realization of the cable
of the cut passages** (Lemma 15.17), when the realized passages through the letters of the wire are the realized cut
passages. -/
theorem letterCable_hostCable_of
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = hostWirePassOf Y N R' X E hK hO Pp he b) :
    ∀ l : List Bool, RecordDatum.letterCable (RLaws) (realNat Y N R' X E hK hO e he) pass
        (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList l)) (hostCable_actual_of Y Pp he l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U)
  | [] => letterCable_hostCable_nil_of Y N R' X E hK hO Pp he pass
  | b :: l => letterCable_hostCable_cons_of Y N R' X E hK hO Pp he pass b (hpass b) l
      (letterCable_hostCable_of pass hpass l)

include K in
/-- **The cable of the realized passages of the host through the letters of a list is the realization of the cable
of the cut passages** (Lemma 15.17), when the realized passages through the letters of the wire are the realized cut
passages. -/
theorem letterCable_hostCable
    (pass : ∀ c, (Rn).OMap (cellHostWord Y N R' X E U ++ [c]) ([c] ++ cellHostWord Y N R' X E U))
    (hpass : ∀ b, pass (cw b) = cellHostWirePass Y N R' X E hK hO K Pp b) :
    ∀ l : List Bool, RecordDatum.letterCable (RLaws) (cellHostE Y N R' X E hK hO K) pass
        (cellWord Y N R' X E (wireListWord Y l)) =
      realNatAt Y N R' X E hK hO (treeHostCab Y Pp (WireTree.ofList l)) (hostCable_actual Y K Pp l) (jSrc Y N R' X
          E U (wireListWord Y l))
        (jSrc Y N R' X E (wireListWord Y l) U) :=
  letterCable_hostCable_of Y N R' X E hK hO Pp (CellWordCode.he K) pass hpass


/-- The realization list of the word of a list of letters of the wire is the list. -/
theorem rword_wireListWord : ∀ l : List Bool, (AlphY).rword (wireListWord Y l) = l
  | [] => rfl
  | b :: l => congrArg (b :: ·) (rword_wireListWord l)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
