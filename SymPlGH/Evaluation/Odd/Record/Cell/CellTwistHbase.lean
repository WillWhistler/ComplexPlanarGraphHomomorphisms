module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwistThetaE
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWireCell
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostMaps
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.HostMirrorTransport
public import SymPlGH.Evaluation.Odd.Record.BlockTwistBase
public import SymPlGH.Evaluation.Odd.Record.Cell.CellChartHchart
public import SymPlGH.Util.KernelRefl
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twisted mirror of the projection of the host of the cell (Lemmas 15.16 and 15.17)

Lemma 15.16 (the twisted vacuum `C_0 = D_0 ⊗_τ A_0`), Lemmas 15.16 and 15.17.

The projection of the uncut host of the cell is the tensor `e_t ⊗ e_f` of the realized projections of its two blocks
(`RNatCell.cellHostE_whole_heq`), and the realized native twist `κ` absorbs `e_f ⊗ e_t` on its source and
`e_t ⊗ e_f` on its target, by functoriality of the realization. When each realized block projection is its own mate
for the nested cap of the block word (`RNatCell.CellVacSelfMate`), the base identity of the twisted mirror holds
(`RNatCell.cellTwist_hbase`): the adjoint of the bend of `e_t ⊗ e_f` through the nested pairing of the host, followed
by `κ`, is `κ` followed by `e_t ⊗ e_f`. Transported to the bent datum and along the slot twists, it gives the twisted
mirror of the projection of every vacuum whose projection is a slot twist of the projection of the uncut host
(`RNatCell.cellTwist_mateAdjoint_rE`). At the cell's own codes the realized native twist is natural
(`RNatCell.cellNatural_twist_own`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Structure (mateAdjoint)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Composing two maps moved along equalities of their words. -/
theorem ocomp_ocast_ocast_all {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws (ocast R hv hw g) (ocast R hu hv f) = ocast R hu hw (ocomp laws g f) := by
  subst hu hv hw
  rfl

/-- Moving a map back along the equalities it was moved along. -/
theorem ocast_symm_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    ocast R hu.symm hv.symm (ocast R hu hv f) = f := by
  subst hu hv
  rfl

/-- Slot twists of maps equal up to equalities of their words are equal up to the same equalities. -/
theorem heq_otwist_words (g : R.Perms) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    {f' : R.OMap u' v'} (h : HEq f f') : HEq (otwist laws g f) (otwist laws g f') :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.heq_otwist_of laws g hu hv h

/-- **A projection absorbing the adjoint of a twist followed by the twist**, read on words: from the identity of
opened maps `e (T T†) = e`, for maps equal to `T` and `e` up to equalities of their words. -/
theorem wordRd_adj_comp_absorb {h u v : List (Fin R.letters)} {T : R.OMap u v} {e : R.OMap v v} (Θ E : R.OMap h h)
    (hu : u = h) (hv : v = h) (hΘ : HEq Θ T) (hE : HEq E e) (hT : R.OBimod laws T) (he : R.OBimod laws e)
    (key : ocomp laws e (ocomp laws T (oadj laws T)) = e) :
    (wordDagger laws).adjoint (wordRd laws Θ) ≫ wordRd laws Θ ≫ wordRd laws E = wordRd laws E := by
  subst hu hv
  obtain rfl := eq_of_heq hΘ
  obtain rfl := eq_of_heq hE
  have k := congrArg (wordRd laws) key
  rw [wordRd_ocomp laws (obimod_ocomp hT (obimod_oadj laws hT)) he, wordRd_ocomp laws (obimod_oadj laws hT) hT,
    wordRd_oadj laws hT] at k
  simpa only [Category.assoc] using k

namespace RecordVacua

variable {X : RecordVacua laws} {d : Fin R.letters}

/-- The base identity on the host word of a vacuum from the base identity on the juxtaposed block words. -/
theorem hbase_ocast (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d]) (h : List (Fin R.letters))
    (hH : h = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {E₀ θ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    (hbase : ocomp laws θ₀ (oadj laws (OPairing.obend
      (OPairing.host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl)
      (OPairing.host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl) E₀)) =
      ocomp laws E₀ θ₀) :
    ocomp laws (ocast R hH.symm hH.symm θ₀) (oadj laws (OPairing.obend (OPairing.host O₁ O₂ h hH)
      (OPairing.host O₁ O₂ h hH) (ocast R hH.symm hH.symm E₀))) =
      ocomp laws (ocast R hH.symm hH.symm E₀) (ocast R hH.symm hH.symm θ₀) := by
  subst hH
  exact hbase

/-- **The twisted mirror of the projection of a vacuum from the base identity on the juxtaposed block words**
(Lemmas 15.16 and 15.17): the slot twist by `g` of maps `E₀`, `θ₀` of the two blocks `[d, dᵛ, d, dᵛ]`, moved to
the host word of the vacuum. -/
theorem mateAdjoint_rE_twist_of_blockBase (O₁ : OPairing laws [d] [R.dual d]) (O₂ : OPairing laws [R.dual d] [d])
    (g : R.Perms) (h₁ : O₁.Fixed g) (h₂ : O₂.Fixed g) (v : X.V)
    (hH : X.host v = [d, R.dual d, d, R.dual d, d, R.dual d, d, R.dual d])
    {E₀ θ₀ : R.OMap ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])
      ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d])}
    (hE₀ : R.OBimod laws E₀) (hθ₀ : R.OBimod laws θ₀)
    (he : X.e v = otwist laws g (ocast R hH.symm hH.symm E₀))
    (hbase : ocomp laws θ₀ (oadj laws (OPairing.obend
      (OPairing.host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl)
      (OPairing.host O₁ O₂ ([d, R.dual d, d, R.dual d] ++ [d, R.dual d, d, R.dual d]) rfl) E₀)) =
      ocomp laws E₀ θ₀) :
    mateAdjoint (wordDagger laws) (X.hostSelfPairing d O₁.P O₂.P v hH) (X.hostSelfPairing d O₁.P O₂.P v hH) (X.rE v) ≫
        wordRd laws (otwist laws g (ocast R hH.symm hH.symm θ₀)) =
      wordRd laws (otwist laws g (ocast R hH.symm hH.symm θ₀)) ≫ X.rE v :=
  mateAdjoint_rE_twist_of_base (X := X) O₁ O₂ g h₁ h₂ v hH (obimod_ocast _ _ hE₀) (obimod_ocast _ _ hθ₀) he
    (hbase_ocast O₁ O₂ (X.host v) hH hbase)

end RecordVacua

end RecordDatum

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.VacY Notation.ExtY Notation.LiftsY_2 Notation.URealY_2 Notation.FixY_2 Notation.HutY_2 Notation.PassY
  Notation.Rb_3 Notation.lawsb_3 Notation.AWY

set_option hygiene false in
set_option quotPrecheck false in
local notation "θB" => RecordDatum.ocast (Rn)
  (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
  (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm (cellTwistRec Y N R' X E hK hO)

open scoped Notation.B4 Notation.O₁n Notation.O₂n Notation.O₁b_O₂b

set_option hygiene false in
set_option quotPrecheck false in
local notation "EtfR" => RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO true)
  (cellVacIdRec Y N R' X E hK hO false)

/-- **The realized projection of the uncut host is the tensor of the realized projections of its two blocks**
(Lemma 15.16), up to the identification of the record word of the host with the juxtaposed block words. -/
theorem cellHostE_whole_heq :
    HEq (cellHostE Y N R' X E hK hO (wholeHostCode Y)) (EtfR) := by
  have h1 : InducedCategory.Hom.hom (𝟙 (blockWord Y true)) ∈ (EActY).actual := (EActY).id_mem _
  have h2 : InducedCategory.Hom.hom (𝟙 (blockWord Y false)) ∈ (EActY).actual := (EActY).id_mem _
  have e := realNat_tensorHom Y N R' X E hK hO h1 h2
  have k : ∀ (f : blockWord Y true ⊗ blockWord Y false ⟶ blockWord Y true ⊗ blockWord Y false)
      (hf : InducedCategory.Hom.hom f ∈ (EActY).actual), f = 𝟙 _ →
      HEq (cellHostE Y N R' X E hK hO (wholeHostCode Y)) (realNat Y N R' X E hK hO f hf) := by
    intro f hf hf1
    subst hf1
    exact HEq.rfl
  exact (k _ (actual_tensorHom_cell Y h1 h2) (MonoidalCategory.id_tensorHom_id _ _)).trans
    ((heq_of_eq e).trans (RecordDatum.heq_ocast _ _ _))

/-- **The realized native twist absorbs `e_f ⊗ e_t` on its source** (functoriality of the realization). -/
theorem cellTwist_absorb_source :
    RecordDatum.ocomp (RLaws) (θB) (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO false)
      (cellVacIdRec Y N R' X E hK hO true)) = θB := by
  have hf : InducedCategory.Hom.hom (𝟙 (blockWord Y false)) ∈ (EActY).actual := (EActY).id_mem _
  have ht : InducedCategory.Hom.hom (𝟙 (blockWord Y true)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y hf ht
  have t := realNat_tensorHom Y N R' X E hK hO hf ht
  have t' := (congrArg (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm) t).trans
    (RecordDatum.ocast_symm_ocast _ _ _)
  have c := RecordDatum.ocomp_ocast_ocast_all (laws := RLaws)
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm (cellTwistRec Y N R' X E hK hO)
    (realNat Y N R' X E hK hO (𝟙 (blockWord Y false) ⊗ₘ 𝟙 (blockWord Y true)) hT)
  have r := ocomp_realNat Y N R' X E hK hO hT (cellTwistMap_actual Y)
  have e : (𝟙 (blockWord Y false) ⊗ₘ 𝟙 (blockWord Y true)) ≫ cellTwistMap Y = cellTwistMap Y := by
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp]
  have r2 := realNat_of_eq Y N R' X E hK hO e ((EActY).comp_mem hT (cellTwistMap_actual Y)) (cellTwistMap_actual Y)
  exact (congrArg (RecordDatum.ocomp (RLaws) (θB)) t'.symm).trans
    (c.trans (congrArg (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
      (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm) (r.trans r2)))

/-- **The realized native twist absorbs `e_t ⊗ e_f` on its target** (functoriality of the realization). -/
theorem cellTwist_absorb_target :
    RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (cellVacIdRec Y N R' X E hK hO true)
      (cellVacIdRec Y N R' X E hK hO false)) (θB) = θB := by
  have hf : InducedCategory.Hom.hom (𝟙 (blockWord Y false)) ∈ (EActY).actual := (EActY).id_mem _
  have ht : InducedCategory.Hom.hom (𝟙 (blockWord Y true)) ∈ (EActY).actual := (EActY).id_mem _
  have hT := actual_tensorHom_cell Y ht hf
  have t := realNat_tensorHom Y N R' X E hK hO ht hf
  have t' := (congrArg (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm) t).trans
    (RecordDatum.ocast_symm_ocast _ _ _)
  have c := RecordDatum.ocomp_ocast_ocast_all (laws := RLaws)
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm
    (realNat Y N R' X E hK hO (𝟙 (blockWord Y true) ⊗ₘ 𝟙 (blockWord Y false)) hT) (cellTwistRec Y N R' X E hK hO)
  have r := ocomp_realNat Y N R' X E hK hO (cellTwistMap_actual Y) hT
  have e : cellTwistMap Y ≫ (𝟙 (blockWord Y true) ⊗ₘ 𝟙 (blockWord Y false)) = cellTwistMap Y := by
    rw [MonoidalCategory.id_tensorHom_id, Category.comp_id]
  have r2 := realNat_of_eq Y N R' X E hK hO e ((EActY).comp_mem (cellTwistMap_actual Y) hT) (cellTwistMap_actual Y)
  exact (congrArg (fun A => RecordDatum.ocomp (RLaws) A (θB)) t'.symm).trans
    (c.trans (congrArg (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm
      (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm) (r.trans r2)))

/-- The realized projection of a block is self-adjoint. -/
theorem cellVacIdRec_oadj (b : Bool) :
    RecordDatum.oadj (RLaws) (cellVacIdRec Y N R' X E hK hO b) = cellVacIdRec Y N R' X E hK hO b := by
  have hid : InducedCategory.Hom.hom (𝟙 (blockWord Y b)) ∈ (EActY).actual := (EActY).id_mem _
  exact (oadj_realNat Y N R' X E hK hO hid ((EActY).adjoint_mem hid)).trans
    (realNat_of_eq Y N R' X E hK hO ((AWY).adjoint_id (blockWord Y b)) _ hid)

variable (snake : (Rn).Snake) (hNe : ∀ b, CellNatural Y N R' X E (𝟙 (blockWord Y b)))
  (hNκ : CellNatural Y N R' X E (cellTwistMap Y))

include hNe hNκ in
set_option maxHeartbeats 800000 in
/-- **The base identity of the twisted mirror of the projection of the host** (Lemmas 15.16 and 15.17): when each
realized block projection is its own mate for the nested cap of the block word, the adjoint of the bend of `e_t ⊗ e_f`
through the nested pairing of the host, followed by the realized native twist, is the twist followed by `e_t ⊗ e_f`. -/
theorem cellTwist_hbase (hEt : ∀ b, CellVacSelfMate Y N R' X E hK hO snake b) :
    RecordDatum.ocomp (RLaws) (θB) (RecordDatum.oadj (RLaws) (RecordDatum.OPairing.obend
      (RecordDatum.OPairing.host (O₁n) (O₂n) ((B4) ++ (B4)) rfl)
      (RecordDatum.OPairing.host (O₁n) (O₂n) ((B4) ++ (B4)) rfl) (EtfR))) =
      RecordDatum.ocomp (RLaws) (EtfR) (θB) := by
  have hEb : ∀ b, (Rn).OBimod (RLaws) (cellVacIdRec Y N R' X E hK hO b) := fun b =>
    obimod_realNat Y N R' X E hK hO ((EActY).id_mem _) (hNe b)
  have hθ : (Rn).OBimod (RLaws) (θB) :=
    RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (cellTwistMap_actual Y) hNκ)
  exact RecordDatum.OPairing.hbase_of_blocks (O₁n) (O₂n) (hEb true) (hEb false)
    (cellVacIdRec_oadj Y N R' X E hK hO true)
    (cellVacIdRec_oadj Y N R' X E hK hO false) (hEt true) (hEt false) hθ
    (cellTwist_absorb_source Y N R' X E hK hO) (cellTwist_absorb_target Y N R' X E hK hO)

include hNe hNκ in
set_option maxHeartbeats 800000 in
/-- **The base identity of the twisted mirror at the bent datum**, which differs from the datum with the wire only in
its coupons. -/
theorem cellTwist_hbase_bend (hEt : ∀ b, CellVacSelfMate Y N R' X E hK hO snake b) :
    RecordDatum.ocomp (lawsb) (θB) (RecordDatum.oadj (lawsb) (RecordDatum.OPairing.obend
      (RecordDatum.OPairing.host (O₁b) (O₂b)
        ([cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true)] ++
          [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true)]) rfl)
      (RecordDatum.OPairing.host (O₁b) (O₂b)
        ([cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true)] ++
          [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true)]) rfl) (EtfR))) =
      RecordDatum.ocomp (lawsb) (EtfR) (θB) := by
  kernel_exact cellTwist_hbase Y N R' X E hK hO snake hNe hNκ hEt

include hNe hNκ in
set_option maxHeartbeats 800000 in
/-- **The twisted mirror of the projection of a vacuum of the host of the cell** (Lemmas 15.16 and 15.17): for a vacuum
at the bent datum whose projection is the slot twist by `g` of the realized projection of the uncut host, the adjoint of
the mate of its projection for the nested self-pairing of its host, followed by the slot twist of the realized native
twist, is the twist followed by the projection. -/
theorem cellTwist_mateAdjoint_rE (hEt : ∀ b, CellVacSelfMate Y N R' X E hK hO snake b)
    {Xv : RecordDatum.RecordVacua (lawsb)} (g : (Rb).Perms) (w : Xv.V)
    (hH : Xv.host w = [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true),
      cw true, (Rb).dual (cw true)])
    (he : HEq (Xv.e w) (RecordDatum.otwist (lawsb) g (cellHostE Y N R' X E hK hO (wholeHostCode Y)))) :
    mateAdjoint (RecordDatum.wordDagger (lawsb)) (Xv.hostSelfPairing (cw true) (O₁b).P (O₂b).P w hH)
        (Xv.hostSelfPairing (cw true) (O₁b).P (O₂b).P w hH) (Xv.rE w) ≫
        RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) g (RecordDatum.ocast (Rb) hH.symm hH.symm (θB))) =
      RecordDatum.wordRd (lawsb) (RecordDatum.otwist (lawsb) g (RecordDatum.ocast (Rb) hH.symm hH.symm (θB))) ≫
        Xv.rE w := by
  have hEb : ∀ b, (Rn).OBimod (RLaws) (cellVacIdRec Y N R' X E hK hO b) := fun b =>
    obimod_realNat Y N R' X E hK hO ((EActY).id_mem _) (hNe b)
  have hE₀ : (Rb).OBimod (lawsb) (EtfR) :=
    obimod_bendDatum N R' X E (RecordDatum.obimod_otensor (hEb true) (hEb false))
  have hθ : (Rb).OBimod (lawsb) (θB) := obimod_bendDatum N R' X E
    (RecordDatum.obimod_ocast _ _ (obimod_realNat Y N R' X E hK hO (cellTwistMap_actual Y) hNκ))
  have hX : HEq (cellHostE Y N R' X E hK hO (wholeHostCode Y)) (RecordDatum.ocast (Rb) hH.symm hH.symm (EtfR)) :=
    (cellHostE_whole_heq Y N R' X E hK hO).trans (RecordDatum.heq_ocast hH.symm hH.symm (EtfR)).symm
  have he' : Xv.e w = RecordDatum.otwist (lawsb) g (RecordDatum.ocast (Rb) hH.symm hH.symm (EtfR)) :=
    eq_of_heq (he.trans (RecordDatum.heq_otwist_words g (rfl.trans hH.symm) (rfl.trans hH.symm) hX))
  have h₁ := RecordDatum.OPairing.fixed_ofLetter (laws := lawsb) (snake_bend N R' X E snake) (cw true) g
  have h₂ := RecordDatum.OPairing.fixed_dualLetter (laws := lawsb) (snake_bend N R' X E snake) (d := cw true) rfl g
  exact RecordDatum.RecordVacua.mateAdjoint_rE_twist_of_blockBase (X := Xv) (O₁b) (O₂b) g h₁ h₂ w hH hE₀ hθ he'
    (cellTwist_hbase_bend Y N R' X E hK hO snake hNe hNκ hEt)

include hNe hNκ in
set_option maxHeartbeats 800000 in
/-- **The twisted mirror of the projection of a vacuum of the host of the cell, for a map equal to the slot twist of
the realized native twist** up to the identification of the words (Lemmas 15.16 and 15.17). -/
theorem cellTwist_mateAdjoint_rE_heq (hEt : ∀ b, CellVacSelfMate Y N R' X E hK hO snake b)
    {Xv : RecordDatum.RecordVacua (lawsb)} (g : (Rb).Perms) (w : Xv.V)
    (hH : Xv.host w = [cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true), cw true, (Rb).dual (cw true),
      cw true, (Rb).dual (cw true)])
    (he : HEq (Xv.e w) (RecordDatum.otwist (lawsb) g (cellHostE Y N R' X E hK hO (wholeHostCode Y))))
    (Θ : (Rb).OMap (Xv.host w) (Xv.host w))
    (hΘ : HEq Θ (RecordDatum.otwist (lawsb) g (cellTwistRec Y N R' X E hK hO))) :
    mateAdjoint (RecordDatum.wordDagger (lawsb)) (Xv.hostSelfPairing (cw true) (O₁b).P (O₂b).P w hH)
        (Xv.hostSelfPairing (cw true) (O₁b).P (O₂b).P w hH) (Xv.rE w) ≫ RecordDatum.wordRd (lawsb) Θ =
      RecordDatum.wordRd (lawsb) Θ ≫ Xv.rE w := by
  have hu : cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true) = Xv.host w :=
    (cellWord_tensor Y N R' X E (blockWord Y false) (blockWord Y true)).symm.trans hH.symm
  have hv : cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) = Xv.host w :=
    (cellWord_tensor Y N R' X E (blockWord Y true) (blockWord Y false)).symm.trans hH.symm
  have hκ : HEq (cellTwistRec Y N R' X E hK hO) (RecordDatum.ocast (Rb) hH.symm hH.symm (θB)) :=
    (RecordDatum.heq_ocast _ _ _).symm.trans (RecordDatum.heq_ocast hH.symm hH.symm (θB)).symm
  have hΘ' : Θ = RecordDatum.otwist (lawsb) g (RecordDatum.ocast (Rb) hH.symm hH.symm (θB)) :=
    eq_of_heq (hΘ.trans (RecordDatum.heq_otwist_words g hu hv hκ))
  rw [hΘ']
  exact cellTwist_mateAdjoint_rE Y N R' X E hK hO snake hNe hNκ hEt g w hH he

include hNκ in
set_option maxHeartbeats 800000 in
/-- **The adjoint of the twist followed by the twist is absorbed by the projection of every vacuum**
(Lemmas 15.16 and 15.17), read on words, for maps equal to the slot twists of the realized native
twist and of the realized projection of
the uncut host up to the identification of the words: the premise `hθE` of the mirror up to the twist. -/
theorem cellTwist_adj_comp_rE (hNeW : CellNatural Y N R' X E (CellWordCode.eOf (wholeHostCode Y)))
    {Xv : RecordDatum.RecordVacua (lawsb)} (O : RecordDatum.SlotOrbit (Rb)) (p : O.V) (w : Xv.V)
    (hu : cellWord Y N R' X E (blockWord Y false ⊗ blockWord Y true) = Xv.host w)
    (hv : cellWord Y N R' X E (blockWord Y true ⊗ blockWord Y false) = Xv.host w)
    (Θ : (Rb).OMap (Xv.host w) (Xv.host w)) (hΘ : HEq Θ (cellTwistTheta Y N R' X E hK hO O p))
    (he : HEq (Xv.e w) (O.mapAt (lawsb) (cellHostE Y N R' X E hK hO (wholeHostCode Y)) p)) :
    (RecordDatum.wordDagger (lawsb)).adjoint (RecordDatum.wordRd (lawsb) Θ) ≫ RecordDatum.wordRd (lawsb) Θ ≫
      Xv.rE w = Xv.rE w := by
  have hT : (Rb).OBimod (lawsb) (cellTwistTheta Y N R' X E hK hO O p) :=
    RecordDatum.obimod_otwist (lawsb) _ (obimod_bendDatum N R' X E
      (obimod_realNat Y N R' X E hK hO (cellTwistMap_actual Y) hNκ))
  have hE : (Rb).OBimod (lawsb) (O.mapAt (lawsb) (cellHostE Y N R' X E hK hO (wholeHostCode Y)) p) :=
    RecordDatum.obimod_otwist (lawsb) _ (obimod_bendDatum N R' X E
      (obimod_cellHostE Y N R' X E hK hO (wholeHostCode Y) hNeW))
  exact RecordDatum.wordRd_adj_comp_absorb (laws := lawsb) Θ (Xv.e w) hu hv hΘ he hT hE
    (mapAt_cellHostE_twistTheta_adj Y N R' X E hK hO (wholeHostCode Y) O p)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
