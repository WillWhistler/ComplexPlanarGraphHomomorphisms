module

public import SymPlGH.Paper.Section17EntriesQCutTables
public import SymPlGH.Paper.Section17SlotFormQPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutAssemblyQGauge
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQSplitDataExistOf
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutQTSlotTablesOf

/-!
# Lemma 17.27 for Clifford summands at the cut

At every presentation of the normal form with record tags and inputs at the cut whose corners of `A` carry a
multiplicity other than one, the face entries of the records assembly of type Q carry the data of the proof of Lemma
17.27 for Clifford summands (`entriesInternalsQ_at_cut`). The assembly is that of
`cutAssemblyQFaceExists_of_gauge`, at the tables of type Q over the split data (`cutQTablesAt`) of the T-frame of the
inputs of the alphabet data of the slot frames at the cut; the data of the closed last test at its local matrices are
`cutQLastLabelDataAt`, and the kinds of the entries of the tables have their caps first: the coupon and reader
programs (`kindsCapsFirst_progsLc`), the pure cups and their mirrors (`kindsCapsFirst_qTMA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Paper.Section17Slots
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry
open SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open SymPlGH.OrderedCoordinateMatrix Matrix
open scoped Matrix Kronecker

/-- **Indexed entries keep the property of their entries** when the index does not change the kind. -/
theorem kindsCapsFirst_mapIdx {α β : Type} (k : α → Fin 4) (k' : β → Fin 4) (f : ℕ → α → β)
    (hf : ∀ i a, k' (f i a) = k a) {L : List α} (h : KindsCapsFirst k L) : KindsCapsFirst k' (L.mapIdx f) := by
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := h
  refine ⟨L₁.mapIdx f, L₂.mapIdx fun i => f (i + L₁.length), List.mapIdx_append, ?_, ?_⟩
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hb
    rw [hf]
    exact h₁ _ (List.getElem_mem hi)
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hb
    rw [hf]
    exact h₂ _ (List.getElem_mem hi)

section Progs

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d nJ : ℕ} [NeZero d]

/-- **The programs of the coupons and the readers over the labelled letters have their caps first.** -/
theorem kindsCapsFirst_progsLc (c : Fin (withReaders T.signature).coupons) :
    KindsCapsFirst (fun e : LocalEntry (lettersOfL 2 (closedSlots N T) d nJ)
      (closedSlots N T * posBound ρ roleOf (d := d)) => e.1.1) (progsLc ρ roleOf (d := d) (nJ := nJ) c) := by
  refine Fin.addCases (motive := fun c => KindsCapsFirst _ (progsLc ρ roleOf (d := d) (nJ := nJ) c))
    (fun c' => ?_) (fun x => ?_) c
  · simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc]
    exact kindsCapsFirst_mapIdx (fun e : LocalEntry (closedSlotLetters N T d) (closedSlots N T) => e.1.1)
      (fun e : LocalEntry (lettersOfL 2 (closedSlots N T) d nJ) (closedSlots N T * posBound ρ roleOf (d := d)) =>
        e.1.1) _ (fun _ _ => rfl) (couponLCP_kinds ρ roleOf c')
  · simp only [progsLc, couponsWithReaders, Fin.addCases_right, readerLLc]
    exact kindsCapsFirst_map _ _ (readerLC_kinds ρ x)

end Progs

section Assembly

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype
attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq
attribute [local instance] CutRecordCore.gG CutRecordCore.fG CutRecordCore.dG CutRecordCore.fJ CutRecordCore.dJ
  CutRecordCore.aG CutRecordCore.nD CutRecordCore.fGy CutRecordCore.dGy CutRecordCore.nB CutRecordCore.fBlk
  CutRecordCore.dBlk
attribute [local instance] CutQCoords.grp CutQCoords.deq CutQCoords.nz CutQTables.nzR CutQTables.nzT

set_option maxHeartbeats 100000000 in
/-- **Lemma 17.27 for Clifford summands at the cut**: at every presentation of the normal form with record tags
and inputs at the cut whose corners of `A` carry a multiplicity other than one, the face entries of the records
assembly of type Q carry the data of the proof of Lemma 17.27 (`EntriesInternalsQ`). -/
theorem entriesInternalsQ_at_cut {q : ℕ} {P : Presentation q}
    {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
    {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
    {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
    (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀) (I : CutRecordInputs T) (hμ1 : I.μ ≠ 1) :
    ∃ E : FaceEntries P, Nonempty (EntriesInternalsQ E) := by
  have hμ : I.μ = 2 := I.hμ12.resolve_left hμ1
  have hμ : I.μ = 2 := I.hμ12.resolve_left hμ1
  -- a coherent matrix-unit gauge of type Q on a first record field
  obtain ⟨R₁⟩ := nonempty_physRecordField_cover T ∅ I.htag fun z hz => absurd hz (Finset.notMem_empty z)
  obtain ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX, hGQ₁⟩ :=
    cut_gauge_q_exists_at T I hμ R₁
  -- the final record field, covering the numbers of the assembly, with its section on the range of its embedding
  obtain ⟨R₀⟩ := nonempty_physRecordField_cover T (cutNumsQ T I R₁ V) I.htag fun z hz =>
    (Finset.mem_insert.mp hz).elim (fun h => h ▸ (Complex.isIntegral_I ℚ).isAlgebraic)
      (isAlgebraic_of_mem_cutNumsR T I R₁ V hGQ₁.alg z)
  obtain ⟨R, hRf⟩ : ∃ R : PhysRecordField P (physCover T (cutNumsQ T I R₁ V)),
      ∀ z ∈ RingHom.fieldRange R.L.complexEmbedding, R.L.complexEmbedding (R.f z) = z :=
    ⟨R₀.withRange, fun z hz => rangeSection_spec R₀.L.complexEmbedding hz⟩
  have hGQR : ∀ z ∈ cutNumsQ T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => PhysRecordField.mem_range R (Finset.mem_union_right _ hz)
  have hGR : ∀ z ∈ cutNumsR T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGQR z (Finset.mem_insert_of_mem hz)
  have hG : ∀ z ∈ cutNums T I R₁ V, z ∈ RingHom.fieldRange R.L.complexEmbedding :=
    fun z hz => hGR z (Finset.mem_union_left _ (Finset.mem_union_left _ hz))
  let G : CutQGauge I hμ R := ⟨V, famA, multA, rowA, colA, blkX, rowX, colX, multX, liveX, πX,
    cutGaugeQ_of_field I hμ R R₁ hGQ₁⟩
  have hE : CutQEntries I R V :=
    ⟨hRf, cutNums_V T I R₁ V hG, fun a x w h l m => cutNums_J T I R₁ V hG a x w h l m, cutNums_U T I R₁ V hG,
      cutNums_C T I R₁ V hG R, fun x b c v => cutNums_Q T I R₁ V hG x b c v,
      fun x => hGR _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ x)))),
      fun x l m i j => hGR _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _,
          mem_entrySet _ i j⟩⟩⟩)), hGQR _ (Finset.mem_insert_self _ _)⟩
  -- the data of type Q at the tables over the split data
  obtain ⟨s, φ, hst⟩ := cut_q_twists_exist T I hμ
  obtain ⟨d⟩ := cutQSplitDataExist_of cut_q_twist_port_laws T I hμ R G hE s φ hst (cutQBitLaws_of_twists I hμ hst R)
  have hRI := hE.hRf _ hE.hIK
  obtain ⟨Rd⟩ := cut_q_cup_secs_exist T I hμ R G d
  obtain ⟨Ec⟩ := cut_q_cup_sectors_exist T I hμ R G d
  obtain ⟨Ad⟩ := cutQTAlphabetDataExist_of (cutQTSlotFramesExist_of_tables cut_qt_slot_tables_exist) T I hμ R hRI G d Rd Ec
  haveI : NeZero (cutQTablesAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad))).sdT :=
    (cutQTablesAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad))).nzT
  haveI : NeZero (cutQTablesAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad))).Rq :=
    (cutQTablesAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad))).nzR
  exact exists_entriesInternalsQ_cutRecord T I R hE.hRf V G.gauge.unitary hE.hVK hE.hJK hE.hGK hE.hQK hE.hPK
    (cutQTablesAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad)))
    (cutQLastLabelDataAt d hRI Rd Ec (cutQTFrameOf d Rd.rdS Ec.εCup (cutQTFrameInputsOf (d := d) Ad)))
    (fun o => kindsCapsFirst_qTMA _ _ _ _ _ _ _ _ _ _ _ _
      (fun c => kindsCapsFirst_map _ _ (kindsCapsFirst_progsLc _ _ c)) o)

end Assembly

end SymPlGH.Paper.Section17
