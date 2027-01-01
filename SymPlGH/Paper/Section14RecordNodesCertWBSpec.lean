module

public import SymPlGH.Paper.Section14RecordNodesCertWBStages
public import SymPlGH.Paper.Section14RecordNodesWBMove
public import SymPlGH.Paper.Section14RecordNodesShadedBigonFinal
public import SymPlGH.Paper.Section14RecordMoveWBTermVisitStateFacts
public import SymPlGH.Paper.Section14OpenUnmarkedCanonClean
public import SymPlGH.Paper.Section14RecordMoveCleanTransfer

/-!
# The host visit and the merge of the unshaded bigon write every node for consecutive items (Lemma 14.39 (b))

A stage whose nodes are all written for consecutive items of the records at its two ends writes every node for
consecutive items (`Record.nodesConsecutive_of_stage`). At the record before the host visit, and at that before the
merge, every side of every crossing is read (`Record.crossSides_read`, from the cleaned state the record describes),
so the host visit (`wbVisitNodes_visitRec`) and the merge with the dead root closed (`wbMergeNodes_mergeCloseRoot`)
write every node for consecutive items.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item
open SymPlGH.Paper.Section14OpenUnmarked

/-- **A stage written for the records at its two ends writes every node for consecutive items.** -/
theorem Record.nodesConsecutive_of_stage {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r r' : Record}
    (hp : r.program <+: r'.program) (h : StageWritten K (r :: ([] ++ [r'])) r r') :
    Record.NodesConsecutive Cat K r r' :=
  ⟨hp, [], by simp, h⟩

/-- **A record describing a cleaned state with the unmarked invariant reads the far side of every crossing.** -/
theorem Record.farSidesRead_of_denotes {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
    [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt} (hd : DenotesE Kt K r nm e st)
    (hu : UInv Kt letters decs PM st) (hng : NoGhost st) (hs : StageInv K letters r) : r.FarSidesRead :=
  fun t ht c hc => Record.crossSides_read hd hu hng hs t ht c hc true

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {Kt : OpenKit} {K : RecordKit} {letters : List ℕ}
  {decs : Bool → List ℕ} {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {vac : Letter → ℕ → ℂ}

/-- **The host visit writes every node for consecutive items** (Lemma 14.39 (b)). -/
theorem wbVisitNodes_visitRec
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f)) :
    WBVisitNodes Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) (Record.visitRec ops₀) := by
  intro _ _ _ laws wl _ _ _ _ _ Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hs _ _ _ _ _ _ _ _
  obtain ⟨hoS, -, -, -, -, -, -, -, -⟩ := wbVacOut_start (K := K) laws wl hu hcl hp spot hoi h hexp
  obtain ⟨dsc, hpc⟩ := wbClear_pieces Kt (st := st.liftAt c) d (show (st.liftAt c).pieces = [.face ds] from hp)
  have hps : (wbVacOut Kt vac st c d τ).1.pieces = [.face dsc] := (wbVacOut_pieces st c d τ).trans hpc
  have huS : UInv Kt letters decs PM (wbVacOut Kt vac st c d τ).1.strip := OState.uinv_strip hoS.inv hoS.supply hps
  have huc : UInv Kt letters decs PM ((wbVacOut Kt vac st c d τ).1.strip.clean₃ Kt) := uinv_clean₃' huS hps
  have hfs : r.FarSidesRead := Record.farSidesRead_of_denotes hD huc (clean_clean₃ Kt _).1 hs
  obtain ⟨hpre, -⟩ := visitRec_nodes (ops := ops₀) r (e d).val (N := r.program.length)
  exact Record.nodesConsecutive_of_stage hpre (visitStage_nodeWritten ops₀ r (e d).val (by simp)
    fun hQ => ⟨r, by simp, Record.visitPQ_readsNode hfs (e d).val hQ⟩)

/-- **The merge with the dead root closed writes every node for consecutive items** (Lemma 14.39 (b)). -/
theorem wbMergeNodes_mergeCloseRoot
    (ops₀ : KitFormOps K Kt letters (fun s b => K.bank s (K.wire b)) (fun v => K.gen v.src v.tgt v.f))
    (VOut : ∀ {E : Type} [Fintype E] [DecidableEq E], OState E → E → E → NFTerm → Record → Naming → ℕ → Bool → Prop) :
    WBMergeNodes Cat Kt K letters decs PM vac (fun s => s.strip.clean₃ Kt) VOut
      (fun vis r i => r.mergeCloseRoot ops₀ i vis) := by
  intro _ _ _ laws wl _ _ _ _ _ Dt _ _ st r nm e ds c d τ hu hcl hp spot hoi h hexp hD hs _ _ vis _ _ _ _
  obtain ⟨-, -, -, huc, -⟩ := wbVisitOut_visitFacts (K := K) laws wl hu hcl hp spot hoi h hexp
  have hfs : r.FarSidesRead := Record.farSidesRead_of_denotes hD huc (clean_clean₃ Kt _).1 hs
  obtain ⟨hpre, -⟩ := r.mergeCloseRoot_nodes ops₀ (e d).val vis (N := r.program.length) le_rfl
  exact Record.nodesConsecutive_of_stage hpre (mergeStage_nodeWritten ops₀ r (e d).val vis (by simp)
    fun ρ hρ => ⟨r, by simp, Record.mgRoot_readsNode hfs (e d).val vis ρ hρ⟩)

end SymPlGH.Paper.Section14Record
