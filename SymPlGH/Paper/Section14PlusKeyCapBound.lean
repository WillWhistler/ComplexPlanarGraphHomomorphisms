module

public import SymPlGH.Paper.Section14PlusDiscRotPortsPlus
public import SymPlGH.Paper.Section14PlusDiscVarRunC1
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeExpOKConcrete

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Composite
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record
  SymPlGH.TwoSorted FieldReaderCycle SymPlGH.Paper.MovingNames SymPlGH.Evaluation.Summation
open SymPlGH.Problem.CaiChen SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
  SymPlGH.Paper.WireSystemRoute


section General

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

private theorem c1Cap_id_not_mem (ps : List (ℕ × Bool)) (o m : ℕ) (qp : ℕ × Bool) :
    (m, CExpr.cap qp) ∉ leavesFrom (Cat.idPorts ws ps) o := by
  induction ps generalizing o with
  | nil => simp [PlusCatalogue.idPorts, leavesFrom]
  | cons p ps ih =>
    cases ps with
    | nil => simp [PlusCatalogue.idPorts, leavesFrom]
    | cons q qs =>
      rw [PlusCatalogue.idPorts, leavesFrom, List.mem_append] <;> [skip; simp]
      exact fun h => ih _ (h.resolve_left (by simp [leavesFrom]))

theorem c1Cap_mem_capPorts (ps : List (ℕ × Bool)) {o m : ℕ} {qp : ℕ × Bool}
    (hcap : (m, CExpr.cap qp) ∈ leavesFrom (Cat.capPorts ws ps) o) : qp ∈ ps := by
  induction ps generalizing o with
  | nil => simp [PlusCatalogue.capPorts, leavesFrom] at hcap
  | cons p ps ih =>
    cases ps with
    | nil =>
      have h : m = o ∧ qp = p := by simpa [PlusCatalogue.capPorts, leavesFrom] using hcap
      exact List.mem_singleton.mpr h.2
    | cons q qs =>
      rw [PlusCatalogue.capPorts, leavesFrom, List.mem_append] at hcap <;> [skip; simp]
      rcases hcap with hcap | hcap
      · rw [leavesFrom, List.mem_append, leavesFrom, List.mem_append] at hcap
        have h : (m, CExpr.cap qp) ∈ leavesFrom (CExpr.cap p : CExpr P.R.signature)
            (o + leafCount (Cat.idPorts ws (dualPorts (q :: qs)))) :=
          (hcap.resolve_left (c1Cap_id_not_mem Cat ws _ _ _ _)).resolve_right
            (c1Cap_id_not_mem Cat ws _ _ _ _)
        have hp : m = o + leafCount (Cat.idPorts ws (dualPorts (q :: qs))) ∧ qp = p := by
          simpa [leavesFrom] using h
        exact List.mem_cons.mpr (.inl hp.2)
      · exact List.mem_cons_of_mem _ (ih hcap)

theorem c1Cap_ports_bound (hold : Cat.OldWords ws) {c : List Item} (hall : c.all (itemIsNode ws) = true)
    {qp : ℕ × Bool} (hq : qp ∈ Cat.ports ws c) :
    qp.1 < Cat.n0 ws ∧ Cat.PortOK ws qp := by
  obtain ⟨it, hit, hq⟩ := List.mem_flatMap.mp hq
  have hn := List.all_eq_true.mp hall it hit
  cases it with
  | wire => contradiction
  | node p b =>
    have hp : p < ws.length := of_decide_eq_true hn
    have : qp = (Cat.flatAddr ws p, b) := List.mem_singleton.mp hq
    subst qp
    exact ⟨Cat.flatAddr_lt ws p hp, PlusCatalogue.portOK_flatAddr hold p hp b⟩

/-- An active slot in a rotated string has a one-letter leaf in the expanded pairing. -/
theorem c1Cap_slot_pos (hW : Cat.WordsListed ws) {ps : List (ℕ × Bool)} {j : ℕ}
    (hj : j < (Cat.pws ws ps).length) :
    0 < (portWordAt (Cat.plusProgram ws)
      ((Section14Composite.leafPorts Cat ws (Cat.pws ws ps)).getD j (0, false))).length := by
  have hj' : j < (Section14Composite.leafPorts Cat ws (Cat.pws ws ps)).length := by
    simpa only [Section14Composite.leafPorts, List.length_map] using hj
  rw [List.getD_eq_getElem _ _ hj', portWordAt_leafPorts_length Cat ws (pws_listedW Cat ws hW ps) _ (List.getElem_mem _)]
  exact Nat.one_pos

/-- A rotation moves a segment of the target of a body. Its items are all program nodes. -/
theorem c1Cap_cut_nodes {K : RecordKit} {r : Record} (hw : r.WellTyped K) (hl : r.ExprsLinear)
    (hs : ExprsTgtShape r.exprs) {a k : ℕ} {c₁ c₂ : List Item}
    (href : a ∈ r.exprs.flatMap ENode.bodyRefs)
    (hc : (r.exprLegs K a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂)) :
    c₁.all (itemIsNode r.program) = true := by
  obtain ⟨la, hla, hsp⟩ := Option.bind_eq_some_iff.mp hc
  have hnodes := exprLegs_tgt_nodeItems hl hs a
    (fun _ he => not_transport_of_bodyRefs hl hs href he) la.1 la.2 hla
  obtain ⟨_, tgt, ht, _, _, hin⟩ := hw a (Record.exprLegs_lt hla)
  rw [hla] at ht
  have et : la.2 = tgt := (Prod.mk.inj (Option.some.inj ht)).2
  have hcut : la.2 = c₁ ++ c₂ := (splitItems_spec r.program k la.2 _ hsp).1
  rw [List.all_eq_true]
  intro u hu
  have hm : u ∈ la.2 := hcut.symm ▸ List.mem_append_left c₂ hu
  obtain ⟨p,b,rfl⟩ := hnodes u hm
  simpa [itemIsNode, Item.InProgram] using hin _ (List.mem_append_right _ (et ▸ hm))

end General

attribute [local instance] Classical.propDecidable


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The catalogue of the expansion. -/
local notation "𝐂" => concreteCat X
/-- The kit of the records. -/
local notation "𝐊" => recordKit X Cp.tagPeriod
set_option maxHeartbeats 3000000

theorem c1Cap_close_bound {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i a n p : ℕ} (he : r.exprs[i]? = some (.close a n p))
    {j : ℕ} {z : Letter}
    (ha : (portWordAt (runWs X Cp r) ((𝐂).flatAddr r.program p, true))[j]? = some z) :
    (𝐂).flatAddr r.program p < (𝐂).n0 r.program ∧ (𝐂).isColour z = false := by
  have hF := runRecordFacts H h
  have hp : p < r.program.length := hF.covered _ (List.mem_of_getElem? he)
  have hold := (PlusCatalogue.portOK_flatAddr hF.oldWords p hp true).2 z (List.mem_of_getElem? ha)
  exact ⟨(𝐂).flatAddr_lt r.program p hp, plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X) hold z.2⟩

theorem c1Cap_body_bound {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {a k : ℕ} {c₁ c₂ : List Item}
    (href : a ∈ r.exprs.flatMap ENode.bodyRefs)
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    {oc m j : ℕ} {qp : ℕ × Bool} {z : Letter}
    (hcap : (m, CExpr.cap qp) ∈ leavesFrom ((𝐂).capPorts r.program ((𝐂).ports r.program c₁)) oc)
    (ha : (portWordAt (runWs X Cp r) qp)[j]? = some z) :
    qp.1 < (𝐂).n0 r.program ∧ (𝐂).isColour z = false := by
  have hF := runRecordFacts H h
  obtain ⟨-, -, -, -, hinv, -⟩ := H.concrete.pieces.outcome_spec h
  have hall := c1Cap_cut_nodes hF.value.typed hinv.exprLinear (H.concrete.pieces.outcome_tgtShape h) href hc
  obtain ⟨hw, hq⟩ := c1Cap_ports_bound 𝐂 r.program hF.oldWords hall (c1Cap_mem_capPorts 𝐂 r.program _ hcap)
  exact ⟨hw, plusCatalogue_isColour_old X (routeBlocks X) (routeBanks X)
    (hq.2 z (List.mem_of_getElem? ha)) z.2⟩

theorem c1Cap_rotate_bound {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i a k : ℕ} {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotate a k))
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    {oc m j : ℕ} {qp : ℕ × Bool} {z : Letter}
    (hcap : (m, CExpr.cap qp) ∈ leavesFrom ((𝐂).capPorts r.program ((𝐂).ports r.program c₁)) oc)
    (ha : (portWordAt (runWs X Cp r) qp)[j]? = some z) :
    qp.1 < (𝐂).n0 r.program ∧ (𝐂).isColour z = false :=
  c1Cap_body_bound X H h (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? he, by simp [ENode.bodyRefs]⟩)
    hc hcap ha

theorem c1Cap_rotMap_bound {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W) {x : Input D}
    {r : Record} {root : ℕ} (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {i tR tL a k : ℕ} {c₁ c₂ : List Item}
    (he : r.exprs[i]? = some (.rotMap tR tL a k))
    (hc : (r.exprLegs 𝐊 a).bind (fun la => splitItems r.program k la.2) = some (c₁, c₂))
    {oc m j : ℕ} {qp : ℕ × Bool} {z : Letter}
    (hcap : (m, CExpr.cap qp) ∈ leavesFrom ((𝐂).capPorts r.program ((𝐂).ports r.program c₁)) oc)
    (ha : (portWordAt (runWs X Cp r) qp)[j]? = some z) :
    qp.1 < (𝐂).n0 r.program ∧ (𝐂).isColour z = false :=
  c1Cap_body_bound X H h (List.mem_flatMap.mpr ⟨_, List.mem_of_getElem? he, by simp [ENode.bodyRefs]⟩)
    hc hcap ha

end SymPlGH.Paper.Section14Record
