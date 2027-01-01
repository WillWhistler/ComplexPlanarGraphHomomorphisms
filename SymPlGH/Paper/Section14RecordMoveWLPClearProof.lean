module

public import SymPlGH.Paper.Section14RecordMoveWLPClearDenotes
public import SymPlGH.Paper.Section14RecordMoveWLPClearPre
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvStage
public import SymPlGH.Paper.Section14RecordMoveClearVertexInvBound
public import SymPlGH.Paper.Section14RecordMoveWLPClear

/-!
# The clearing before the unshaded doubled leaf on records (Lemma 14.11, with Lemma 14.23)

For a kit whose maps read their trees locally and whose generated maps are closed, the record clearing before the
unshaded doubled leaf (`wlpClear`) has the properties the move needs (`wlpClearSpec_of`): it describes the cleaned
cleared lift (`wlpClear_denotesE`), keeps the invariants between the stages and the sound forms
(`Record.clearVertex_stageInv`), keeps the counts and grows the program, the expressions and the crossings within the
bounds (`Record.clearVertex_counts`, `Record.clearVertex_exprNodes`, `Record.clearVertex_crossings`), and is cleared
at the doubled leaf as the move reads it (`LeafPre.wlpClear_leafShape'`, `LeafPre.wlpClear_hubSplit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked
open SymPlGH.Decision.Even (PlaneMaps)

/-- **The crossings of the trees after the clearing of a vertex** grow by at most one for each leaf of the trees. -/
theorem Record.clearVertex_crossings (r : Record) (x : ℕ) (hN : r.TreesNormal) :
    (r.clearVertex x).treeCrossings ≤ r.treeCrossings + r.treeLeaves := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; omega
  | some val =>
    obtain ⟨ρ, ch, gp, ws⟩ := val
    obtain ⟨hi, hρ, hch, hws⟩ := Record.clearData_some hd
    set v := r.vertexTrees[r.hubIndex x] with hv
    set t₁ := SymPlGH.Paper.Section14Record.rerootAt r.graph r.freshKey x ρ v.2 with ht₁
    have hc := rerootAt_counts r.graph r.freshKey x ρ v.2
    have hx := RTree.bare_crossings t₁ none (r.program, r.freshKey + r.freshKey)
    rw [← hch] at hx
    rw [← ht₁] at hc
    have hmem : v.2 ∈ r.trees := by
      simp only [Record.trees, List.mem_append, List.mem_map]
      exact .inl ⟨v, List.getElem_mem hi, rfl⟩
    have hle : v.2.leaves ≤ r.treeLeaves := by
      unfold Record.treeLeaves
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have hcrs : v.2.crossings ≤ r.treeCrossings := by
      unfold Record.treeCrossings
      exact List.le_sum_of_mem (List.mem_map_of_mem hmem)
    have kc := Record.clearVertex_sum hd hi RTree.crossings (collapse_sum RTree.crossings rfl fun L =>
      (RForest.ofTrees_counts L).1)
    rw [← hv] at kc
    have hcx : (ch.map RTree.crossings).sum ≤ v.2.corners := by
      rcases TreesNormal.mem hN v.2 hmem with hnv | hdead
      · unfold RTree.crossings; rw [hc.2.2.1, hc.2.2.2, hnv.emptyEqs] at hx; simpa using hx
      · have ht₁e : t₁ = .equality .nil := by
          rw [ht₁]
          unfold SymPlGH.Paper.Section14Record.rerootAt
          rw [hdead]
          simp [RTree.cornerNames, RForest.cornerNames]
        rw [hch, ht₁e]
        simp [RTree.bare, RTree.crossings, RTree.crossingKeys, RForest.crossingKeys]
    have hlv : v.2.leaves = v.2.corners + v.2.readouts := RTree.leaves_eq v.2
    unfold Record.treeCrossings
    unfold Record.treeCrossings at hcrs
    omega

variable (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
  (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)

/-- **The clearing before the unshaded doubled leaf on records** (Lemma 14.11, with Lemma 14.23), for a kit whose
maps read their trees locally and whose generated maps are closed. -/
theorem wlpClearSpec_of (hK : K.DetachedLocal) (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) :
    WLPClearSpec Kt K letters decs PM (fun s => (s.strip).clean₃ Kt) := by
  intro Dt _ _ st r nm e ds c d laws hD hu hcl hR hon hFS hp spot hoi h
  have hI := hR.stageInv (letters := letters) hon
  have PL : PassLaws Kt letters := ⟨laws.magic, laws.mate⟩
  have eL : ∀ y, r.graph.L (e y).val = (e (st.S.left y)).val := fun y => (hD.2.1.1 y).symm
  have eR : ∀ y, r.graph.R (e y).val = (e (st.S.right y)).val := fun y => (hD.2.1.2.1 y).symm
  have hxe : (e (st.S.right (st.S.left d))).val = r.graph.R (r.graph.L (e d).val) := by rw [eL, eR]
  have hw : wlpClear r (e d).val = r.clearVertex (e (st.S.right (st.S.left d))).val := by
    unfold wlpClear; rw [hxe]
  -- the record at the leaf, and the counts
  have hP := leafPre_of_state hu hD hR hI hoi h
  have hshape := hP.wlpClear_leafShape' hR.normal.1
  have hsplit := hP.wlpClear_hubSplit
  have hcnt := Record.clearVertex_counts r (e (st.S.right (st.S.left d))).val hR.normal
  have hcross := Record.clearVertex_crossings r (e (st.S.right (st.S.left d))).val hR.normal
  -- the place of the clearing at `P_x`
  obtain ⟨vh, hvh, hxh, -, -, -⟩ := hub_lookup hD hu (st.S.right (st.S.left d))
  have hs := clearSpot_of_denotesE hu hD hI hvh hxh h.black_r₂
    (fun hi => hR.normal.1 _ (List.getElem_mem hi))
  obtain ⟨hS', hF'⟩ := Record.clearVertex_stageInv hK hD.1 PL M hI hFS hs
  have hex := Record.clearVertex_exprNodes hK hD.1 PL M hI hFS hs
  -- the cleaned cleared lift
  obtain ⟨nm', hDn⟩ := wlpClear_denotesE laws hu hcl hp spot hoi h hD hI hK hR.itemsOfTrees
  rw [hw] at hshape hsplit ⊢
  refine ⟨nm', clearEnum r _ e, hDn, fun y => clearEnum_val r _ e y, hS', hF', hcnt.1, hcnt.2.1, hcnt.2.2.2.1,
    hcnt.2.2.2.2.1, hcnt.2.2.1, hcnt.2.2.2.2.2.1, hshape, hsplit, hcnt.2.2.2.2.2.2, ?_, hcross⟩
  unfold clearVertexExprBound
  omega

end SymPlGH.Paper.Section14Record
