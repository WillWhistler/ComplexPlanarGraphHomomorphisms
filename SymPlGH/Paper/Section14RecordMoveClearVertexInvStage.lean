module

public import SymPlGH.Paper.Section14RecordMoveClearVertexInvFields

/-!
# The clearing of a vertex keeps the invariants between the stages (proof of Lemma 14.23; Theorem 14.10, Lemma 14.11)

At a black corner `x` whose place is as `ClearSpot` says, the clearing of the vertex of `x` (`Record.clearVertex`)
keeps the invariants between the stages (`StageInv`) and the sound base-vector forms (`Record.clearVertex_stageInv`),
under the laws of the passages and for a class of generated maps closed under the rules.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open scoped List

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ}

/-- **The clearing of a vertex keeps the invariants between the stages and the sound forms** (proof of Lemma 14.23,
`The program of the strings`, `Boxes`; proof of Theorem 14.10, `Clearing`; proof of Lemma 14.11). -/
theorem Record.clearVertex_stageInv (hK : K.DetachedLocal) (hdim : K.A.dim = Kt.dim) (PL : PassLaws Kt letters)
    (M : MapClosure K.A.dim letters fun v => K.gen v.src v.tgt v.f) (hS : StageInv K letters r)
    (hF : r.FormsSound K Kt) (hs : ClearSpot r x) :
    StageInv K letters (r.clearVertex x) ∧ (r.clearVertex x).FormsSound K Kt := by
  have hd := Record.clearData_eq hs.hub_lt
  set ch := ((r.cvTree x).bare none r.cvState).1
  set gp := (r.cvTree x).bareGaps none r.cvState
  set ws := ((r.cvTree x).bare none r.cvState).2.1
  obtain ⟨m, hm, hx⟩ := hs.x_at
  obtain ⟨I, P, V, S, hF', -, hcont⟩ := clearVertex_cups hK hdim PL M hs hS hF hd
  obtain ⟨hB, -, -⟩ := chains_ext hs hS hd
  have htr : (r.clearVertex x).rtrees = (r.clearBase x ch gp ws).rtrees := by unfold Record.rtrees; rw [V, S]
  have hgr := Record.clearVertex_graph r x
  have hok := clearBase_trees_ok hs hS hd
  have hst := clearBase_stretches hs hS ((ch.takeWhile fun t => t.cornerNames.isEmpty).map
    fun g => (r.graph.shore.getD x false, g))
  have hprog := clear_progOK (letters := letters) hs hS hd
  have hmapfst : (r.clearVertex x).faces.map Prod.fst = r.faces.map Prod.fst := by
    have := congrArg (List.map Prod.fst) hF'
    simpa [Function.comp_def] using this
  refine ⟨⟨by rw [P]; exact hB, fun t ht => by rw [P]; exact (hok t (htr ▸ ht)).1,
    fun t ht => by rw [P]; exact (hok t (htr ▸ ht)).2,
    clear_itemsKeyed hs hS hd hm hx htr hF', I.typed, I.exprsBelow, I.exprLinear, I.exprBackward,
    I.contentsFree, fun f hf => (hcont f hf).2, ?_, ?_, by rw [htr]; exact clearBase_keysNodup hs hS hd,
    fun p hp => (hprog p (by rw [P] at hp; exact hp)).2 |> fun h => by rw [P]; exact h, I.formItems, I.mapsFree,
    I.formsNodup, I.formsInBanks, I.formsGen, I.exprTyped,
    clear_entriesStart hs hS hd hm hx hF' hgr (by rw [S]; rfl), I.fixedArity,
    fun p hp => (hprog p (by rw [P] at hp; exact hp)).1 |> fun h => by rw [P]; exact h,
    clear_itemsOfTrees hs hS hd hm hx htr hF', by rw [V]; exact clearBase_vertexLeaves hs hS hd, ?_, ?_, I.belowSep,
    fun f hf => (hcont f hf).1⟩, I.sound⟩
  · rw [S, hgr]; exact ⟨hst.1, hst.2.1⟩
  · refine ⟨by rw [List.flatMap_def, hmapfst, ← List.flatMap_def]; exact hS.facesNodup.1,
      fun f hf i hi => ?_, fun f hf => ?_⟩
    · rw [hgr]
      have : f.1 ∈ (r.clearVertex x).faces.map Prod.fst := List.mem_map_of_mem hf
      rw [hmapfst] at this
      obtain ⟨f₀, hf₀, e⟩ := List.mem_map.mp this
      exact hS.facesNodup.2.1 f₀ hf₀ i (e ▸ hi)
    · have : (f.1, f.2.1) ∈ (r.clearVertex x).faces.map (fun f => (f.1, f.2.1)) := List.mem_map_of_mem hf
      rw [hF'] at this
      obtain ⟨f₀, hf₀, e⟩ := List.mem_map.mp this
      simp only [Prod.mk.injEq] at e
      rw [← e.1, ← e.2, clearEntries, List.length_map]
      unfold faceSlots
      simp [hS.facesNodup.2.2 f₀ hf₀]
  · rw [S, hgr]; exact hst.2.2
  · intro f hf
    rw [(hcont f hf).1, List.map_flatMap]

end SymPlGH.Paper.Section14Record
