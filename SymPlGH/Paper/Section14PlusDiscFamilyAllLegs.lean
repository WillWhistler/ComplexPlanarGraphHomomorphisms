module

public import SymPlGH.Paper.Section14PlusDiscFamilyMapCost
public import SymPlGH.Paper.Section14PlusDiscFamilyLegBound

/-! Computing the leg table of every expression node (Lemma 14.36). -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CoreProg (mapWithProgram mapWithProgram_run
  inProgram enumProgram enumProgram_run wordLensProgram_run)

variable {K : RecordKit} (KP : K.PlusPrograms)

/-- Local leg data at every node, followed by the bounded fold in address order. -/
def fullLegsP : Program Record (List (Option (List Item × List Item))) recordData LAccB :=
  (legsFoldP 200 4).comp (rLens.fanout
    (mapWithProgram (enumProgram (exprsP (Program.identity recordData)))
      (mNode.fanout (locLegsP KP (inProgram rWs) mNode mTree))))

theorem fullLegsP_run (r : Record) (hinv : RunInv K r) (hp : MapsPaid r.exprs) :
    (fullLegsP KP).run r = legsFrom K r.program [] r.exprs := by
  have het : ((r.exprs.mapIdx fun k e => (k, e)).map fun x =>
      (mNode.fanout (locLegsP KP (inProgram rWs) mNode mTree)).run (x, r)) =
      legsEntries K r.program r.exprs := by
    apply List.ext_getElem
    · simp [legsEntries]
    · intro i h₁ h₂
      simp only [legsEntries, List.getElem_map, List.getElem_mapIdx, Program.fanout_run]
      rw [locLegsP_run KP (inProgram rWs) mNode mTree _]
      · simp [rWs]
      · intro t w he
        simp at he
        simp [mTree, nTree, he, ENode.fields]
  have hmap : (legsEntries K r.program r.exprs).map Prod.fst = r.exprs := by
    simp [legsEntries, Function.comp_def]
  have hws : rWs.run r = r.program := by simp [rWs]
  unfold fullLegsP
  simp only [Program.comp_run, Program.fanout_run, mapWithProgram_run, enumProgram_run,
    exprsP_run, Program.identity_run] at het ⊢
  rw [het, hws, wordLensProgram_run, legsFoldP_run]
  · symm
    apply legsFrom_eq_foldl
    intro j _ hj
    obtain ⟨src, tgt, h, _⟩ := hinv.typed j (by simpa using hj)
    unfold Record.exprLegs at h
    rw [h]
    rfl
  · apply legsFold_bound_paid
    · rw [hmap]
      exact hp
    · rw [hmap]
      exact fun j => (hinv.exprLinear j).1
    · intro k hk a ha
      simp only [legsEntries, List.getElem_map] at ha
      exact hinv.exprBackward k (by simpa [legsEntries] using hk) a ha


end SymPlGH.Paper.Section14Record
