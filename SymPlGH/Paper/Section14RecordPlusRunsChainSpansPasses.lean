module

public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusEntryFlowTables

/-!
# The crossings of `D⁺` pass the letters of an occurrence (Lemma 14.40, (R3); Lemma 14.46)

A step at a crossing of `D⁺` between two occurrences of a flattened node joins every letter of the target block, a
letter `j ≥ 1` of the target of the crossing, to the letter `j - 1` of its source: the crossing passes it
(`plusPasses`), so the flow of the turn slots moves along it (`crossStep_passes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The crossings of `D⁺` pass the letters of an occurrence** (Lemma 14.40, (R3)): at a step at a crossing between
two occurrences of a flattened node, every letter of the target block is a letter `j` of the target of the crossing
that the crossing passes, and the letter of the source block is the letter of the source that it continues. -/
theorem crossStep_passes (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) {X : ℕ}
    (hX : X < Cat.n0 r.program) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B') :
    ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
      ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
        plusPasses (Record.tws Cat K r) l s t j ∧
        blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
        blockLetter (Record.tws Cat K r) X B p =
          (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j) := by
  obtain ⟨l, s, t, hl, hall⟩ := crossStep_letters Cat K htr r hcov hX hB hB' h
  obtain ⟨-, -, -, -, -, h2, -, -, -⟩ := h
  have hsh : CrossShape (Record.tws Cat K r) X s t := by
    rcases blk_table (Record.plusTagged_blk htr r hcov) 0 hl with hg | ⟨a, ha, rfl, rfl⟩
    · exact goodTable_shape hg hX
    · exfalso
      obtain ⟨e, he, he1, bp, hbp, -, hkd⟩ := hB'
      have hee : e = (o, CExpr.table l (Cat.leafAddr r.program a, true) (Cat.leafAddr r.program a, true)) :=
        leavesFrom_eq_of_fst he hl (by rw [he1, h2])
      subst hee
      simp only [leafPorts, List.mem_cons, List.not_mem_nil, or_false] at hbp
      have hnil := portOccs_marker (Cat := Cat) (ws := r.program) ha hX
      rcases hbp with rfl | rfl <;>
        · change (B'.off, B'.rev) ∈ portOccs (Cat.plusProgram r.program) X _ at hkd
          rw [hnil] at hkd; simp at hkd
  refine ⟨l, s, t, hl, fun p hp => ?_⟩
  obtain ⟨j, hj0, hjt, e1, e2, -⟩ := hall p hp
  exact ⟨j, hjt, ⟨hj0, ((crossShape_letters hsh).2.2 j hj0 hjt).1⟩, e1, e2⟩

/-- **A step at a crossing of `D⁺` joins the letters of the two blocks** (`StepJoins` at the passes of `D⁺`). -/
theorem crossStep_joins (htr : Cat.TransColour) (r : Record) (hcov : r.Covered Cat K) {X : ℕ}
    (hX : X < Cat.n0 r.program) {B B' : OccBlock}
    (hB : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B)
    (hB' : OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B') {o : ℕ}
    (h : CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B') :
    ∀ p < Record.flen Cat K r X, ∃ j, StepJoins (Record.tws Cat K r) (plusPasses (Record.tws Cat K r))
      (Record.plusTagged Cat K r).2 (.cross o j) (blockLetter (Record.tws Cat K r) X B p)
      (blockLetter (Record.tws Cat K r) X B' p) := by
  obtain ⟨l, s, t, hl, hall⟩ := crossStep_passes Cat K htr r hcov hX hB hB' h
  intro p hp
  obtain ⟨j, hjt, hpj, e1, e2⟩ := hall p hp
  exact ⟨j, l, s, t, hl, hjt, hpj, e2, e1⟩

end SymPlGH.Paper.Section14Record
