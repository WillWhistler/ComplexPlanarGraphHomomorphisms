module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexNearFar
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAlign

/-!
# Runs of the cleared diagram through the cups and the new crossings (Theorem 14.10, Lemma 14.23)

On the diagram of the cleared record: two letters joined inside a content lie on one run (`wLinked_content`); the two
halves of the cup at a gap, read where the cup is placed (`ClearCupRead`), lie on one run (`cupGapPair_linked`); the
near and the far side of a new crossing of the chains are joined letter by letter (`cvNew_cross_join`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **Two letters on one run of a content lie on one run of the diagram.** -/
theorem wLinked_content {r : Record} {f : ℕ} (hf : f < r.faces.length) {a b : ℕ × ℕ}
    (h : Relation.EqvGen (fun a b => ∃ φ, RunJoins (Cat.plusProgram r.program)
      (Record.nodeTagged Cat K r (Record.faceContent r f)) 0 a b φ) a b) :
    Record.WLinked Cat K r (.content f a) (.content f b) := by
  induction h with
  | rel a b h => obtain ⟨φ, h⟩ := h; exact Relation.EqvGen.rel _ _ ⟨rfl, hf, φ, h⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

section Hub

variable {letters : List ℕ} {r : Record} {x ρ : ℕ} {ch : List RTree} {gp : List (Option ℕ)} {ws : WordProgram}
  (hs : ClearSpot r x) (hS : StageInv K letters r) (hd : r.clearData x = some (ρ, ch, gp, ws))
include hs hS hd

omit hs hS in
/-- **The two halves of the cup at a gap lie on one run of the cleared diagram.** -/
theorem cupGapPair_linked (hCR : ClearCupRead Cat K r x ws) {tA tB : ℕ × ℕ × ℕ}
    (h : r.CupGapPair Cat x ws tA tB) :
    Record.WLinked Cat K (r.clearVertex x) (.side tA.1 tA.2.1 tA.2.2) (.side tB.1 tB.2.1 tB.2.2) := by
  obtain ⟨f, hf, ss, he, jA, jB, vbA, vbB, u, hsA, hsB, htA, htB, hrA, hrB⟩ := hCR tA tB h
  have hp : (r.clearVertex x).program = ws := Record.clearVertex_program hd
  set E₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f)
  have hlink : ∀ v, Cat.traceR ws (Cat.plusProgram ws) E₀ ss.reverse v = .inr u →
      Relation.EqvGen (fun a b => ∃ φ, RunJoins (Cat.plusProgram (r.clearVertex x).program)
        (Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent (r.clearVertex x) f)) 0 a b φ) v u := by
    intro v hv
    have := PlusCatalogue.traceR_linked (Cat := Cat) (ws := ws) (Cat.plusProgram ws) E₀ ss.reverse v
    rw [hv] at this
    rw [he, hp, PlusCatalogue.chainE_eq_cupChainR]
    exact this
  have j₁ : Record.WJoin Cat K (r.clearVertex x) (.content f vbA.1) (.side tA.1 tA.2.1 tA.2.2) :=
    ⟨hf, jA, vbA.2, by rw [hp]; simpa using htA, by simpa using hsA⟩
  have j₂ : Record.WJoin Cat K (r.clearVertex x) (.content f vbB.1) (.side tB.1 tB.2.1 tB.2.2) :=
    ⟨hf, jB, vbB.2, by rw [hp]; simpa using htB, by simpa using hsB⟩
  have l : Record.WLinked Cat K (r.clearVertex x) (.content f vbA.1) (.content f vbB.1) :=
    wLinked_content Cat K hf (Relation.EqvGen.trans _ _ _ (hlink _ hrA) (Relation.EqvGen.symm _ _ (hlink _ hrB)))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ j₁))
    (Relation.EqvGen.trans _ _ _ l (Relation.EqvGen.rel _ _ j₂))

/-- **The sides of a new crossing of the chains are joined letter by letter.** -/
theorem cvNew_cross_join {κ P : ℕ} {Lc : List PAtom} (h : (CTok.item ⟨κ, some false, P⟩, Lc) ∈ r.hubTok x)
    {k : ℕ} (hk : k < Record.itemLen Cat (r.clearVertex x) P) :
    Record.WJoin Cat K (r.clearVertex x) (.side κ 0 k) (.side κ 1 (Record.itemLen Cat (r.clearVertex x) P - 1 - k)) := by
  have hmem : (⟨κ, some false, P⟩ : RItem) ∈ ch.flatMap RTree.ritems := by
    rw [← secItems_chainToks ch gp, ← hubTok_fst hs hS hd]
    unfold secItems
    exact List.mem_filterMap.mpr ⟨_, List.mem_map_of_mem (f := Prod.fst) h, rfl⟩
  have hc := (clearVertex_crossing_iff hd hs.hub_lt κ P).mpr (.inr hmem)
  exact ⟨rfl, .inl ⟨P, hc, rfl, rfl, hk, rfl⟩⟩

end Hub

end SymPlGH.Paper.Section14Record
