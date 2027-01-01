module

public import SymPlGH.Paper.Section14PlusCapSafeParts
public import SymPlGH.Paper.Section14PlusCapSafeInsert
public import SymPlGH.Paper.Section14PlusCapSafeTrees
public import SymPlGH.Paper.Section14PlusCapOld

/-! Every pairing in a constructed disc is on old wires or consumes the two
leading legs of a local tensor of a detached readout. -/

@[expose] public section

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
    {K : RecordKit} {r : Record}

set_option maxHeartbeats 1800000 in
/-- The pairing invariant at every computed node, including all placements of cups. -/
theorem Record.partsAt_safePairs (hw : Cat.WiresOld) (ht : r.WellTyped K) :
    ∀ i, i < r.exprs.length →
      NodeParts.SafePairs Cat r.program (fun a => a.1 ∈ Cat.oldNames) (Record.partsAt Cat leg K r i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  let Q : Letter → Prop := fun a => a.1 ∈ Cat.oldNames
  have env : ∀ a, NodeParts.SafePairs Cat r.program Q
      (if a < i then Record.partsAt Cat leg K r a else ⟨none, none, none⟩) := by
    intro a
    split
    · next h => exact ih a h (lt_trans h hi)
    · exact ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  have hnil : NodeParts.SafePairs Cat r.program Q ⟨none, none, none⟩ :=
    ⟨(fun _ e => by cases e), (fun _ e => by cases e)⟩
  rw [partsAt_eq Cat leg K r i hi]
  generalize r.exprs[i] = e
  cases e with
  | fixed t s g | fixedMap t s g =>
    simp only [nodeParts]
    split
    · apply safePairs_of_disc rfl rfl
      simp [Disc.SafePairs, Body.SafePairs]
    · exact hnil
  | cup p | ident p =>
    simp [nodeParts, NodeParts.SafePairs, Disc.SafePairs, Body.SafePairs]
  | scalar _ a => exact env a
  | juxt a b | mtensor a b =>
    refine ⟨fun Δ e => ?_, fun bb e => ?_⟩
    · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨da, hda, db, hdb, rfl⟩ := e
      simp only [Disc.SafePairs, Body.SafePairs]
      exact ⟨(env a).1 da hda, (env b).1 db hdb, trivial⟩
    · simp only [nodeParts, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
      obtain ⟨ba, hba, bb', hbb, rfl⟩ := e
      exact Body.safePairs_append ba bb' ((env a).2 ba hba) ((env b).2 bb' hbb)
  | placeCup p a n =>
    simp only [nodeParts]
    split
    · refine ⟨fun Δ e => ?_, fun b e => ?_⟩
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        exact Disc.safePairs_insertCups _ _ _ _ _ ((env a).1 da hda)
      · obtain ⟨da, hda, rfl⟩ := Option.map_eq_some_iff.mp e
        rw [Body.SafePairs, Body.SafePairs]
        exact ⟨Disc.safePairs_insertCups _ _ _ _ _ ((env a).1 da hda), trivial⟩
    · exact hnil
  | rotate a k =>
    simp only [nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      rw [Disc.SafePairs]
      exact ⟨safePairs_wrapItems Cat r.program Q da c.1 ((env a).1 da hda),
        Or.inl (p36_old_turn Cat hw ht hc)⟩
    · exact hnil
  | close a n p =>
    simp only [nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      rw [Disc.SafePairs]
      exact ⟨(env a).1 da hda, Or.inl (p36_old_close Cat r.program hw p)⟩
    · exact hnil
  | bend a k =>
    simp only [nodeParts]
    split
    · rename_i da c hda hc
      apply safePairs_of_disc rfl rfl
      simp only [Disc.SafePairs, Body.SafePairs]
      exact ⟨(env a).1 da hda, trivial⟩
    · exact hnil
  | apply m a =>
    simp only [nodeParts]
    exact safePairs_compParts Cat r.program Q (env m).2
  | mcomp a m =>
    simp only [nodeParts]
    exact safePairs_regroupParts Cat r.program Q (env a).1 (env m).2
  | transport _ _ _ => exact hnil
  | detached t w =>
    simp only [nodeParts]
    split
    · split
      · next Δ hΔ =>
        exact safePairs_of_disc rfl rfl (safePairs_detached Cat r.program Q leg i hΔ)
      · exact hnil
    · exact hnil
  | rotMap tR tL j k =>
    simp only [nodeParts]
    split
    · next Δ hΔ =>
      exact safePairs_of_disc rfl rfl (rotMap_safePairs Cat r.program Q
        (p36_old_rotDisc Cat r.program hw) hΔ (env j).1)
    · exact hnil

end SymPlGH.Paper.Section14Composite
