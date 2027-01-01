module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksBoxChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleTreeBoxed

/-!
# The occurrences of a new node in a box, all chained (Lemma 14.40, (R3); Lemma 14.22)

In a tangle whose joins carry the occurrences of `Q`, whose source letters and ends carry none, any two occurrences
are chained when any two occurrences with their first letters at places of the target are (`chained_of_tangle`): each
occurrence is chained to one with its first letter at the target (`reach_of_tangle`).

For a tree put into a box, the occurrences of a node `q` in the new record are all chained when they all stand in the
box and any two occurrences of `q` in the expansion of the box are chained there (`Record.TreeBox.newNode_of_box`).

The markers of a record with a tree put into a box carry distinct codes when those of the record do, the markers of
the box carry distinct codes, and no code of the box is one of a face of the record (`Record.treeBoxed_codes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **Any two occurrences of a tangle are chained** (see the head of the file). -/
theorem chained_of_tangle {ws : WordProgram} {e : CExpr P.R.signature} {o Q : ℕ} {π : TPt → TPt}
    (hT : Tangle (Cat.plusProgram ws) e o π) (hG : GoodE Cat ws e o Q) (hQ : 0 < Cat.qLen ws Q)
    (hS : ∀ x ∈ srcLs (Cat.plusProgram ws) e o, Blockless Cat ws e o Q x)
    (hE : ∀ x ∈ endsAt e o, Blockless Cat ws e o Q x)
    (htg : ∀ (T T' : OccBlock) (k k' : ℕ), OccAtO Cat ws e o Q T → OccAtO Cat ws e o Q T' →
      (tgtL (Cat.plusProgram ws) e o)[k]? = some (blockLetter (Cat.plusProgram ws) Q T 0) →
      (tgtL (Cat.plusProgram ws) e o)[k']? = some (blockLetter (Cat.plusProgram ws) Q T' 0) → ChainX Cat ws e o Q T T')
    {B B' : OccBlock} (hB : OccAtO Cat ws e o Q B) (hB' : OccAtO Cat ws e o Q B') : ChainX Cat ws e o Q B B' := by
  obtain ⟨k, -, T, hT1, hT2, hc⟩ := reach_of_tangle hT hG hS hE hB hQ
  obtain ⟨k', -, T', hT1', hT2', hc'⟩ := reach_of_tangle hT hG hS hE hB' hQ
  exact hc.trans _ _ _ ((htg T T' k k' hT1 hT1' hT2 hT2').trans _ _ _ (Relation.EqvGen.symm _ _ hc'))

variable {r r' : Record} {t : RTree} {kf : ℕ → ℕ} {π : TPt → TPt}

/-- **The occurrences of a node standing only in the box, all chained** (see the head of the file). -/
theorem Record.TreeBox.newNode_of_box (H : Record.TreeBox Cat K r r' t kf π) {q : ℕ}
    (hbox : ∀ B, Record.WBlockAt Cat K r' q B → ∃ B₀, B = .content r.faces.length B₀)
    (hch : ∀ B B', OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B →
      OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B' →
      ChainX Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B B') :
    ∀ B B', Record.WBlockAt Cat K r' q B → Record.WBlockAt Cat K r' q B' → Record.WChainLinked Cat K r' q B B' := by
  intro B B' hB hB'
  obtain ⟨B₀, rfl⟩ := hbox B hB
  obtain ⟨B₀', rfl⟩ := hbox B' hB'
  obtain ⟨hf, ho⟩ := hB
  obtain ⟨-, ho'⟩ := hB'
  have h1 : OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B₀ := by
    have := ho; rw [H.prog] at this; exact this
  have h2 : OccAtO Cat r.program (tbBox Cat K r r') 0 (Cat.flatAddr r.program q) B₀' := by
    have := ho'; rw [H.prog] at this; exact this
  have hc : ChainLinked (Cat.plusProgram r'.program) (tbBox Cat K r r') (Cat.flatAddr r'.program q) B₀ B₀' := by
    have := (hch B₀ B₀' h1 h2).chainLinked; rw [← H.prog] at this; exact this
  exact wChain_of_chainLinked Cat K hf hc

/-- **The codes of the markers of a record with a tree put into a box** (see the head of the file). -/
theorem Record.treeBoxed_codes {r : Record} {i : ℕ} {t : RTree} {kf : ℕ → ℕ} {c : ℕ}
    (hr : ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)) →
      e' ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f')) → f < r.faces.length →
      f' < r.faces.length → e.2.1 = e'.2.1 → f = f' ∧ e = e')
    (hbox : ∀ e e', e ∈ markers (Record.nodeTagged Cat K r c) → e' ∈ markers (Record.nodeTagged Cat K r c) →
      e.2.1 = e'.2.1 → e = e')
    (hdisj : ∀ f, f < r.faces.length → ∀ e ∈ markers (Record.nodeTagged Cat K r (Record.faceContent r f)),
      ∀ e' ∈ markers (Record.nodeTagged Cat K r c), e.2.1 ≠ e'.2.1) :
    ∀ f f' e e', e ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c)
        (Record.faceContent (r.treeBoxed i t kf c) f)) →
      e' ∈ markers (Record.nodeTagged Cat K (r.treeBoxed i t kf c) (Record.faceContent (r.treeBoxed i t kf c) f')) →
      f < (r.treeBoxed i t kf c).faces.length → f' < (r.treeBoxed i t kf c).faces.length → e.2.1 = e'.2.1 →
      f = f' ∧ e = e' := by
  have hn : ∀ j, Record.nodeTagged Cat K (r.treeBoxed i t kf c) j = Record.nodeTagged Cat K r j := fun j => rfl
  have hfc : ∀ f, f < r.faces.length →
      Record.faceContent (r.treeBoxed i t kf c) f = Record.faceContent r f := fun f hf => by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_old hf]
  have hbc : Record.faceContent (r.treeBoxed i t kf c) r.faces.length = c := by
    unfold Record.faceContent; rw [Record.treeBoxed_getD_box]
  intro f f' e e' he he' hf hf' hc
  rw [Record.treeBoxed_faces_length] at hf hf'
  rw [hn] at he he'
  rcases Nat.lt_or_ge f r.faces.length with h1 | h1 <;> rcases Nat.lt_or_ge f' r.faces.length with h2 | h2
  · rw [hfc f h1] at he; rw [hfc f' h2] at he'
    exact hr f f' e e' he he' h1 h2 hc
  · have : f' = r.faces.length := by omega
    subst this
    rw [hfc f h1] at he; rw [hbc] at he'
    exact absurd hc (hdisj f h1 e he e' he')
  · have : f = r.faces.length := by omega
    subst this
    rw [hbc] at he; rw [hfc f' h2] at he'
    exact absurd hc.symm (hdisj f' h2 e' he' e he)
  · have e1 : f = r.faces.length := by omega
    have e2 : f' = r.faces.length := by omega
    subst e1 e2
    rw [hbc] at he he'
    exact ⟨rfl, hbox e e' he he' hc⟩

end SymPlGH.Paper.Section14Record
