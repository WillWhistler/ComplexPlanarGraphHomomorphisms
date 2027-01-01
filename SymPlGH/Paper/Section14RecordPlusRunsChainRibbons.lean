module

public import SymPlGH.Paper.Section14RecordPlusRunsChainTopsPlus

/-!
# The descending pass computes the ribbons of `D⁺` (Lemma 14.40, (R3); Lemma 14.47)

At a closed record whose flattened program has the shape `PlusCatalogue.FlatTops`, for every flattened node `X` of
positive length the chain of the descending pass is the ribbon of `X` (`Record.chainOfF_spec`): one path of adjacent
occurrences through every occurrence of `X`, once each, with the ends of its pieces and a step at every joint; and `X`
has a chain exactly when it has an occurrence (`Record.chainOfF_isSome_iff`). At a node of the program:
`Record.chainEnds_spec`.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit} {r : Record}

/-- **The chain of a flattened node is its ribbon.** -/
theorem Record.chainOfF_spec (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) {X : ℕ} (hX : X < Cat.n0 r.program)
    (hL : 0 < Record.flen Cat K r X) :
    (∀ C, Record.chainOfF Cat K r X = some C → Record.ChainSpec Cat K r X C) ∧
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
  chainOfF_spec_of htr hcov hc hinv hflat
    (fun _ _ _ htop => Record.directRoots_nonTop hcov hflat.1 htop) hX hL

/-- **A flattened node of positive length has a chain exactly when it has an occurrence.** -/
theorem Record.chainOfF_isSome_iff (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ}
    (hc : r.IsClosed root) (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) :
    ∀ X < Cat.n0 r.program, 0 < Record.flen Cat K r X →
      ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B) ↔ (Record.chainOfF Cat K r X).isSome) :=
  fun _ hX hL => (Record.chainOfF_spec htr hcov hc hinv hflat hX hL).2

/-- **The ends of the ribbon of a node of the program** (Lemma 14.40, (R3); Lemma 14.47): the node has ends
exactly when it occurs, and its chain is its ribbon. -/
theorem Record.chainEnds_spec (htr : Cat.TransColour) (hcov : r.Covered Cat K) {root : ℕ} (hc : r.IsClosed root)
    (hinv : PlusRunInvW Cat K r) (hflat : Cat.FlatTops r.program) {q : ℕ} (hq : q < r.program.length)
    (hL : 0 < Record.flen Cat K r (Cat.flatAddr r.program q)) :
    ((∃ B, OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 (Cat.flatAddr r.program q) B) ↔
        (Record.chainEnds Cat K r q).isSome) ∧
      ∀ C, Record.chainOfF Cat K r (Cat.flatAddr r.program q) = some C →
        Record.ChainSpec Cat K r (Cat.flatAddr r.program q) C := by
  have hX : Cat.flatAddr r.program q < Cat.n0 r.program := Cat.flatAddr_lt r.program q hq
  obtain ⟨h1, h2⟩ := Record.chainOfF_spec htr hcov hc hinv hflat hX hL
  refine ⟨?_, h1⟩
  rw [h2]
  unfold Record.chainEnds
  cases Record.chainOfF Cat K r (Cat.flatAddr r.program q) <;> rfl

end SymPlGH.Paper.Section14Record
