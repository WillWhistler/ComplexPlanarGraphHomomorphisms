module

public import SymPlGH.Evaluation.Odd.Record.Verification

/-!
# The block states of the members as the cuts of one uncut state

See Section 15.

A family of verification components is *fresh uniform* (`VerFamily.FreshUniform`) when for every fresh key one uncut
neutral state cuts, at every member, to the block state of the fresh block of the key there. A state inserted at a
member is then read in the fibre of the member where the whole is read, and acts at the member reached at its gap.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The block states of the members are the cuts of one uncut state** (Section 15): for every fresh key
there is one uncut neutral state whose cut by every member is the block state of the fresh block of the key at that
member, read on the word of the key. -/
def VerFamily.FreshUniform {S : VerLetters R laws} (Fam : VerFamily S) : Prop :=
  ∀ q : FreshKeyOf R S.base, ∃ B ∈ S.neutral [] q.sites, ∀ (i : Fam.ι)
    (hf : S.FreshBlock ⟨(Fam.F i).comp, (Fam.F i).comp_avail⟩
      (freshBlockOf S.blockTree S.blockCap ⟨(Fam.F i).comp, (Fam.F i).comp_avail⟩ q))
    (hs : S.blockSites (freshBlockOf S.blockTree S.blockCap ⟨(Fam.F i).comp, (Fam.F i).comp_avail⟩ q) = q.sites),
    ocast R rfl (congrArg (R.jflat S.base) hs) ((Fam.F i).blockState _ hf) = ocut R (Fam.F i).comp B

end SymPlGH.Evaluation.Odd.Record
