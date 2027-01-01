module

public import SymPlGH.Even.Direct.Cut.CutShared
public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.Cut.CutGraphFinal

/-!
# The node of a run of the reads of the cut graph is a node of the compact program

Lemmas 14.23 and 14.37 (the standalone nodes of the positions with sharing are placed after the
program) (one node for every strip entry, one after another, is the extra program).

The slice of a run read at a key of the reads is a node of the standalone nodes (`CutReads.runEntry_spec`), so after
the program it is a node of the compact program (`CutReads.runEntry_add_lt_compactProg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace CutGraph

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The slice of a run read at a key is a node of the compact program**, placed after the program. -/
theorem CutReads.runEntry_add_lt_compactProg (c : CutReads R) (hroot : c.root < c.wp.length) {off st len : ℕ}
    {segs : List (ReadSeg R)} {rev dual : Bool} {g : AccTerm} (hkeys : c.keys.lookup off = some segs)
    (hseg : ReadSeg.run st len rev dual g ∈ segs) (Pc : DecoProgram) :
    (c.runEntry (st, len)).1 + Pc.length < (compactProg c.build Pc).length := by
  have hkm := mem_of_lookup_eq hkeys
  have hsg : ReadSeg.run st len rev dual g ∈ c.segs :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hkm, hseg⟩)
  have hk : (st, len) ∈ c.runKeys := List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨_, hsg, rfl⟩)
  obtain ⟨-, -, h3, -⟩ := c.runEntry_spec hroot hk (fun _ => (1 : R.Perms))
  rw [length_compactProg]
  show _ < Pc.length + c.trans.1.length
  omega

end CutGraph

end SymPlGH.Record.Direct
