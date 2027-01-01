module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2Relab
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRerootItems

/-!
# The subdivision of the contraction: the re-rooting (Lemma 14.8, Lemma 14.39(d))

The subdivision of the contraction (`m2Subdiv`) first re-roots the trees of the two neighbours below the key bound
and relabels every item (`Record.m2Relab`); this is a renaming of the letters of the items
(`m2Relab_rerootItems`), so it keeps the invariant of the expansion (`plusInv_m2Relab`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

variable {Pd : PlusData} (Cat : PlusCatalogue Pd) (K : RecordKit)

/-- **The re-rooting of the contraction keeps the invariant of the expansion.** -/
theorem plusInv_m2Relab {r : Record} {d : ℕ} (F : M2RelabFacts r d) (hr : PlusInv Cat K r) :
    PlusInv Cat K (r.m2Relab d) :=
  plusInv_reroot Cat K (m2Relab_rerootItems F) hr

end SymPlGH.Paper.Section14Record
