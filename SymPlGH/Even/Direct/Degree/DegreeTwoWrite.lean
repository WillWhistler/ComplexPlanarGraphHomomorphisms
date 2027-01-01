module

public import SymPlGH.Even.Direct.ChainStep
public import SymPlGH.Even.Direct.StemMerge
public import SymPlGH.Even.Direct.CrossWords

/-!
# The writer of the degree-two move on the drawing

See Section 14. The degree-two vertex `z` (shore `!s`) between the
corners of `x` and `x'` (shore `s`) in the black face `F`:

1. the stem of `z` with its COPY node of one leg and its corner contracts to deltas (`macroDenote_mergeStem`);
2. the concatenated word of the crossings of the host path `Fz` after the corner of `x` is written in the
   word program (`crossNodes`);
3. the corner of `x` passes `Fz` with one bundled strip on its stem (`macroDenote_bundlePass`).

The remaining steps (bundling the stems of `x` and `x'`, moving them through the COPY nodes, fusing the two
corners) are `macroDenote_chainBundle`, `macroDenote_moveStrip` and `macroDenote_fuse`.

* `Macro.extendWords`, `macroDenote_extendWords`: appending word nodes keeps the value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The drawing with nodes appended to its word program. -/
def Macro.extendWords (m : Macro) (more : WordProgram) : Macro := (m.1 ++ more,m.2)

/-- Extending the words keeps the ribbon words. -/
theorem macroWord_extendWords (m : Macro) (wf : m.WellFormed) (more : WordProgram) (e : ℕ)
    (he : e ∈ m.2.1.map Prod.fst) : macroWord (m.extendWords more) e = macroWord m e := by
  unfold macroWord Macro.extendWords
  simp only
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  have lk : m.2.1.lookup r.1 = some r.2 := lookup_of_mem_nodup _ wf.names r.1 r.2 hr
  rw [lk]
  exact WordProgram.word_append _ _ (wf.addresses r hr)

/-- **Appending word nodes keeps the value** (for Lemma 14.13). -/
theorem macroDenote_extendWords {K : Type} [CommRing K] (A : Alphabet K) (m : Macro) (wf : m.WellFormed)
    (more : WordProgram) : macroDenote A (m.extendWords more) = macroDenote A m := by
  have same := macroDenote_replace A m (m.extendWords more) more (m.2.1.map Prod.fst) [] [] m.2.2 [] [] 1 rfl
    (by simp) (by simp [Macro.extendWords]) (by simp [Macro.names]) (by simp [Macro.names,Macro.extendWords])
    (by simpa using wf.names) (by simpa using wf.names)
    (fun e he => macroWord_extendWords m wf more e he)
    (fun v hv p hp => wf.ports v hv p hp)
    (fun v hv recipe hr => wf.recipes v hv recipe hr)
    (fun c _ => by simp [sumCol])
  rw [one_mul] at same
  exact same.symm

end SymPlGH.Record.Direct
