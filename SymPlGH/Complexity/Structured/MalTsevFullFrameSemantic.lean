module

public import SymPlGH.Complexity.Structured.MalTsevFullFrameProgram
public import SymPlGH.Core.MalTsevFrameGeneration
public import SymPlGH.Encoding.Table

/-!
# The printed initial rows form a frame for the full relation

This proves Dyer–Richerby's initial-frame step in the same pairwise
frame interface consumed by normalization. Each one-coordinate spike
can witness any value, and two spikes at the same coordinate share
their entire earlier prefix.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

def fullSpike {d n : ℕ}
    (default : Fin d) (index : Fin n) (value : Fin d) :
    Fin n → Fin d :=
  fun slot => if slot.val = index.val then value else default

/-- Typed form of the physical base row and coordinate spikes. -/
def malTsevFullFrameTuples {d : ℕ}
    (n : ℕ) (default : Fin d) :
    List (Fin n → Fin d) :=
  (fun _ => default) ::
    (List.finRange n).flatMap fun index =>
      (List.finRange d).map fun value =>
        fullSpike default index value

private theorem ofFn_fullSpike {d n : ℕ}
    (default : Fin d) (index : Fin n) (value : Fin d) :
    List.ofFn (fullSpike default index value) =
      (List.replicate n default).set index.val value := by
  apply List.ext_getElem
  · simp
  · intro position hleft hright
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases h : position = index.val
    · subst position
      simp [fullSpike]
    · have h' : index.val ≠ position := Ne.symm h
      simp [fullSpike, h, h']

/-- The costed writer prints exactly the canonical serialization of
the typed initial frame, not merely some extensionally equivalent
set of rows. -/
theorem malTsevFullFrameProgram_eq_typed
    {d n : ℕ} (default : Fin d) :
    (malTsevFullFrameProgram d default).run
      (List.replicate n ()) =
        (malTsevFullFrameTuples n default).map List.ofFn := by
  rw [malTsevFullFrameProgram_run]
  simp [malTsevFullFrameRows, malTsevFullFrameTuples,
    allMalTsevWitnessKeys, List.map_flatMap,
    List.map_map, Function.comp_def, ofFn_fullSpike]
  rw [List.length_replicate]

/-- The source-paid initial frame is a pairwise Mal'tsev frame for
the unconstrained relation. This theorem needs only an inhabited
domain, supplied as `default`; no Mal'tsev identities are required
until constraints are inserted. -/
theorem malTsevFullFrame_isFrame
    {d n : ℕ} (default : Fin d) :
    MalTsevFrame (fun _ : Fin n → Fin d => True)
      (fun tuple => tuple ∈ malTsevFullFrameTuples n default) := by
  let spike : Fin n → Fin d → Fin n → Fin d :=
    fullSpike default
  have hspike (index : Fin n) (value : Fin d) :
      spike index value ∈ malTsevFullFrameTuples n default := by
    apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr
    refine ⟨index, by simp, ?_⟩
    exact List.mem_map.mpr ⟨value, by simp, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro tuple _
    trivial
  · intro tuple _
    exact ⟨fun _ => default, by
      simp [malTsevFullFrameTuples]⟩
  · intro index first second _ _ _
    refine ⟨spike index (first index),
      spike index (second index),
      hspike index (first index),
      hspike index (second index), ?_, ?_, ?_⟩
    · simp [spike, fullSpike]
    · simp [spike, fullSpike]
    · intro earlier hearlier
      have hne : earlier.val ≠ index.val := by omega
      simp [spike, fullSpike, hne]

end SymPlGH.Complexity.Structured
