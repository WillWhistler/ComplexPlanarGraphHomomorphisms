module

public import SymPlGH.Problem.CaiChen.CaiChenLocalHigherRowPacket

/-!
# Recovering a class name from a nonempty physical frame

An occupied class frame contains a row with its unique ray label.
The class identifier can therefore be reconstructed semantically
from the untagged frame state after empty frames are removed.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement

abbrev CaiChenClassStateLabelFromWitness.ClassState (d : ℕ) :=
  List Unit × List (List (Fin d))
open CaiChenClassStateLabelFromWitness

/-- The class name recovered from a nonempty physical frame. -/
noncomputable def classOfNonemptyFrameState
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (fallback : Fin d) (state : ClassState d) : Fin d :=
  if h : ∃ pre : Fin n → Fin d,
      List.ofFn pre ∈ state.2 ∧ packet.label pre ≠ none
  then (packet.label (Classical.choose h)).getD fallback
  else fallback

/-- Every row of one source-built class frame bears the same
nonzero label. Any nonempty such frame determines that label without
retaining its numeric tag in the union-printer input. -/
theorem classOfNonemptyFrameState_eq
    {d n : ℕ} (P : Presentation d)
    (f : (Fin (n + 1) → Fin d) → P.K)
    (packet : LocalHigherRowPacket P f)
    (fallback classId : Fin d)
    (state : ClassState d)
    (hnonempty : state.2 ≠ [])
    (hsound : ∀ row ∈ state.2,
      ∃ witness : Fin n → Fin d,
        List.ofFn witness = row ∧
          packet.label witness = some classId) :
    classOfNonemptyFrameState P f packet fallback
      state = classId := by
  classical
  have hexists : ∃ pre : Fin n → Fin d,
      List.ofFn pre ∈ state.2 ∧
        packet.label pre ≠ none := by
    obtain ⟨row, hrow⟩ :=
      List.exists_mem_of_ne_nil state.2 hnonempty
    obtain ⟨witness, hprint, hlabel⟩ :=
      hsound row hrow
    refine ⟨witness, ?_, ?_⟩
    · rw [hprint]
      exact hrow
    · rw [hlabel]
      simp
  have hchosen := Classical.choose_spec hexists
  obtain ⟨witness, hprint, hlabel⟩ :=
    hsound (List.ofFn (Classical.choose hexists))
      hchosen.1
  have hwitness : witness = Classical.choose hexists :=
    List.ofFn_injective hprint
  subst witness
  simp [classOfNonemptyFrameState, hexists, hlabel]

end SymPlGH.Problem.CaiChen
