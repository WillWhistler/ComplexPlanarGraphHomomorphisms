module

public import SymPlGH.Even.Direct.EndRoute

/-!
# The tables shifting their letters by one

Lemma 14.37 (a transport has a separate position at its current argument) and Lemma 14.34. Among the
letter sources of the route tables, the only table shifting every letter by one, its first output fresh, is the
transport (`letterSrcAt_shift_iff`): every core table has a source at its first output, and a table without a core
has none at its second.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable {transportLabel : ℕ} {coreOf : ℕ → Option CoreKind}

/-- **The tables of the route shifting their letters by one are the transport.** -/
theorem letterSrcAt_shift_iff (l : ℕ) :
    (∀ n m j, letterSrcAt transportLabel coreOf l n m j = if j = 0 then none else some (j - 1)) ↔
      l = transportLabel := by
  constructor
  · intro h
    by_contra hl
    have h0 := h 0 2 0
    have h1 := h 0 2 1
    rw [letterSrcAt_core hl] at h0 h1
    rcases hc : coreOf l with _ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ <;> simp [hc, cuSrc, dpSrc, slLetterSrc] at h0 h1
  · rintro rfl n m j
    exact letterSrcAt_transport n m j

end SymPlGH.Record.Direct
