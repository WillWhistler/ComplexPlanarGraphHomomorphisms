module

public import SymPlGH.Even.Direct.EnclosedKeys
public import SymPlGH.Even.Direct.CompactTerminal

/-!
# The letters keyed by their own copies are at most the enclosed strands

Lemma 14.37 (a segment starts a fresh letter at the start of a strand) and Lemma 14.23 (every strand has one start).

At a state whose owner recipes have empty sources and read distinct addresses, every letter keyed by its own copy
(`KeyRuns.repLetters`) is an enclosed start of its owner (`mem_enclosedStarts_of_ownKey`), and the letters of an owner
are distinct, so the letters keyed by their own copies are at most the starts of the strands enclosed by the owners
(`length_repLetters_le_enclosedStrands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The letters keyed by their own copies are at most the starts of the enclosed strands** (Lemmas 14.23 and 14.37),
at a state whose owner recipes read distinct addresses and have empty sources. -/
theorem length_repLetters_le_enclosedStrands {p : MacroState}
    (hnd : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → e.addresses.Nodup)
    (hsrc : ∀ v ∈ p.1.2.2, ∀ e, v.1 = .inr e → Expr.srcPos p.1.1 e = []) :
    (KeyRuns.repLetters listOne tsrc p).length ≤ (enclosedStrands listOne tsrc p).length := by
  classical
  unfold KeyRuns.repLetters enclosedStrands
  rw [List.length_flatMap, List.length_flatMap]
  refine List.sum_le_sum fun v hv => ?_
  rcases he : v.1 with l | e
  · simp [nodeEnclosedStarts, he]
  · simp only [nodeEnclosedStarts, he]
    refine List.Subperm.length_le (List.Nodup.subperm ((Expr.nodup_positions p.1.1 (hnd v hv e he)).filter _)
      fun x hx => ?_)
    obtain ⟨hxp, hxk⟩ := List.mem_filter.mp hx
    exact mem_enclosedStarts_of_ownKey listOne tsrc hv he (hnd v hv e he) (hsrc v hv e he) hxp (eq_of_beq hxk)

end SymPlGH.Record.Direct
