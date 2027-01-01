module

public import SymPlGH.Even.Direct.Route.RouteFlowInputsMoved
public import SymPlGH.Even.Direct.Cut.CutWordNodes

/-!
# The offsets of the transports of an expression are the places of its transports

See Lemma 14.34. Every offset of a transport of an expression from an offset (`trOffsets`) lies at or past
that offset, and the word node at its place, counted from there, is a table of the transport label
(`wordNodeAt_of_mem_trOffsets`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {n : ℕ} {S : CouponSignature n}

/-- **Every offset of a transport is the place of a table of the transport label**, counted from the first offset. -/
theorem wordNodeAt_of_mem_trOffsets (trLabel : ℕ) : ∀ (c : CExpr S) (off k : ℕ), k ∈ trOffsets trLabel c off →
    off ≤ k ∧ ∃ s t, CutGraph.WordNodeAt c (k - off) (.table trLabel s t)
  | .comp f g, off, k, h => by
      simp only [trOffsets, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, s, t, hJ⟩ := wordNodeAt_of_mem_trOffsets trLabel f off k h
        exact ⟨h1, s, t, Or.inl hJ⟩
      · obtain ⟨h1, s, t, hJ⟩ := wordNodeAt_of_mem_trOffsets trLabel g _ k h
        refine ⟨by omega, s, t, Or.inr ⟨?_, ?_⟩⟩
        · rw [← nWord_eq_wordCount]
          omega
        · rw [← nWord_eq_wordCount, show k - off - nWord f = k - (off + nWord f) by omega]
          exact hJ
  | .tensor f g, off, k, h => by
      simp only [trOffsets, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨h1, s, t, hJ⟩ := wordNodeAt_of_mem_trOffsets trLabel f off k h
        exact ⟨h1, s, t, Or.inl hJ⟩
      · obtain ⟨h1, s, t, hJ⟩ := wordNodeAt_of_mem_trOffsets trLabel g _ k h
        refine ⟨by omega, s, t, Or.inr ⟨?_, ?_⟩⟩
        · rw [← nWord_eq_wordCount]
          omega
        · rw [← nWord_eq_wordCount, show k - off - nWord f = k - (off + nWord f) by omega]
          exact hJ
  | .table l s t, off, k, h => by
      simp only [trOffsets] at h
      split_ifs at h with hl
      · rw [List.mem_singleton] at h
        subst h hl
        exact ⟨le_rfl, s, t, Nat.sub_self _, rfl⟩
      · simp at h
  | .identity _, _, _, h => by simp [trOffsets] at h
  | .cup _, _, _, h => by simp [trOffsets] at h
  | .cap _, _, _, h => by simp [trOffsets] at h
  | .occ _, _, _, h => by simp [trOffsets] at h
  | .read _, _, _, h => by simp [trOffsets] at h
  | .select _, _, _, h => by simp [trOffsets] at h

end SymPlGH.Record.Direct
