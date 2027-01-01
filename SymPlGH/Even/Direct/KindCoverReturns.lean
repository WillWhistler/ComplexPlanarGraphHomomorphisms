module

public import SymPlGH.Even.Direct.KindCover
public import SymPlGH.Even.Direct.LabelsCoveredEnds

/-!
# The returns of the circles of a recipe are read at variables of their letters

See Section 12. A carried position of a recipe that is not a reader of a cut is the return
of a circle: it reads the node of the reader of the cut, a node of one letter, at its first letter, from the other end,
at the variable of the reader (`passCarried_return_var`). So when the carried positions but the returns are read at
variables of their letters, all are, a return at the letter of its reader or its dual (`kindIs_passCarried`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

variable {L : ExactFieldPresentation} {R : RecordDatum L}

section Returns

variable (NT : NodeTables R.signature) (ws : WordProgram) (ra : ℕ → ℕ) (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ))
  (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm) (P : DecoProgram)
  (X : CompressedExpansion R.signature) (carries : Fin R.signature.coupons → Bool)

/-- **A carried position of a recipe but its readers is the return of a circle at the variable of its reader**
(Section 12): it reads the node of the reader of the cut of the circle, a node of one letter, at its first
letter, and carries the variable of the reader. -/
theorem passCarried_return_var : ∀ (r : Recipe) (offW offV : ℕ) (ms : List AccTerm),
    WordsOK NT ws ra cutsAt segs P X carries r →
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms ∨
      ∃ e' ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms,
        e'.2.1.1 = e.2.1.1 ∧ e'.2.1.2.1 = 0 ∧ e.2.1.2.1 = 0 ∧ e'.2.2 = e.2.2 ∧ P.len e.2.1.1 = 1
  | .coupon _ _ _, _, _, _, _, _, he => Or.inl he
  | .identity _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cup _, _, _, _, _, e, he => by simp [passCarried] at he
  | .cap w, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ⟨ci, hci, he⟩ := he
      have hc : ci.1 ∈ cutsAt w := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hci)
      have hreadR : ((ms.drop (segs (ra w)).length).getD ci.1.1 .one,
          (((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1, 0, ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1),
          offV + ci.2) ∈ passCarriedR NT ws ra cutsAt segs cw cv P (.cap w) offW offV ms := by
        simp only [passCarriedR, List.mem_map]
        exact ⟨ci, hci, rfl⟩
      rcases he with rfl | rfl
      · exact Or.inl hreadR
      · refine Or.inr ⟨_, hreadR, rfl, rfl, rfl, rfl, ?_⟩
        obtain ⟨-, -, hone, -, hlen⟩ := hW.2 ci.1 hc
        have h1 : segDecoWord P [(segs (ra w)).getD ci.1.1 (0, false, false, 0)] =
            decoWordAt P ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).1
              ((segs (ra w)).getD ci.1.1 (0, false, false, 0)).2.1 := by
          simp [segDecoWord]
        have h2 := congrArg List.length (h1.symm.trans hone)
        rw [length_decoWordAt, hlen] at h2
        exact h2
  | .comp f g, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases passCarried_return_var f offW offV ms hW.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inl h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inl he', h⟩
      · rcases passCarried_return_var g _ _ _ hW.2.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inr h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inr he', h⟩
  | .tensor f g, offW, offV, ms, hW, e, he => by
      simp only [passCarried, List.mem_append] at he
      rcases he with he | he
      · rcases passCarried_return_var f _ _ _ hW.1 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inl h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inl he', h⟩
      · rcases passCarried_return_var g _ _ _ hW.2 e he with h | ⟨e', he', h⟩
        · exact Or.inl (by simp only [passCarriedR, List.mem_append]; exact Or.inr h)
        · exact Or.inr ⟨e', by simp only [passCarriedR, List.mem_append]; exact Or.inr he', h⟩

/-- **The carried positions of a recipe are read at variables of their letters** when those but the returns are
(Section 12): a return reads the one letter of the node of its reader from the other end, the letter of the
reader or its dual, at the variable of the reader. -/
theorem kindIs_passCarried (lo : Letter → Fin R.letters) (ks : List (Option (Fin R.letters)))
    (r : Recipe) (offW offV : ℕ) (ms : List AccTerm) (hW : WordsOK NT ws ra cutsAt segs P X carries r)
    (hk : ∀ e ∈ passCarriedR NT ws ra cutsAt segs cw cv P r offW offV ms,
      ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ LetterKindIs lo ks[e.2.2]? t') :
    ∀ e ∈ passCarried NT ws ra cutsAt segs cw cv P r offW offV ms,
      ∃ t', (decoWordAt P e.2.1.1 e.2.1.2.2)[e.2.1.2.1]? = some t' ∧ LetterKindIs lo ks[e.2.2]? t' := by
  intro e he
  rcases passCarried_return_var NT ws ra cutsAt segs cw cv P X carries r offW offV ms hW e he with
    h | ⟨e', he', hn, h0', h0, hv, hl⟩
  · exact hk e h
  · obtain ⟨t', ht', hkd⟩ := hk e' he'
    rw [hn, h0'] at ht'
    obtain ⟨t₂, ht₂, hrel⟩ := decoWordAt_one_letter hl e'.2.1.2.2 e.2.1.2.2 ht'
    refine ⟨t₂, by rw [h0]; exact ht₂, ?_⟩
    rw [← hv]
    exact hkd.of_letter hrel

end Returns

end SymPlGH.Record.Direct
