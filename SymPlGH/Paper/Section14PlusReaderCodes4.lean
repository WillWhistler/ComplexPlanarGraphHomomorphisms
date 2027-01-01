module

public import SymPlGH.Paper.Section14DiscHiddenTurns
public import SymPlGH.Paper.Section14PlusKeyFrontVarsOn

/-!
# Four reader codes respecting the operation (Lemma 14.54, proof of Lemma 14.36)

Four numbers are reader codes of one letter whose global slots satisfy the operation (`ReaderCodes4`); the property is
carried along four chains that follow compatible permutations of the global slots (`ReaderCodes4.push`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} (RT : RecordDatum L)
  (op : Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth → Fin RT.slotWidth)

/-- The four numbers are valid reader codes and their global slots satisfy the operation. -/
def ReaderCodes4 (a : Fin RT.letters) (n₁ n₂ n₃ n : ℕ) : Prop :=
  ∃ i₁ i₂ i₃ i : Fin (RT.readerCount a),
    n₁ = i₁.val ∧ n₂ = i₂.val ∧ n₃ = i₃.val ∧ n = i.val ∧
    RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i⟩ =
      op (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₁⟩)
        (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₂⟩)
        (RT.globalSlot ⟨RT.letterSort a, RT.readerSlot a i₃⟩)

variable {RT op} {a b : Fin RT.letters} {n₁ n₂ n₃ n : ℕ}

private theorem follows_slot4 [RT.PrincipalReaders]
    {f : Equiv.Perm ℕ} {g : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (hf : Follows f g a b) (i : Fin (RT.readerCount a)) :
    ∃ j : Fin (RT.readerCount b),
      f i % textLabelCount RT = j.val ∧
      g ⟨RT.letterSort a, RT.readerSlot a i⟩ = ⟨RT.letterSort b, RT.readerSlot b j⟩ := by
  obtain ⟨h, e⟩ := hf i (i.isLt.trans_eq (RT.readerCount_eq_slots a))
  have h' := h.trans_eq (RT.readerCount_eq_slots b).symm
  refine ⟨⟨_, h'⟩, Nat.mod_eq_of_lt (h'.trans_le (readerCount_le_textLabelCount RT b)), ?_⟩
  rw [RT.readerSlot_eq_cast, RT.readerSlot_eq_cast]
  exact e

/-- Transport the four reader codes along four chains following compatible permutations of global slots. -/
theorem ReaderCodes4.push [RT.PrincipalReaders] (h : ReaderCodes4 RT op a n₁ n₂ n₃ n)
    {f₁ f₂ f₃ f : Equiv.Perm ℕ} {g₁ g₂ g₃ g : Equiv.Perm (Σ s, Fin (RT.slots s))}
    (h₁ : Follows f₁ g₁ a b) (h₂ : Follows f₂ g₂ a b) (h₃ : Follows f₃ g₃ a b) (h₀ : Follows f g a b)
    (hg : ∀ s (i₁ i₂ i₃ i : Fin (RT.slots s)),
      RT.globalSlot ⟨s,i⟩ = op (RT.globalSlot ⟨s,i₁⟩) (RT.globalSlot ⟨s,i₂⟩) (RT.globalSlot ⟨s,i₃⟩) →
      RT.globalSlot (g ⟨s,i⟩) =
        op (RT.globalSlot (g₁ ⟨s,i₁⟩)) (RT.globalSlot (g₂ ⟨s,i₂⟩)) (RT.globalSlot (g₃ ⟨s,i₃⟩))) :
    ReaderCodes4 RT op b (f₁ n₁ % textLabelCount RT) (f₂ n₂ % textLabelCount RT)
      (f₃ n₃ % textLabelCount RT) (f n % textLabelCount RT) := by
  obtain ⟨i₁, i₂, i₃, i, rfl, rfl, rfl, rfl, hi⟩ := h
  obtain ⟨j₁, h₁', e₁⟩ := follows_slot4 h₁ i₁
  obtain ⟨j₂, h₂', e₂⟩ := follows_slot4 h₂ i₂
  obtain ⟨j₃, h₃', e₃⟩ := follows_slot4 h₃ i₃
  obtain ⟨j, h', e⟩ := follows_slot4 h₀ i
  refine ⟨j₁, j₂, j₃, j, h₁', h₂', h₃', h', ?_⟩
  rw [← e, ← e₁, ← e₂, ← e₃]
  exact hg _ _ _ _ _ hi


end SymPlGH.Paper.Section14Record
