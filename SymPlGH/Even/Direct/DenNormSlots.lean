module

public import SymPlGH.Even.Direct.DenLetterValues

/-!
# The slots of a value split by the kind of its word node

Lemmas 14.23 and 14.37 (a strip value is split at its letter midpoint; a read cup or
read cap value is rebuilt from the half of its segments). A value along one path split by a kind other than a read cup
or a read cap keeps its slots; at a read cup or read cap it keeps them when the rebuilt value reads the same decorated
letters with values (`slotDataM_normAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Norm

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act R₀.readerCount hreaders τ)
  (pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (P : DecoProgram)

/-- **A value along one path split by the kind of its word node keeps its slots**
(Lemmas 14.34 and 14.37): at a kind other
than a read cup or a read cap the split keeps the decorated letters (`expandM_normAt`); at a read cup or a read cap,
when the rebuilt value lies along one path and reads the same decorated letters with values. -/
theorem slotDataM_normAt (k : ℕ) {σ : DecoSel R₀ (RT.Perms ⋊[actHom hτ.act hτ.mul] H)} (hp : PathTerm σ)
    (hcc : k = 1 ∨ k = 2 → PathTerm (normAt P.len k σ) ∧
      (expandM P (normAt P.len k σ)).map (letterValue pv) = (expandM P σ).map (letterValue pv)) :
    PathTerm (normAt P.len k σ) ∧
      CutGraph.slotDataM hτ pv P (normAt P.len k σ) = CutGraph.slotDataM hτ pv P σ := by
  by_cases hk : k = 1 ∨ k = 2
  · obtain ⟨hpN, hlv⟩ := hcc hk
    refine ⟨hpN, ?_⟩
    rw [slotDataM_eq_expandM hτ pv P _ hpN, slotDataM_eq_expandM hτ pv P σ hp]
    have := congrArg (List.map (Sum.inl : _ → _ ⊕ (Σ a : Fin R₀.letters, Fin (R₀.readerCount a)))) hlv
    simpa only [List.map_map, Function.comp_def] using this
  · simp only [not_or] at hk
    obtain ⟨hpN, he⟩ := expandM_normAt P P.len hk.1 hk.2 hp
    refine ⟨hpN, ?_⟩
    rw [slotDataM_eq_expandM hτ pv P _ hpN, slotDataM_eq_expandM hτ pv P σ hp, he]

end Norm

end SymPlGH.Record.Direct
