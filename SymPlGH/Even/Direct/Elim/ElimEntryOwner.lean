module

public import SymPlGH.Even.Direct.Elim.ElimEntryTyped
public import SymPlGH.Even.Direct.Elim.ElimEntryCoupon
public import SymPlGH.Even.Direct.Lifted.LiftedRecipeCarried
public import SymPlGH.Even.Direct.TD.TDFrameBridges

/-!
# The lifts of the carried positions of a recipe are the lifts of their variables

Lemmas 14.34, 14.36 and 14.37, at the lifts of Lemma 13.25: an occurrence reads its
source and target from the left lifts of their words at its right lift, a composite reads its arms at its right lift,
a tensor product its first arm at the left lift of the output of the second.

The carried positions of a recipe at a right lift come with the lifts of their letters (`passCarriedLL`). They have the
lifts of their variables (`AnnotLifts`) when every entry whose word is one letter is read at its first letter, its
variable is a variable of the expression after the variable offset, and the variable reads, at its lift, a typed letter
of the sort of the letter at the lift of the entry. A composite and a tensor product keep this (`annotLifts_comp`,
`annotLifts_tensor`, the first arm of a tensor product read at the left lift of the output of the second, which is the
right lift `passCarriedLL` gives it). The readers of a segment list read from the left lift of its letters, the
variables reading its letters at the left lifts of the letters from each on, have it (`annotLifts_carriedAtL`): at the
typed datum the lift after a word is the permutation of the word times the lift (`after_rdTD`), so the lift of the
letter `j` is the left lift of the letters from `j` on.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Annot

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram) (P : DecoProgram)

/-- **The entries of a list with lifts have the lifts of their variables** in the expression `c` read at the right
lift `ρ`, its variables after the offset `offV` Lemma 13.25. -/
def AnnotLifts (c : CExpr R₀.signature) (ρ : H) (offV : ℕ)
    (es : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)) : Prop :=
  ∀ p ∈ es, ∀ t' : DecoLetter, decoWordAt P p.1.2.1.1 p.1.2.1.2.2 = [t'] → p.1.2.1.2.1 = 0 ∧
    ∃ i < nVars c, p.1.2.2 = offV + i ∧ ∀ (a : Fin R₀.letters) (l : H),
      (varLifts T X ws c ρ)[i]? = some (some a, l) →
        RT.letterSort (T.lo l a) = RT.letterSort (T.lo p.2 (X.letterOf t'.1))

variable {T X ws P}

/-- Annotated lifts are preserved by concatenation. -/
theorem annotLifts_append {c : CExpr R₀.signature} {ρ : H} {offV : ℕ}
    {E₁ E₂ : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)}
    (h₁ : AnnotLifts T X ws P c ρ offV E₁) (h₂ : AnnotLifts T X ws P c ρ offV E₂) :
    AnnotLifts T X ws P c ρ offV (E₁ ++ E₂) := fun p hp =>
  (List.mem_append.mp hp).elim (h₁ p) (h₂ p)

/-- **A composite keeps the lifts of the variables**: its arms at its right lift, the second after the first. -/
theorem annotLifts_comp {f g : CExpr R₀.signature} {ρ : H} {offV : ℕ}
    {E₁ E₂ : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)}
    (h₁ : AnnotLifts T X ws P f ρ offV E₁) (h₂ : AnnotLifts T X ws P g ρ (offV + nVars f) E₂) :
    AnnotLifts T X ws P (.comp f g) ρ offV (E₁ ++ E₂) := by
  have hlf : (varLifts T X ws f ρ).length = nVars f := by rw [length_varLifts, length_liftVarKinds]
  have hn : nVars (CExpr.comp f g) = nVars f + nVars g := by
    show (CExpr.varKinds f ++ CExpr.varKinds g).length = _
    rw [List.length_append]
  intro p hp t' ht'
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h0, i, hi, he, hl⟩ := h₁ p hp t' ht'
    refine ⟨h0, i, by rw [hn]; omega, he, fun a l hal => hl a l ?_⟩
    rwa [varLifts_comp, List.getElem?_append_left (by rw [hlf]; exact hi)] at hal
  · obtain ⟨h0, i, hi, he, hl⟩ := h₂ p hp t' ht'
    refine ⟨h0, nVars f + i, by rw [hn]; omega, by rw [he]; omega, fun a l hal => hl a l ?_⟩
    rwa [varLifts_comp, List.getElem?_append_right (by rw [hlf]; omega), hlf, Nat.add_sub_cancel_left] at hal

/-- **A tensor product keeps the lifts of the variables**: its first arm at the left lift of the output of the second,
the second at its right lift. -/
theorem annotLifts_tensor {f g : CExpr R₀.signature} {ρ : H} {offV : ℕ}
    {E₁ E₂ : List ((AccTerm × (ℕ × ℕ × Bool) × ℕ) × H)}
    (h₁ : AnnotLifts T X ws P f (permLift (outPC T X ws g) ρ) offV E₁)
    (h₂ : AnnotLifts T X ws P g ρ (offV + nVars f) E₂) :
    AnnotLifts T X ws P (.tensor f g) ρ offV (E₁ ++ E₂) := by
  have hpl : permLift (outPC T X ws g) ρ = leftLift T.σ (outLettersC X ws g) ρ := rfl
  have hlf : ∀ ρ', (varLifts T X ws f ρ').length = nVars f := fun ρ' => by rw [length_varLifts, length_liftVarKinds]
  have hn : nVars (CExpr.tensor f g) = nVars f + nVars g := by
    show (CExpr.varKinds f ++ CExpr.varKinds g).length = _
    rw [List.length_append]
  intro p hp t' ht'
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨h0, i, hi, he, hl⟩ := h₁ p hp t' ht'
    refine ⟨h0, i, by rw [hn]; omega, he, fun a l hal => hl a l ?_⟩
    rwa [varLifts_tensor, List.getElem?_append_left (by rw [hlf]; exact hi), ← hpl] at hal
  · obtain ⟨h0, i, hi, he, hl⟩ := h₂ p hp t' ht'
    refine ⟨h0, nVars f + i, by rw [hn]; omega, by rw [he]; omega, fun a l hal => hl a l ?_⟩
    rwa [varLifts_tensor, List.getElem?_append_right (by rw [hlf]; omega), hlf, Nat.add_sub_cancel_left] at hal

end Annot

section CarriedAt

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {tl : Letter → H → Letter} {loT : Letter → Fin RT.letters} {A : H → Matrix RT.Reg RT.Reg L.K}
  {act : H → RT.Perms → RT.Perms} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} {hτ : SlotTwist T A act R₀.readerCount hreaders τ}
  {pv : ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H} {D₀ : DecoReading R₀}
  {untyped : Fin RT.letters → Fin R₀.letters} {hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a}
  {P : DecoProgram} {κ : ℕ → H}

local notation "𝓡" => rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ

/-- **The readers of a segment list read from the left lift of its letters have the lifts of their variables**: when
the variables after `i₀` read the letters of the segments, every letter `j` at the left lift of the letters from `j`
on, the entry `j` of the list sits at the permutation of the letters before it times the left lift of the word. -/
theorem annotLifts_carriedAtL {c : CExpr R₀.signature} {ρ ρ' : H} (offV i₀ : ℕ) :
    ∀ (l0 : H) (l : List (ℕ × Bool × Bool × ℕ)) (ms : List AccTerm) (Ls : List (Fin R₀.letters)) (pre : ℕ),
      l0 = leftLift T.σ Ls ρ' → Ls = (segsLetters X.letterOf P (segPairs l)) →
      (∀ j < Ls.length, i₀ + pre + j < nVars c ∧ ∀ a, Ls[j]? = some a →
        (varLifts T X ws c ρ)[i₀ + pre + j]? = some (some a, leftLift T.σ (Ls.drop j) ρ')) →
      AnnotLifts T X ws P c ρ offV ((𝓡).carriedAtL P l0 (offV + i₀ + pre) l ms)
  | _, [], _, _, _, _, _, _ => fun p hp => by
      simp only [MemberReading.carriedAtL] at hp; exact absurd hp List.not_mem_nil
  | _, _ :: _, [], _, _, _, _, _ => fun p hp => by
      simp only [MemberReading.carriedAtL] at hp; exact absurd hp List.not_mem_nil
  | l0, s :: l, m :: ms, Ls, pre, hl0, hLs, hv => by
      have hsplit : Ls = segLetters X.letterOf P (s.1, s.2.1) ++ segsLetters X.letterOf P (segPairs l) := by
        rw [hLs]
        simp [segPairs, segsLetters]
      obtain ⟨Ws, hWs⟩ : ∃ Ws, segLetters X.letterOf P (s.1, s.2.1) = Ws := ⟨_, rfl⟩
      rw [hWs] at hsplit
      have hWlen : Ws.length = P.len s.1 := by rw [← hWs]; simp [segLetters]
      intro p hp t' ht'
      simp only [MemberReading.carriedAtL] at hp
      rcases List.mem_append.mp (show p ∈ _ ++ _ from hp) with hp | hp
      · -- a letter of the first segment
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
        rw [List.mem_range] at hj
        dsimp only at ht' ⊢
        have hlen1 : P.len s.1 = 1 := by
          have := congrArg List.length ht'
          simpa using this
        have hj0 : j = 0 := by omega
        subst hj0
        have hW1 : Ws = [X.letterOf t'.1] := by
          rw [← hWs, segLetters, ht']
          rfl
        have h0 := hv 0 (by rw [hsplit, List.length_append, hWlen]; omega)
        refine ⟨rfl, i₀ + pre, by simpa using h0.1, by omega, fun a l' hal => ?_⟩
        have h0' := h0.2 (X.letterOf t'.1) (by rw [hsplit, hW1]; rfl)
        rw [Nat.add_zero] at h0'
        rw [h0'] at hal
        simp only [Option.some.injEq, Prod.mk.injEq] at hal
        obtain ⟨rfl, rfl⟩ := hal
        rw [after_rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ, List.take_zero, List.drop_zero, hl0]
        simp
      · -- a letter of a later segment
        have hlift : (𝓡).after l0 (((decoWordAt P s.1 s.2.1).map Prod.fst).map X.letterOf) =
              (leftLift T.σ (segsLetters X.letterOf P (segPairs l)) ρ' : H) := by
          rw [after_rdTD T X.letterOf tl loT hτ pv D₀ untyped hcount P κ, hl0, hsplit, ← hWs]
          exact wordPerm_mul_leftLift_append T.σ _ _ ρ'
        rw [show offV + i₀ + pre + P.len s.1 = offV + i₀ + (pre + Ws.length) by rw [hWlen]; omega] at hp
        refine annotLifts_carriedAtL offV i₀ _ l ms _ (pre + Ws.length) hlift rfl (fun j hj => ?_) p hp t' ht'
        have h := hv (Ws.length + j) (by rw [hsplit, List.length_append]; omega)
        rw [show i₀ + pre + (Ws.length + j) = i₀ + (pre + Ws.length) + j by omega] at h
        refine ⟨h.1, fun a ha => ?_⟩
        have e2 : Ls.drop (Ws.length + j) = (segsLetters X.letterOf P (segPairs l)).drop j := by
          rw [hsplit]; simp
        rw [← e2]
        exact h.2 a (by rw [hsplit, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact ha)

end CarriedAt

end SymPlGH.Record.Direct
