module

public import SymPlGH.Even.Direct.Elim.ElimLifts
public import SymPlGH.Evaluation.Odd.Record.LiftedTwistRules
public import SymPlGH.Even.Direct.RouteEntry.RouteEntryDomain

/-!
# The twist of the top label of an expression at the lifts

Lemma 13.25 (the twist `t_f(ρ) = a⁻¹ b` of a node `f: Y → V` at the right lift `ρ`, `a`, `b` the left lifts of its
output and input; `d_(gf) = d_g d_f`, and the tensor rule `t_(f₁ ⊗ f₂)(ρ) = t_(f₁)(σ_(V₂)⁻¹ ρ) t_(f₂)(ρ)`), on the
compressed expressions of Lemma 14.37 (the top label of an expression is the product of the labels of its occurrences,
`rootTerm`).

Read every occurrence variable of an expression at the twist of its coupon at the right lift of the occurrence, and
every reader at one (`varTwist`). When the letters of the expression compose (`LetTyped`) and its word nodes and readers
are untwisted (`LeavesUntwisted`: their input and output words have the same permutation), the top label evaluates to
the twist of the whole expression at its right lift (`eval_rootTerm_twist`): the twists telescope along the composites
and the tensor products. A state, an expression with empty input, read at the right lift `ρ` therefore has the twist
`(σ(V)⁻¹ ρ)⁻¹ ρ = ρ⁻¹ σ(V) ρ` of its output word `V` (`eval_rootTerm_state`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

section Twists

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  (T : LiftedLetters RT R₀.letters H) (X : CompressedExpansion R₀.signature) (ws : WordProgram)

/-- **The twist of a variable at the lifts** Lemma 13.25: the twist of the coupon of an occurrence at the right lift
of the occurrence, one at a reader. -/
def varTwist : Option (Fin R₀.signature.coupons × H) → H
  | some (k, ρ) => nodeTwist T.σ (R₀.signature.input k) (R₀.signature.output k) ρ
  | none => 1

/-- **The leaves other than the occurrences are untwisted**: the word nodes and the readers of an expression have input
and output words of the same permutation (Lemma 13.25: `d_f = 1`). -/
def LeavesUntwisted : CExpr R₀.signature → Prop
  | .comp f g => LeavesUntwisted f ∧ LeavesUntwisted g
  | .tensor f g => LeavesUntwisted f ∧ LeavesUntwisted g
  | .occ _ => True
  | .read a => wordPerm T.σ (outLettersC X ws (.read a)) = wordPerm T.σ (inLettersC X ws (.read a))
  | .select ls => wordPerm T.σ (outLettersC X ws (.select ls)) = wordPerm T.σ (inLettersC X ws (.select ls))
  | .table l s t => wordPerm T.σ (outLettersC X ws (.table l s t)) = wordPerm T.σ (inLettersC X ws (.table l s t))
  | .identity q => wordPerm T.σ (outLettersC X ws (.identity q)) = wordPerm T.σ (inLettersC X ws (.identity q))
  | .cup q => wordPerm T.σ (outLettersC X ws (.cup q)) = wordPerm T.σ (inLettersC X ws (.cup q))
  | .cap q => wordPerm T.σ (outLettersC X ws (.cap q)) = wordPerm T.σ (inLettersC X ws (.cap q))

/-- **The top label of an expression evaluates to the twist of the expression** Lemma 13.25: with every
occurrence variable read at the twist of its coupon at the right lift of its occurrence (`varTwist` of `occLifts`), the
top label `rootTerm` of an expression whose letters compose and whose other leaves are untwisted is its twist
`nodeTwist` at its right lift. -/
theorem eval_rootTerm_twist : ∀ (c : CExpr R₀.signature) (ρ : H) (base : ℕ) (leaf fr : ℕ → H),
    (∀ j, j < (CExpr.varKinds c).length →
      leaf (base + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ c).getD j none)) →
    LetTyped X ws c → LeavesUntwisted T X ws c →
    (rootTerm c base).eval leaf fr = nodeTwist T.σ (inLettersC X ws c) (outLettersC X ws c) ρ
  | .occ k, ρ, base, leaf, fr, hleaf, _, _ => by
      have h := hleaf 0 (by simp [CExpr.varKinds])
      simp only [Nat.add_zero, CExpr.occLifts, List.getD_cons_zero, varTwist] at h
      simp only [rootTerm, AccTerm.eval, h, inLettersC, outLettersC]
  | .read a, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .select ls, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .table l s t, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .identity q, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .cup q, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .cap q, ρ, _, _, _, _, _, hu => by
      simp only [rootTerm, AccTerm.eval]
      exact ((nodeTwist_eq_one_iff T.σ _ _ ρ).mpr hu).symm
  | .comp f g, ρ, base, leaf, fr, hleaf, hlet, hu => by
      have hlf := CExpr.length_occLifts (outPC T X ws) ρ f
      have hf := eval_rootTerm_twist f ρ base leaf fr (fun j hj => by
        have h := hleaf j (by simp only [CExpr.varKinds, List.length_append]; omega)
        simp only [CExpr.occLifts] at h
        rwa [List.getD_append _ _ _ _ (by omega)] at h) hlet.1 hu.1
      have hg := eval_rootTerm_twist g ρ (base + (CExpr.varKinds f).length) leaf fr (fun j hj => by
        have h := hleaf ((CExpr.varKinds f).length + j) (by simp only [CExpr.varKinds, List.length_append]; omega)
        simp only [CExpr.occLifts] at h
        rw [← hlf, getD_append_length_add, hlf, ← Nat.add_assoc] at h
        exact h) hlet.2.1 hu.2
      simp only [rootTerm, AccTerm.eval, hf, hg, inLettersC, outLettersC]
      rw [← hlet.2.2, ← nodeTwist_comp]
  | .tensor f g, ρ, base, leaf, fr, hleaf, hlet, hu => by
      have hlf := CExpr.length_occLifts (outPC T X ws) ((outPC T X ws g)⁻¹ * ρ) f
      have hf := eval_rootTerm_twist f ((outPC T X ws g)⁻¹ * ρ) base leaf fr (fun j hj => by
        have h := hleaf j (by simp only [CExpr.varKinds, List.length_append]; omega)
        simp only [CExpr.occLifts] at h
        rwa [List.getD_append _ _ _ _ (by omega)] at h) hlet.1 hu.1
      have hg := eval_rootTerm_twist g ρ (base + (CExpr.varKinds f).length) leaf fr (fun j hj => by
        have h := hleaf ((CExpr.varKinds f).length + j) (by simp only [CExpr.varKinds, List.length_append]; omega)
        simp only [CExpr.occLifts] at h
        rw [← hlf, getD_append_length_add, hlf, ← Nat.add_assoc] at h
        exact h) hlet.2 hu.2
      simp only [rootTerm, AccTerm.eval, hf, hg, inLettersC, outLettersC]
      exact (nodeTwist_tensor T.σ (inLettersC X ws f) (outLettersC X ws f) (inLettersC X ws g)
        (outLettersC X ws g) ρ).symm

/-- **A state read at the right lift `ρ` has the twist `(σ(V)⁻¹ ρ)⁻¹ ρ` of its output word `V`** (Lemma 13.25 with an
empty input). -/
theorem eval_rootTerm_state (c : CExpr R₀.signature) (ρ : H) (base : ℕ) (leaf fr : ℕ → H)
    (hleaf : ∀ j, j < (CExpr.varKinds c).length →
      leaf (base + j) = varTwist T ((CExpr.occLifts (outPC T X ws) ρ c).getD j none))
    (hlet : LetTyped X ws c) (hu : LeavesUntwisted T X ws c) (hin : inLettersC X ws c = []) :
    (rootTerm c base).eval leaf fr = (leftLift T.σ (outLettersC X ws c) ρ)⁻¹ * ρ := by
  rw [eval_rootTerm_twist T X ws c ρ base leaf fr hleaf hlet hu, hin]
  simp [nodeTwist]

end Twists

end SymPlGH.Record.Direct
