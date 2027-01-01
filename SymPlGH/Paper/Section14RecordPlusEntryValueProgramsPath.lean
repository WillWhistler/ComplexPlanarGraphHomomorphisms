module

public import SymPlGH.Paper.Section14RecordPlusEntryValuesSteps

/-!
# The pair of a band as a product along the path of its letter (Section 14.10, Lemma 14.47; Lemma 14.37)

The pair of the input letter `k` of an expression `c` at the right lift `ρ` (`srcPair` at the left lift of the input of
`c`) is a product of one factor per tensor product `f ⊗ g` whose first arm the letter enters on its way to the leaf
that reads it (`pathV`, `srcPair_eq_pathV`): the top label of `g` at the right lift of the tensor product, with the
change of lift `ρ_f⁻¹ · s(f) · s(f ⊗ g)⁻¹ · ρ` from the right lift `ρ` of the tensor product to the right lift `ρ_f` of
its first arm, `s` the permutations of the inputs. The factor does not depend on the letter; the letter only selects
the path.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))}
  (hτ : SlotTwist T A act R₀.readerCount hreaders τ) {d : ℕ} (code : RT.Perms ↪ Fin d)
  (inProgram outP : CExpr R₀.signature → H) (ws : WordProgram)

/-- **The factor of a tensor product** `f ⊗ g` at its right lift `ρ` and its first variable `vb`: the top label of `g`,
with the change of lift from `ρ` to the right lift of `f`. -/
def tensorFactor (y : List (Fin d)) (ρ : H) (f g : CExpr R₀.signature) (vb : ℕ) :
    RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  ⟨topCL code act inProgram outP g ((y.drop (vb + nVars f)).take (nVars g)) ρ,
    (permLift (outP g) ρ)⁻¹ * inProgram f * (inProgram (.tensor f g))⁻¹ * ρ⟩

/-- **The pair of the input letter `k` along its path**: the product of the factors of the tensor products whose first
arms it enters, the innermost first. -/
def pathV (y : List (Fin d)) : H → CExpr R₀.signature → ℕ → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H
  | ρ, .tensor f g, vb, k =>
      if k < inLen ws f then pathV y (permLift (outP g) ρ) f vb k * tensorFactor hτ code inProgram outP y ρ f g vb
      else pathV y ρ g (vb + nVars f) (k - inLen ws f)
  | ρ, .comp f _, vb, k => pathV y ρ f vb k
  | _, _, _, _ => 1

variable {inProgram outP ws}

/-- **The pair of a band is the product along the path of its letter.** -/
theorem srcPair_eq_pathV {X : CompressedExpansion R₀.signature} (hin : ∀ s, inProgram s = wordPerm T.σ (inLettersC X ws s))
    (y : List (Fin d)) :
    ∀ (ρ : H) (c : CExpr R₀.signature) (vb k : ℕ),
      srcPair hτ code inProgram outP X ws ρ (permLift (inProgram c) ρ) c vb y k = pathV hτ code inProgram outP ws y ρ c vb k
  | ρ, .tensor f g, vb, k => by
      have hlf : (inLettersC X ws f).length = inLen ws f := length_inLettersC X ws f
      by_cases hk : k < inLen ws f
      · have ih := srcPair_eq_pathV hin y (permLift (outP g) ρ) f vb k
        have htk : (inLettersC X ws (.tensor f g)).take k = (inLettersC X ws f).take k := by
          simp only [inLettersC]
          rw [List.take_append_of_le_length (by omega)]
        simp only [pathV, hk, ite_true]
        rw [← ih]
        unfold srcPair
        simp only [srcMovesL, hk, ite_true, movesPair, htk]
        congr 1
        unfold tensorFactor
        congr 1
        simp only [permLift]
        group
      · have ih := srcPair_eq_pathV hin y ρ g (vb + nVars f) (k - inLen ws f)
        simp only [pathV, hk, ite_false]
        rw [← ih]
        unfold srcPair
        simp only [srcMovesL, hk, ite_false]
        congr 1
        have htk : (inLettersC X ws (.tensor f g)).take k =
            inLettersC X ws f ++ (inLettersC X ws g).take (k - inLen ws f) := by
          simp only [inLettersC]
          rw [List.take_append, List.take_of_length_le (by omega), hlf]
        rw [htk, wordPerm_append, hin (.tensor f g), hin g]
        simp only [inLettersC, wordPerm_append, permLift]
        group
  | ρ, .comp f g, vb, k => by
      have ih := srcPair_eq_pathV hin y ρ f vb k
      have hcf : inProgram (.comp f g) = inProgram f := by rw [hin, hin f]; rfl
      simp only [pathV]
      rw [← ih]
      unfold srcPair
      simp only [srcMovesL, hcf]
      rfl
  | ρ, .occ _, vb, k | ρ, .read _, vb, k | ρ, .select _, vb, k | ρ, .table _ _ _, vb, k
  | ρ, .identity _, vb, k | ρ, .cup _, vb, k | ρ, .cap _, vb, k => by
      simp [srcPair, srcMovesL, movesPair, pathV]

end SymPlGH.Paper.Section14Record
