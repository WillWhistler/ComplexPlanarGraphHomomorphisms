module

public import SymPlGH.Even.Direct.Elim.ElimEntryOwnerReturns
public import SymPlGH.Even.Direct.Elim.ElimEntryReads

/-!
# The initial nodes of the elimination with their entries at their sorts

Lemmas 13.27 and 14.37, on the nodes of the elimination of Lemmas 14.34, 14.36 and 14.37.

An entry is at the sort of its variable at the frames `ν` exactly when an entry of the same value at the frames `ν'`
is (`entSortAt_congr_eval`); a node whose frames are placed after a base reads its members so. An owner node has its
entries at their sorts (`entSortsL_owner`) when the carried positions of its recipe are at their sorts at the frames
read from its base (`entSortAt_passCarried`) and the runs of its row are typed: the entries of its reads are read at
runs (`entryAtRun_reads`, `entSortAt_of_atRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Nodes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters RT R₀.letters H} {X : CompressedExpansion R₀.signature} {ws : WordProgram}
  {st : ℕ × ℕ → H × Fin R₀.letters} {tw : ℕ → H} {P : DecoProgram} {segs : ℕ → List (ℕ × Bool)} {addr : ℕ → ℕ}

/-- **An entry is at the sort of its variable at `ν` when an entry of the same value at `ν'` is.** -/
theorem entSortAt_congr_eval {ν ν' : ℕ → H} {c : CExpr R₀.signature} {ρ : H}
    {e e' : AccTerm × (ℕ × ℕ × Bool) × ℕ} (h2 : e.2 = e'.2)
    (h1 : e.1.eval (leafTwAt T X ws c ρ) ν = e'.1.eval (leafTwAt T X ws c ρ) ν')
    (h : EntSortAt T X ws st P ν' c ρ e') : EntSortAt T X ws st P ν c ρ e := by
  intro a l hl t' ht'
  rw [h2] at hl ht'
  rw [h1]
  exact h a l hl t' ht'

variable (hsortR : ∀ (l₁ l₂ : H) (a b : Fin R₀.letters) (v : H), RT.letterSort (T.lo l₁ a) = RT.letterSort (T.lo l₂ b) →
    RT.letterSort (T.lo (l₁ * v) a) = RT.letterSort (T.lo (l₂ * v) b))
  (hone : ∀ (j : ℕ) (b : Bool) (u : H) (t' : DecoLetter), decoWordAt P j b = [t'] →
    TypesPort T X.letterOf st tw P (j, b) u →
      RT.letterSort (T.lo ((st t'.2.1).1 * u⁻¹) (st t'.2.1).2) = RT.letterSort (T.lo 1 (X.letterOf t'.1)))

end Nodes

end SymPlGH.Record.Direct
