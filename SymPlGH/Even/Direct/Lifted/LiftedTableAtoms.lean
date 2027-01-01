module

public import SymPlGH.Even.Direct.Lifted.LiftedOwnerFitsTD
public import SymPlGH.Even.Direct.TerminalThreadIn

/-!
# Properties at the atoms of a recipe from the members threaded to them

Lemmas 14.34 and 14.37, read at the lifts.

A property holds at the atoms of a recipe (`AtAtomsL`) when it holds at every atom under an invariant passed to the
arms as `AtAtomsL` passes its arguments (`atAtomsL_of_inv`). The members a recipe threads to its atoms are the values
of their source ends (`AtomsIn`), an invariant of this kind, and these are equalities in every group: so a property
holds at the atoms when it holds at every atom whose members are the values of its source ends
(`atAtomsL_of_atomsIn`). At a table of list `1` whose source ends carry the members of its source segments, the
members threaded to it are those members in every group (`eval_ms_of_atomsIn_coupon`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "Recipe" => SymPlGH.Record.Direct.Expr

section Atoms

variable {L : ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} [Group H]
  (outP : CExpr R₀.signature → H) (NT : NodeTables R₀.signature) (ws : WordProgram) (ra : ℕ → ℕ)
  (cutsAt : ℕ → List (ℕ × ℕ × ℕ × ℕ)) (segs : ℕ → List (ℕ × Bool × Bool × ℕ)) (cw cv : ℕ → List AccTerm)
  (F : H → Recipe → ℕ → ℕ → List AccTerm → Prop)

/-- **A property at the atoms from an invariant**: when an invariant passed to the arms as `AtAtomsL` passes its
arguments gives the property at every atom, the property holds at the atoms of every recipe where the invariant
holds. -/
theorem atAtomsL_of_inv (I : H → Recipe → ℕ → ℕ → List AccTerm → Prop)
    (hIc : ∀ ρ f g offW offV ms, I ρ (.comp f g) offW offV ms →
      I ρ f offW offV ms ∧
        I ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (memOut NT ws ra cutsAt segs cw cv f offW offV ms))
    (hIt : ∀ ρ f g offW offV ms, I ρ (.tensor f g) offW offV ms →
      I (permLift (outP (recipeC NT ws ra cutsAt g)) ρ) f offW offV (armIn NT ws ra cutsAt segs f g offV ms) ∧
        I ρ g (offW + wordCount (recipeC NT ws ra cutsAt f)) (offV + nVars (recipeC NT ws ra cutsAt f))
          (ms.drop (f.segSrc segs ra).length))
    (hat : ∀ ρ r offW offV ms, (∀ f g, r ≠ .comp f g) → (∀ f g, r ≠ .tensor f g) → I ρ r offW offV ms →
      F ρ r offW offV ms) :
    ∀ (ρ : H) (r : Recipe) (offW offV : ℕ) (ms : List AccTerm), I ρ r offW offV ms →
      AtAtomsL outP NT ws ra cutsAt segs cw cv F ρ r offW offV ms
  | ρ, .comp f g, offW, offV, ms, hI => by
      obtain ⟨hf, hg⟩ := hIc ρ f g offW offV ms hI
      exact ⟨atAtomsL_of_inv I hIc hIt hat ρ f offW offV ms hf, atAtomsL_of_inv I hIc hIt hat ρ g _ _ _ hg⟩
  | ρ, .tensor f g, offW, offV, ms, hI => by
      obtain ⟨hf, hg⟩ := hIt ρ f g offW offV ms hI
      exact ⟨atAtomsL_of_inv I hIc hIt hat _ f offW offV _ hf, atAtomsL_of_inv I hIc hIt hat ρ g _ _ _ hg⟩
  | ρ, .coupon l s t, offW, offV, ms, hI =>
      hat ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hI
  | ρ, .identity w, offW, offV, ms, hI =>
      hat ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hI
  | ρ, .cup w, offW, offV, ms, hI =>
      hat ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hI
  | ρ, .cap w, offW, offV, ms, hI =>
      hat ρ _ offW offV ms (fun _ _ h => by cases h) (fun _ _ h => by cases h) hI

variable (ws0 : WordProgram) (val : (ℕ × ℕ) × Bool → AccTerm)

end Atoms

end SymPlGH.Record.Direct
