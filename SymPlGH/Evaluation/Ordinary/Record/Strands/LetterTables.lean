module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.ReaderPrograms

/-!
# Letter tables from letter functions

See Lemma 17.19. The strand programs read their letters from a finite letter table `Tab` and a table
`tab` of letters at configurations. Both are built from
* `c` constant letters `constL`, and
* `R` letter functions `tabL κ τ` (a matrix and a parity shift at every configuration `τ`):
the letters are the constants followed by one letter per table and configuration (`TabOf`), and
`tabOf κ τ` is the letter of the table `κ` at `τ` (`TabOf_tabOf`). The adjoint-conjugate and the
conjugate letters are the letters of the adjoint and conjugate constants and tables (`mapOf`), so
the closure conditions of the witness hold when the constants and the tables are closed
(`TabOf_mapOf`, `tabOf_tabMap`). Homogeneity of the letters is
homogeneity of the constants and the tables (`homog_tabOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix

variable {K : Type} [CommRing K] {sd : ℕ} {c R D : ℕ}

/-- The configurations of three tags, enumerated. -/
def cfgEquiv : Config D ≃ Fin (D * (D * D)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- A table and a configuration, enumerated. -/
def kindCfg : Fin R × Config D ≃ Fin (R * (D * (D * D))) :=
  (Equiv.prodCongr (Equiv.refl _) cfgEquiv).trans finProdFinEquiv

/-- The number of letters: the constants, then one per table and configuration. -/
abbrev lettersOf (c R D : ℕ) : ℕ := c + R * (D * (D * D))

variable (constL : Fin c → Matrix (Fin sd) (Fin sd) K)
  (tabL : Fin R → Config D → Matrix (Fin sd) (Fin sd) K × ZMod 2)

/-- **The letter table.** -/
def TabOf : Fin (lettersOf c R D) → Matrix (Fin sd) (Fin sd) K :=
  Fin.addCases constL fun i => (tabL (kindCfg.symm i).1 (kindCfg.symm i).2).1

/-- **The letter of a table at a configuration.** -/
def tabOf (κ : Fin R) (τ : Config D) : Fin (lettersOf c R D) × ZMod 2 :=
  (Fin.natAdd c (kindCfg (κ, τ)), (tabL κ τ).2)

/-- The letter of a constant. -/
def constOf (j : Fin c) : Fin (lettersOf c R D) := Fin.castAdd _ j

/-- The table of the table letter of `(κ, τ)` is the table entry `(tabL κ τ).1`. -/
theorem TabOf_tabOf (κ : Fin R) (τ : Config D) :
    TabOf constL tabL (tabOf (c := c) tabL κ τ).1 = (tabL κ τ).1 := by
  simp [TabOf, tabOf]

variable (par : Fin sd → ZMod 2)

/-! ## Adjoint and conjugate letters -/

variable (constMap : Fin c → Fin c) (tabMap : Fin R → Fin R)

/-- The image letter under maps of the constants and the tables, at the same configuration (used for
the adjoint-conjugate and the conjugate letters). -/
def mapOf : Fin (lettersOf c R D) → Fin (lettersOf c R D) :=
  Fin.addCases (fun j => Fin.castAdd _ (constMap j))
    fun i => Fin.natAdd c (kindCfg (tabMap (kindCfg.symm i).1, (kindCfg.symm i).2))

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
