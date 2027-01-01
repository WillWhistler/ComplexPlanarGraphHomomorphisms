module

public import SymPlGH.Evaluation.Ordinary.Palette.ClassReads
public import SymPlGH.Evaluation.Structural.CodeMul

/-!
# The wiring of the code letter in the physical palette

Theorem 17.5 and Lemmas 17.15 and 17.27. On the point basis of the code letter `κ`:

* the product of the code reads `d^(-1/2) [s = t = u]` (`read_kMul`), so COPY of the points is
  `√d` times its adjoint (`copy_eq_kMul`);
* the unit of the code reads `√d` at every point, so the counit of the points is `1/√d` times its
  adjoint (`counit_eq_kUnit`);
* the passage of the code past a line is the charge permutation of the points beside the one-point
  line coordinate (`crossKY_line_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Structural
open PlanarHom SymPlGH SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The passage of the code past a line is the charge permutation** of the code points beside the
one-point line coordinate (Lemma 17.6: `c(e_a ⊗ w) = w ⊗ e_(π_w a)`). -/
theorem crossKY_line_eq (r : Fin L.period) (d : Bool) :
    (palette P words).read (PalGen.crossKY (.line r d)) =
      fun p i => if p.2 = lineCodePerm P (r, d) i.1 then (1 : ℂ) else 0 := by
  have e₁ : codeIso P.atoms ⊗ₖ lineChart =
      (codeIso P.atoms).submatrix (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
        (fun p => p.1) := by
    ext ⟨a, u⟩ ⟨x, i⟩
    simp [kroneckerMap_apply, lineChart]
  have e₂ : lineChart ⊗ₖ codeIso P.atoms =
      (codeIso P.atoms).submatrix (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit)
        (fun p => p.2) := by
    ext ⟨u, a⟩ ⟨i, x⟩
    simp [kroneckerMap_apply, lineChart]
  change compress (lineChart ⊗ₖ codeIso P.atoms)
    (retype (X := .tensor (.letter ()) (.letter ())) (Y := .tensor (.letter ()) (.letter ()))
      (X' := .tensor (.tensor (.letter ()) (.letter ())) .empty)
      (Y' := .tensor .empty (.tensor (.letter ()) (.letter ()))) rfl rfl (lineCross P (r, d)))
    (codeIso P.atoms ⊗ₖ lineChart) = _
  rw [e₁, e₂]
  erw [retype_eq_submatrix _ _ _ (Equiv.uniqueProd (Fin L.order × Fin L.order) Unit)
    (Equiv.prodUnique (Fin L.order × Fin L.order) Unit)
    (fun y => by funext i; fin_cases i <;> rfl) (fun x => by funext i; fin_cases i <;> rfl),
    compress_submatrix, compress, lineCross_compress]
  ext ⟨i, s⟩ ⟨t, j⟩
  rfl

/-! ## The literal passage of the code past the strand and the code charges -/

end SymPlGH.Evaluation.Ordinary.Palette
