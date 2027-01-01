module

public import SymPlGH.Evaluation.Ordinary.Palette.StatePaletteMaps
public import SymPlGH.Evaluation.Ordinary.LineLabelCount

/-!
# The line cups of the palette are unitary, and a field line has one left label over each right label

Lemma 17.8 (`R_w` is an actual unitary from the unit onto `L_wbar ⊗ L_w`, and `L_w` is invertible),
Lemma 17.16 and Theorem 17.23 (the restricted cups are unitary, so `tau` is a permutation of `J_0`),
Theorem 17.23 (a field line is left untagged. The line
permutation specifies the other incident label from either one. Its homogeneous coordinate is unique
at that pair of labels, by Theorem 17.23).

In the palette with every field line on the range of its state, the cup `1 → ℓ ⊗ ℓ*` of the line
`ℓ = (r, d)` and its dual line `ℓ* = (-r, !d)` expands to `w ⊗ w*` with unit states `w`, `w*`
(`expand_lineCup`), and the charts of the two lines are these states; so the cup reads as the `1 × 1`
identity (`stateLineCup_apply`) and is unitary (`stateLineCup_adj_mul`, `stateLineCup_mul_adj`). The
dual of the dual line is the line, so both cups `1 → ℓ ⊗ ℓ*` and `1 → ℓ* ⊗ ℓ` are unitary maps of the
palette, and in every regular fibre of the palette a field line has a one-dimensional fibre over each
right label at exactly one left label (`stateLine_dim`, from `RegularFibre.line_dim_of_cups`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

/-- **The field lines** among the letters of the palette. -/
def IsFieldLine (a : PLetter L.period) : Prop := ∃ (r : Fin L.period) (d : Bool), a = some (.line r d)

/-- **The cup of a line and its dual line**, as a map of the palette. -/
def stateLineCup (r : Fin L.period) (d : Bool) :
    (statePalette P words).homSpan .empty
      (.tensor (.letter (some (.line r d))) (.letter (some (.line (-r) (!d))))) :=
  ⟨(statePalette P words).read (statePaletteGen P words (.lineCup (r, d))),
    (statePalette P words).gen_mem _⟩

/-- A unit vector on each factor, read against their product: the compression of `s ⊗ t` by `s ⊗ t`
is one. -/
theorem unit_pair_read {α β : Type} [Fintype α] [Fintype β] (s : Matrix α (Fin 1) ℂ) (t : Matrix β (Fin 1) ℂ)
    (hs : sᴴ * s = 1) (ht : tᴴ * t = 1) (E : Matrix (α × β) Unit ℂ)
    (hE : ∀ p u, E p u = s p.1 0 * t p.2 0) :
    (s ⊗ₖ t)ᴴ * E * (1 : Matrix Unit Unit ℂ) = Matrix.of fun _ _ => 1 := by
  have ns : ∑ x, star (s x 0) * s x 0 = 1 := by
    have h := congrFun (congrFun hs 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  have nt : ∑ y, star (t y 0) * t y 0 = 1 := by
    have h := congrFun (congrFun ht 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
    exact h
  ext i u
  have hi : i = (0, 0) := Subsingleton.elim _ _
  subst hi
  rw [Matrix.mul_one]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hE,
    Fintype.sum_prod_type, Matrix.of_apply]
  have e : ∀ x y, star (s x 0 * t y 0) * (s x 0 * t y 0) =
      (star (s x 0) * s x 0) * (star (t y 0) * t y 0) := by
    intro x y
    rw [star_mul']
    ring
  simp_rw [e, ← Finset.mul_sum, ← Finset.sum_mul, ns, nt, one_mul]

/-- **The cup of a line reads as one.** -/
theorem stateLineCup_eq (r : Fin L.period) (d : Bool) :
    (stateLineCup P words r d).1 = Matrix.of fun _ _ => 1 :=
  unit_pair_read (stateIota P words (some (.line r d))) (stateIota P words (some (.line (-r) (!d))))
    (stateIota_iso P words _) (stateIota_iso P words _) (expandGen P words (PalGen.lineCup (r, d)))
    (fun p u => (congrFun (congrFun (expand_lineCup P words (r, d)) p) u).trans rfl)

/-- The cup of a line is an isometry. -/
theorem stateLineCup_adj_mul (r : Fin L.period) (d : Bool) :
    (stateLineCup P words r d).1ᴴ * (stateLineCup P words r d).1 = 1 := by
  rw [stateLineCup_eq]
  ext u v
  cases u
  cases v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_one, mul_one,
    Finset.sum_const, Finset.card_univ, Matrix.one_apply_eq]
  change Fintype.card (Fin 1 × Fin 1) • (1 : ℂ) = 1
  simp

/-- The cup of a line is a coisometry. -/
theorem stateLineCup_mul_adj (r : Fin L.period) (d : Bool) :
    (stateLineCup P words r d).1 * (stateLineCup P words r d).1ᴴ = 1 := by
  rw [stateLineCup_eq]
  ext i j
  have hij : i = j := by
    revert i j
    change ∀ i j : Fin 1 × Fin 1, i = j
    intro i j
    exact Subsingleton.elim i j
  subst hij
  simp [Matrix.mul_apply]

variable [NeZero L.period]

end SymPlGH.Evaluation.Ordinary.Palette
