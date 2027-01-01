module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EndMatrixUnits

/-!
# The matrix units of the neutral algebra acting on the strand and on the odd strands

Theorem 17.23 (on `X` the ordinary matrix bimodule decomposition with multiplicities: the two actions commute
and are star actions, by associativity and the balanced dagger Frobenius identities in class coordinates;
restriction to the read projections), Lemma 17.27 (matrix factors are taken in orthonormal homogeneous matrix
units with one scale per corner, by the left and right star actions).

At a reading of the palette with field lines on states, let states `f i p q` of the strand be matrix units of the
blocks of its neutral algebra, all of one size `B` (`StateMatrixUnits`): they multiply in the read product as matrix
units, the involutions through the left and through the right of the cup reverse them, and they resolve the read unit.
Then:

* the left and the right multiplications of the strand by them (`lmulA`, `rmulA`) are matrix units acting on the strand
  resolving its identity (`StateMatrixUnits.end_units_a`): the multiplications compose as the products of the states,
  commute, are reversed by the adjoints through the two involutions, and the read unit multiplies as the identity;
* the left action and the right action through the split on an odd strand (`leftActX`, `splitActX`) are matrix units
  acting on it resolving its read projection, into the pair and back (`StateMatrixUnits.end_units_x`): the unit of the
  strand acts as the read projection, the actions compose as the products of the states, they commute and are reversed
  by the adjoints, for `X` and for its dual alike.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon (EndUnits)
open scoped BigOperators

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words))
  {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}

/-! ## Linearity of the multiplications in the state -/

/-- Left multiplication by states of the strand is additive over finite sums. -/
theorem lmulA_sum {ι' : Type} (s : Finset ι') (x : ι' → (𝟙_ Q ⟶ R.w αA)) :
    lmulA P words R (∑ i ∈ s, x i) = ∑ i ∈ s, lmulA P words R (x i) := by
  unfold lmulA
  rw [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Right multiplication by states of the strand is additive over finite sums. -/
theorem rmulA_sum {ι' : Type} (s : Finset ι') (x : ι' → (𝟙_ Q ⟶ R.w αA)) :
    rmulA P words R (∑ i ∈ s, x i) = ∑ i ∈ s, rmulA P words R (x i) := by
  unfold rmulA
  rw [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-! ## Matrix units of the neutral algebra -/

/-- **Matrix units of the blocks of the neutral algebra, as states of the strand** (Section 17): they
multiply in the read product as matrix units, the involutions through the left and through the right of the cup
reverse them, and they resolve the read unit. -/
structure StateMatrixUnits
    (f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) : Prop where
  mul : ∀ i p q i' p' q', prodStates P words R (f i p q) (f i' p' q') = if i = i' ∧ q = p' then f i p q' else 0
  star : ∀ i p q, starState P words R (f i p q) = f i q p
  starR : ∀ i p q, starStateR P words R (f i p q) = f i q p
  sum : ∑ i, ∑ p, f i p p = unitReadA P words R

/-- **The read unit is a matrix unit of one block of size one**, at every reading: it squares to itself and both
involutions fix it, the multiplications by it being identities. -/
theorem StateMatrixUnits.unit :
    StateMatrixUnits P words R (fun (_ : Unit) (_ _ : Fin 1) => unitReadA P words R) where
  mul _ _ q _ p' _ := by
    rw [ite_eq_left ⟨rfl, Subsingleton.elim q p'⟩, ← unitReadA_lmulA P words R (prodStates P words R _ _),
      ← lmulA_comp, lmulA_unit, Category.comp_id, Category.comp_id]
  star _ _ _ := by
    rw [← unitReadA_lmulA P words R (starState P words R _), ← lmulA_adjoint, lmulA_unit, d.adjoint_id,
      Category.comp_id]
  starR _ _ _ := by
    rw [← unitReadA_rmulA P words R (starStateR P words R _), ← rmulA_adjoint, rmulA_unit, d.adjoint_id,
      Category.comp_id]
  sum := by
    rw [Fintype.sum_unique, Fintype.sum_unique]

variable {P words R}

/-- **The multiplications of the strand by matrix units of the neutral algebra are matrix units on the strand**
resolving its identity: left multiplications compose as the reversed products of the states, right multiplications as
the products, they commute, the adjoints are the multiplications by the involutions, and the read unit multiplies as
the identity. -/
theorem StateMatrixUnits.end_units_a {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)} (hf : StateMatrixUnits P words R f) :
    EndUnits d (fun i p q => lmulA P words R (f i p q)) (fun i p q => rmulA P words R (f i p q)) (𝟙 (R.w αA)) where
  mulL i p q i' p' q' := by
    have h0 : lmulA P words R 0 = 0 := by simpa only [zero_smul] using lmulA_smul P words R (0 : ℂ) 0
    rw [lmulA_comp, hf.mul, apply_ite (lmulA P words R), h0]
  mulR i p q i' p' q' := by
    have h0 : rmulA P words R 0 = 0 := by simpa only [zero_smul] using rmulA_smul P words R (0 : ℂ) 0
    rw [rmulA_comp, hf.mul, apply_ite (rmulA P words R), h0]
    by_cases h : i = i' ∧ q' = p
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right fun h' => h ⟨h'.1.symm, h'.2⟩, ite_eq_right h]
  adjL i p q := by
    rw [lmulA_adjoint, hf.star]
  adjR i p q := by
    rw [rmulA_adjoint, hf.starR]
  sumL := by
    simp only [← lmulA_sum]
    rw [hf.sum, lmulA_unit]
  sumR := by
    simp only [← rmulA_sum]
    rw [hf.sum, rmulA_unit]
  commLR i p q i' p' q' := (lmulA_comm_rmulA P words R (f i p q) (f i' p' q')).symm

/-- **The actions of matrix units of the neutral algebra on an odd strand are matrix units on it** resolving its read
projection, into the pair and back: left actions compose as the reversed products of the states, right actions through
the split as the products, they commute, the adjoints are the actions of the involutions, and the unit of the strand
acts as the read projection. -/
theorem StateMatrixUnits.end_units_x {f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w αA)} (hf : StateMatrixUnits P words R f)
    (o : Bool) :
    EndUnits d (fun i p q => leftActX P words R o (f i p q)) (fun i p q => splitActX P words R o (f i p q))
      (pairOpenR P words R o ≫ pairCloseR P words R o) where
  mulL i p q i' p' q' := by
    rw [leftActX_comp, hf.mul, apply_ite (leftActX P words R o), leftActX_zero]
  mulR i p q i' p' q' := by
    rw [splitActX_comp, hf.mul, apply_ite (splitActX P words R o), splitActX_zero]
    by_cases h : i = i' ∧ q' = p
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right fun h' => h ⟨h'.1.symm, h'.2⟩, ite_eq_right h]
  adjL i p q := by
    rw [leftActX_adjoint, hf.star]
  adjR i p q := by
    rw [splitActX_adjoint, hf.starR]
  sumL := by
    simp only [← leftActX_sum]
    rw [hf.sum, leftActX_unit]
  sumR := by
    simp only [← splitActX_sum]
    rw [hf.sum, splitActX_unit]
  commLR i p q i' p' q' := (leftActX_comm_splitActX P words R o (f i p q) (f i' p' q')).symm

end SymPlGH.Evaluation.Ordinary.Palette
