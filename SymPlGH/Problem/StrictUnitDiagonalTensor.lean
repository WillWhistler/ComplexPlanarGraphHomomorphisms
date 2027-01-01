module

public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.NonnegativeConstantDiagonalForm

/-!
# A strict tensor chart for a positive unit-diagonal table

On a complete positive component the nonnegative structural class
has uniform amplitudes. If every off-diagonal entry is below one,
the Boolean coordinates distinguish every colour and each Ising
parameter contracts.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom.Structures
open PlanarHom.Boolean

/-- The strictly subunit off-diagonal condition removes the uniform
multiplicity from the nonnegative matrix class. -/
theorem strictCubeChart_of_unitDiagonal_positive
    {C : Type*} [Nonempty C] (A : Matrix C C ℝ)
    (positive : ∀ i j, 0 < A i j) (diag : ∀ i, A i i = 1)
    (off : ∀ i j, i ≠ j → A i j < 1) (classifies : NonnegativeClass A) :
    ∃ (d : ℕ) (chart : C ≃ Cube d) (r : Fin d → ℝ),
      (∀ j, 0 < r j ∧ r j < 1) ∧ ∀ i j, A i j = tensor r (chart i) (chart j) := by
  classical
  obtain ⟨t, block, _, across, blocks⟩ :=
    nonnegativeClass_uniformPositiveTensor_of_constantDiagonal A 1 zero_lt_one diag classifies
  let i : C := Classical.choice inferInstance
  let s := block i
  have all (j : C) : block j = s := by
    by_contra h
    exact (positive j i).ne' (across j i h)
  let lift : C ≃ {x : C // block x = s} :=
    { toFun j := ⟨j, all j⟩
      invFun j := j.val
      left_inv _ := rfl
      right_inv _ := Subtype.ext rfl }
  obtain ⟨k, d, hk, r, hr, e, form⟩ := blocks s
  let coords := lift.trans e
  let f (j : C) := (coords j).2
  have reads (j l : C) : A j l = tensor r (f j) (f l) := by
    change A (lift j).val (lift l).val = tensor r (e (lift j)).2 (e (lift l)).2
    simpa only [one_mul] using form (lift j) (lift l)
  have injective : Function.Injective f := by
    intro j l same
    by_contra different
    have h := off j l different
    rw [reads, same, tensor_diag] at h
    exact (lt_irrefl _ h)
  have surjective : Function.Surjective f := by
    intro z
    exact ⟨coords.symm (⟨0, hk⟩, z), by simp [f]⟩
  let chart := Equiv.ofBijective f ⟨injective, surjective⟩
  refine ⟨d, chart, r, ?_, reads⟩
  intro p
  refine ⟨hr p, ?_⟩
  let z : Cube d := fun _ => false
  let u := unitBit p
  have different : z ≠ u := by
    intro eq
    have atP := congrFun eq p
    simp [z, u, unitBit] at atP
  have hp := off (chart.symm z) (chart.symm u) (chart.symm.injective.ne different)
  have entry : A (chart.symm z) (chart.symm u) = r p := by
    calc
      _ = tensor r (chart (chart.symm z)) (chart (chart.symm u)) := reads _ _
      _ = _ := by simp [z, u, tensor_unitBit]
  exact entry ▸ hp

end SymPlGH.TwoSorted

namespace SymPlGH.GHStatement

open PlanarHom.Boolean

/-- A paid complete positive component with unit diagonal and strict
off-diagonal values has a strict tensor chart under public nonhardness. -/
theorem strictCubeChart_of_realPositivePublicNonhard
    {q : ℕ} [Nonempty (Fin q)] (P : Presentation q) (A : Matrix (Fin q) (Fin q) ℝ)
    (read : ∀ i j, P.field.complexEmbedding (P.interaction.table i j) = (A i j : ℂ))
    (positive : ∀ i j, 0 < A i j) (diag : ∀ i, A i i = 1)
    (off : ∀ i j, i ≠ j → A i j < 1) (notHard : ¬ IsTuringHard P) :
    ∃ (d : ℕ) (chart : Fin q ≃ Cube d) (r : Fin d → ℝ),
      (∀ j, 0 < r j ∧ r j < 1) ∧ ∀ i j, A i j = tensor r (chart i) (chart j) := by
  have hclass := realNonnegative_publicClass_of_notHard P (fun i j => ⟨A i j, read i j⟩)
    (fun i j => by simpa only [read, Complex.ofReal_re] using (positive i j).le) notHard
  have eq : (fun i j => (P.field.complexEmbedding (P.interaction.table i j)).re) = A := by
    funext i j
    rw [read, Complex.ofReal_re]
  rw [eq] at hclass
  exact SymPlGH.TwoSorted.strictCubeChart_of_unitDiagonal_positive A positive diag off hclass

end SymPlGH.GHStatement
