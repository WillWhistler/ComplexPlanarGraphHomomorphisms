module

public import SymPlGH.Problem.UntiedRationalFrameTests
public import SymPlGH.Problem.RealNonnegativePublicDichotomy
public import SymPlGH.Problem.GHPottsRationalPresentation
public import SymPlGH.Problem.Public.PublicFiniteQueryDescent

@[expose] public section

attribute [local simp] Function.swap

/-!
# Liu–Meng tests through a public graph oracle

A rational symmetric sample uses the one-coordinate field encoding.
Its costed query transports public nonhardness, and the resulting
structural class is read back on the original cube.
-/

noncomputable section

namespace SymPlGH.IsingProbes

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Structures
open PlanarHom.Boolean (Cube)
open SymPlGH.TwoSorted SymPlGH
open scoped Classical Matrix

variable {d : ℕ}

/-- A numbering of the sites of the cube. -/
def numberedSite (d : ℕ) : Cube d ≃ Fin (Fintype.card (Cube d)) :=
  Fintype.equivFin _

/-- A positive rational test keeps the original site labels through
one fixed reindexing of the cube. -/
def rationalFramePresentation (A : CubeMatrix d ℚ) (symmetric : Aᵀ = A) :
    Presentation (Fintype.card (Cube d)) where
  field := rationalExactField
  interaction := {
    table := fun i j => A ((numberedSite d).symm i) ((numberedSite d).symm j)
    symmetric := fun i j => congrArg (fun M => M ((numberedSite d).symm j) ((numberedSite d).symm i)) symmetric
  }

/-- If the rational frame presentation of a positive symmetric rational cube matrix has a public
    finite query to a non-hard host, the matrix is in the nonnegative class. -/
theorem rationalFrameClass_of_publicQuery (A : CubeMatrix d ℚ) (symmetric : Aᵀ = A)
    (positive : ∀ x y, 0 < A x y) {q : ℕ} (host : Presentation q)
    (nonhard : ¬ IsTuringHard host)
    (query : PublicFiniteQuery (rationalFramePresentation A symmetric) host) :
    NonnegativeClass (A.map (Rat.castHom ℝ)) := by
  let P := rationalFramePresentation A symmetric
  let e := numberedSite d
  have reads (i j : Fin (Fintype.card (Cube d))) :
      P.field.complexEmbedding (P.interaction.table i j) = ((A (e.symm i) (e.symm j) : ℝ) : ℂ) := by
    let f : ℚ →+* ℂ := rationalExactField.complexEmbedding
    let r : ℚ := A (e.symm i) (e.symm j)
    have read := map_ratCast f r
    change f (Rat.castHom ℚ r) = (r : ℂ) at read
    change f r = ((r : ℝ) : ℂ)
    rw [Rat.castHom_rat, RingHom.id_apply] at read
    rw [read]
    simp
  have classifies := realNonnegative_publicClass_of_notHard P
    (fun i j => ⟨_, reads i j⟩)
    (fun i j => by
      rw [reads, Complex.ofReal_re]
      exact_mod_cast (positive (e.symm i) (e.symm j)).le)
    (notTuringHard_of_publicFiniteQuery P host query nonhard)
  simp only [reads, Complex.ofReal_re] at classifies
  obtain ⟨n, block, covers, off, blocks⟩ := classifies
  have same (x y : Cube d) :
      A.map (Rat.castHom ℝ) x y = (A (e.symm (e x)) (e.symm (e y)) : ℝ) := by
    simp [Matrix.map_apply]
  refine ⟨n, block ∘ e, covers.comp e.surjective, fun x y different => ?_, fun r => ?_⟩
  · rw [same]
    exact off (e x) (e y) different
  · let C := {x : Cube d // block (e x) = r}
    let onBlock : C ≃ {i // block i = r} :=
      e.subtypeEquiv (p := fun x => block (e x) = r) (q := fun i => block i = r) (fun _ => Iff.rfl)
    change AllowedBlock (fun x y : C => A.map (Rat.castHom ℝ) x.val y.val)
    have read : (fun x y : C => A.map (Rat.castHom ℝ) x.val y.val) =
        (fun x y : C => (A (e.symm (e x.val)) (e.symm (e y.val)) : ℝ)) :=
      funext fun x => funext fun y => same x.val y.val
    rw [read]
    exact (blocks r).equiv onBlock

variable {K : Type} [Field K] [CharZero K] [FiniteDimensional ℚ K]

end SymPlGH.IsingProbes
