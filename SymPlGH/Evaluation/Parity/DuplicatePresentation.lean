module

public import SymPlGH.Evaluation.Parity.Duplicate
public import SymPlGH.Assembly.FiniteType
public import SymPlGH.Problem.CommonMomentFactorProgram

/-!
# Duplication of an ordinary presentation

The duplication used for Theorem 17.1, at the interface types:
`dupPresentation P d` has `q * d` colours, colour `i` reading the old
colour `(finProdFinEquiv.symm i).1`. Then

* `value_dupPresentation`: the closed value is `d^{|V|}` times the old
  one, on every public plane graph (isolated vertices included);
* `hasPolynomialTimeAlgorithm_dupPresentation_iff`: FP in both
  directions, by one fixed-field multiplication or division by the
  vertex product of the constant `d`;
* `frt_dupPresentation_iff`: FRT in both directions;
* `isSheet_dupPresentation`: a duplicate of an ordinary sheet is an
  ordinary sheet with the same classes and core, class size times `d`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open SymPlGH.GHStatement PlanarCounting.Statement SymPlGH.Assembly SymPlGH.FiniteType
open PlanarHom.Complexity
open scoped BigOperators

/-- The old colour of a new colour. -/
def coverMap (q d : ℕ) (i : Fin (q * d)) : Fin q := (finProdFinEquiv.symm i).1

/-- Counting a predicate of the old colour over a product cover. -/
theorem card_subtype_cover {C C' : Type} [Fintype C] [Fintype C'] {d : ℕ} (e : C' ≃ C × Fin d)
    (π : C' → C) (he : ∀ x, (e x).1 = π x) (p : C → Prop) [DecidablePred p] :
    Fintype.card {x // p (π x)} = Fintype.card {c // p c} * d := by
  rw [Fintype.card_congr (e.subtypeEquiv (p := fun x => p (π x)) (q := fun y => p y.1)
    (fun x => by rw [he])), Fintype.card_congr Equiv.prodSubtypeFstEquivSubtypeProd,
    Fintype.card_prod, Fintype.card_fin]

/-- The duplication cover is uniform of multiplicity `d`. -/
theorem coverMap_uniform (q d : ℕ) : UniformCover (coverMap q d) d := by
  intro c
  have h1 := card_subtype_cover finProdFinEquiv.symm (coverMap q d) (fun _ => rfl) (fun a => a = c)
  simpa using h1

/-- Every colour duplicated `d` times with its old interactions. -/
def dupPresentation {q : ℕ} (P : Presentation q) (d : ℕ) : Presentation (q * d) where
  field := P.field
  interaction :=
    { table := fun i j => P.interaction.table (coverMap q d i) (coverMap q d j)
      symmetric := fun _ _ => P.interaction.symmetric _ _ }

variable {q : ℕ} (P : Presentation q) (d : ℕ)

/-- **Closed value of the duplicate** (for Theorem 17.1: on closed graphs the
factor is `2^{|V|}`). -/
theorem value_dupPresentation (input : PlaneGraphInput) :
    value (dupPresentation P d) input = (d : P.field.K) ^ input.val.vertices * value P input := by
  unfold value
  simp only
  have := sum_comp_cover (K := P.field.K) (V := Fin input.val.vertices) (coverMap_uniform q d)
    (fun σ : Fin input.val.vertices → Fin q => ∏ e : Fin input.val.edges.length,
      P.interaction.table (σ ((input.val.toGraph (Classical.choose input.property)).src e))
        (σ ((input.val.toGraph (Classical.choose input.property)).dst e)))
  rw [Fintype.card_fin] at this
  exact this

/-- The degree scalar product of the constant `d` is `d` to the number of vertices. -/
theorem degreeScalarProduct_const (input : PlaneGraphInput) :
    degreeScalarProduct P (fun _ => (d : P.field.K)) input = (d : P.field.K) ^ input.val.vertices := by
  unfold degreeScalarProduct
  simp

/-- **FP is preserved by duplication in both directions** (for Theorem 17.1). -/
theorem hasPolynomialTimeAlgorithm_dupPresentation_iff (hd : (d : P.field.K) ≠ 0) :
    HasPolynomialTimeAlgorithm (dupPresentation P d) ↔ HasPolynomialTimeAlgorithm P := by
  let F := numberFieldEncoding P.field.planarHomBasis
  have hscale : FP publicInputBits F (degreeScalarProduct P fun _ => (d : P.field.K)) :=
    degreeScalarProduct_publicFP_of_local P _ (PlanarHom.Complexity.fp_const _ _ _)
  constructor
  · intro algorithm
    have hdup : FP publicInputBits F (value (dupPresentation P d)) :=
      fp_publicValue_of_algorithm (dupPresentation P d) algorithm
    have hdiv : FP publicInputBits F (fun input => (show P.field.K from value (dupPresentation P d) input) /
        degreeScalarProduct P (fun _ => (d : P.field.K)) input) :=
      (hdup.pair hscale).comp (PlanarHom.FixedFieldArithmetic.fp_division P.field.planarHomBasis)
    apply hasPolynomialTimeAlgorithm_of_fp_publicValue P
    apply hdiv.congr
    intro input
    rw [value_dupPresentation, degreeScalarProduct_const]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hd)
  · intro algorithm
    have hP : FP publicInputBits F (value P) := fp_publicValue_of_algorithm P algorithm
    have hmul : FP publicInputBits F (fun input =>
        degreeScalarProduct P (fun _ => (d : P.field.K)) input * value P input) :=
      (hscale.pair hP).comp (PlanarHom.FixedFieldArithmetic.fp_multiplication P.field.planarHomBasis)
    apply hasPolynomialTimeAlgorithm_of_fp_publicValue (dupPresentation P d)
    apply hmul.congr
    intro input
    rw [value_dupPresentation, degreeScalarProduct_const]

/-- **FRT is preserved by duplication in both directions** (for Theorem 17.1). -/
theorem frt_dupPresentation_iff (hd : (d : P.field.K) ≠ 0) :
    (EdgeProblem.ordinary (dupPresentation P d)).FRT ↔ (EdgeProblem.ordinary P).FRT :=
  ordinaryFRT_pullMatrix_iff (Matrix.of P.interaction.table) (coverMap_uniform q d) hd

/-- The lift of the duplicate: same classes, core, scalar and phases
read through the cover, class size multiplied by `d`. -/
def dupLift {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) (hd : 0 < d) :
    OrdinaryLift fun i j => D (coverMap q d i) (coverMap q d j) where
  order := L.order
  order_pos := L.order_pos
  rowClass i := L.rowClass (coverMap q d i)
  colClass i := L.colClass (coverMap q d i)
  rowSize := L.rowSize * d
  colSize := L.colSize * d
  rowSize_pos := Nat.mul_pos L.rowSize_pos hd
  colSize_pos := Nat.mul_pos L.colSize_pos hd
  row_card a := by
    obtain ⟨e, he⟩ := (coverMap_uniform q d).exists_equiv
    rw [card_subtype_cover e (coverMap q d) he (fun x => L.rowClass x = a), L.row_card a]
  col_card a := by
    obtain ⟨e, he⟩ := (coverMap_uniform q d).exists_equiv
    rw [card_subtype_cover e (coverMap q d) he (fun x => L.colClass x = a), L.col_card a]
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  rowPhase i := L.rowPhase (coverMap q d i)
  colPhase i := L.colPhase (coverMap q d i)
  core := L.core
  rowPhase_torsion i := L.rowPhase_torsion _
  colPhase_torsion i := L.colPhase_torsion _
  core_torsion := L.core_torsion
  hadamard := L.hadamard
  entry i j := L.entry _ _
  class_eq := by rw [L.class_eq]
  phase_eq := by rw [L.phase_eq]
  core_symmetric := L.core_symmetric

end SymPlGH.Evaluation.Parity
