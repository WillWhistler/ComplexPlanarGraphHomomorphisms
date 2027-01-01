module

public import SymPlGH.Evaluation.Parity.EvenField
public import SymPlGH.Problem.Projecting.ProjectingTwinMomentTerminal
public import SymPlGH.Problem.EdgeScaleAlgorithm
public import SymPlGH.Problem.CoefficientFieldBranches

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary edge as a twin split with its even moments

See Lemma 6.1. In the common field `E` the ordinary edge is `c β_x β_y S(i(x), i(y))`.
The edge scalar `c` is removed by uniform edge scaling, and the remaining
matrix is a twin split with amplitudes `β` and quotient `S`
(`evenTwinDatum`). Its class moments are the moments `W_i(n)` of Section 6, so the
odd ones vanish when the odd moments of the lift vanish.

`hasPolynomialTimeAlgorithm_of_evenMoments`: an evaluator for the Eulerian
quotient problem with the moment `W(deg v)` written at every vertex
(`projectingTwinEvenMomentInput`) evaluates the ordinary edge; an odd
degree gives the value zero (Section 16).
-/

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.ConjugateInterpolation PlanarHom.Complexity
open SymPlGH.Complexity.Structured
open scoped Matrix BigOperators

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {F : ExactFieldPresentation}
  {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}

namespace EvenField

variable (X : EvenField P L F Λ)

/-- The core matrix is symmetric. -/
theorem core_symmetric (a b : Fin L.order) : X.core a b = X.core b a := by
  apply X.E.complexEmbedding.injective
  rw [X.readCore, X.readCore]
  have h := congrFun (congrFun L.core_symmetric b) a
  simpa [Matrix.transpose_apply] using h

/-- The ordinary edge without its scalar: `β_x β_y S(i(x), i(y))`. -/
def unscaled : Presentation q where
  field := X.E
  interaction :=
    { table := fun x y => X.phase x * X.phase y * X.core (L.rowClass x) (L.rowClass y)
      symmetric := fun x y => by rw [X.core_symmetric, mul_comm (X.phase x)] }

/-- The complex image of an interaction table entry is `L.scale * L.rowPhase x * L.rowPhase y *
    L.core (L.rowClass x) (L.rowClass y)`. -/
theorem read_table (x y : Fin q) :
    P.field.complexEmbedding (P.interaction.table x y) =
      L.scale * L.rowPhase x * L.rowPhase y * L.core (L.rowClass x) (L.rowClass y) := by
  have h := L.entry x y
  rw [← L.class_eq, ← L.phase_eq] at h
  exact h

omit X in
/-- The number of colours is positive. -/
theorem q_pos (L : OrdLift P) (h2 : 2 ≤ L.order) : 0 < q := by
  obtain ⟨x, -⟩ := rowClass_surjective L ⟨0, by omega⟩
  exact Fin.pos x

/-- The edge scalar `c` in `E`. -/
def scale (h2 : 2 ≤ L.order) : X.E.K :=
  let x0 : Fin q := ⟨0, q_pos L h2⟩
  X.ιP (P.interaction.table x0 x0) / (X.phase x0 * X.phase x0)

/-- The complex image of the scale of the twin datum is the scale `L.scale` of the lift. -/
theorem read_scale (h2 : 2 ≤ L.order) (hdiag : ∀ a, L.core a a = 1) :
    X.E.complexEmbedding (X.scale h2) = L.scale := by
  have hne := L.rowPhase_ne_zero (⟨0, q_pos L h2⟩ : Fin q)
  simp only [scale, map_div₀, map_mul, X.readP, X.readPhase]
  rw [read_table (L := L), hdiag, mul_one]
  field_simp

/-- The scale of the twin datum is nonzero. -/
theorem scale_ne_zero (h2 : 2 ≤ L.order) (hdiag : ∀ a, L.core a a = 1) : X.scale h2 ≠ 0 := by
  intro h
  have := X.read_scale h2 hdiag
  rw [h] at this
  simp only [map_zero] at this
  exact L.scale_ne_zero this.symm

/-- The presentation mapped to the twin field is the unscaled presentation. -/
theorem mapField_eq (h2 : 2 ≤ L.order) (hdiag : ∀ a, L.core a a = 1) :
    P.mapField X.E X.ιP = X.unscaled.edgeScale (X.scale h2) := by
  have key : ∀ x y, X.ιP (P.interaction.table x y) =
      X.scale h2 * (X.phase x * X.phase y * X.core (L.rowClass x) (L.rowClass y)) := by
    intro x y
    apply X.E.complexEmbedding.injective
    simp only [map_mul, X.readP, X.readPhase, X.readCore, X.read_scale h2 hdiag]
    rw [read_table (L := L)]
    ring
  unfold Presentation.mapField Presentation.edgeScale SymmetricInteraction.map
    SymmetricInteraction.edgeScale
  congr 1
  congr 1
  funext x y
  exact key x y

/-- **The ordinary edge reduces to its unscaled form.** -/
theorem hasPolynomialTimeAlgorithm_of_unscaled (h2 : 2 ≤ L.order) (hdiag : ∀ a, L.core a a = 1)
    (h : HasPolynomialTimeAlgorithm X.unscaled) : HasPolynomialTimeAlgorithm P := by
  apply P.hasPolynomialTimeAlgorithm_of_mapField X.E X.ιP
  rw [X.mapField_eq h2 hdiag]
  exact edgeScale_hasPolynomialTimeAlgorithm_of_original _ _ h

/-- The quotient `S` as a symmetric interaction over `E`. -/
def quotient : SymmetricInteraction X.E.K L.order where
  table := X.core
  symmetric := X.core_symmetric

/-- The quotient table has no two proportional rows. -/
theorem quotient_reduced (c d : Fin L.order) (h : RowProportional X.quotient c d) : c = d := by
  by_contra hcd
  obtain ⟨s, hs, hrow⟩ := h
  have had := congrFun (congrFun L.hadamard c) d
  have hdd := congrFun (congrFun L.hadamard d) d
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    hcd, smul_eq_mul] at had hdd
  simp only [↓reduceIte, mul_one, mul_zero] at had hdd
  have hrow' (k : Fin L.order) : L.core c k = X.E.complexEmbedding s * L.core d k := by
    rw [← X.readCore, ← X.readCore, ← map_mul]
    exact congrArg X.E.complexEmbedding (hrow k)
  simp only [hrow', mul_assoc, ← Finset.mul_sum, hdd] at had
  have hs' : X.E.complexEmbedding s ≠ 0 := by
    rw [map_ne_zero]; exact hs
  have hn : (L.order : ℂ) ≠ 0 := by exact_mod_cast L.order_pos.ne'
  exact mul_ne_zero hs' hn (by simpa using had)

/-- **The ordinary edge as a twin split** (Section 6): classes
`i`, amplitudes `β`, quotient `S`. -/
def twinDatum (hdiag : ∀ a, L.core a a = 1) : TwinSplitDatum X.unscaled L.order where
  classOf := L.rowClass
  classOf_surjective := rowClass_surjective L
  amplitude := X.phase
  amplitude_ne_zero x := by
    intro h
    exact L.rowPhase_ne_zero x (by rw [← X.readPhase x, show X.phase x = (0 : X.E.K) from h, map_zero])
  quotient := X.quotient
  quotient_reduced := X.quotient_reduced
  quotient_diagonal_one c := by
    change X.core c c = (1 : X.E.K)
    apply X.E.complexEmbedding.injective
    rw [X.readCore, hdiag, map_one]
  factorization _ _ := rfl

/-- The complex image of a moment of the twin datum is the corresponding moment `liftMoment L c n`
    of the lift. -/
theorem read_moment (hdiag : ∀ a, L.core a a = 1) (c : Fin L.order) (n : ℕ) :
    X.E.complexEmbedding ((X.twinDatum hdiag).moment c n) = liftMoment L c n := by
  change X.E.complexEmbedding (∑ x : Fin q, if L.rowClass x = c then X.phase x ^ n else (0 : X.E.K)) = _
  rw [map_sum, liftMoment]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [X.readPhase]

/-- When the odd moments vanish, the odd moments of the twin datum vanish. -/
theorem moment_odd (hdiag : ∀ a, L.core a a = 1) (hodd : OddMomentsVanish L)
    (c : Fin L.order) (n : ℕ) (h : Odd n) : (X.twinDatum hdiag).moment c n = 0 := by
  have h1 : X.E.complexEmbedding ((X.twinDatum hdiag).moment c n) = X.E.complexEmbedding (0 : X.E.K) := by
    rw [X.read_moment, hodd c n h, map_zero]
  exact X.E.complexEmbedding.injective h1

omit X in
/-- A positive period `p` with `β^(2p) = 1`. -/
def momentPeriod (L : OrdLift P) : ℕ := L.toPeriodicLift.period

omit X in
/-- The moment period is positive. -/
theorem momentPeriod_pos (L : OrdLift P) : 0 < momentPeriod L :=
  PeriodicLift.period_pos L.toPeriodicLift

/-- The amplitudes of the twin datum are roots of unity of order dividing twice the moment period. -/
theorem amplitude_pow (hdiag : ∀ a, L.core a a = 1) (x : Fin q) :
    (X.twinDatum hdiag).amplitude x ^ (2 * (momentPeriod L)) = 1 := by
  change X.phase x ^ (2 * momentPeriod L) = (1 : X.E.K)
  apply X.E.complexEmbedding.injective
  rw [map_pow, X.readPhase, map_one, mul_comm, pow_mul, momentPeriod,
    L.toPeriodicLift.rowPhase_pow_period, one_pow]

/-- When the odd moments vanish, inputs with an odd-degree vertex have value zero. -/
theorem value_zero_of_odd (hdiag : ∀ a, L.core a a = 1) (hodd : OddMomentsVanish L)
    (x : PlaneGraphInput) (odd : GraphCode.evenDegreeTest x.val ≠ true) :
    value X.unscaled x = 0 := by
  let valid := Classical.choose x.property
  have notEven : ¬ GraphCode.EvenDegree x.val valid :=
    fun even => odd ((GraphCode.evenDegreeTest_spec x.val valid).mpr even)
  obtain ⟨v, oddV⟩ := not_forall.mp notEven
  rw [(X.twinDatum hdiag).value_eq_degreeWeighted_quotient]
  unfold degreeWeightedValue degreeWeightedGraphValue
  apply Finset.sum_eq_zero
  intro colouring _
  rw [Finset.prod_eq_zero (Finset.mem_univ v)
    (X.moment_odd hdiag hodd _ _ (Nat.not_even_iff_odd.mp oddV)), mul_zero]

/-- **Evaluation from the even moments** (for Lemma 16.7): an evaluator of the
Eulerian quotient with the moment `W(deg v)` written at each vertex gives
an evaluator of the ordinary edge. Only the inputs printed by the degree
writer are evaluated. -/
theorem hasPolynomialTimeAlgorithm_of_evenMoments (h2 : 2 ≤ L.order)
    (hdiag : ∀ a, L.core a a = 1) (hodd : OddMomentsVanish L)
    (block : Matrix (Fin L.order) (Fin L.order) X.unscaled.field.K)
    (evaluate : FP evenGHBits (numberFieldEncoding X.unscaled.field.planarHomBasis)
      (fun x => evenPlainValue (X.twinDatum hdiag).quotient.table
        (projectingTwinMomentBlock (X.twinDatum hdiag) block (momentPeriod L)).leftFields.get
        (fun _ => 1)
        (projectingTwinEvenMomentInput (X.twinDatum hdiag) block (momentPeriod_pos L) x))) :
    HasPolynomialTimeAlgorithm P := by
  apply X.hasPolynomialTimeAlgorithm_of_unscaled h2 hdiag
  apply hasPolynomialTimeAlgorithm_of_fp_publicValue
  have entered := fp_routedEvenInput.comp evaluate
  have parity : FP publicInputBits BitEncoding.bool
      (fun x : PlaneGraphInput => decide (GraphCode.evenDegreeTest x.val = true)) :=
    fp_evenDegreeTest.congr (fun x => by
      cases GraphCode.evenDegreeTest x.val <;> simp)
  apply (parity.ite entered (fp_const _ _ (0 : X.unscaled.field.K))).congr
  intro x
  by_cases pass : GraphCode.evenDegreeTest x.val = true
  · rw [ite_eq_left pass]
    simpa only [Function.comp_def, routedEvenInput, dite_eq_left pass] using
      projectingTwinEvenMomentInput_value (X.twinDatum hdiag) block (momentPeriod_pos L)
        (X.amplitude_pow hdiag) (routedEvenInput x)
  · rw [ite_eq_right pass, X.value_zero_of_odd hdiag hodd x pass]

end EvenField

end SymPlGH.Evaluation.Parity
