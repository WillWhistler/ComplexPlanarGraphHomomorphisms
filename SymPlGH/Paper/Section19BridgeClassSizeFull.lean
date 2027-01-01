module

public import SymPlGH.Paper.PrintedFirstD3
public import SymPlGH.Paper.ZeroFreeTwinClasses

/-!
# Lemmas 19.2 and 19.5 as printed

* `SymPlGH.Paper.PrintedFirstD.lemma_19_2_printed_full`: Lemma 19.2 (the bridge is a Gram
  matrix), with the printed matrix `Q_v = B^* diag(v) B` and the printed vectors
  `V_x(c, c') = B(x,c) conj B(x,c') |Q_v(c,c')|`.
* `SymPlGH.TwoSorted.flatProportionalRowClasses_card_eq_of_notHard_full`: Lemma 19.5 (twin classes
  of one size) for a block without zero entry, on both sides.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.PrintedFirstD

open SymPlGH.Structure.Rectangular
open scoped BigOperators ComplexConjugate Matrix Classical

section Bridge

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- The matrix `Q_v = B^* diag(v) B` of Lemma 19.2, for a matrix `Ψ` with rows `X` (the left
colours) and columns `Y` (the right colours) and a real weight `v` on the left colours. -/
def bridgeQ (Ψ : X → Y → ℂ) (v : X → ℝ) : Matrix Y Y ℂ :=
  (Matrix.of Ψ : Matrix X Y ℂ)ᴴ * (Matrix.diagonal (fun z => (v z : ℂ)) : Matrix X X ℂ) *
    (Matrix.of Ψ : Matrix X Y ℂ)

/-- The vectors `V_x(c, c') = Ψ(x,c) conj Ψ(x,c') |Q_v(c,c')|` of Lemma 19.2. -/
def bridgeVecPrinted (Ψ : X → Y → ℂ) (v : X → ℝ) (x : X) (p : Y × Y) : ℂ :=
  Ψ x p.1 * conj (Ψ x p.2) * (‖bridgeQ Ψ v p.1 p.2‖ : ℂ)

omit [Fintype Y] in
theorem bridgeQ_apply (Ψ : X → Y → ℂ) (v : X → ℝ) (c c' : Y) :
    bridgeQ Ψ v c c' = ∑ z, (v z : ℂ) * conj (Ψ z c) * Ψ z c' := by
  rw [bridgeQ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_diagonal]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def]
  ring

omit [Fintype Y] in
theorem bridgeQ_eq_conj_bridgeWeight (Ψ : X → Y → ℂ) (v : X → ℝ) (c c' : Y) :
    bridgeQ Ψ v c c' = conj (bridgeWeight Ψ v c c') := by
  rw [bridgeQ_apply, bridgeWeight, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]

omit [Fintype Y] in
theorem norm_bridgeQ (Ψ : X → Y → ℂ) (v : X → ℝ) (c c' : Y) :
    ‖bridgeQ Ψ v c c'‖ = ‖bridgeWeight Ψ v c c'‖ := by
  rw [bridgeQ_eq_conj_bridgeWeight, Complex.norm_conj]

omit [Fintype Y] in
theorem bridgeVecPrinted_mul_conj (Ψ : X → Y → ℂ) (v : X → ℝ) (x x' : X) (p : Y × Y) :
    bridgeVecPrinted Ψ v x p * conj (bridgeVecPrinted Ψ v x' p) =
      bridgeVec Ψ v x p * conj (bridgeVec Ψ v x' p) := by
  have sq : (‖bridgeQ Ψ v p.1 p.2‖ : ℂ) * (‖bridgeQ Ψ v p.1 p.2‖ : ℂ) =
      bridgeWeight Ψ v p.1 p.2 * conj (bridgeWeight Ψ v p.1 p.2) := by
    rw [norm_bridgeQ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  simp only [bridgeVecPrinted, bridgeVec, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  linear_combination (Ψ x p.1 * conj (Ψ x p.2) * conj (Ψ x' p.1) * Ψ x' p.2) * sq

/-- **Lemma 19.2 (the bridge is a Gram matrix)**, as printed. For a matrix `Ψ` and a real
weight `v`, the value of the bridge is the Gram matrix of the vectors
`V_x(c, c') = Ψ(x,c) conj Ψ(x,c') |Q_v(c,c')|` with `Q_v = Ψ^* diag(v) Ψ`; its diagonal entry
at `x` is `∑_{c,c'} |V_x(c,c')|²`; and if the entries of `Ψ` have absolute value one, its
diagonal is constant. -/
theorem lemma_19_2_printed_full (Ψ : X → Y → ℂ) (v : X → ℝ) :
    (∀ x x', (bridge Ψ v x x' : ℂ) =
      ∑ p, bridgeVecPrinted Ψ v x p * conj (bridgeVecPrinted Ψ v x' p)) ∧
    (∀ x, (bridge Ψ v x x : ℂ) = ∑ p, ((‖bridgeVecPrinted Ψ v x p‖ ^ 2 : ℝ) : ℂ)) ∧
    ((∀ x y, ‖Ψ x y‖ = 1) → ∀ x x', bridge Ψ v x x = bridge Ψ v x' x') := by
  have gram : ∀ x x', (bridge Ψ v x x' : ℂ) =
      ∑ p, bridgeVecPrinted Ψ v x p * conj (bridgeVecPrinted Ψ v x' p) := by
    intro x x'
    rw [bridge_gram]
    exact Finset.sum_congr rfl fun p _ => (bridgeVecPrinted_mul_conj Ψ v x x' p).symm
  refine ⟨gram, fun x => ?_, (lemma_19_2_printed_core Ψ v).2.2⟩
  rw [gram]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Lemma 19.2 (the bridge is a Gram matrix).** The printed statement: `lemma_19_2_printed_full`. -/
alias lemma_19_2_printed := lemma_19_2_printed_full

end Bridge

end SymPlGH.Paper.PrintedFirstD

namespace SymPlGH.TwoSorted

open SymPlGH PlanarCounting.Statement
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.FiniteLanguageAliases
open SymPlGH.Paper.ZeroFreeTwinClasses
open scoped Classical Matrix

variable {q b u dt hostColours : ℕ}

/-- **Lemma 19.5 (twin classes of one size)**, as printed. Let `B` be a block without zero entry,
placed from the row domain to the column domain of a typed language, and suppose that its
bipartite problem, the public oracle reached by the language, is not `#P`-hard. Then all twin
classes of one side have the same number of colours: any two classes of proportional rows of `B`
have the same size, and so have any two classes of proportional columns. -/
theorem flatProportionalRowClasses_card_eq_of_notHard_full
    (host : SymPlGH.GHStatement.Presentation hostColours) (F : ExactFieldPresentation)
    (M : Fin b → Matrix (Fin q) (Fin q) F.K) (U : Fin u → Fin q → F.K)
    (D : Fin dt → Set (Fin q))
    (B : Fin b → Fin dt → Fin dt → Prop) (T : Fin u → Fin dt → Prop)
    (original : Fin b) (rowTag colTag : Fin dt) (placed : B original rowTag colTag)
    [DecidablePred (· ∈ D rowTag)] [DecidablePred (· ∈ D colTag)]
    (zeroFree : ∀ (i : D rowTag) (j : D colTag), M original i.val j.val ≠ 0)
    (available : DomainProductQuery F.planarHomBasis M U (fun _ => 1) D B T
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding host.field.planarHomBasis).toFinEncoding
      (SymPlGH.GHStatement.value host))
    (notHard : ¬ SymPlGH.GHStatement.IsTuringHard host) :
    let A : Matrix (D rowTag) (D colTag) ℂ := fun i j =>
      F.complexEmbedding (M original i.val j.val)
    (∀ c c' : ProportionalRowClass A,
      Fintype.card {x : D rowTag // proportionalRowClassOf A x = c} =
        Fintype.card {x : D rowTag // proportionalRowClassOf A x = c'}) ∧
    (∀ c c' : ProportionalRowClass Aᵀ,
      Fintype.card {y : D colTag // proportionalRowClassOf Aᵀ y = c} =
        Fintype.card {y : D colTag // proportionalRowClassOf Aᵀ y = c'}) :=
  ⟨zeroFreeProportionalRowClasses_card_eq_of_notHard host F M U D B T original rowTag colTag
      placed zeroFree available notHard,
    zeroFreeProportionalColumnClasses_card_eq_of_notHard host F M U D B T original rowTag colTag
      placed zeroFree available notHard⟩

/-- **Lemma 19.5 (twin classes of one size).** The printed statement: `flatProportionalRowClasses_card_eq_of_notHard_full`. -/
alias flatProportionalRowClasses_card_eq_of_notHard := flatProportionalRowClasses_card_eq_of_notHard_full

end SymPlGH.TwoSorted
