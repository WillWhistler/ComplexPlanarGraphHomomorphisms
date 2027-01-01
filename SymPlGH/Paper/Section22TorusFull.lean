module

public import SymPlGH.Paper.Section22FixedLineFull
public import SymPlGH.Paper.Section22TopFull

/-!
# Lemmas 22.2 and 22.6 at the points of the Ising torus

The deformed block is read along a parametrisation of the Ising torus `𝒯` by monomials, as in the
standing notation of Section 22. With one colour on each side the Gram matrices are positive
numbers, the top projections are `1`, and the lemmas hold directly.

* `SymPlGH.TwoSorted.TwinPhaseCompletionData.exists_torusGramPhysicalChart_full`: **Lemma 22.2**
  (Gram phases at a sample) at every algebraic point of `𝒯`, on either side.
* `SymPlGH.Paper.quotientInTorus_full`: **Lemma 22.6** (the quotient by the top part lies in the
  torus) for every parametrisation of `𝒯` by monomials.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH.GHStatement SymPlGH.Core SymPlGH.Paper
open PlanarCounting.Statement (ExactFieldPresentation Qbar)
open SymPlGH.Bridge (qbarComplexEmbedding)
open scoped Classical Matrix

section OneRow

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- **Lemma 22.2 on one colour.** For a matrix with one row and no zero entry, the normalised Gram
chart, the physical phase chart (phases `1`), and the top projection. -/
theorem exists_oneRowGramChart [Subsingleton X] [Nonempty X] [Nonempty Y] (A : Matrix X Y ℂ)
    (live : ∀ x y, A x y ≠ 0) :
    ∃ (C : NormalizedGramComponentChart A) (width : ℕ) (diagonal : ℝ)
        (P : GramComponentPhaseChart (A * Aᴴ) (Fin C.count)),
      0 < width ∧ (∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width) ∧
      0 < diagonal ∧ P.component = C.component ∧ P.phase = C.phase ∧
      (∀ x y, (A * Aᴴ) x y = (diagonal : ℂ) * unitNormalizedRowGram A x y) ∧
      (∀ x, (A * Aᴴ) x x = (diagonal : ℂ)) ∧
      (∀ x y, (A * Aᴴ) x y = P.phase x * (‖(A * Aᴴ) x y‖ : ℂ) * star (P.phase y)) ∧
      (∀ x y, (A * Aᴴ) x y ≠ 0 ↔ P.component x = P.component y) ∧
      (∀ x y, P.component x = P.component y → IsOfFinOrder (P.phase x * star (P.phase y))) ∧
      IsTopEigenprojection (A * Aᴴ) (chartTopMatrix P) := by
  let x₀ : X := Classical.arbitrary X
  have rowLive : ∀ x, ∃ y, A x y ≠ 0 := fun x => ⟨Classical.arbitrary Y, live x _⟩
  have gram1 : ∀ x y, unitNormalizedRowGram A x y = 1 := fun x y => by
    rw [Subsingleton.elim y x]
    exact unitNormalizedRowGram_diagonal A x (rowLive x)
  have classSub : Subsingleton (ProportionalRowClass A) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x y => by rw [Subsingleton.elim x y]⟩
  let C : NormalizedGramComponentChart A :=
    { count := 1
      part := fun _ => 0
      onto := fun b => ⟨proportionalRowClassOf A x₀, Subsingleton.elim _ _⟩
      phase := fun _ => 1
      phaseNorm := fun _ => norm_one
      support := fun x y => by
        rw [gram1]
        exact ⟨fun _ => rfl, fun _ => one_ne_zero⟩
      phased := fun x y => by
        rw [gram1]
        simp
      dimension := fun _ => 0
      coordinates := fun s =>
        { toFun := fun _ => ⟨proportionalRowClassOf A x₀, Subsingleton.elim _ _⟩
          invFun := fun _ => fun j => Fin.elim0 j
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subtype.ext (Subsingleton.elim _ _) }
      parameter := fun _ j => Fin.elim0 j
      parameterStrict := fun _ j => Fin.elim0 j
      quotientNorm := fun s x y => by
        simp only [representativeRowGram, Matrix.submatrix_apply, gram1, norm_one]
        simp [PlanarHom.Boolean.tensor] }
  let diagonal := rowSquaredNorm A x₀
  have pos : 0 < diagonal := rowSquaredNorm_positive A x₀ (rowLive x₀)
  have diag : ∀ x, (A * Aᴴ) x x = (diagonal : ℂ) := fun x => by
    rw [Subsingleton.elim x x₀]
    exact gram_diagonal_eq_rowSquaredNorm A x₀
  have read : ∀ x y, (A * Aᴴ) x y = (diagonal : ℂ) * unitNormalizedRowGram A x y := fun x y => by
    rw [Subsingleton.elim y x, gram1, mul_one, diag]
  have capRead : ∀ x, (∑ y, ‖(A * Aᴴ) x y‖) = diagonal := fun x => by
    rw [Fintype.sum_subsingleton _ x, diag, Complex.norm_real, Real.norm_of_nonneg pos.le]
  let P := C.toPhysicalPhaseChart (A * Aᴴ) diagonal pos read diagonal pos capRead
  refine ⟨C, 1, diagonal, P, one_pos, fun u => ?_, pos, rfl, rfl, read, diag, P.phased, P.support,
    fun x y _ => ?_, isTopEigenprojection_chartTopMatrix P⟩
  · rw [Fintype.card_eq_one_iff]
    exact ⟨⟨x₀, Subsingleton.elim _ _⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩
  · change IsOfFinOrder ((1 : ℂ) * star (1 : ℂ))
    simp

end OneRow

namespace TwinPhaseCompletionData

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- **Lemma 22.2 (Gram phases at a sample)**, as printed, at every algebraic point of the Ising
torus, on either side (`side`). Let the block `B` without magnitudes (reduced, without zero entry)
have a bipartite problem that is not `#P`-hard, and let `N` be an algebraic point of its Ising
torus `𝒯` (for instance the point `𝒯(z)` of a sample `z`). For the Gram matrix `H = B(z) B(z)^*`
of the deformed block (or `B(z)^* B(z)` on the right): the twin classes have one width and `H` is a
positive constant `diagonal` times the normalised Gram matrix; the diagonal of `H` is constant; its
entries have the phases `ψ_x ψ̄_{x'}` and vanish exactly between different Gram classes; on a
Gram class the phases `ψ_x ψ̄_{x'}` are roots of unity; and the projection on its top eigenspace has
the entries `ψ_x ψ̄_{x'} / |O|` on each Gram class `O`, zero between classes. -/
theorem exists_torusGramPhysicalChart_full [Nonempty (Dom 0)] [Nonempty (Dom 1)]
    (N : Dom 0 × Dom 1 → Qbarˣ) (torus : N ∈ isingTorus D 0 1 Qbar)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation) (side : Bool) :
    let A := D.dressedRows N side
    let H := (D.dressedGramOn N side).map qbarComplexEmbedding
    ∃ (C : NormalizedGramComponentChart A) (width : ℕ) (diagonal : ℝ)
        (P : GramComponentPhaseChart H (Fin C.count)),
      0 < width ∧ (∀ u : ProportionalRowClass A, Fintype.card {x // proportionalRowClassOf A x = u} = width) ∧
      0 < diagonal ∧ P.component = C.component ∧ P.phase = C.phase ∧
      (∀ x y, H x y = (diagonal : ℂ) * unitNormalizedRowGram A x y) ∧
      (∀ x, H x x = (diagonal : ℂ)) ∧
      (∀ x y, H x y = P.phase x * (‖H x y‖ : ℂ) * star (P.phase y)) ∧
      (∀ x y, H x y ≠ 0 ↔ P.component x = P.component y) ∧
      (∀ x y, P.component x = P.component y → IsOfFinOrder (P.phase x * star (P.phase y))) ∧
      IsTopEigenprojection H (chartTopMatrix P) := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    exact D.exists_dressedGramPhysicalChart_full N
      (respectsActualCrossRelations_of_mem_isingTorus D large torus) reduced zeroFree notHard side
  · intro A H
    have : Subsingleton (Dom (crossCapRoot side)) := subsingleton_dom_of_small large _
    have : Nonempty (Dom (crossCapRoot side)) := by cases side <;> assumption
    have : Nonempty (Dom (crossCapRoot (!side))) := by cases side <;> assumption
    have hH : H = A * Aᴴ := (D.dressedRows_gram N side).symm
    rw [hH]
    exact exists_oneRowGramChart A (D.dressedRows_live N zeroFree side)

/-- **Lemma 22.2 (Gram phases at a sample).** The printed statement: `exists_torusGramPhysicalChart_full`. -/
alias exists_dressedGramPhysicalChart := exists_torusGramPhysicalChart_full

end TwinPhaseCompletionData

end SymPlGH.TwoSorted

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted
open SymPlGH.TwoSorted.TwinPhaseCompletionData
open PlanarHom.Boolean (Cube)
open SymPlGH SymPlGH.Core SymPlGH.Bridge
open scoped Classical Matrix BigOperators

variable {T : Type} [Fintype T]
variable {F : ExactFieldPresentation} {l r q : ℕ} (D : TwinPhaseCompletionData F l r q q)
local notation "Dom" => crossDomains l r

/-- **Lemma 22.6 (the quotient by the top part lies in the torus)**, as printed, for every
parametrisation of the Ising torus `𝒯` by monomials. Let the reduced zero-free block with
invertible quotient not be `#P`-hard, let `z ↦ 𝒯(z)` be a parametrisation of `𝒯` by monomials
(`param`: `N ∈ 𝒯` exactly when `N = 𝒯(z)`), `B(z)` the block deformed along it, and `𝒰`, `z₀`, `P`
the data of Lemma 22.4 for `B(z)`. Then the entrywise quotient `B(z₀) / P B(z₀)` is a point of the
complex Ising torus. For every scalar function `c` with `P B(z) = c(z) P B(z₀)` at every `z` with
nonzero coordinates (Lemma 22.5), `B(z) / P B(z)` is a point of the torus wherever `c(z) ≠ 0`. And
for every frame of bit vectors of Lemma 21.3 there is a sample `z*` of `𝒰` with `c(z*) ≠ 0` at
which, in every expression `B(z*) / P B(z*) = κ ∏_j η_j ^ [s_j(x) ≠ s'_j(y)]` in these bit vectors,
every parameter `η_j` differs from `1` and from `-1`. -/
theorem quotientInTorus_full [Nonempty (Fin l)] [Nonempty (Fin r)]
    (exponent : Fin l → Fin r → T → ℤ)
    (param : ∀ N : Dom 0 × Dom 1 → Qbarˣ,
      N ∈ isingTorus D 0 1 Qbar ↔ ∃ z : T → Qbarˣ, N = laurentDresser exponent z)
    (reduced : D.HasReducedCore) (zeroFree : ∀ i j, D.core i j ≠ 0)
    (invertible : IsUnit (Matrix.of (fun i j => F.complexEmbedding (D.core i j))))
    (notHard : ¬ IsTuringHard D.originalPresentation.symmetricBlockPresentation)
    {avoid : MvPolynomial T ℂ} (X : FixedTopProjections (D.dressedLaurentFamily exponent) avoid) :
    (∃ Q ∈ isingTorus D 0 1 ℂ, ∀ i j, (Q (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
        D.dressedLaurentFamily exponent X.z₀ i j /
          (X.left * D.dressedLaurentFamily exponent X.z₀) i j) ∧
    ∀ c : (T → ℂ) → ℂ, (∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        X.left * D.dressedLaurentFamily exponent z =
          c z • (X.left * D.dressedLaurentFamily exponent X.z₀)) →
      (∀ z : T → ℂ, (∀ t, z t ≠ 0) → c z ≠ 0 →
        ∃ Q ∈ isingTorus D 0 1 ℂ, ∀ i j, (Q (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
          D.dressedLaurentFamily exponent z i j / (X.left * D.dressedLaurentFamily exponent z) i j) ∧
      ∀ G : D.DressedCoreGridFrame, ∃ zs ∈ X.U, IsGaussianRationalPoint zs ∧ c zs ≠ 0 ∧
        ∀ (κ : ℂ) (η : Fin G.dimension → ℂ),
          (∀ i j, D.dressedLaurentFamily exponent zs i j /
              (X.left * D.dressedLaurentFamily exponent zs) i j =
            κ * cubeCoordinateProduct η (G.leftClass (D.quotientClass (leftDomainEquiv l r i).val)).2
              (G.rightClass (D.quotientClass (rightDomainEquiv l r j).val)).2) →
          ∀ h, η h ≠ 1 ∧ η h ≠ -1 := by
  by_cases large : ∃ shore : Fin 2, 1 < Fintype.card (Dom shore)
  · obtain ⟨shore, large⟩ := large
    exact quotientInTorus_core D exponent (complete_of_torusParametrisation D large param) reduced
      zeroFree invertible notHard X
  · have := subsingleton_left_of_small large
    have := subsingleton_right_of_small large
    have hL := (fixedTopProjections_eq_one_of_subsingleton D zeroFree exponent X).1
    have ratio : ∀ z : T → ℂ, (∀ t, z t ≠ 0) → ∀ i j, D.dressedLaurentFamily exponent z i j /
        (X.left * D.dressedLaurentFamily exponent z) i j = 1 := fun z live i j => by
      rw [hL, Matrix.one_mul]
      exact div_self (dressedLaurentFamily_ne_zero_of_subsingleton D zeroFree exponent live i j)
    have one : ∀ z : T → ℂ, (∀ t, z t ≠ 0) →
        ∃ Q ∈ isingTorus D 0 1 ℂ, ∀ i j, (Q (leftDomainEquiv l r i, rightDomainEquiv l r j) : ℂ) =
          D.dressedLaurentFamily exponent z i j / (X.left * D.dressedLaurentFamily exponent z) i j :=
      fun z live => ⟨1, one_mem _, fun i j => by rw [ratio z live]; simp⟩
    refine ⟨one _ (X.live _ X.mem), fun c line => ⟨fun z live _ => one z live, fun G => ?_⟩⟩
    have lpos : 0 < l := Fin.pos (Classical.arbitrary (Fin l))
    have dim := (bits_trivial_of_one (card_classes_of_small D large lpos reduced) G.leftClass).2
    refine ⟨X.z₀, X.mem, X.sample, fun hc0 => ?_, fun κ η _ h => absurd h.isLt (by omega)⟩
    let i₀ : Fin l := Classical.arbitrary _
    let j₀ : Fin r := Classical.arbitrary _
    have h := congrFun (congrFun (line X.z₀ (X.live _ X.mem)) i₀) j₀
    rw [hc0, zero_smul, hL, Matrix.one_mul] at h
    exact dressedLaurentFamily_ne_zero_of_subsingleton D zeroFree exponent (X.live _ X.mem) i₀ j₀ h

/-- **Lemma 22.6 (the quotient by the top part lies in the torus).** The printed statement: `quotientInTorus_full`. -/
alias quotientInTorus := quotientInTorus_full

end SymPlGH.Paper
