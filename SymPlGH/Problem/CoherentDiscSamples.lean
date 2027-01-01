module

public import SymPlGH.Problem.CrossCoherentSamplePalette
public import SymPlGH.Problem.CoherentMonomialSamples
public import SymPlGH.Problem.Directed.DirectedTwinPathFiniteQuery

/-!
# The paid coherent cross and copy family over the exact unit disc

At every nonzero exact parameter of norm less than one, evaluate the
original Laurent generators along the supplied positive functional.
The paid cross table and copy mask are kept as the two literal
binary labels of the sample.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement SymPlGH.GHStatement
open PlanarHom.Boolean (Cube)
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open PlanarHom.PrescribedDomains
open PlanarHom.HomogeneousSourceOrientation
open scoped BigOperators Classical

/-- The sample has the normalized cross interaction at label zero
and its copy mask at label one. -/
def coherentCrossCopyTables {d l r : ℕ} {A Y K : Type} [Field K]
    (left : Fin l ≃ Cube d × A) (right : Fin r ≃ Cube d × Y)
    (a : Fin l → K) (c : Fin r → K) (Ψ : Cube d → Cube d → K)
    (weights : Fin d → ℕ) (t : K) : Fin 2 → Matrix (Fin (l + r)) (Fin (l + r)) K :=
  ![torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
      (fun x y => t ^ cubeWeightDistance weights x y),
    torsionTwinCopyTable (fun i => (left i).1) right a c Ψ]

/-- Evaluate a fixed coherent Laurent chart at any nonzero exact
disc parameter and pay its cross and copy labels through the original
public GH presentation. -/
def coherentCrossCopyToPublicFiniteQuery
    {l r k₁ k₂ d : ℕ} {J : Type} [Fintype J]
    [Nonempty (Fin k₁)] [Nonempty (Fin k₂)]
    (P : Presentation l r) (nonzero : ∀ x y, P.block x y ≠ 0)
    (data : CrossGeneratorData P J)
    (eL : Fin l ≃ Fin k₁ × Cube d) (eR : Fin r ≃ Fin k₂ × Cube d)
    (α : Fin k₁ → J → Multiplicative ℤ) (δ : Fin k₂ → J → Multiplicative ℤ)
    (β : Fin d → J → Multiplicative ℤ)
    (chart : ∀ x y, data.exponent (crossEntryGroup P nonzero x y) =
      α (eL x).1 * δ (eR y).1 * ∏ j, if (eL x).2 j = (eR y).2 j then 1 else β j)
    (ℓ : J → ℤ) (positive : ∀ j, 0 < laurentAlongWeight ℓ (β j))
    (a : Fin l → P.field.K) (c : Fin r → P.field.K) (Ψ : Cube d → Cube d → P.field.K)
    (phaseRead : ∀ x y, crossGeneratorPhase P nonzero data x y = a x * c y * Ψ (eL x).2 (eR y).2)
    (period : ℕ) (periodPositive : 0 < period)
    (leftPhase : ∀ x, a x ^ period = 1) (rightPhase : ∀ y, c y ^ period = 1)
    (phase : ∀ x y, Ψ x y ^ period = 1)
    (t : P.field.K) (tPos : 0 < Complex.normSq (P.field.complexEmbedding t))
    (tLt : Complex.normSq (P.field.complexEmbedding t) < 1) :
    let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
    let right := eR.trans (Equiv.prodComm (Fin k₂) (Cube d))
    let M := coherentCrossCopyTables left right a c Ψ (coherentCoordinateWeights ℓ β) t
    DomainProductQuery P.field.planarHomBasis M (Fin.elim0 : Fin 0 → Fin (l + r) → P.field.K)
      (fun _ => 1) (crossDomains l r) (CrossBinaryPolicies 2) emptyPolicies
      SymPlGH.GHStatement.publicInputBits.toFinEncoding
      (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P.symmetricBlockPresentation) := by
  let left := eL.trans (Equiv.prodComm (Fin k₁) (Cube d))
  let right := eR.trans (Equiv.prodComm (Fin k₂) (Cube d))
  let weights := coherentCoordinateWeights ℓ β
  let M := coherentCrossCopyTables left right a c Ψ weights t
  let : Nonempty (Fin l) := ⟨eL.symm (Classical.choice inferInstance, fun _ => false)⟩
  let : Nonempty (Fin r) := ⟨eR.symm (Classical.choice inferInstance, fun _ => false)⟩
  let τ : P.field.Kˣ := Units.mk0 t ((map_ne_zero P.field.complexEmbedding).mp
    (Complex.normSq_pos.mp tPos))
  let z (j : J) := τ ^ ℓ j
  let tables := normalizedCrossAndCopyTables P nonzero data eL eR β z
  have norm₀ : ‖P.field.complexEmbedding t‖ < 1 := by
    rw [Complex.normSq_eq_norm_sq] at tLt
    nlinarith [norm_nonneg (P.field.complexEmbedding t)]
  have strict (i : Fin d) : ‖P.field.complexEmbedding (laurentValue z (β i))‖ < 1 := by
    rw [laurentValue_positiveMonomial ℓ β positive τ, map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) norm₀ (coherentCoordinateWeights_pos ℓ β positive i).ne'
  have normPhase (i : Fin l) (j : Fin r) :
      ‖P.field.complexEmbedding (crossGeneratorPhase P nonzero data i j)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one ?_ periodPositive.ne'
    rw [← map_pow, phaseRead, mul_pow, mul_pow, leftPhase, rightPhase, phase, one_mul, one_mul, map_one]
  have crossRead : tables 2 = M 0 := by
    change normalizedCrossAndCopyTables P nonzero data eL eR β z 2 =
      torsionTwinCrossTable (fun i => (left i).1) right a c Ψ
        (fun x y => t ^ cubeWeightDistance weights x y)
    rw [normalizedCrossAndCopyTables_cross]
    unfold phaseIsingCrossInteraction torsionTwinCrossTable
    congr 1
    funext x y
    rw [phaseRead, crossIsingKernel_monomial eL eR ℓ β positive τ]
    rfl
  have copyRead : tables 3 = M 1 := by
    change normalizedCrossAndCopyTables P nonzero data eL eR β z 3 =
      torsionTwinCopyTable (fun i => (left i).1) right a c Ψ
    rw [normalizedCrossAndCopyTables_copy]
    unfold crossGridCopyInteraction torsionTwinCopyTable
    congr 1
    funext x y
    rw [phaseRead]
    by_cases same : (eL x).2 = (eR y).2
    · exact (ite_eq_left same).trans (ite_eq_left same).symm
    · exact (ite_eq_right same).trans (ite_eq_right same).symm
  have pay := normalizedCrossAndCopyToPublicFiniteQuery P nonzero data eL eR β z
    α δ chart P.field.complexEmbedding normPhase strict
  let U := normalizedCrossUnaries P eL eR α δ 1 (fun _ => z)
  let zero : Fin 0 → Fin 4 := Fin.elim0
  let noUnary : Fin 0 → Fin (l + r) → P.field.K := Fin.elim0
  have unaries := domainUnaryRelabelStructuredFiniteQuery P.field.planarHomBasis zero tables U
    (fun _ => 1) (crossDomains l r) (CrossBinaryPolicies 4) emptyPolicies
    (ChartAmplitudePolicies emptyPolicies 2) (fun i => i.elim0)
  rw [show U ∘ zero = noUnary from funext fun i => i.elim0] at unaries
  let labels : Fin 2 → Fin 4 := ![2, 3]
  have matrices : tables ∘ labels = M := by
    funext i
    fin_cases i
    · exact crossRead
    · exact copyRead
  have choose := domainBinaryRelabelStructuredFiniteQuery P.field.planarHomBasis labels tables noUnary
    (fun _ => 1) (crossDomains l r) (CrossBinaryPolicies 2) (CrossBinaryPolicies 4) emptyPolicies
    (fun _ _ _ h => h)
  rw [matrices] at choose
  exact pay.comp (unaries.comp choose)

end SymPlGH.TwoSorted
