module

public import SymPlGH.Evaluation.Parity.EvenFace
public import SymPlGH.Evaluation.Parity.LeafQuery
public import SymPlGH.Structure.Sheet.ForwardSorted
public import SymPlGH.Problem.TwoSorted.TwoSortedPublicForwardEvaluator

/-!
# The value direction of the even case

Section 16: an evaluator of the
sorted sheet `B(x, α) = β_x² Λ(i(x), α)` evaluates the ordinary sheet whose
odd moments vanish. The chain, all in the common exact field of
`EvenField`:

1. the sorted evaluator gives the bare physical value (`bareBlockEvaluatorProgram`);
2. the leaf rule gives the class-level block with one moment per vertex
   (`classBlock_fp_of_physical`);
3. the checkerboard construction gives the Eulerian moment problem
   (`EvenField.evenMoments_fp_of_singleMark`);
4. the degree writer, the odd-degree test, the edge scalar and the field
   embedding give the ordinary edge (`EvenField.hasPolynomialTimeAlgorithm_of_evenMoments`).

`allEvenValueTransfer` is the second conjunct of `AllEvenSortedTransfer`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Assembly SymPlGH.Hardness.Ordinary
open SymPlGH.ProjectingSpider SymPlGH.TwoSorted PlanarHom.Complexity
open SymPlGH.Complexity.Structured SymPlGH.FiniteType
open scoped Matrix BigOperators

/-- A unitary matrix with column sums one has row sums one. -/
theorem rowSum_of_unitary {m : ℕ} (G : Matrix (Fin m) (Fin m) ℂ) (hGu : Gᴴ * G = 1)
    (hcol : ∀ r, ∑ c, G c r = 1) (c : Fin m) : ∑ r, G c r = 1 := by
  let one : Fin m → ℂ := fun _ => 1
  have hadj : Gᴴ *ᵥ one = one := by
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, one, mul_one]
    rw [← star_sum, hcol r, star_one]
  have hright : G * Gᴴ = 1 := mul_eq_one_comm.mp hGu
  have hG : G *ᵥ one = one := by
    calc G *ᵥ one = G *ᵥ (Gᴴ *ᵥ one) := by rw [hadj]
      _ = one := by rw [Matrix.mulVec_mulVec, hright, Matrix.one_mulVec]
  have := congrFun hG c
  simpa [Matrix.mulVec, dotProduct, one] using this

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {F : ExactFieldPresentation}
  {Λ : Matrix (Fin L.order) (Fin L.order) ℂ}

namespace EvenField

variable (X : EvenField P L F Λ) (hdiag : ∀ a, L.core a a = 1)

/-- The moment block of the checkerboard construction is the class-level
block of the leaf rule, with `φ = β²`. -/
theorem momentBlock_eq :
    X.momentBlock hdiag =
      classBlock L.rowClass (fun x => X.phase x ^ 2) X.block (EvenField.momentPeriod L) := by
  show (⟨X.E, X.block, _, []⟩ : SymPlGH.TwoSorted.Presentation L.order L.order) = ⟨X.E, X.block, _, []⟩
  congr 1
  apply List.ofFn_inj.mpr
  funext s c
  change (∑ x : Fin q, if L.rowClass x = c then X.phase x ^ (2 * s.val) else (0 : X.E.K)) =
    ∑ x : Fin q, if L.rowClass x = c then (X.phase x ^ 2) ^ s.val else 0
  simp only [← pow_mul]

end EvenField

/-- **The value direction of the even case** (Lemma 16.7, the reverse
construction): an evaluator of the sorted sheet evaluates the ordinary
sheet. -/
theorem allEvenValueTransfer {q : ℕ} (P : Presentation q) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ L.order) (hodd : OddMomentsVanish L)
    (frt : (EdgeProblem.ordinary P).FRT)
    (G Λ : Matrix (Fin L.order) (Fin L.order) ℂ) (F : ExactFieldPresentation)
    (B : Fin q → Fin L.order → F.K)
    (hΛ : Λ = (Real.sqrt L.order : ℂ) • G) (hGu : Gᴴ * G = 1) (hcol : ∀ r, ∑ c, G c r = 1)
    (tri : TriangleLaw L.core G)
    (hB : ∀ x α, F.complexEmbedding (B x α) = L.rowPhase x ^ 2 * Λ (L.rowClass x) α) :
    HasPolynomialTimeAlgorithm (EdgeProblem.sorted F B).member.2 → HasPolynomialTimeAlgorithm P := by
  intro alg
  obtain ⟨X⟩ := exists_evenField P L F Λ B hB
  have := X.E.charZero
  let cls := L.rowClass
  let φ : Fin q → X.E.K := fun x => X.phase x ^ 2
  let W := EvenField.momentPeriod L
  have hW : 0 < W := EvenField.momentPeriod_pos L
  -- the physical sorted edge over `E`
  have hPb : unmarkedPresentation X.E (fun x α => X.ιF (B x α)) = physicalPresentation cls φ X.block := by
    unfold unmarkedPresentation physicalPresentation
    congr 1
    funext x α
    apply X.E.complexEmbedding.injective
    simp only [map_mul, map_pow, X.readF, hB, X.readPhase, X.readBlock, φ, cls]
  have algE : HasPolynomialTimeAlgorithm (physicalPresentation cls φ X.block).symmetricBlockPresentation := by
    have h := Presentation.mapField_hasPolynomialTimeAlgorithm _ X.E X.ιF alg
    change HasPolynomialTimeAlgorithm
      ((unmarkedPresentation F B).symmetricBlockPresentation.mapField X.E X.ιF) at h
    rw [SymPlGH.Structure.symmetricBlockPresentation_mapField, hPb] at h
    exact h
  have bare := (FP.ofLocalProgram (bareBlockEvaluatorProgram _ algE)).congr
    (bareBlockEvaluatorProgram_run _ algE)
  -- the constants of the leaf rule
  have hφ (x : Fin q) : φ x ^ W = 1 := by
    have := X.amplitude_pow hdiag x
    change X.phase x ^ (2 * W) = 1 at this
    simp only [φ, ← pow_mul, this]
  have rows (i : Fin L.order) : X.E.complexEmbedding (∑ α, X.block i α) = (Real.sqrt L.order : ℂ) := by
    rw [map_sum]
    simp only [X.readBlock, hΛ, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      rowSum_of_unitary G hGu hcol i, mul_one]
  let i0 : Fin L.order := ⟨0, L.order_pos⟩
  let ρ : X.E.K := ∑ α, X.block i0 α
  have hρ (i : Fin L.order) : ∑ α, X.block i α = ρ :=
    X.E.complexEmbedding.injective (by rw [rows, rows])
  have hρ0 : ρ ≠ 0 := by
    intro h
    have := rows i0
    rw [show (∑ α, X.block i0 α) = ρ from rfl, h, map_zero] at this
    have hpos : (0 : ℝ) < Real.sqrt L.order :=
      Real.sqrt_pos.mpr (by exact_mod_cast L.order_pos)
    exact absurd (congrArg Complex.re this.symm) (by simp [hpos.ne'])
  let t : X.E.K := (L.rowSize : X.E.K)
  have ht (i : Fin L.order) : classMoment cls φ i 0 = t := by
    simp only [classMoment, pow_zero, Finset.sum_boole, t]
    rw [← L.row_card i, Fintype.card_subtype]
  have ht0 : t ≠ 0 := Nat.cast_ne_zero.mpr L.rowSize_pos.ne'
  have hn0 : (L.order : X.E.K) ≠ 0 := Nat.cast_ne_zero.mpr L.order_pos.ne'
  have hq0 : (q : X.E.K) ≠ 0 := Nat.cast_ne_zero.mpr (EvenField.q_pos L h2).ne'
  have cb := classBlock_fp_of_physical cls φ X.block ρ t hW hφ hρ ht hρ0 ht0 hn0 hq0 bare
  have cb' := (cb.comp (FP.ofLocalProgram (ghPublicAnswerReader X.E))).congr (fun _ => rfl)
  have target : FP (BitEncoding.ofLocal (singleMarkBits (X.momentBlock hdiag)))
      (BitEncoding.ofLocal (numberFieldEncoding X.unscaled.field.planarHomBasis).toFinEncoding)
      (fun y : SingleMarkInput (X.momentBlock hdiag) => fieldedValue (X.momentBlock hdiag) y.val) := by
    have transport : ∀ (Q : SymPlGH.TwoSorted.Presentation L.order L.order),
        Q = classBlock cls φ X.block W →
        FP (BitEncoding.ofLocal (singleMarkBits Q))
          (BitEncoding.ofLocal (numberFieldEncoding Q.field.planarHomBasis).toFinEncoding)
          (fun y : SingleMarkInput Q => fieldedValue Q y.val) := by
      intro Q hQ
      subst hQ
      exact cb'
    exact transport _ (X.momentBlock_eq hdiag)
  obtain ⟨period, factor, -, -, -, bundle⟩ :=
    exists_conjugateBundle_of_blockRatios (X.momentBlock hdiag) (projectingHalfOfLift L hdiag h2 frt) G
      X.conj X.readConj tri hGu (X.read_block_scale hdiag h2 frt G hΛ)
      (X.momentBlock_ratios hdiag h2 frt G hΛ hGu tri) i0
  have ev := X.evenMoments_fp_of_singleMark hdiag h2 frt G hΛ hGu tri period factor bundle target
  exact X.hasPolynomialTimeAlgorithm_of_evenMoments h2 hdiag hodd X.block ev

end SymPlGH.Evaluation.Parity
