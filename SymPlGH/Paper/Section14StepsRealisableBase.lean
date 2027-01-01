module

public import SymPlGH.Paper.Section14StepsDisplacementFrame
public import SymPlGH.Paper.Section14StepsRealisableLabels

/-!
# The base vector of a displacement wire is realisable (Section 14.6, Lemma 14.17, `Displacement wires')

On the colour wire of a side, the matrix `𝟙𝟙^*` is realisable on the wire of the matrices (the vector `1` on
each leg), and its image under the realisable projection onto a displacement wire `𝕄` is `(n / √d) X_0`, `n` the
number of the colours: `⟨X_g, 𝟙𝟙^*⟩ = 𝟙^* X_g^* 𝟙 = [g = 0] n / √d`. So the base vector `X_0` is realisable on the
framed wire of `𝕄` (`baseVector_realisable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsDisplacementFrame

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsBaseVector
  SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.CopyPartition
open scoped ComplexConjugate

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **`𝟙𝟙^*` is realisable on the wire of the matrices of the colour wire.** -/
theorem controlWire_vecOnes :
    (Matrix.of fun (_ : Fin q × Fin q) (_ : Unit) => (1 : ℂ)) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (controlWire D c).matricesWord emptyPacketChart (controlWire D c).matricesChart := by
  have h1 := controlWire_ones_neutral D c
  have h2 := D.neutralCodeMapBank_parallel h1 h1
  have h3 := bank_recast h2 (show 0 = 0 + 0 from rfl) rfl (u' := (Fin.elim0 : Fin 0 → Bool))
    (by funext i; exact i.elim0) (by funext i; rfl) (Equiv.punitProd Unit).symm (Equiv.refl _)
    (A' := emptyPacketChart) (B' := (controlWire D c).matricesChart) (v' := (controlWire D c).matricesWord)
    (by ext p u; simp [orderedProductChart, emptyPacketChart, Matrix.kronecker_apply])
    (by rw [controlWire_matricesChart]; ext p i; rfl)
  convert h3 using 1
  ext p u; simp [Matrix.kronecker_apply]

variable {r d : ℕ} [NeZero r] {S : SideAlgebra (Fin q) r d}

/-- **(B3) The base vector of a displacement wire is realisable** on its framed wire. -/
theorem baseVector_realisable [Nonempty (Fin q)] (M : DisplacementWire S)
    (proj : RealisableOnMatrices (controlWire D c) (dispProj M)) :
    (Matrix.of fun g (_ : Unit) => e₀ g) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool)
      (dispFrame (controlWire D c) M proj).word emptyPacketChart (dispFrame (controlWire D c) M proj).chart := by
  have h := D.neutralCodeMapBank_series (by convert matricesChart_iso (controlWire D c)) (controlWire_vecOnes D c) proj
  obtain ⟨G, s, hs, tab⟩ := h
  set vones : Matrix (Fin q × Fin q) Unit ℂ := Matrix.of fun _ _ => 1
  have hd : (sqd d : ℂ) ≠ 0 := by
    have : 0 < d := by
      have h := card_eq S
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero] at h; have := Fintype.card_pos (α := Fin q); omega
      · exact h0
    simp only [sqd, Complex.ofReal_ne_zero]; exact (Real.sqrt_pos.mpr (by exact_mod_cast this)).ne'
  have hq : (q : ℂ) ≠ 0 := by
    have := Fintype.card_pos (α := Fin q); simp at this; exact_mod_cast this.ne'
  have key : (dispBasis M)ᴴ * vones = ((q : ℂ) * (sqd d)⁻¹) • Matrix.of fun g (_ : Unit) => e₀ g := by
    ext g u
    have hb := basis_mulVec_one M g
    have hsum : ∑ a, ∑ b, basis M g a b = if g = 0 then (q : ℂ) * (sqd d)⁻¹ else 0 := by
      have : ∀ a, ∑ b, basis M g a b = (basis M g *ᵥ fun _ => (1 : ℂ)) a := fun a => by
        simp [mulVec, dotProduct]
      simp only [this, hb]
      split_ifs <;> simp [mul_comm]
    simp only [Matrix.mul_apply, conjTranspose_apply, dispBasis, Matrix.of_apply, vones, mul_one,
      Fintype.sum_prod_type, Matrix.smul_apply, e₀, smul_eq_mul]
    have hst : ∑ a, ∑ b, star (basis M g a b) = star (∑ a, ∑ b, basis M g a b) := by simp [star_sum]
    rw [hst, hsum]
    by_cases hg : g = 0
    · subst hg
      simp [sqd, Complex.conj_ofReal]
    · simp [hg, Pi.single_apply]
  have hne : s * ((q : ℂ) * (sqd d)⁻¹) ≠ 0 := mul_ne_zero hs (mul_ne_zero hq (inv_ne_zero hd))
  refine ⟨G, s * ((q : ℂ) * (sqd d)⁻¹), hne, tab.trans ?_⟩
  change s • ((controlWire D c).matricesChart * (dispProj M * vones) * emptyPacketChartᴴ) =
    (s * ((q : ℂ) * (sqd d)⁻¹)) • ((controlWire D c).matricesChart * dispBasis M *
      (Matrix.of fun g (_ : Unit) => e₀ g) * emptyPacketChartᴴ)
  calc s • ((controlWire D c).matricesChart * (dispProj M * vones) * emptyPacketChartᴴ)
      = s • ((controlWire D c).matricesChart * dispBasis M * ((dispBasis M)ᴴ * vones) * emptyPacketChartᴴ) := by
        simp only [dispProj, Matrix.mul_assoc]
    _ = _ := by
        rw [key]; simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        congr 1

end SymPlGH.Paper.StepsDisplacementFrame
