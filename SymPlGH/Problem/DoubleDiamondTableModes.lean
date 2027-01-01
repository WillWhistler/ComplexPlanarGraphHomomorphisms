module

public import SymPlGH.Problem.DoubleDiamondSpectrum
public import SymPlGH.Problem.DoubleDiamondExactLimit

/-!
# Modes of the actual double diamond table

The normalized modes act on the chosen original chord. Their
stationary sum is the exact class mean. The physical graph queries
use the same modes scaled by the cubic per-step factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open Matrix Filter SymPlGH.Bridge SymPlGH.Statement
open scoped Classical Matrix BigOperators Topology

variable {q : ℕ}

/-- Read all unnormalized physical iterates and their normalized
limit in one finite exact spectral expansion. -/
theorem exists_doubleDiamondTableModesAndLimit (A B : Matrix (Fin q) (Fin q) Qbar)
    (hadamard : (A.map qbarComplexEmbedding).IsHadamard) (q_pos : 0 < q)
    (S : Matrix (Fin q) (Fin q) ℝ) (positive : S.PosSemidef) (nonnegative : ∀ i j, 0 ≤ S i j)
    (read : ∀ i j, qbarComplexEmbedding (B i j) = (S i j : ℂ)) :
    ∃ (classes : Setoid (Fin q × Fin q)) (k : ℕ) (mode : Fin k → Qbar)
        (rho : Fin k → ℝ) (table : Fin k → Matrix (Fin q) (Fin q) Qbar),
      (∀ i, qbarComplexEmbedding (mode i) = (rho i : ℂ)) ∧
      (∀ i, 0 ≤ rho i) ∧ (∀ i, rho i ≤ 1) ∧
      (∀ i j, Tendsto (fun n : ℕ => (((q : ℝ)^3)^n)⁻¹ *
        realDoubleDiamondIterate (A.map qbarComplexEmbedding) S n i j)
        atTop (𝓝 (entryClassMean classes S i j))) ∧
      (∀ n i j, qbarComplexEmbedding (∑ l, (((q : Qbar)^3) * mode l)^n * table l i j) =
        (realDoubleDiamondIterate (A.map qbarComplexEmbedding) S n i j : ℂ)) ∧
      ∀ i j, (∑ l, (if mode l = 1 then 1 else 0) * table l i j) = entryClassMean classes B i j := by
  let H := A.map qbarComplexEmbedding
  let T := algebraicDoubleDiamondPinching A
  let v (p : Fin q × Fin q) := B p.1 p.2
  let x (p : Fin q × Fin q) := S p.1 p.2
  obtain ⟨classes,converges⟩ := exists_doubleDiamond_entryClasses H hadamard q_pos S positive nonnegative
  obtain ⟨k,mode,rho,projector,modeRead,nn,leOne,powers⟩ :=
    exists_algebraicDoubleDiamondSpectrum A hadamard
  let table (l : Fin k) (i j : Fin q) := (projector l *ᵥ v) (i,j)
  have coeffs (n : ℕ) (i j : Fin q) : (T^n *ᵥ v) (i,j) = ∑ l, mode l^n * table l i j := by
    change (algebraicDoubleDiamondPinching A ^ n *ᵥ v) (i,j) = _
    rw [powers,Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,table]
  have vRead : (qbarComplexEmbedding : Qbar → ℂ) ∘ v = (Complex.ofRealHom : ℝ → ℂ) ∘ x :=
    funext fun p => read p.1 p.2
  have mapCoeff (n : ℕ) (i j : Fin q) :
      qbarComplexEmbedding ((T^n *ᵥ v) (i,j)) = (((doubleDiamondPinching H)^n *ᵥ x) (i,j) : ℂ) := by
    rw [RingHom.map_mulVec,Matrix.map_pow,algebraicDoubleDiamondPinching_map,vRead,
      ← Matrix.map_pow,← RingHom.map_mulVec]
    rfl
  have value (n : ℕ) (i j : Fin q) :
      realDoubleDiamondIterate H S n i j = ((q : ℝ)^3)^n * ((doubleDiamondPinching H)^n *ᵥ x) (i,j) :=
    congrFun (realDoubleDiamondIterate_vector H q_pos S positive nonnegative n) (i,j)
  have exactMean (i j : Fin q) : qbarComplexEmbedding (entryClassMean classes B i j) =
      ((entryClassMean classes S i j : ℝ) : ℂ) := by
    have tables : B.map qbarComplexEmbedding = S.map Complex.ofRealHom := by
      ext a b
      exact read a b
    rw [entryClassMean_map,tables]
    exact (entryClassMean_map Complex.ofRealHom classes S i j).symm
  refine ⟨classes,k,mode,rho,table,modeRead,nn,leOne,converges,fun n i j => ?_,fun i j => ?_⟩
  · change qbarComplexEmbedding _ = (realDoubleDiamondIterate H S n i j : ℂ)
    have scale : (∑ l, (((q : Qbar)^3) * mode l)^n * table l i j) =
        ((q : Qbar)^3)^n * ((T^n *ᵥ v) (i,j)) := by
      simp only [mul_pow,coeffs,Finset.mul_sum,mul_assoc]
    first | rw [scale,value] | (rw [scale]; dsimp only; rw [value])
    simp only [map_mul,map_pow,map_natCast,mapCoeff,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_natCast]
  · apply qbarComplexEmbedding.injective
    rw [exactMean]
    have modeTest (l : Fin k) : mode l = 1 ↔ rho l = 1 := by
      rw [← qbarComplexEmbedding.injective.eq_iff,modeRead,map_one,← Complex.ofReal_one,Complex.ofReal_inj]
    have series (n : ℕ) : qbarComplexEmbedding ((T^n *ᵥ v) (i,j)) =
        ∑ l, ((rho l : ℝ) : ℂ)^n * qbarComplexEmbedding (table l i j) := by
      simp only [coeffs,map_sum,map_mul,map_pow,modeRead]
    have modeLimit (l : Fin k) : Tendsto (fun n : ℕ => ((rho l : ℝ) : ℂ)^n) atTop
        (𝓝 (qbarComplexEmbedding (if mode l = 1 then 1 else 0))) := by
      by_cases fixed : mode l = 1
      · simp [(modeTest l).mp fixed,fixed]
      · have lt : rho l < 1 := lt_of_le_of_ne (leOne l) (fun h => fixed ((modeTest l).mpr h))
        have vanishes : Tendsto (fun n : ℕ => ((rho l^n : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
          (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (tendsto_pow_atTop_nhds_zero_of_lt_one (nn l) lt)
        simpa only [fixed,ite_false,map_zero,Complex.ofReal_zero,Complex.ofReal_pow] using vanishes
    have spectrumLimit : Tendsto (fun n : ℕ => qbarComplexEmbedding ((T^n *ᵥ v) (i,j))) atTop
        (𝓝 (qbarComplexEmbedding (∑ l, (if mode l = 1 then 1 else 0) * table l i j))) := by
      simp_rw [series,map_sum,map_mul]
      exact tendsto_finsetSum (s := Finset.univ) (fun l _ => (modeLimit l).mul_const _)
    have normalized (n : ℕ) : (((q : ℝ)^3)^n)⁻¹ * realDoubleDiamondIterate H S n i j =
        ((doubleDiamondPinching H)^n *ᵥ x) (i,j) := by
      rw [value,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr q_pos.ne'))),one_mul]
    have direct : Tendsto (fun n : ℕ => qbarComplexEmbedding ((T^n *ᵥ v) (i,j))) atTop
        (𝓝 ((entryClassMean classes S i j : ℝ) : ℂ)) := by
      convert (Complex.continuous_ofReal.tendsto _).comp (converges i j) using 1
      exact funext fun n => (mapCoeff n i j).trans (congrArg Complex.ofReal (normalized n).symm)
    exact tendsto_nhds_unique spectrumLimit direct

end SymPlGH.TwoSorted
