module

public import SymPlGH.Hardness.Ordinary.Chart.CubeTest
public import SymPlGH.Hardness.Ordinary.GradedLibrary

@[expose] public section

attribute [local simp] Function.swap

/-!
# The Gram gadget of the chunk test

See Section 35.

For an even actual binary `T` whose class matrix is `c X`, put
`Z = T^{∘k} ∘ H` and `W = T^{∘k} ∘ H^{∘(2D-1)}` (the conjugate edge by the
period `D`). The binary `Y = (Z Wᵀ) ∘ (W Zᵀ)` is actual and even, and its class
matrix is a nonzero multiple of

  `Y_k(u, v) = |Σ_w X(u, w)^k X(v, w)^k S(u, w) conj S(v, w)|²`,

the matrix `|(X^{∘k} ∘ S)(X^{∘k} ∘ S)^*|^{∘2}` of Lemma 35.6 (`gramSquare`).
-/

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Chart

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement SymPlGH
open SymPlGH.Hardness.Ordinary
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

attribute [local instance] field_charZero

/-- The Gram entry `Σ_w X(u, w)^k X(v, w)^k S(u, w) conj S(v, w)`. -/
def gramEntry (L : OrdLift P) (X : Matrix (Fin L.order) (Fin L.order) ℝ) (k : ℕ)
    (u v : Fin L.order) : ℂ :=
  ∑ w, (X u w : ℂ) ^ k * (X v w : ℂ) ^ k * L.core u w * star (L.core v w)

/-- **The test matrix** `Y_k = |(X^{∘k} ∘ S)(X^{∘k} ∘ S)^*|^{∘2}` Lemma 35.6. -/
def gramSquare (L : OrdLift P) (X : Matrix (Fin L.order) (Fin L.order) ℝ) (k : ℕ) :
    Matrix (Fin L.order) (Fin L.order) ℝ :=
  fun u v => Complex.normSq (gramEntry L X k u v)

variable (P L) in
/-- `T^{∘(n+1)} ∘ H^{∘m}`. -/
def powEdge (T : Matrix (Fin q) (Fin q) P.field.K) (n m : ℕ) : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun i j => (Matrix.of fun i j => T i j ^ (n + 1)) i j *
    (Matrix.of fun i j => edge P i j ^ (m + 1)) i j

variable (P L) in
/-- The Gram gadget `(Z Wᵀ) ∘ (W Zᵀ)`. -/
def gramGadget (T : Matrix (Fin q) (Fin q) P.field.K) (n : ℕ) : Matrix (Fin q) (Fin q) P.field.K :=
  Matrix.of fun i j => (powEdge P T n 0 * (powEdge P T n (2 * L.period - 2))ᵀ) i j *
    (powEdge P T n (2 * L.period - 2) * (powEdge P T n 0)ᵀ) i j

/-- The power edge of an even library binary lies in the library with bits `m + 1, m + 1`. -/
theorem powEdge_mem {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) (n m : ℕ) :
    powEdge P T n m ∈ Lib P L (m + 1) (m + 1) := by
  have h1 := lib_pow hT n
  have h2 := lib_pow (lib_edge P L) m
  simp only [zero_mul, one_mul] at h1 h2
  have := lib_hadamard h1 h2
  simpa [powEdge] using this

/-- The Gram gadget of an even library binary lies in the even library. -/
theorem gramGadget_mem {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) (n : ℕ) :
    gramGadget P L T n ∈ Lib P L 0 0 := by
  have hD := L.period_pos
  have hZ := powEdge_mem hT n 0
  have hW := powEdge_mem hT n (2 * L.period - 2)
  have h1 := lib_mul hZ (lib_transpose hW)
  have h2 := lib_mul hW (lib_transpose hZ)
  have h3 := lib_hadamard h1 h2
  have hm : 0 + 1 + (2 * L.period - 2 + 1) = 2 * L.period := by omega
  have hm' : 2 * L.period - 2 + 1 + (0 + 1) = 2 * L.period := by omega
  rw [hm, hm'] at h3
  refine lib_congr ?_ ?_ h3 <;> simp [Nat.mul_mod_left]

/-- The Gram test matrix is conjugate symmetric. -/
theorem gramEntry_swap (L : OrdLift P) (X : Matrix (Fin L.order) (Fin L.order) ℝ) (k : ℕ)
    (u v : Fin L.order) : gramEntry L X k v u = star (gramEntry L X k u v) := by
  unfold gramEntry
  rw [star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- A root of unity of order dividing `D` has `z^{2D-1} = conj z`. -/
theorem pow_two_period_pred {z : ℂ} {D : ℕ} (hD : 0 < D) (hz : z ^ D = 1) :
    z ^ (2 * D - 2 + 1) = star z := by
  have h2 : z ^ (2 * D) = 1 := by rw [mul_comm, pow_mul, hz, one_pow]
  rw [star_eq_pow_pred_of_torsion (by omega) h2]
  congr 1; omega

/-- The class value of the Gram gadget. -/
theorem gramGadget_image {T : Matrix (Fin q) (Fin q) P.field.K} (hT : T ∈ Lib P L 0 0) {c : ℂ}
    {X : Matrix (Fin L.order) (Fin L.order) ℝ}
    (hTX : (res P L T).map P.field.complexEmbedding = c • X.map Complex.ofRealHom) (n : ℕ)
    (i j : Fin L.order) :
    P.field.complexEmbedding (res P L (gramGadget P L T n) i j) =
      ((L.rowSize : ℂ) ^ 2 * c ^ (4 * (n + 1)) * L.scale ^ (4 * L.period)) *
        (gramSquare L X (n + 1) i j : ℂ) := by
  have hD := L.period_pos
  set m := 2 * L.period - 2
  have hm : m + 1 + 1 = 2 * L.period := by omega
  set emb := P.field.complexEmbedding
  have hT' : ∀ x z, emb (T x z) = c * X (L.rowClass x) (L.rowClass z) := by
    intro x z
    rw [eq_res_of_even hT.2.1 hT.2.2 x z]
    have := congrFun (congrFun hTX (L.rowClass x)) (L.rowClass z)
    simpa using this
  have hph : ∀ x : Fin q, L.rowPhase x * L.rowPhase x ^ (m + 1) = 1 := by
    intro x
    rw [← pow_succ', hm, mul_comm, pow_mul, phase_pow_period, one_pow]
  have hcore : ∀ a b, L.core a b ^ (m + 1) = star (L.core a b) :=
    fun a b => pow_two_period_pred hD (OrdinaryLift.core_torsion' (M := edge P) L a b)
  have hsc : L.scale * L.scale ^ (m + 1) = L.scale ^ (2 * L.period) := by
    rw [← pow_succ', hm]
  have he : ∀ x z, emb (P.interaction.table x z) =
      L.scale * L.rowPhase x * L.rowPhase z * L.core (L.rowClass x) (L.rowClass z) :=
    fun x z => edge_entry P L x z
  have hZ : ∀ x z, emb (powEdge P T n 0 x z) = (c * (X (L.rowClass x) (L.rowClass z) : ℂ)) ^ (n + 1) *
      (L.scale * L.rowPhase x * L.rowPhase z * L.core (L.rowClass x) (L.rowClass z)) := by
    intro x z
    simp only [powEdge, Matrix.of_apply, map_mul, map_pow, hT', he, zero_add, pow_one]
  have hW : ∀ y z, emb (powEdge P T n m y z) = (c * (X (L.rowClass y) (L.rowClass z) : ℂ)) ^ (n + 1) *
      (L.scale ^ (m + 1) * L.rowPhase y ^ (m + 1) * L.rowPhase z ^ (m + 1) *
        star (L.core (L.rowClass y) (L.rowClass z))) := by
    intro y z
    simp only [powEdge, Matrix.of_apply, map_mul, map_pow, hT', he, mul_pow, hcore]
  -- one term of `Z Wᵀ`
  have term : ∀ x y z, emb (powEdge P T n 0 x z * powEdge P T n m y z) =
      c ^ (2 * (n + 1)) * L.scale ^ (2 * L.period) * L.rowPhase x * L.rowPhase y ^ (m + 1) *
        ((X (L.rowClass x) (L.rowClass z) : ℂ) ^ (n + 1) * (X (L.rowClass y) (L.rowClass z) : ℂ) ^ (n + 1) *
          L.core (L.rowClass x) (L.rowClass z) * star (L.core (L.rowClass y) (L.rowClass z))) := by
    intro x y z
    rw [map_mul, hZ, hW]
    set Q := c ^ (2 * (n + 1)) * L.rowPhase x * L.rowPhase y ^ (m + 1) *
      ((X (L.rowClass x) (L.rowClass z) : ℂ) ^ (n + 1) * (X (L.rowClass y) (L.rowClass z) : ℂ) ^ (n + 1) *
        L.core (L.rowClass x) (L.rowClass z) * star (L.core (L.rowClass y) (L.rowClass z)))
    linear_combination (Q * L.scale * L.scale ^ (m + 1)) * hph z + Q * hsc
  have hsum : ∀ x y, emb ((powEdge P T n 0 * (powEdge P T n m)ᵀ) x y) =
      c ^ (2 * (n + 1)) * L.scale ^ (2 * L.period) * L.rowPhase x * L.rowPhase y ^ (m + 1) *
        ((L.rowSize : ℂ) * gramEntry L X (n + 1) (L.rowClass x) (L.rowClass y)) := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, term]
    rw [← Finset.mul_sum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have := L.toPeriodicLift.sum_rowClass (fun w => (X (L.rowClass x) w : ℂ) ^ (n + 1) *
      (X (L.rowClass y) w : ℂ) ^ (n + 1) * L.core (L.rowClass x) w * star (L.core (L.rowClass y) w))
    rw [this, nsmul_eq_mul]
    rfl
  have hsum' : ∀ x y, emb ((powEdge P T n m * (powEdge P T n 0)ᵀ) x y) =
      emb ((powEdge P T n 0 * (powEdge P T n m)ᵀ) y x) := by
    intro x y
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact congrArg emb (Finset.sum_congr rfl fun z _ => mul_comm _ _)
  change emb ((powEdge P T n 0 * (powEdge P T n m)ᵀ) (classRep P L i) (classRep P L j) *
    (powEdge P T n m * (powEdge P T n 0)ᵀ) (classRep P L i) (classRep P L j)) = _
  rw [map_mul, hsum', hsum, hsum, classRep_spec, classRep_spec, gramEntry_swap L X (n + 1) i j]
  have hn := Complex.mul_conj (gramEntry L X (n + 1) i j)
  simp only [gramSquare]
  rw [← hn]
  have hpi := hph (classRep P L i)
  have hpj := hph (classRep P L j)
  set S := gramEntry L X (n + 1) i j
  set Q := c ^ (2 * (n + 1)) * L.scale ^ (2 * L.period)
  have hQ : ((L.rowSize : ℂ) ^ 2 * c ^ (4 * (n + 1)) * L.scale ^ (4 * L.period)) =
      (L.rowSize : ℂ) ^ 2 * Q * Q := by simp only [Q]; ring
  rw [hQ, Complex.star_def]
  linear_combination ((L.rowSize : ℂ) ^ 2 * Q * Q * S * (starRingEnd ℂ) S) *
    (L.rowPhase (classRep P L j) * L.rowPhase (classRep P L j) ^ (m + 1)) * hpi +
    ((L.rowSize : ℂ) ^ 2 * Q * Q * S * (starRingEnd ℂ) S) * hpj


end SymPlGH.Hardness.Ordinary.Chart
