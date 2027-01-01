module

public import SymPlGH.Even.Direct.CableVacuum
public import SymPlGH.Even.Direct.TransportOwnSquare

/-!
# The letter transport carries the vacuum to the vacuum

Lemma 14.13 (`β(x ⊗ ω_M) = ω_N ⊗ x`), Lemma 14.13. Let `h` be the blocks of a magic passage of `q`
colours through a letter of dimension `d`, and `Mc`,
`Nc` orthonormal coordinates of two currents of `End(A)` whose rows have constant sums `rM a`, `rN n`, with
`Σ_a |rM a|² = Σ_n |rN n|²`. If the cable maps `y ⊗ M` into `N ⊗ y` (the forward range fact of Lemma 14.13), the
letter transport `β` (the `Nc`-coordinates of the cable of `e_b ⊗ Mc a`) carries the conjugate row sums of `M` to
those of `N`: `Σ_a β(n, j; b, a) conj(rM a) = [j = b] conj(rN n)` (`letterTransport_vacuum`). The proof reads the
blocks and the coordinates in `ℂ` by an injective star-embedding and applies `CableVacuum.cable_vacuum` to the
normalised vector `σ Σ_a conj(rM a) Mc a`, `σ = (Σ_a |rM a|²)^(-1/2)`.

* `letterTransport_vacuum`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

namespace TransportLabel

open scoped BigOperators ComplexConjugate Matrix

variable {K : Type} [Field K] [StarRing K] (φ : K →+* ℂ) (inj : Function.Injective φ)
  (starφ : ∀ z, φ (star z) = star (φ z))

include inj starφ in
/-- **The letter transport carries the vacuum to the vacuum** (Section 14). -/
theorem letterTransport_vacuum {q d m m' : ℕ} (h : ℕ → ℕ → ℕ → ℕ → K) (Mc Nc : ℕ → ℕ → ℕ → K)
    (selfAdj : ∀ j i a b, j < q → i < q → a < d → b < d → star (h j i a b) = h j i b a)
    (colOrth : ∀ j k i a b, j < q → k < q → i < q → a < d → b < d →
      ∑ c : Fin d, h j i a c.val * h k i c.val b = if j = k then h j i a b else 0)
    (colSum : ∀ i a b, i < q → a < d → b < d → ∑ j : Fin q, h j.val i a b = if a = b then 1 else 0)
    (rowSum : ∀ j a b, j < q → a < d → b < d → ∑ i : Fin q, h j i.val a b = if a = b then 1 else 0)
    (orthM : ∀ a a', a < m → a' < m → ∑ u : Fin q, ∑ v : Fin q, star (Mc a u.val v.val) * Mc a' u.val v.val =
      if a = a' then 1 else 0)
    (orthN : ∀ n n', n < m' → n' < m' → ∑ u : Fin q, ∑ v : Fin q, star (Nc n u.val v.val) * Nc n' u.val v.val =
      if n = n' then 1 else 0)
    (rM rN : ℕ → K)
    (rowsM : ∀ a u, a < m → u < q → ∑ v : Fin q, Mc a u v.val = rM a)
    (rowsN : ∀ n u, n < m' → u < q → ∑ v : Fin q, Nc n u v.val = rN n)
    (same : ∑ a : Fin m, star (rM a.val) * rM a.val = ∑ n : Fin m', star (rN n.val) * rN n.val)
    (rangeFwd : ∀ b a u v j, b < d → a < m → u < q → v < q → j < d →
      ∑ n : Fin m', Nc n.val u v * letterTransport q d h Mc Nc n.val j b a = letterCable q d h b (Mc a) u v j)
    (n j b : ℕ) (hn : n < m') (hj : j < d) (hb : b < d) :
    ∑ a : Fin m, letterTransport q d h Mc Nc n j b a.val * star (rM a.val) =
      (if j = b then 1 else 0) * star (rN n) := by
  -- the blocks, coordinates and row sums in `ℂ`
  set h' : Fin q → Fin q → Matrix (Fin d) (Fin d) ℂ := fun x z => Matrix.of fun i k => φ (h z.val x.val i.val k.val) with hh'
  have mg : CableVacuum.Magic h' := by
    refine ⟨fun x z => ?_, fun x z z' => ?_, fun x => ?_, fun z => ?_⟩
    · ext i k
      simp only [hh', Matrix.conjTranspose_apply, Matrix.of_apply, ← starφ, selfAdj z.val x.val k.val i.val z.isLt x.isLt k.isLt i.isLt]
    · ext i k
      simp only [hh', Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum]
      rw [colOrth z.val z'.val x.val i.val k.val z.isLt z'.isLt x.isLt i.isLt k.isLt]
      by_cases e : z = z'
      · simp [e]
      · have : ¬ z.val = z'.val := fun e' => e (Fin.ext e')
        simp [e, this]
    · ext i k
      simp only [hh', Matrix.sum_apply, Matrix.of_apply, ← map_sum, Matrix.one_apply]
      rw [colSum x.val i.val k.val x.isLt i.isLt k.isLt]
      by_cases e : i = k
      · simp [e]
      · have : ¬ i.val = k.val := fun e' => e (Fin.ext e')
        simp [e, this]
    · ext i k
      simp only [hh', Matrix.sum_apply, Matrix.of_apply, ← map_sum, Matrix.one_apply]
      rw [rowSum z.val i.val k.val z.isLt i.isLt k.isLt]
      by_cases e : i = k
      · simp [e]
      · have : ¬ i.val = k.val := fun e' => e (Fin.ext e')
        simp [e, this]
  set Nc' : Fin m' → Fin q × Fin q → ℂ := fun n p => φ (Nc n.val p.1.val p.2.val) with hNc'
  set Mc' : Fin m → Fin q × Fin q → ℂ := fun a p => φ (Mc a.val p.1.val p.2.val) with hMc'
  have cableRead : ∀ (a : Fin m) (bf : Fin d) (u v : Fin q) (jf : Fin d),
      (CableVacuum.cableMatrix h' bf *ᵥ Mc' a) (u, v, jf) =
        φ (letterCable q d h bf.val (Mc a.val) u.val v.val jf.val) := by
    intro a bf u v jf
    simp only [Matrix.mulVec, dotProduct, CableVacuum.cableMatrix, Fintype.sum_prod_type, letterCable, map_sum,
      map_mul, Matrix.mul_apply, Matrix.of_apply, hh', hMc', Finset.sum_mul]
  have orth' : ∀ n n', star (Nc' n) ⬝ᵥ Nc' n' = if n = n' then 1 else 0 := by
    intro n n'
    have e := congrArg φ (orthN n.val n'.val n.isLt n'.isLt)
    simp only [map_sum, map_mul, starφ] at e
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, hNc', e]
    by_cases hnn : n = n'
    · simp [hnn]
    · have : ¬ n.val = n'.val := fun e' => hnn (Fin.ext e')
      simp [hnn, this]
  have sq : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  set ρr : ℝ := ∑ a : Fin m, Complex.normSq (φ (rM a.val)) with hρr
  set ρ : ℂ := (ρr : ℂ) with hρ
  have hρsum : ρ = ∑ a : Fin m, star (φ (rM a.val)) * φ (rM a.val) := by
    simp only [sq, hρ, hρr, Complex.ofReal_sum]
  have ρN : ρ = ∑ n : Fin m', star (φ (rN n.val)) * φ (rN n.val) := by
    have e := congrArg φ same
    simp only [map_sum, map_mul, starφ] at e
    rw [hρsum]
    exact e
  have ρnn : 0 ≤ ρr := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  by_cases hz : ρr = 0
  · -- every row sum vanishes
    have zM : ∀ a : Fin m, rM a.val = 0 := by
      intro a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg _)).mp hz a (Finset.mem_univ _)
      exact inj (by rw [Complex.normSq_eq_zero.mp this, map_zero])
    have zN : rN n = 0 := by
      have hs' : ((∑ n : Fin m', Complex.normSq (φ (rN n.val)) : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum]
        simp only [← sq]
        rw [← ρN, hρ, hz, Complex.ofReal_zero]
      have hs : ∑ n : Fin m', Complex.normSq (φ (rN n.val)) = 0 := by exact_mod_cast hs'
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg _)).mp hs ⟨n, hn⟩
        (Finset.mem_univ _)
      exact inj (by rw [Complex.normSq_eq_zero.mp this, map_zero])
    simp [zM, zN]
  -- the normalised vacuum of `M`
  have ρpos : 0 < ρr := lt_of_le_of_ne ρnn (Ne.symm hz)
  set σ : ℂ := (((Real.sqrt ρr)⁻¹ : ℝ) : ℂ) with hσ
  have sqrtpos : 0 < Real.sqrt ρr := Real.sqrt_pos.mpr ρpos
  have σReal : star σ = σ := by simp [hσ]
  have σLive : σ ≠ 0 := by
    simp only [hσ, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
    exact sqrtpos.ne'
  have σsq : σ * σ * ρ = 1 := by
    rw [hρ, hσ, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt ρnn,
      inv_mul_cancel₀ ρpos.ne', Complex.ofReal_one]
  set ω : Fin q × Fin q → ℂ := fun p => σ * ∑ a : Fin m, star (φ (rM a.val)) * Mc' a p with hω
  have orthM' : ∀ a a' : Fin m, ∑ p : Fin q × Fin q, star (Mc' a p) * Mc' a' p = if a = a' then 1 else 0 := by
    intro a a'
    have e := congrArg φ (orthM a.val a'.val a.isLt a'.isLt)
    simp only [map_sum, map_mul, starφ] at e
    simp only [Fintype.sum_prod_type, hMc', e]
    by_cases ha : a = a'
    · simp [ha]
    · have : ¬ a.val = a'.val := fun e' => ha (Fin.ext e')
      simp [ha, this]
  have normω : star ω ⬝ᵥ ω = 1 := by
    have e : star ω ⬝ᵥ ω = σ * σ * ∑ a : Fin m, ∑ a' : Fin m, φ (rM a'.val) * star (φ (rM a.val)) *
        ∑ p : Fin q × Fin q, star (Mc' a' p) * Mc' a p := by
      simp only [dotProduct, Pi.star_apply, hω, star_mul', star_sum, star_star, σReal, Finset.mul_sum,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun p _ => by ring
    rw [e]
    simp only [orthM', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [← σsq, hρsum]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have rowsω : ∀ a' : Fin q, ∑ b'' : Fin q, ω (a', b'') = σ⁻¹ := by
    intro a'
    have e : ∀ a : Fin m, ∑ b'' : Fin q, Mc' a (a', b'') = φ (rM a.val) := by
      intro a
      simp only [hMc', ← map_sum]
      rw [rowsM a.val a'.val a.isLt a'.isLt]
    calc
      _ = σ * ∑ a : Fin m, star (φ (rM a.val)) * ∑ b'' : Fin q, Mc' a (a', b'') := by
        simp only [hω]
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
      _ = σ * ρ := by simp only [e, hρsum]
      _ = σ⁻¹ := by
        rw [← mul_eq_one_iff_eq_inv₀ σLive, show σ * ρ * σ = σ * σ * ρ by ring]
        exact σsq
  set rN' : Fin m' → ℂ := fun n => φ (rN n.val) with hrN'
  have rowsN' : ∀ n a', ∑ b'' : Fin q, Nc' n (a', b'') = rN' n := by
    intro n a'
    simp only [hNc', hrN', ← map_sum]
    rw [rowsN n.val a'.val n.isLt a'.isLt]
  set wN : Fin m' → ℂ := fun n => σ * star (rN' n) with hwN
  have normN : ∑ n, star (wN n) * wN n = 1 := by
    simp only [hwN, star_mul', star_star, σReal]
    calc
      _ = σ * σ * ∑ n : Fin m', star (rN' n) * rN' n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
      _ = 1 := by rw [hrN', ← ρN, σsq]
  -- the range fact for `ω`
  have range : ∀ (bf : Fin d) u v (jf : Fin d), (CableVacuum.cableMatrix h' bf *ᵥ ω) (u, v, jf) =
      ∑ n, Nc' n (u, v) * ∑ p, star (Nc' n p) * (CableVacuum.cableMatrix h' bf *ᵥ ω) (p.1, p.2, jf) := by
    intro bf u v jf
    have lin : ∀ r : Fin q × Fin q × Fin d, (CableVacuum.cableMatrix h' bf *ᵥ ω) r =
        σ * ∑ a : Fin m, star (φ (rM a.val)) * (CableVacuum.cableMatrix h' bf *ᵥ Mc' a) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hω, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring
    have one : ∀ a : Fin m, (CableVacuum.cableMatrix h' bf *ᵥ Mc' a) (u, v, jf) =
        ∑ n, Nc' n (u, v) * ∑ p, star (Nc' n p) * (CableVacuum.cableMatrix h' bf *ᵥ Mc' a) (p.1, p.2, jf) := by
      intro a
      have e := congrArg φ (rangeFwd bf.val a.val u.val v.val jf.val bf.isLt a.isLt u.isLt v.isLt jf.isLt)
      rw [cableRead, ← e]
      simp only [map_sum, map_mul, letterTransport, starφ, hNc', Fintype.sum_prod_type, cableRead]
    simp only [lin, one, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun a _ => by ring
  have key := CableVacuum.cable_vacuum mg ⟨b, hb⟩ Nc' orth' rN' rowsN' σ σReal σLive wN (fun _ => rfl) normN ω
    normω rowsω (range ⟨b, hb⟩) ⟨n, hn⟩ ⟨j, hj⟩
  -- read back: `σ φ(Σ_a β conj(rM a)) = [j = b] σ φ(conj(rN n))`
  have lhs : ∑ p, star (Nc' ⟨n, hn⟩ p) * (CableVacuum.cableMatrix h' ⟨b, hb⟩ *ᵥ ω) (p.1, p.2, ⟨j, hj⟩) =
      σ * φ (∑ a : Fin m, letterTransport q d h Mc Nc n j b a.val * star (rM a.val)) := by
    have lin : ∀ r : Fin q × Fin q × Fin d, (CableVacuum.cableMatrix h' ⟨b, hb⟩ *ᵥ ω) r =
        σ * ∑ a : Fin m, star (φ (rM a.val)) * (CableVacuum.cableMatrix h' ⟨b, hb⟩ *ᵥ Mc' a) r := by
      intro r
      simp only [Matrix.mulVec, dotProduct, hω, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun p _ => by ring
    simp only [lin, map_sum, map_mul, starφ, letterTransport, Fintype.sum_prod_type, cableRead, hNc',
      Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun u _ => Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  rw [lhs] at key
  apply inj
  have e2 : φ ((if j = b then 1 else 0) * star (rN n)) = if (⟨j, hj⟩ : Fin d) = ⟨b, hb⟩ then star (rN' ⟨n, hn⟩) else 0 := by
    by_cases e : j = b
    · simp [e, starφ, hrN']
    · have : ¬ (⟨j, hj⟩ : Fin d) = ⟨b, hb⟩ := fun e' => e (congrArg Fin.val e')
      simp [e, this]
  rw [e2]
  have key' : σ * φ (∑ a : Fin m, letterTransport q d h Mc Nc n j b a.val * star (rM a.val)) =
      σ * (if (⟨j, hj⟩ : Fin d) = ⟨b, hb⟩ then star (rN' ⟨n, hn⟩) else 0) := by
    rw [key]
    split_ifs <;> simp [hwN]
  exact mul_left_cancel₀ σLive key'

end TransportLabel

end SymPlGH.Record.Direct
