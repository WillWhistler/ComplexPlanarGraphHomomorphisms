module

public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Commutator
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.Algebraic
public import SymPlGH.Evaluation.Odd.Selection.PairNormalization
public import SymPlGH.Util.SharedFacts

/-!
# Commuting basis elements rescaled to a representation

See Section 15.

On a subgroup `C` of pairwise commuting indices, a common eigenvector `v` of the `u_c`
(`Selection.exists_common_eigenvector`) with eigenvalues `ν_c` rescales them to a
representation: `X_c = ν_c⁻¹ u_c` satisfies `X_c X_{c'} = X_{c+c'}` (compare the two sides on
`v`). The eigenvalues have modulus one and are algebraic, since `X_c^{|D|} = 1` makes `ν_c^{|D|}`
an entry of `u_c^{|D|}` (`exists_rep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ShiftClock

open Matrix

variable {r : Type} [Fintype r] [DecidableEq r] {par : r → ZMod 2}
  {D : Type} [AddCommGroup D] [Fintype D] [DecidableEq D]
  {u : D → Matrix r r ℂ} {deg : D → ZMod 2}

/-- A nonzero vector may be cancelled from an equation between scalar multiples of it. -/
theorem vec_smul_cancel {c c' : ℂ} {v : r → ℂ} (hv : v ≠ 0) (h : c • v = c' • v) : c = c' := by
  have : (c - c') • v = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp this with h1 | h1
  · exact sub_eq_zero.mp h1
  · exact absurd h1 hv

/-- The inner product of `A v` and `A w` is the inner product of `v` and `Aᴴ A w`. -/
theorem star_mulVec_dot (A : Matrix r r ℂ) (v w : r → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (A *ᵥ w) = star v ⬝ᵥ ((Aᴴ * A) *ᵥ w) := by
  simp only [star_mulVec, dotProduct_mulVec, vecMul_vecMul]

/-- A nonzero vector has nonzero squared norm. -/
alias star_dot_self_ne_zero := SymPlGH.Shared.star_dotProduct_self_ne_zero

variable (hb : Structure.IsProjectiveBasis par u deg)
include hb

/-- **A commuting subgroup of basis elements rescales to a representation with algebraic
scalars of modulus one, fixing a common vector.** -/
theorem exists_rep [Nonempty r] (C : AddSubgroup D)
    (hC : ∀ c ∈ C, ∀ c' ∈ C, u c * u c' = u c' * u c) :
    ∃ (ν : D → ℂ) (v : r → ℂ), v ≠ 0 ∧
      (∀ c ∈ C, u c *ᵥ v = ν c • v ∧ star (ν c) * ν c = 1 ∧ ν c ∈ algNum) ∧
      (∀ c ∈ C, ∀ c' ∈ C,
        ((ν c)⁻¹ • u c) * ((ν c')⁻¹ • u c') = (ν (c + c'))⁻¹ • u (c + c')) := by
  classical
  obtain ⟨v, hv0, χ, hχ⟩ := Selection.exists_common_eigenvector (H := C) (fun c => u c)
    (fun c c' => hC c c.2 c' c'.2)
  let ν : D → ℂ := fun c => if h : c ∈ C then χ ⟨c, h⟩ else 1
  have eig : ∀ c ∈ C, u c *ᵥ v = ν c • v := by
    intro c hc
    have := hχ ⟨c, hc⟩
    simp only [ν, hc, ↓reduceDIte]
    exact this
  have norm1 : ∀ c ∈ C, star (ν c) * ν c = 1 := by
    intro c hc
    have e := star_mulVec_dot (u c) v v
    rw [hb.unitary, Matrix.one_mulVec, eig c hc, star_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc] at e
    have := star_dot_self_ne_zero hv0
    calc star (ν c) * ν c = star (ν c) * ν c * (star v ⬝ᵥ v) / (star v ⬝ᵥ v) := by
          field_simp
      _ = 1 := by rw [e, div_self this]
  have ν0 : ∀ c ∈ C, ν c ≠ 0 := by
    intro c hc h0
    have := norm1 c hc
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have law : ∀ c ∈ C, ∀ c' ∈ C,
      ((ν c)⁻¹ • u c) * ((ν c')⁻¹ • u c') = (ν (c + c'))⁻¹ • u (c + c') := by
    intro c hc c' hc'
    obtain ⟨k, hk⟩ := hb.law c c'
    have k0 := law_ne_zero hb hk
    have onv : (ν c * ν c') • v = (k * ν (c + c')) • v := by
      have e1 : (u c * u c') *ᵥ v = (ν c * ν c') • v := by
        rw [← mulVec_mulVec, eig c' hc', mulVec_smul, eig c hc, smul_smul, mul_comm]
      have e2 : (u c * u c') *ᵥ v = (k * ν (c + c')) • v := by
        rw [hk, smul_mulVec, eig _ (C.add_mem hc hc'), smul_smul]
      rw [← e1, e2]
    have eq := vec_smul_cancel hv0 onv
    rw [smul_mul_smul_comm, hk, smul_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    have n1 := ν0 c hc
    have n2 := ν0 c' hc'
    have n3 : ν (c + c') ≠ 0 := ν0 _ (C.add_mem hc hc')
    field_simp
    exact eq.symm
  refine ⟨ν, v, hv0, fun c hc => ⟨eig c hc, norm1 c hc, ?_⟩, law⟩
  -- algebraicity: `X_c^{|D|} = 1`
  have pw : ∀ k : ℕ, ((ν c)⁻¹ • u c) ^ k = (ν (k • c))⁻¹ • u (k • c) := by
    intro k
    induction k with
    | zero =>
      have : ν 0 = 1 := by
        have e := eig 0 C.zero_mem
        rw [hb.unit, Matrix.one_mulVec] at e
        exact vec_smul_cancel hv0 (by rw [one_smul]; exact e.symm)
      rw [pow_zero, zero_smul, this, hb.unit, inv_one, one_smul]
    | succ k ih =>
      rw [pow_succ, ih, law _ (C.nsmul_mem hc k) _ hc, succ_nsmul]
  set N := Fintype.card D
  have Npos : 0 < N := Fintype.card_pos
  have e := pw N
  rw [card_nsmul_eq_zero] at e
  have one : (ν (0 : D))⁻¹ • u 0 = 1 := by
    rw [← pow_zero ((ν c)⁻¹ • u c), pw 0, zero_smul]
  rw [one, smul_pow] at e
  -- `u_c^N = ν_c^N • 1`
  have uN : (u c) ^ N = (ν c) ^ N • (1 : Matrix r r ℂ) := by
    have h' : (ν c) ^ N • ((ν c)⁻¹ ^ N • (u c) ^ N) = (ν c) ^ N • (1 : Matrix r r ℂ) := by rw [e]
    rw [smul_smul, ← mul_pow, mul_inv_cancel₀ (ν0 c hc), one_pow, one_smul] at h'
    exact h'
  obtain ⟨i⟩ := ‹Nonempty r›
  have alg := (algMat_of_isAlgebraic (hb.algebraic c)).pow N i i
  rw [uN, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at alg
  exact mem_algNum_of_pow Npos alg

end ShiftClock

end SymPlGH.Evaluation.Odd.Overlap
