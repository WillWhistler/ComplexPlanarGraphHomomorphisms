module

public import SymPlGH.Structure.Frame.Theorem
public import SymPlGH.Problem.Ordered.OrderedPortWalshPairing
public import SymPlGH.Problem.Tied.TiedTwoWeightFourier
public import SymPlGH.Hardness.Ordinary.BlockRestriction

/-!
# The frame on a restricted code palette

Lemma 31.7, with Section 21.
On a binary palette on the cube `Fin d → Bool` with access to a nonhard
public host (for a restricted code palette this access is Lemma 31.6,
`paletteAccess_block`), whose binary closure contains a strict Ising
point `∏ j r_j^{x_j ⊕ y_j}`, `0 < r_j < 1`:

* (i) every binary of nonzero trace in the closure is
  `c ∏_j w(G(j), [x_j = y_j])`, a tensor product of factors in
  `span{I, J}` identical within each tie group `G`;
* (ii) with conjugate mirrors: a binary `u ū^T` of the closure with
  `u ≠ 0` has `u` a multiple of a character (Walsh diagonalization of
  a rank-one matrix);
* (ii) a binary `u u^T` of the closure with `u` real, nonnegative and
  nonzero has `u` constant.

The binaries `u u^T` and `u ū^T` are two disjoint copies of a unary
(and of its conjugate mirror) joined as one binary, as in the text.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.MixedTriangles SymPlGH.TwoSorted
open SymPlGH.IsingProbes
open PlanarHom.Boolean (Cube tensor)
open SymPlGH SymPlGH.Core
open scoped ComplexConjugate Classical Matrix BigOperators

variable {d : ℕ}

/-- The Walsh transform of a function on the cube. -/
def cubeWalshCoeff (U : Cube d → ℂ) (a : Cube d) : ℂ := ∑ x, booleanCharacter a x * U x

/-- Walsh inversion: summing characters against the Walsh coefficients of `U` gives `2 ^ d U`. -/
theorem cubeWalshCoeff_inversion (U : Cube d → ℂ) (x : Cube d) :
    ∑ a, booleanCharacter a x * cubeWalshCoeff U a = (2 : ℂ) ^ d * U x := by
  unfold cubeWalshCoeff
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have step (y : Cube d) : (∑ a, booleanCharacter a x * (booleanCharacter a y * U y)) =
      (if x = y then (2 : ℂ) ^ d else 0) * U y := by
    rw [← sum_booleanCharacter_comp x y, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [booleanCharacter_symm a x]
    ring
  simp_rw [step]
  simp

/-- The binary Fourier transform of the rank-one matrix `U ⊗ conj U` is the product of the Walsh
    coefficients, divided by `2 ^ d`. -/
theorem binaryFourier_rankOne (U : Cube d → ℂ) (a b : Cube d) :
    binaryFourier (Matrix.of fun x y => U x * conj (U y)) a b =
      ((2 : ℂ) ^ d)⁻¹ * (cubeWalshCoeff U a * conj (cubeWalshCoeff U b)) := by
  rw [binaryFourier_apply, Fintype.sum_prod_type]
  congr 1
  unfold cubeWalshCoeff
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [map_mul, booleanCharacter_map]
  simp only [Matrix.of_apply]
  ring

/-- A rank-one binary `U Ū^T` whose Walsh transform is diagonal has `U`
a multiple of one character. -/
theorem eq_smul_character_of_rankOne (U : Cube d → ℂ) (hU : U ≠ 0)
    (diag : ∀ a b, a ≠ b → binaryFourier (Matrix.of fun x y => U x * conj (U y)) a b = 0) :
    ∃ (a : Cube d) (c : ℂ), ∀ x, U x = c * booleanCharacter a x := by
  have q0 : ((2 : ℂ) ^ d) ≠ 0 := pow_ne_zero _ two_ne_zero
  obtain ⟨a, ha⟩ : ∃ a, cubeWalshCoeff U a ≠ 0 := by
    by_contra none
    push Not at none
    apply hU
    funext x
    have h := cubeWalshCoeff_inversion U x
    simp only [none, mul_zero, Finset.sum_const_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left q0
  have others (b : Cube d) (hb : b ≠ a) : cubeWalshCoeff U b = 0 := by
    have h := diag a b (Ne.symm hb)
    rw [binaryFourier_rankOne] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (inv_ne_zero q0)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h ha
      · simpa using h
  refine ⟨a, ((2 : ℂ) ^ d)⁻¹ * cubeWalshCoeff U a, fun x => ?_⟩
  have h := cubeWalshCoeff_inversion U x
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [others b hb, mul_zero])
    (fun h => absurd (Finset.mem_univ a) h)] at h
  have hx : U x = ((2 : ℂ) ^ d)⁻¹ * (booleanCharacter a x * cubeWalshCoeff U a) := by
    rw [h, ← mul_assoc, inv_mul_cancel₀ q0, one_mul]
  rw [hx]
  ring

/-- A real nonnegative nonzero multiple of a character is constant. -/
theorem const_of_nonneg_character (U : Cube d → ℝ) (hU : U ≠ 0) (nonneg : ∀ x, 0 ≤ U x)
    (a : Cube d) (c : ℂ) (form : ∀ x, (U x : ℂ) = c * booleanCharacter a x) :
    ∀ x y, U x = U y := by
  by_cases trivialMask : ∀ i, a i = false
  · intro x y
    have one (z : Cube d) : booleanCharacter (K := ℂ) a z = 1 := by
      unfold booleanCharacter
      exact Finset.prod_eq_one fun i _ => by simp [trivialMask i]
    have hx := form x
    have hy := form y
    rw [one x] at hx
    rw [one y] at hy
    exact_mod_cast hx.trans hy.symm
  · exfalso
    push Not at trivialMask
    obtain ⟨i, hi⟩ := trivialMask
    have hi' : a i = true := by simpa using hi
    let zero : Cube d := fun _ => false
    let flip : Cube d := fun j => decide (j = i)
    have atZero : booleanCharacter (K := ℂ) a zero = 1 := by
      unfold booleanCharacter
      exact Finset.prod_eq_one fun j _ => by simp [zero]
    have atFlip : booleanCharacter (K := ℂ) a flip = -1 := by
      unfold booleanCharacter
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [flip, hj]) (by simp)]
      simp [flip, hi']
    have e0 := form zero
    have e1 := form flip
    rw [atZero, mul_one] at e0
    rw [atFlip, mul_neg_one, ← e0] at e1
    have sum0 : U flip + U zero = 0 := by
      have : ((U flip + U zero : ℝ) : ℂ) = 0 := by push_cast; rw [e1]; ring
      exact_mod_cast this
    have z0 : U zero = 0 := by linarith [nonneg zero, nonneg flip]
    apply hU
    funext x
    have ex := form x
    rw [← e0] at ex
    simp only [z0, Complex.ofReal_zero, zero_mul] at ex
    exact_mod_cast ex

/-- A tied product diagonal matrix vanishes off the diagonal. -/
theorem diagonal_offDiag {G K : Type} [Field K] (group : Fin d → G) (A : CubeMatrix d K)
    (h : IsTiedProductDiagonal group A) : ∀ a b, a ≠ b → A a b = 0 := by
  obtain ⟨s, w, rfl⟩ := h
  intro a b hab
  simp [Matrix.diagonal_apply_ne _ hab]

variable {h b t : ℕ}

local instance (G : ExactFieldPresentation) : CharZero G.K := G.charZero

/-- **(Lemma 31.7)** on a binary palette on the cube with access
to a nonhard host and a strict Ising point in its binary closure. -/
theorem blockFrame_core (host : Presentation h) (F : ExactFieldPresentation)
    (M : Fin b → CubeMatrix d F.K) (charge : Fin b → ℤ) (sides : Fin t → Fin 3 → Fin b)
    (nonhard : ¬ IsTuringHard host)
    (common : ∀ l i, charge (sides l i) = charge (sides l 0))
    (access : Sorted.PaletteAccess host F M charge)
    (T : CubeMatrix d F.K)
    (member : T ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
      (Set.range (Code.cycleTable M sides)))
    (r : Fin d → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (tensor r x y : ℂ)) :
    ∃ (g : ℕ) (group : Fin d → Fin g) (frame : TiedBinaryFrame group F.K),
      Function.Surjective group ∧
      frame.matrices = mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
        (Set.range (Code.cycleTable M sides)) ∧
      (∀ Z ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
          (Set.range (Code.cycleTable M sides)), Z.trace ≠ 0 →
        IsTiedProductDiagonal group (binaryFourier Z) ∧
          ∃ (c : F.K) (w : Fin g × Bool → F.K), Z = tiedTwoWeightMatrix group c w) ∧
      (∀ Z ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
          (Set.range (Code.cycleTable M sides)), ∀ U : Cube d → ℂ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
          ∃ (a : Cube d) (c : ℂ), ∀ x, U x = c * booleanCharacter a x) ∧
      (∀ Z ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
          (Set.range (Code.cycleTable M sides)), ∀ U : Cube d → ℝ,
        (∀ x y, F.complexEmbedding (Z x y) = U x * U y) → (∀ x, 0 ≤ U x) → U ≠ 0 →
          ∀ x y, U x = U y) := by
  obtain ⟨query⟩ := access
  obtain ⟨g, group, frame, onto, same, live, -, -⟩ :=
    Structure.Frame.frame_of_strictClosurePoint host F M charge sides nonhard common query
      T member r strict read
  have local_ : ∀ Z ∈ mixedFrame {A : CubeMatrix d F.K | ∃ l, charge l = 0 ∧ M l = A}
      (Set.range (Code.cycleTable M sides)), ∀ U : Cube d → ℂ,
      (∀ x y, F.complexEmbedding (Z x y) = U x * conj (U y)) → U ≠ 0 →
        ∃ (a : Cube d) (c : ℂ), ∀ x, U x = c * booleanCharacter a x := by
    intro Z hZ U readZ hU
    have trace : Z.trace ≠ 0 := by
      intro zero
      have tr := congrArg F.complexEmbedding zero
      rw [map_zero, Matrix.trace, map_sum] at tr
      simp only [Matrix.diag, readZ, Complex.mul_conj] at tr
      have real : (∑ x, Complex.normSq (U x) : ℝ) = 0 := by exact_mod_cast tr
      apply hU
      funext x
      have each := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (U y))).mp
        real x (Finset.mem_univ x)
      simpa using each
    have diagK := diagonal_offDiag group (binaryFourier Z) (live Z hZ trace)
    apply eq_smul_character_of_rankOne U hU
    intro a b hab
    have mapZ : Z.map F.complexEmbedding = Matrix.of fun x y => U x * conj (U y) := by
      ext x y
      simp [readZ]
    rw [← mapZ, binaryFourier_map]
    simp [diagK a b hab]
  refine ⟨g, group, frame, onto, same, fun Z hZ live' =>
    ⟨live Z hZ live', exists_twoWeightMatrix_of_isTiedProductDiagonal_fourier group Z (live Z hZ live')⟩,
    local_, ?_⟩
  intro Z hZ U readZ nonneg hU
  have hUc : (fun x => (U x : ℂ)) ≠ 0 := by
    intro zero
    apply hU
    funext x
    have := congrFun zero x
    simpa using this
  obtain ⟨a, c, form⟩ := local_ Z hZ (fun x => (U x : ℂ)) (fun x y => by
    rw [readZ]; simp) hUc
  exact const_of_nonneg_character U hU nonneg a c form

end SymPlGH.Hardness.Ordinary
