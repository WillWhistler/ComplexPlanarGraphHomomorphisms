module

public import SymPlGH.Hardness.Ordinary.DiscCore
public import SymPlGH.Hardness.Ordinary.NestedInvariance
public import SymPlGH.Hardness.Ordinary.ResidualCrossGadget

/-!
# The disc core read in `ℂ`

With `hm ↦ H̄`, `hp ↦ H`, `t ↦ T`, `lx ↦ [~X]`, `le ↦ [~E]` for a symmetric
`H` and a symmetric real `T`, the legs of the disc core are the disc Gram
entries (`Channel.nestedEntry`): the walk `u – t₁ – y – t₂ – v` summed over `y`
with the spoke to `k_b` is `A_{k_b}(u, v)` (`leg₃_map`), the walk back
`v – t₃ – y' – t₄ – u` with the spoke to `k_c` is `A_{k_c}(v, u)`, and the core
is `∑_{u, v} [k₃ ~E u][u ~E k₀][k₁ ~E v][k₂ ~E v] A_{k_b}(u, v) A_{k_c}(v, u)`
(`discCore_map`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Crossed

open Matrix SymPlGH.Hardness.Ordinary.Channel SymPlGH.Hardness.Ordinary.Outer SymPlGH.Drawn
open scoped BigOperators Matrix ComplexConjugate Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The nested vector at `z, y` is `∑ x, conj (H x y · T x y) · H x z`. -/
theorem nestedVec_apply (H : Matrix ι ι ℂ) (T : Matrix ι ι ℝ) (z y : ι) :
    nestedVec H T z y = ∑ x, star (H x y * (T x y : ℂ)) * H x z := by
  simp [nestedVec, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, nestedEdge]

/-- The value of the disc core in `ℂ`. -/
def discQ (H : Matrix ι ι ℂ) (X E : Setoid ι) (T : Matrix ι ι ℝ) (k₀ kb k₁ k₂ kc k₃ : ι) : ℂ :=
  ∑ u, ∑ v, nestedEntry H X T kb u v * edgeInd E k₁ v * edgeInd E k₂ v *
    nestedEntry H X T kc v u * edgeInd E k₃ u * edgeInd E u k₀

section Read

variable {H : Matrix ι ι ℂ} (hsym : ∀ i j, H i j = H j i) (X E : Setoid ι) {T : Matrix ι ι ℝ}
  (hT : T.IsSymm)
variable {K : Type} [Field K] (ce : K →+* ℂ) {b : ℕ} (M : Fin b → Matrix ι ι K) {hm hp t lx le : Fin b}
  (rhm : ∀ u v, ce (M hm u v) = conj (H u v)) (rhp : ∀ u v, ce (M hp u v) = H u v)
  (rt : ∀ u v, ce (M t u v) = (T u v : ℂ)) (rlx : ∀ u v, ce (M lx u v) = edgeInd X u v)
  (rle : ∀ u v, ce (M le u v) = edgeInd E u v)

omit [DecidableEq ι] in
include hsym rhm rhp rt in
/-- The first leg reads as the conjugate nested vector. -/
theorem leg₁_map (u y : ι) : ce (leg₁ hm hp t M u y) = star (nestedVec H T u y) := by
  unfold leg₁
  rw [nestedVec_apply, map_sum, star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, map_mul, rhm, rhp, rt]
  simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
  rw [hsym u x]
  ring

omit [DecidableEq ι] in
include hsym hT rhm rhp rt rlx in
/-- The third leg reads as the nested entry. -/
theorem leg₃_map (u kb v : ι) : ce (leg₃ hm hp t lx M u kb v) = nestedEntry H X T kb u v := by
  unfold leg₃ leg₂ nestedEntry
  simp only [map_sum, map_mul, leg₁_map hsym ce M rhm rhp rt, rlx, rhm, rhp, rt, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold edgeInd
  split_ifs with h
  · rw [nestedVec_apply H T v y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : T y x = T x y := hT.apply x y
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [hsym y x, hx]
    ring
  · simp

/-- Reordering four sums. -/
theorem sum_perm4 {α : Type} [Fintype α] (S : α → α → α → α → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, S a b c d = ∑ d, ∑ b, ∑ c, ∑ a, S a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, S a b c d = ∑ b, ∑ a, ∑ c, ∑ d, S a b c d := Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ a, ∑ d, S a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ c, ∑ d, ∑ a, S a b c d :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ b, ∑ d, ∑ c, ∑ a, S a b c d := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ d, ∑ b, ∑ c, ∑ a, S a b c d := Finset.sum_comm

omit [DecidableEq ι] in
include hsym hT rhm rhp rt rlx rle in
/-- The cycle reads as the sum of nested entries against the E-indicators. -/
theorem cycle_map (u kb k₁ k₂ kc : ι) :
    ce (cycle hm hp t lx le M u kb k₁ k₂ kc) =
      ∑ v, nestedEntry H X T kb u v * edgeInd E k₁ v * edgeInd E k₂ v * nestedEntry H X T kc v u := by
  unfold cycle leg₆ leg₅ leg₄
  simp only [map_sum, map_mul, leg₃_map hsym X hT ce M rhm rhp rt rlx, rlx, rle, rhm, rhp, rt,
    Finset.sum_mul]
  refine (sum_perm4 _).trans ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold nestedEntry
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y' _ => ?_
  unfold edgeInd
  by_cases h : X kc y'
  · simp only [h, ↓reduceIte]
    rw [nestedVec_apply H T v y', nestedVec_apply H T u y', star_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₃ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₄ _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]
    rw [hsym v x₃, hsym y' x₄, hT.apply x₄ y']
    ring
  · simp [h]

omit [DecidableEq ι] in
include hsym hT rhm rhp rt rlx rle in
/-- **The disc core read in `ℂ`.** -/
theorem discCore_map (x : Fin 6 → ι) :
    ce ((discCore hm hp t lx le).value M x) = discQ H X E T (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
  rw [discCore_value, map_sum]
  unfold discQ
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_mul, map_mul, cycle_map hsym X E hT ce M rhm rhp rt rlx rle, rle, rle, Finset.sum_mul,
    Finset.sum_mul]

end Read

end SymPlGH.Hardness.Ordinary.Crossed
