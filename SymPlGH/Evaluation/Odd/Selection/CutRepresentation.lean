module

public import SymPlGH.Evaluation.Odd.Selection.ComparisonCharacters
public import SymPlGH.Evaluation.Odd.Selection.ComparisonRanges

@[expose] public section

attribute [local simp] Function.swap

/-!
# The matching cut read on a wire through a representation with standard traces (Section 38)

Lemma 15.17 (the positive bends of the opened carriers are standard for the canonical module traces; the action
of a point of the opened `J` on the pair `S^v ⊗ S` is the orthogonal projection of `Y_(ij)` onto
`S_i^v ⊗_(L_i) {}_φ S_j`).

A representation of the algebra `C` of a matching cut on a wire `ℂ^κ` (`CutRepresentation`): a linear map `ρ`,
unital, multiplicative and star preserving on the grades, whose trace is a positive multiple of the trace of `C`,
`Tr ρ(x) = κ Tr x` (the standard module traces). It is faithful on every grade (`CutRepresentation.eq_zero_of`).

* `pairRepr ρ`: the action of the pair `C ⊗ C` on `S^v ⊗ S` carried to the wire pair, `xᵀ ⊗ y ↦ ρ(x)ᵀ ⊗ ρ(y)`
  (`pairRepr_kron`).
* `MatchingCutAlgebra.transport`: the grades `ρ(C_g)` are a matching-cut algebra on the wire, with Gram scalar
  `s⁻¹ / κ` and the frames `κ^(-1/2) ρ(b)`; a central element in the vacuum is a scalar on the wire when it is so
  on the cut (`transport_factor`).
* `CentralBlocks.transport`, `LoopSystem.transport`, `LoopSystem.Points.transport`: the block units `ρ(p_a)`, the
  loops `ρ(L_(ag))` with the unitaries `ρ(u_(ag))`, and the points `ρ_l = (ρᵀ ⊗ ρ)(P_l)` of the comparison code; the
  points under `1_(ab)` keep their block pair (`Points.transport_blockPair`), and the mate of the pair is carried
  along (`pairRepr_pairDual`, `Points.transport_dualPt`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Selection

open Matrix
open scoped BigOperators Kronecker ComplexOrder

/-! ### The action of the pair on the wire pair -/

section PairRepr

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The action of the pair on the wire pair, entrywise. -/
def pairReprFun (ρ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (κ × κ) (κ × κ) ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, M (i, k) (j, l) • ((ρ (single j i 1))ᵀ ⊗ₖ ρ (single k l 1))

/-- **The action of the pair on the wire pair**: the linear map with `xᵀ ⊗ y ↦ ρ(x)ᵀ ⊗ ρ(y)`. -/
def pairRepr (ρ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ →ₗ[ℂ] Matrix (κ × κ) (κ × κ) ℂ where
  toFun := pairReprFun ρ
  map_add' M N := by
    simp only [pairReprFun, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' t M := by
    simp only [pairReprFun, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

omit [Fintype κ] [DecidableEq κ] in
/-- A linear map on matrices is determined by its values on matrix units. -/
theorem linearMap_eq_sum_single (ρ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (x : Matrix ι ι ℂ) :
    ρ x = ∑ j, ∑ i, x j i • ρ (single j i 1) := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← map_smul, smul_single, smul_eq_mul, mul_one]

/-- `xᵀ ⊗ y ↦ ρ(x)ᵀ ⊗ ρ(y)`. -/
theorem pairRepr_kron (ρ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (x y : Matrix ι ι ℂ) :
    pairRepr ρ (xᵀ ⊗ₖ y) = (ρ x)ᵀ ⊗ₖ ρ y := by
  change pairReprFun ρ (xᵀ ⊗ₖ y) = _
  ext ⟨a, c⟩ ⟨b, d⟩
  rw [linearMap_eq_sum_single ρ x, linearMap_eq_sum_single ρ y]
  simp only [pairReprFun, kroneckerMap_apply, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  ring

end PairRepr

/-! ### Representations of a matching cut with standard traces -/

/-- **A representation of the algebra of a matching cut on a wire with standard traces** (Lemma 15.17): unital,
multiplicative and star preserving on the grades, with `Tr ρ(x) = κ Tr x` for a positive `κ`. -/
structure CutRepresentation (A : MatchingCutAlgebra) (κ : Type) [Fintype κ] [DecidableEq κ] where
  ρ : Matrix A.ι A.ι ℂ →ₗ[ℂ] Matrix κ κ ℂ
  map_one : ρ 1 = 1
  map_mul : ∀ {g h : A.G} {x y : Matrix A.ι A.ι ℂ}, x ∈ A.part g → y ∈ A.part h → ρ (x * y) = ρ x * ρ y
  map_star : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → ρ xᴴ = (ρ x)ᴴ
  scale : ℝ
  scale_pos : 0 < scale
  trace : ∀ {g : A.G} {x : Matrix A.ι A.ι ℂ}, x ∈ A.part g → (ρ x).trace = (scale : ℂ) * x.trace

namespace CutRepresentation

variable {A : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)

/-- The scale of the representation is nonzero. -/
theorem scale_ne_zero : (R.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr R.scale_pos.ne'

/-- **The representation is faithful on every grade.** -/
theorem eq_zero_of {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) (h0 : R.ρ x = 0) : x = 0 := by
  have hxx : xᴴ * x ∈ A.part 0 := by
    have := A.mul_mem (A.star_mem hx) hx
    rwa [neg_add_cancel] at this
  have ht := R.trace hxx
  rw [R.map_mul (A.star_mem hx) hx, h0, Matrix.mul_zero, trace_zero] at ht
  have htr : (xᴴ * x).trace = 0 := by
    rcases mul_eq_zero.mp ht.symm with h | h
    · exact absurd h R.scale_ne_zero
    · exact h
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr

/-- The representation is injective on each graded part. -/
theorem injOn {g : A.G} {x y : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) (hy : y ∈ A.part g)
    (h : R.ρ x = R.ρ y) : x = y := by
  have := R.eq_zero_of ((A.part g).sub_mem hx hy) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

/-- The scale `κ^(-1/2)` of the transported frames. -/
def frameScale : ℂ := (((Real.sqrt R.scale)⁻¹ : ℝ) : ℂ)

/-- The frame scale is real. -/
theorem star_frameScale : star R.frameScale = R.frameScale := Complex.conj_ofReal _

/-- The square of the frame scale is the reciprocal of the trace scale. -/
theorem frameScale_mul_self : R.frameScale * R.frameScale = ((R.scale : ℂ))⁻¹ := by
  rw [frameScale, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt R.scale_pos.le, Complex.ofReal_inv]

/-- The representation maps each graded part into its image. -/
theorem mem_map {g : A.G} {x : Matrix A.ι A.ι ℂ} (hx : x ∈ A.part g) : R.ρ x ∈ (A.part g).map R.ρ :=
  Submodule.mem_map_of_mem hx

/-- The images of graded parts multiply according to the grading. -/
theorem map_mul_mem {g h : A.G} {x y : Matrix κ κ ℂ} (hx : x ∈ (A.part g).map R.ρ)
    (hy : y ∈ (A.part h).map R.ρ) : x * y ∈ (A.part (g + h)).map R.ρ := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  rw [← R.map_mul hx hy]
  exact R.mem_map (A.mul_mem hx hy)

end CutRepresentation

/-! ### The matching cut on the wire -/

namespace MatchingCutAlgebra

variable (A : MatchingCutAlgebra) {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)

/-- **The matching cut read on the wire** (Lemmas 15.17 and 15.16): the grades `ρ(C_g)`, with the frames
`κ^(-1/2) ρ(b)` and the Gram scalar `s⁻¹ / κ`. -/
abbrev transport : MatchingCutAlgebra where
  ι := κ
  G := A.G
  part g := (A.part g).map R.ρ
  mul_mem := R.map_mul_mem
  one_mem := by rw [← R.map_one]; exact R.mem_map A.one_mem
  star_mem := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [← R.map_star hx]
    exact R.mem_map (A.star_mem hx)
  orthogonal := by
    rintro g h _ _ hgh ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [← R.map_star ha, ← R.map_mul (A.star_mem ha) hb, R.trace (A.mul_mem (A.star_mem ha) hb),
      A.orthogonal hgh ha hb, mul_zero]
  gramScalar := A.gramScalar / R.scale
  gramScalar_pos := div_pos A.gramScalar_pos R.scale_pos
  gram g := by
    let F := A.frame g
    refine ⟨F.κ, inferInstance, fun k => R.frameScale • R.ρ (F.b k), fun k => ?_, ?_, ?_⟩
    · exact Submodule.smul_mem _ _ (R.mem_map (F.mem k))
    · rintro _ ⟨x, hx, rfl⟩
      have hb (k : F.κ) : ((R.frameScale • R.ρ (F.b k))ᴴ * R.ρ x).trace • (R.frameScale • R.ρ (F.b k)) =
          R.ρ (((F.b k)ᴴ * x).trace • F.b k) := by
        rw [conjTranspose_smul, R.star_frameScale, Matrix.smul_mul, ← R.map_star (F.mem k),
          ← R.map_mul (A.star_mem (F.mem k)) hx, trace_smul, R.trace (A.mul_mem (A.star_mem (F.mem k)) hx),
          smul_smul, map_smul, smul_eq_mul]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
        rw [show R.frameScale * (↑R.scale * ((F.b k)ᴴ * x).trace) * R.frameScale =
          (R.frameScale * R.frameScale) * ↑R.scale * ((F.b k)ᴴ * x).trace by ring, R.frameScale_mul_self,
          inv_mul_cancel₀ R.scale_ne_zero, one_mul]
      simp only [hb, ← map_sum]
      exact congrArg R.ρ (F.parseval x hx)
    · have hk (k : F.κ) : (R.frameScale • R.ρ (F.b k))ᴴ * (R.frameScale • R.ρ (F.b k)) =
          ((R.scale : ℂ))⁻¹ • R.ρ ((F.b k)ᴴ * F.b k) := by
        rw [conjTranspose_smul, R.star_frameScale, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          R.frameScale_mul_self, ← R.map_star (F.mem k), ← R.map_mul (A.star_mem (F.mem k)) (F.mem k)]
      simp only [hk, ← Finset.smul_sum, ← map_sum, F.gram, map_smul, R.map_one, smul_smul]
      first | refine congrArg (fun t => t • _) ?_ | congr 1
      push_cast
      rw [div_eq_mul_inv, mul_comm]

/-- The index type of the transported matching cut is the coordinate type `κ` of the
    representation. -/
@[simp] theorem transport_ι : (A.transport R).ι = κ := rfl

/-- The transported matching cut has the same grading group. -/
@[simp] theorem transport_G : (A.transport R).G = A.G := rfl

end MatchingCutAlgebra


/-! ### The block units on the wire -/

namespace CutRepresentation

variable {A : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)

/-- The representation maps central elements to central elements of the transported grading. -/
theorem central_map {x : Matrix A.ι A.ι ℂ} (hx : A.grading.Central x) :
    (A.transport R).grading.Central (R.ρ x) := by
  refine ⟨R.mem_map hx.1, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  change (R.ρ x : Matrix κ κ ℂ) * R.ρ c = R.ρ c * R.ρ x
  rw [← R.map_mul hx.1 hc, ← R.map_mul hc hx.1, hx.2 c hc]

/-- The image of a split of the unit is a split of the unit on the wire. -/
def splitMap {g : A.G} (s : A.grading.Split g) : (A.transport R).grading.Split g where
  ι := s.ι
  x k := R.ρ (s.x k)
  y k := R.ρ (s.y k)
  x_mem k := R.mem_map (s.x_mem k)
  y_mem k := R.mem_map (s.y_mem k)
  sum := by
    change ∑ k, (R.ρ (s.x k) : Matrix κ κ ℂ) * R.ρ (s.y k) = (1 : Matrix κ κ ℂ)
    rw [← R.map_one, ← s.sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => (R.map_mul (s.x_mem k) (s.y_mem k)).symm

/-- The transported split acts on images by transporting the conjugation `θ`. -/
theorem splitMap_theta {g : A.G} (s : A.grading.Split g) {b : Matrix A.ι A.ι ℂ} (hb : b ∈ A.part 0) :
    (R.splitMap s).theta (R.ρ b) = R.ρ (s.theta b) := by
  change ∑ k, (R.ρ (s.x k) : Matrix κ κ ℂ) * R.ρ b * R.ρ (s.y k) = R.ρ (∑ k, s.x k * b * s.y k)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : s.x k * b ∈ A.part g := by simpa using A.mul_mem (s.x_mem k) hb
  rw [← R.map_mul (s.x_mem k) hb, ← R.map_mul h1 (s.y_mem k)]

/-- **The moves of the grades are carried to the wire**: `θ_g(ρ b) = ρ(θ_g b)` on the centre of the vacuum. -/
theorem theta_map (g : A.G) {b : Matrix A.ι A.ι ℂ} (hb : A.grading.Central b) :
    ((A.transport R).split g).theta (R.ρ b) = R.ρ ((A.split g).theta b) := by
  rw [Grading.Split.theta_indep _ (R.splitMap (A.split g)) (R.central_map hb), R.splitMap_theta _ hb.1]

end CutRepresentation

namespace CentralBlocks

variable {A : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)
  (Z : CentralBlocks A)

/-- Each block unit has grade zero. -/
theorem p_mem_zero (a : Fin Z.r) : Z.p a ∈ A.part 0 := (Z.central a).1

/-- **The block units on the wire**: `ρ(p_a)`. -/
abbrev transport : CentralBlocks (A.transport R) where
  S := R.ρ '' Z.S
  S_central := by
    rintro _ ⟨x, hx, rfl⟩
    exact R.central_map (Z.S_central x hx)
  theta_mem := by
    rintro g _ ⟨x, hx, rfl⟩
    rw [R.theta_map g (Z.S_central x hx)]
    exact ⟨_, Z.theta_mem g x hx, rfl⟩
  r := Z.r
  p a := R.ρ (Z.p a)
  p_mem a := ⟨_, Z.p_mem a, rfl⟩
  herm a := by
    change (R.ρ (Z.p a) : Matrix κ κ ℂ)ᴴ = R.ρ (Z.p a)
    rw [← R.map_star (Z.p_mem_zero a), Z.herm]
  mul a b := by
    change (R.ρ (Z.p a) : Matrix κ κ ℂ) * R.ρ (Z.p b) = if a = b then R.ρ (Z.p a) else 0
    rw [← R.map_mul (Z.p_mem_zero a) (Z.p_mem_zero b), Z.mul]
    split_ifs <;> simp
  ne_zero a h := Z.ne_zero a (R.eq_zero_of (Z.p_mem_zero a) h)
  sum := by
    change ∑ a, (R.ρ (Z.p a) : Matrix κ κ ℂ) = 1
    rw [← map_sum, Z.sum, R.map_one]
  span := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := Z.span x hx
    exact ⟨t, by simp only [map_sum, map_smul]⟩

/-- The transported block units have the same number of blocks. -/
@[simp] theorem transport_r : (Z.transport R).r = Z.r := rfl

/-- The transported block units are the images of the block units. -/
theorem transport_p (a : Fin Z.r) : (Z.transport R).p a = R.ρ (Z.p a) := rfl

/-- **The blocks move as on the cut.** -/
theorem transport_move (g : A.G) (a : Fin Z.r) : (Z.transport R).move g a = Z.move g a := by
  apply (Z.transport R).injective
  rw [← (Z.transport R).theta_eq, transport_p, R.theta_map g (Z.central a), Z.theta_eq]

/-- **The trace of a block unit on the wire** is `κ` times its trace on the cut. -/
theorem trace_transport_p (a : Fin Z.r) : ((Z.transport R).p a).trace = (R.scale : ℂ) * (Z.p a).trace :=
  R.trace (Z.p_mem_zero a)

end CentralBlocks

/-! ### The loops on the wire -/

namespace LoopSystem

variable {A : MatchingCutAlgebra} {κ : Type} [Fintype κ] [DecidableEq κ] (R : CutRepresentation A κ)
  {Z : CentralBlocks A} (S : LoopSystem Z)

/-- A loop space has zero image exactly when it is zero. -/
theorem map_loop_eq_bot_iff (a : Fin Z.r) (g : A.G) : (S.loop a g).map R.ρ = ⊥ ↔ S.loop a g = ⊥ := by
  constructor
  · intro h
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : R.ρ x ∈ (S.loop a g).map R.ρ := Submodule.mem_map_of_mem hx
    rw [h] at this
    exact R.eq_zero_of (S.part hx) ((Submodule.mem_bot ℂ).mp this)
  · intro h
    rw [h, Submodule.map_bot]

/-- **The loops on the wire**: `ρ(L_(ag))`, with the unitaries `ρ(u_(ag))`. -/
abbrev transport : LoopSystem (Z.transport R) where
  loop a g := (S.loop a g).map R.ρ
  left := by
    rintro a g _ ⟨x, hx, rfl⟩
    change R.ρ (Z.p a) * R.ρ x = R.ρ x
    rw [← R.map_mul (Z.p_mem_zero a) (S.part hx), S.left hx]
  right := by
    rintro a g _ ⟨x, hx, rfl⟩
    change R.ρ x * R.ρ (Z.p a) = R.ρ x
    rw [← R.map_mul (S.part hx) (Z.p_mem_zero a), S.right hx]
  part := by
    rintro a g _ ⟨x, hx, rfl⟩
    exact R.mem_map (S.part hx)
  mul_mem := by
    rintro a g h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    rw [← R.map_mul (S.part hx) (S.part hy)]
    exact Submodule.mem_map_of_mem (S.mul_mem hx hy)
  star_mem := by
    rintro a g _ ⟨x, hx, rfl⟩
    rw [← R.map_star (S.part hx)]
    exact Submodule.mem_map_of_mem (S.star_mem hx)
  unit_mem a := Submodule.mem_map_of_mem (S.unit_mem a)
  unit a g := R.ρ (S.unit a g)
  unit_in a g := Submodule.mem_map_of_mem (S.unit_in a g)
  unit_spec := by
    intro a g h
    have h' : S.loop a g ≠ ⊥ := fun h0 => h ((S.map_loop_eq_bot_iff R a g).mpr h0)
    have hu := S.part (S.unit_in a g)
    rw [← R.map_star hu, ← R.map_mul (A.star_mem hu) hu, ← R.map_mul hu (A.star_mem hu), (S.unit_spec h').1,
      (S.unit_spec h').2]
    exact ⟨rfl, rfl⟩
  eq_smul := by
    rintro a g _ ⟨x, hx, rfl⟩
    obtain ⟨t, rfl⟩ := S.eq_smul hx
    exact ⟨t, map_smul _ _ _⟩
  live_iff a b g := by
    rw [Ne, Ne, S.map_loop_eq_bot_iff R, S.map_loop_eq_bot_iff R]
    exact S.live_iff a b g
  commutation := by
    rintro a b g h _ _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩ h1 h2 h3 h4
    have n (z : Matrix A.ι A.ι ℂ) : R.ρ z ≠ 0 → z ≠ 0 := fun hz h0 => hz (by rw [h0, map_zero])
    obtain ⟨β, β', e1, e2, e3⟩ := S.commutation hx hy hx' hy' (n x h1) (n y h2) (n x' h3) (n y' h4)
    refine ⟨β, β', ?_, ?_, e3⟩
    · rw [← R.map_mul (S.part hx) (S.part hy), ← R.map_mul (S.part hy) (S.part hx), e1, map_smul]
    · rw [← R.map_mul (S.part hy') (S.part hx'), ← R.map_mul (S.part hx') (S.part hy'), e2, map_smul]

/-- The transported units are the represented units. -/
theorem transport_unit (a : Fin Z.r) (g : A.G) : (S.transport R).unit a g = R.ρ (S.unit a g) := rfl

/-! ### The comparison code on the wire pair -/

variable {S}

/-- The pair representation of a pair generator is a pair generator of the transported code. -/
theorem pairRepr_gen {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.pairGenerators) :
    pairRepr R.ρ M ∈ (S.transport R).pairGenerators := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  exact ⟨a, b, g, R.ρ x, R.ρ x', Submodule.mem_map_of_mem hx, Submodule.mem_map_of_mem hx', pairRepr_kron _ _ _⟩

/-- The pair representation carries the comparison code into the transported comparison code. -/
theorem pairRepr_mem {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) :
    pairRepr R.ρ M ∈ (S.transport R).comparison := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  change pairRepr R.ρ M ∈ Submodule.span ℂ (S.transport R).pairGenerators
  induction hM using Submodule.span_induction with
  | mem M hM => exact Submodule.subset_span (pairRepr_gen R hM)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul t x _ hx => rw [map_smul]; exact Submodule.smul_mem _ t hx

/-- The pair representation is multiplicative on pair generators. -/
theorem pairRepr_gen_mul {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.pairGenerators)
    (hN : N ∈ S.pairGenerators) : pairRepr R.ρ (M * N) = pairRepr R.ρ M * pairRepr R.ρ N := by
  obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
  obtain ⟨c, e, h, y, y', hy, hy', rfl⟩ := hN
  rw [MatchingCutAlgebra.pairOp_mul, pairRepr_kron, pairRepr_kron, pairRepr_kron,
    R.map_mul (S.part hy) (S.part hx), R.map_mul (S.part hx') (S.part hy')]
  exact (MatchingCutAlgebra.pairOp_mul (A := A.transport R) _ _ _ _).symm

/-- **The action on the wire pair is multiplicative on the comparison code.** -/
theorem pairRepr_mul {M N : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison)
    (hN : N ∈ S.comparison) : pairRepr R.ρ (M * N) = pairRepr R.ρ M * pairRepr R.ρ N := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  change N ∈ Submodule.span ℂ S.pairGenerators at hN
  induction hM using Submodule.span_induction with
  | mem M hM =>
    induction hN using Submodule.span_induction with
    | mem N hN => exact pairRepr_gen_mul R hM hN
    | zero => rw [Matrix.mul_zero, map_zero, Matrix.mul_zero]
    | add x y _ _ hx hy => rw [Matrix.mul_add, map_add, map_add, hx, hy, Matrix.mul_add]
    | smul t x _ hx => rw [Matrix.mul_smul, map_smul, map_smul, hx, Matrix.mul_smul]
  | zero => rw [Matrix.zero_mul, map_zero, Matrix.zero_mul]
  | add x y _ _ hx hy => rw [Matrix.add_mul, map_add, map_add, hx, hy, Matrix.add_mul]
  | smul t x _ hx => rw [Matrix.smul_mul, map_smul, map_smul, hx, Matrix.smul_mul]

/-- The pair representation commutes with adjoints on the comparison code. -/
theorem pairRepr_star {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) :
    pairRepr R.ρ Mᴴ = (pairRepr R.ρ M)ᴴ := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
    rw [MatchingCutAlgebra.pairOp_star, pairRepr_kron, pairRepr_kron, R.map_star (S.part hx),
      R.map_star (S.part hx')]
    exact (MatchingCutAlgebra.pairOp_star (A := A.transport R) _ _).symm
  | zero => rw [conjTranspose_zero, map_zero, conjTranspose_zero]
  | add x y _ _ hx hy => rw [conjTranspose_add, map_add, map_add, hx, hy, conjTranspose_add]
  | smul t x _ hx => rw [conjTranspose_smul, map_smul, map_smul, hx, conjTranspose_smul]

/-- The pair representation sends the identity to the identity. -/
theorem pairRepr_one : pairRepr R.ρ (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = 1 := by
  rw [show (1 : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ) = (1 : Matrix A.ι A.ι ℂ)ᵀ ⊗ₖ 1 by
    rw [transpose_one, one_kronecker_one], pairRepr_kron, R.map_one, transpose_one, one_kronecker_one]

/-- **The traces on the wire pair are standard**: `Tr (ρᵀ ⊗ ρ)(M) = κ² Tr M` on the comparison code. -/
theorem trace_pairRepr {M : Matrix (A.ι × A.ι) (A.ι × A.ι) ℂ} (hM : M ∈ S.comparison) :
    (pairRepr R.ρ M).trace = (R.scale : ℂ) ^ 2 * M.trace := by
  change M ∈ Submodule.span ℂ S.pairGenerators at hM
  induction hM using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨a, b, g, x, x', hx, hx', rfl⟩ := hM
    rw [pairRepr_kron, trace_kronecker, trace_kronecker, trace_transpose, trace_transpose, R.trace (S.part hx),
      R.trace (S.part hx')]
    ring
  | zero => rw [map_zero, trace_zero, trace_zero, mul_zero]
  | add x y _ _ hx hy => rw [map_add, trace_add, trace_add, hx, hy, mul_add]
  | smul t x _ hx => rw [map_smul, trace_smul, trace_smul, hx, smul_eq_mul, smul_eq_mul]; ring

/-- Every transported pair generator is the pair representation of an element of the comparison
    code. -/
theorem exists_pairRepr_gen {M' : Matrix (κ × κ) (κ × κ) ℂ} (hM' : M' ∈ (S.transport R).pairGenerators) :
    ∃ M ∈ S.comparison, pairRepr R.ρ M = M' := by
  obtain ⟨a, b, g, _, _, ⟨x, hx, rfl⟩, ⟨x', hx', rfl⟩, rfl⟩ := hM'
  exact ⟨xᵀ ⊗ₖ x', Submodule.subset_span ⟨a, b, g, x, x', hx, hx', rfl⟩, pairRepr_kron _ _ _⟩

/-- **Every element of the comparison code on the wire pair comes from the comparison code.** -/
theorem exists_pairRepr {M' : Matrix (κ × κ) (κ × κ) ℂ} (hM' : M' ∈ (S.transport R).comparison) :
    ∃ M ∈ S.comparison, pairRepr R.ρ M = M' := by
  change M' ∈ Submodule.span ℂ (S.transport R).pairGenerators at hM'
  induction hM' using Submodule.span_induction with
  | mem M hM => exact exists_pairRepr_gen R hM
  | zero => exact ⟨0, S.comparison.zero_mem, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨M, hM, rfl⟩ := hx
    obtain ⟨N, hN, rfl⟩ := hy
    exact ⟨M + N, S.comparison.add_mem hM hN, map_add _ _ _⟩
  | smul t x _ hx =>
    obtain ⟨M, hM, rfl⟩ := hx
    exact ⟨t • M, S.comparison.smul_mem hM t, map_smul _ _ _⟩

namespace Points

variable (Q : S.Points)

/-- **The points of the comparison code by their pairs of blocks** (Lemma 15.17): the points are the pairs `(a, b)` of
blocks with a point under `1_(ab)`. -/
def blockPairEquiv : Fin Q.k ≃ Σ ab : Fin Z.r × Fin Z.r, {l : Fin Q.k // Q.blockPair l = ab} :=
  (Equiv.sigmaFiberEquiv Q.blockPair).symm

/-- **The points of the comparison code on the wire pair**: `ρ_l = (ρᵀ ⊗ ρ)(P_l)` (Lemma 15.17). -/
abbrev transport : (S.transport R).Points where
  k := Q.k
  P l := pairRepr R.ρ (Q.P l)
  mem l := pairRepr_mem R (Q.mem l)
  herm l := by rw [← pairRepr_star R (Q.mem l), Q.herm]
  mul l l' := by
    rw [← pairRepr_mul R (Q.mem l) (Q.mem l'), Q.mul]
    split_ifs <;> simp
  ne_zero l h := by
    have := trace_pairRepr R (Q.mem l)
    rw [h, trace_zero] at this
    rcases mul_eq_zero.mp this.symm with h1 | h1
    · exact R.scale_ne_zero (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h1)
    · exact Q.trace_P_ne_zero l h1
  sum := by rw [← map_sum, Q.sum, pairRepr_one]
  span M' hM' := by
    obtain ⟨M, hM, rfl⟩ := exists_pairRepr R hM'
    obtain ⟨c, rfl⟩ := Q.span M hM
    exact ⟨c, by simp only [map_sum, map_smul]⟩

/-- The transported comparison points have the same number of points. -/
@[simp] theorem transport_k : (Q.transport R).k = Q.k := rfl

end Points

end LoopSystem

end SymPlGH.Evaluation.Odd.Selection
