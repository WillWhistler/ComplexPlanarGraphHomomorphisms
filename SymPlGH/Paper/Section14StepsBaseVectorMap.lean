module

public import SymPlGH.Paper.Section14StepsOtherPassage
public import SymPlGH.Paper.Section14StepsChannelBridgeVector
public import SymPlGH.Paper.Section14StepsSquareRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# The map `j_ψ` of a realisable vector (Lemma 14.20 (c), the matrix form)

Let a wire `Y` be passed by the colour of a side with the blocks `P_{zx}` (orthogonal projections with sum `I` in
every row and column), let `ψ` be a vector on `Y` whose matrices `K_μ(z, x) = ⟨μ, P_{zx} ψ⟩` lie in a displacement
wire `𝕄 = W 𝒜`, and let `𝕹 = 𝕄^* = W^* 𝒜` be its dual under the pairing `tr(Z X)` (`dualWire`; its basis is that of
`𝕄` conjugated and transposed, `basis_dual`). The map `j_ψ(Z) = d^{-1/2} ∑_{x,z} Z(x, z) P_{zx} ψ` (`jvec`, and
`jmap` in the basis of `𝕹`):

* sends the base vector of `𝕹` to `ψ` (`jmap_base`);
* commutes with the passages of the colour: `P_{zx}[𝕐] j_ψ = j_ψ P_{zx}[𝕹]` (`jmap_comm`);
* if `ψ` is transparent to the other colour and `𝕐` runs from `u` to `u` (14.yb), it carries that passage to the
  array `κ^{(u,u)}` on all matrices (`jvec_kap`), so commutes with the passage of the other colour through `𝕹`
  formed with the exponents `u, u` (`jmap_comm_other`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBaseVectorMap

open Matrix SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsOtherColour
  SymPlGH.Paper.StepsBaseVector SymPlGH.Paper.StepsOtherPassage
open scoped ComplexConjugate

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

/-! ## The dual of a displacement wire -/

theorem sideE_herm (g : Fin r) : (A.E g)ᴴ = A.E g := by
  ext a b
  rw [conjTranspose_apply]
  exact E_conj (A := A) g b a

theorem W_adj_mul (M : DisplacementWire A) : M.Wᴴ * M.W = 1 := mul_eq_one_comm.mp M.unitary

/-- **The dual `𝕄^* = W^* 𝒜` of a displacement wire** under the pairing `tr(Z X)` (Lemma 14.17(c)). -/
def dualWire (M : DisplacementWire A) : DisplacementWire A where
  W := M.Wᴴ
  unitary := by rw [conjTranspose_conjTranspose]; exact W_adj_mul M
  fixOne := by
    conv_lhs => rw [← M.fixOne]
    rw [mulVec_mulVec, W_adj_mul, one_mulVec]
  τ := M.τ.symm
  parts := fun x a h => by
    rw [conjTranspose_apply]
    have : A.part a ≠ M.τ (A.part x) := fun e => h (by rw [e, Equiv.symm_apply_apply])
    rw [M.parts a x this, star_zero]
  π := M.π.symm
  conjE := fun g => by
    have h := M.conjE (M.π.symm g)
    rw [Equiv.apply_symm_apply] at h
    rw [conjTranspose_conjTranspose, ← h]
    simp only [← Matrix.mul_assoc, W_adj_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, W_adj_mul, Matrix.mul_one]

@[simp] theorem dualWire_W (M : DisplacementWire A) : (dualWire M).W = M.Wᴴ := rfl

theorem star_sqd_inv : star ((sqd d)⁻¹) = (sqd d)⁻¹ := by
  rw [star_inv₀]; exact congrArg _ (conj_sqd)

/-- The basis of the dual is that of `𝕄` conjugated and transposed: `X_g^* = Z_{π(g)}`. -/
theorem basis_dual (M : DisplacementWire A) (g : Fin r) : (basis M g)ᴴ = basis (dualWire M) (M.π g) := by
  unfold basis
  rw [conjTranspose_smul, star_sqd_inv, conjTranspose_mul, sideE_herm]
  congr 1
  rw [dualWire_W, ← M.conjE g, ← Matrix.mul_assoc, ← Matrix.mul_assoc, W_adj_mul, Matrix.one_mul]

/-- **The rows of the basis are orthonormal**: `n ∑_{z} X_g(x, z) conj X_{g'}(x, z) = [g = g']`. -/
theorem basis_row_orth (M : DisplacementWire A) (x : ι) (g g' : Fin r) :
    (Fintype.card ι : ℂ) * ∑ z, basis M g x z * conj (basis M g' x z) = if g = g' then 1 else 0 := by
  have e : ∑ z, basis M g x z * conj (basis M g' x z) = (basis M g * (basis M g')ᴴ) x x := by
    simp only [Matrix.mul_apply, conjTranspose_apply]; rfl
  have hW : M.W * A.E g * (M.W * A.E g')ᴴ = if g = g' then A.E (M.π g) else 0 := by
    rw [conjTranspose_mul, sideE_herm, Matrix.mul_assoc, ← Matrix.mul_assoc (A.E g), A.orth]
    split_ifs with h
    · rw [← M.conjE g, Matrix.mul_assoc]
    · rw [Matrix.zero_mul, Matrix.mul_zero]
  rw [e]
  unfold basis
  rw [conjTranspose_smul, star_sqd_inv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hW]
  have hd : (d : ℂ) ≠ 0 := by
    have : 0 < d := Fin.pos (A.part x)
    exact_mod_cast this.ne'
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne r
  split_ifs with h
  · rw [Matrix.smul_apply, smul_eq_mul, A.E_eq, if_pos rfl, mul_comm (A.v _ x), A.v_abs, card_eq A]
    push_cast
    have hs := sqd_sq (d := d)
    have hs0 : sqd d ≠ 0 := fun h0 => by rw [h0, zero_mul] at hs; exact hd hs.symm
    field_simp
    rw [← hs]; ring
  · simp

/-- The traces `∑_{x, z} X_g(x, z) conj X_{g'}(x, z)` are `[g = g']`. -/
theorem basis_orth [Nonempty ι] (M : DisplacementWire A) (g g' : Fin r) :
    ∑ x, ∑ z, basis M g x z * conj (basis M g' x z) = if g = g' then 1 else 0 := by
  have hn : (Fintype.card ι : ℂ) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos
    exact_mod_cast this.ne'
  have h := fun x => basis_row_orth M x g g'
  have e : ∀ x, ∑ z, basis M g x z * conj (basis M g' x z) =
      (Fintype.card ι : ℂ)⁻¹ * if g = g' then 1 else 0 := fun x => by
    rw [← h x, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  simp only [e, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The column sums of the basis of the dual: `∑_x Z_g(x, z) = [g = 0] d^{-1/2}`. -/
theorem dualWire_colSum (M : DisplacementWire A) (g : Fin r) (z : ι) :
    ∑ x, basis (dualWire M) g x z = if g = 0 then (sqd d)⁻¹ else 0 := by
  have h1 : ∀ a, ∑ x, star (M.W a x) = 1 := fun a => by
    have := congrFun M.fixOne a
    simp only [mulVec, dotProduct, mul_one] at this
    rw [← star_sum, this, star_one]
  have h2 := congrFun (E_mulVec_one (A := A) g) z
  simp only [mulVec, dotProduct, mul_one] at h2
  simp only [basis, dualWire_W, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.sum_mul, h1, one_mul]
  have h3 : ∑ a, A.E g a z = star (∑ a, A.E g z a) := by
    rw [star_sum]; exact Finset.sum_congr rfl fun a _ => (E_conj (A := A) g z a).symm
  rw [h3, h2]
  split_ifs <;> simp

/-! ## The map `j_ψ` -/

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **`j_ψ(Z) = d^{-1/2} ∑_{x,z} Z(x, z) P_{zx} ψ`**, on all matrices `Z` of the colours. -/
def jvec (d : ℕ) (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (Z : Matrix ι ι ℂ) : Y → ℂ :=
  (sqd d)⁻¹ • ∑ x, ∑ z, Z x z • (P z x *ᵥ ψ)

/-- **`j_ψ` on the displacement wire `𝕹`**, in its basis. -/
def jmap (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (N : DisplacementWire A) : Matrix Y (Fin r) ℂ :=
  Matrix.of fun μ g => jvec d P ψ (basis N g) μ

theorem jsum3_rev {M : Type} [AddCommMonoid M] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, f a b c := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem jsum3_rot {M : Type} [AddCommMonoid M] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  calc _ = ∑ a, ∑ c, ∑ b, f a b c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem jvec_apply (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (Z : Matrix ι ι ℂ) (μ : Y) :
    jvec d P ψ Z μ = (sqd d)⁻¹ * ∑ x, ∑ z, Z x z * (P z x *ᵥ ψ) μ := by
  simp [jvec, Finset.sum_apply]

theorem jmap_mulVec (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (N : DisplacementWire A) (c : Fin r → ℂ) :
    jmap P ψ N *ᵥ c = jvec d P ψ (elt N c) := by
  funext μ
  rw [show (jmap P ψ N *ᵥ c) μ = ∑ g, jmap P ψ N μ g * c g from rfl]
  simp only [jmap, Matrix.of_apply, jvec_apply, elt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun g _ => ?_
  ring

variable {P : ι → ι → Matrix Y Y ℂ} {ψ : Y → ℂ}

/-- The vectors `ψ_g = ∑_{x', z'} Z_g(x', z') P_{z'x'} ψ`, entrywise. -/
def psiv (P : ι → ι → Matrix Y Y ℂ) (ψ : Y → ℂ) (N : DisplacementWire A) (g : Fin r) (μ : Y) : ℂ :=
  ∑ x', ∑ z', basis N g x' z' * (P z' x' *ᵥ ψ) μ

theorem jvec_basis (N : DisplacementWire A) (g : Fin r) (μ : Y) :
    jvec d P ψ (basis N g) μ = (sqd d)⁻¹ * psiv P ψ N g μ := jvec_apply P ψ _ μ

/-- **The expansion of the passage applied to `ψ`** when the matrices of `ψ` lie in `𝕄`:
`P_{zx} ψ = ∑_g conj Z_g(x, z) ψ_g`, with `Z_g` the basis of `𝕹`. -/
theorem passage_expand [Nonempty ι] (M : DisplacementWire A)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices P ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) (z x : ι) (μ : Y) :
    (P z x *ᵥ ψ) μ = ∑ g, conj (basis (dualWire M) g x z) * psiv P ψ (dualWire M) g μ := by
  have hspan : Submodule.span ℂ (Set.range (basis M)) =
      Submodule.span ℂ (Set.range fun g => (basis (dualWire M) g)ᴴ) := by
    congr 1
    ext X
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨M.π h, ?_⟩
      show (basis (dualWire M) (M.π h))ᴴ = basis M h
      rw [← basis_dual, conjTranspose_conjTranspose]
    · rintro ⟨g, rfl⟩
      refine ⟨M.π.symm g, ?_⟩
      show basis M (M.π.symm g) = (basis (dualWire M) g)ᴴ
      have e := basis_dual M (M.π.symm g)
      rw [Equiv.apply_symm_apply] at e
      rw [← e, conjTranspose_conjTranspose]
  have hm := hmem μ
  rw [hspan] at hm
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have K : ∀ z x, (P z x *ᵥ ψ) μ = ∑ h, c h * conj (basis (dualWire M) h x z) := fun z x => by
    have e := congrFun (congrFun hc z) x
    simp only [Matrix.sum_apply, Matrix.smul_apply, conjTranspose_apply, smul_eq_mul] at e
    exact e.symm
  have inner : ∀ g, psiv P ψ (dualWire M) g μ = c g := fun g => by
    simp only [psiv, K, Finset.mul_sum]
    rw [jsum3_rot]
    have orth := basis_orth (dualWire M) g
    calc _ = ∑ h, c h * ∑ x', ∑ z', basis (dualWire M) g x' z' * conj (basis (dualWire M) h x' z') := by
          refine Finset.sum_congr rfl fun h _ => ?_
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = c g := by simp [orth]
  rw [K]
  exact Finset.sum_congr rfl fun g _ => by rw [inner, mul_comm]

/-- `ψ_g = n ∑_{z'} Z_g(x, z') P_{z'x} ψ` for every `x`. -/
theorem psi_col [Nonempty ι] (M : DisplacementWire A)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices P ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) (g : Fin r) (x : ι) (μ : Y) :
    psiv P ψ (dualWire M) g μ =
      (Fintype.card ι : ℂ) * ∑ z', basis (dualWire M) g x z' * (P z' x *ᵥ ψ) μ := by
  simp only [passage_expand M hmem _ x μ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ h, ∑ z', (Fintype.card ι : ℂ) * (basis (dualWire M) g x z' *
      (conj (basis (dualWire M) h x z') * psiv P ψ (dualWire M) h μ)) =
      (if g = h then 1 else 0) * psiv P ψ (dualWire M) h μ := fun h => by
    rw [← basis_row_orth (dualWire M) x g h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [h, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- **`j_ψ` sends the base vector of `𝕹` to `ψ`**. -/
theorem jmap_base [Nonempty ι] (M : DisplacementWire A) (hP : StepsChannelBridge.PassageBlocks P)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices P ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) :
    jmap P ψ (dualWire M) *ᵥ e₀ = ψ := by
  obtain ⟨z⟩ := ‹Nonempty ι›
  have row : ∑ x, P z x *ᵥ ψ = ψ := by rw [← Matrix.sum_mulVec, hP.row z, one_mulVec]
  funext μ
  have h0 : (jmap P ψ (dualWire M) *ᵥ e₀) μ = (sqd d)⁻¹ * psiv P ψ (dualWire M) 0 μ := by
    rw [← jvec_basis]
    simp [jmap, mulVec, dotProduct, e₀, Pi.single_apply]
  rw [h0]
  conv_rhs => rw [← row]
  rw [Finset.sum_apply]
  simp only [passage_expand M hmem z _ μ]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, dualWire_colSum, apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, map_inv₀, conj_sqd]

/-- **`j_ψ` commutes with the passages of the colour**: `P_{zx}[𝕐] j_ψ = j_ψ P_{zx}[𝕹]`. -/
theorem jmap_comm [Nonempty ι] (M : DisplacementWire A) (hP : StepsChannelBridge.PassageBlocks P)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices P ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) (z x : ι) :
    P z x * jmap P ψ (dualWire M) = jmap P ψ (dualWire M) * StepsDisplacement.pass (dualWire M) z x := by
  have colP : ∀ z', P z x *ᵥ (P z' x *ᵥ ψ) = if z = z' then P z x *ᵥ ψ else 0 := fun z' => by
    rw [mulVec_mulVec]
    split_ifs with h
    · rw [h, hP.idem]
    · rw [hP.mul_col x h, zero_mulVec]
  have lhs : ∀ g μ, (P z x *ᵥ fun ν => psiv P ψ (dualWire M) g ν) μ =
      (Fintype.card ι : ℂ) * basis (dualWire M) g x z * (P z x *ᵥ ψ) μ := fun g μ => by
    have e : (fun ν => psiv P ψ (dualWire M) g ν) =
        (Fintype.card ι : ℂ) • ∑ z', basis (dualWire M) g x z' • (P z' x *ᵥ ψ) := by
      funext ν
      rw [psi_col M hmem g x ν]
      simp [Finset.sum_apply]
    rw [e, mulVec_smul, Matrix.mulVec_sum]
    simp only [mulVec_smul, colP, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.smul_apply,
      smul_eq_mul]
    ring
  ext μ g
  simp only [Matrix.mul_apply, jmap, Matrix.of_apply, jvec_basis, StepsDisplacement.pass]
  have hL : ∑ ν, P z x μ ν * ((sqd d)⁻¹ * psiv P ψ (dualWire M) g ν) =
      (sqd d)⁻¹ * (P z x *ᵥ fun ν => psiv P ψ (dualWire M) g ν) μ := by
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hL, lhs, passage_expand M hmem z x μ, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g' _ => ?_
  ring

/-! ## The other colour -/

/-- **The array `κ^{(u,u)}` through the coefficients**: `κ_{ŷy}(Z)(x', z) =
∑_{x, z'', y'} ⟨x', y' | y, x⟩_u conj ⟨z, y' | ŷ, z''⟩_u Z(x, z'')`. -/
theorem kap_apply_coef (C : Matrix ι ι ℂ) (u : ℤ) (yh y : ι) (Z : Matrix ι ι ℂ) (x' z : ι) :
    kap C u u yh y Z x' z = ∑ x, ∑ z'', ∑ y', coef C u x' y' y x * conj (coef C u z y' yh z'') * Z x z'' := by
  simp only [kap, Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [jsum3_rev (fun y' b a => Pp C u u y' y x' a * Z a b * Pp C u u y' yh b z)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z'' _ => Finset.sum_congr rfl fun y' _ => ?_
  simp only [Pp, sig, Matrix.of_apply, coef, map_mul, map_inv₀, map_natCast, Complex.conj_conj]
  ring

/-- **A vector transparent to the other colour, through (14.yb)**: if `𝕐` runs from `u` to `u` and
`R_{ŷy} ψ = [ŷ = y] ψ`, then `R_{ŷ''y} P_{z''x} ψ = ∑_{z, ŷ} conj ⟨z, ŷ | ŷ'', z''⟩_u ∑_{x'} ⟨x', ŷ | y, x⟩_u P_{zx'} ψ`. -/
theorem other_of_transparent {C : Matrix ι ι ℂ} {u : ℤ} {L R : ι → ι → Matrix Y Y ℂ}
    (hu : (pw C u).IsHadamard) (runs : RunsFrom C L R u u)
    (transp : ∀ yh y, R yh y *ᵥ ψ = if yh = y then ψ else 0) (yh'' y z'' x : ι) (μ : Y) :
    (R yh'' y *ᵥ (L z'' x *ᵥ ψ)) μ = ∑ z, ∑ yh, conj (coef C u z yh yh'' z'') *
      ∑ x', coef C u x' yh y x * (L z x' *ᵥ ψ) μ := by
  have rel : ∀ z yh, ∑ x', coef C u x' yh y x * (L z x' *ᵥ ψ) μ =
      ∑ z', ∑ yh', coef C u z yh yh' z' * (R yh' y *ᵥ (L z' x *ᵥ ψ)) μ := by
    intro z yh
    have h := congrFun (congrArg (· *ᵥ ψ) (runs z yh y x)) μ
    have tz : ∀ x' y', L z x' *ᵥ (R yh y' *ᵥ ψ) = if yh = y' then L z x' *ᵥ ψ else 0 := fun x' y' => by
      rw [transp]; split_ifs <;> simp
    simp only [Matrix.sum_mulVec, smul_mulVec, ← mulVec_mulVec, tz, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h
    simp only [apply_ite (fun v : Y → ℂ => v μ), Pi.zero_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true] at h
    exact h
  simp only [rel, Finset.mul_sum]
  rw [sum4_swap (fun z yh z' yh' => conj (coef C u z yh yh'' z'') *
    (coef C u z yh yh' z' * (R yh' y *ᵥ (L z' x *ᵥ ψ)) μ))]
  have col := coef_col_orth hu yh'' z''
  have e : ∀ z' yh', ∑ z, ∑ yh, conj (coef C u z yh yh'' z'') *
      (coef C u z yh yh' z' * (R yh' y *ᵥ (L z' x *ᵥ ψ)) μ) =
      (if z'' = z' ∧ yh'' = yh' then (1 : ℂ) else 0) • (R yh' y *ᵥ (L z' x *ᵥ ψ)) μ := fun z' yh' => by
    have c := col yh' z'
    simp only [← mul_assoc, ← Finset.sum_mul] at c ⊢
    rw [c, smul_eq_mul]; simp only [and_comm]
  simp only [e]
  rw [collapse (fun z' yh' => (R yh' y *ᵥ (L z' x *ᵥ ψ)) μ) z'' yh'']

/-- **`j_ψ` carries the passage of the other colour to `κ^{(u,u)}`**: if `𝕐` runs from `u` to `u` and `ψ` is
transparent to the other colour, then `R_{ŷy} j_ψ(Z) = j_ψ(κ_{ŷy}(Z))` for every matrix `Z`. -/
theorem jvec_kap {C : Matrix ι ι ℂ} {u : ℤ} {L R : ι → ι → Matrix Y Y ℂ}
    (hu : (pw C u).IsHadamard) (runs : RunsFrom C L R u u)
    (transp : ∀ yh y, R yh y *ᵥ ψ = if yh = y then ψ else 0) (yh y : ι) (Z : Matrix ι ι ℂ) :
    R yh y *ᵥ jvec d L ψ Z = jvec d L ψ (kap C u u yh y Z) := by
  funext μ
  have lin : (R yh y *ᵥ jvec d L ψ Z) μ = (sqd d)⁻¹ * ∑ x, ∑ z'', Z x z'' * (R yh y *ᵥ (L z'' x *ᵥ ψ)) μ := by
    simp only [jvec, mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [lin, jvec_apply]
  congr 1
  simp only [other_of_transparent hu runs transp, kap_apply_coef, Finset.sum_mul, Finset.mul_sum]
  rw [sum4_swap (fun x' z x z'' => ∑ y', coef C u x' y' y x * conj (coef C u z y' yh z'') * Z x z'' *
    (L z x' *ᵥ ψ) μ)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z'' _ => ?_
  rw [jsum3_rot (fun z yh' x' => Z x z'' * (conj (coef C u z yh' yh z'') * (coef C u x' yh' y x *
    (L z x' *ᵥ ψ) μ)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **`j_ψ` commutes with the passage of the other colour through `𝕹` formed with the exponents `u, u`**,
when `κ^{(u,u)}` carries `𝕹` into itself. -/
theorem jmap_comm_other [Nonempty ι] {C : Matrix ι ι ℂ} {u : ℤ} {L R : ι → ι → Matrix Y Y ℂ}
    (hu : (pw C u).IsHadamard) (runs : RunsFrom C L R u u)
    (transp : ∀ yh y, R yh y *ᵥ ψ = if yh = y then ψ else 0) (N : DisplacementWire A)
    (hmemN : ∀ yh y g, kap C u u yh y (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) (yh y : ι) :
    R yh y * jmap L ψ N = jmap L ψ N * compression N C u u yh y := by
  refine Matrix.ext_of_mulVec_single fun g => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, jmap_mulVec, jmap_mulVec,
    ← exists_compression N hmemN yh y, jvec_kap hu runs transp]

/-! ## The sides exchanged -/

/-- **The array of the left colour on matrices of the right colours, formed with the exponents `1, 1`**:
read for `Cᵀ` at the exponents `-1, -1`, `κ_{zx}(X) = ∑_{x'} P_{x'x} X P_{x'z}` with `P = P^{(1,1)}`. -/
theorem kap_transpose_neg {C : Matrix ι ι ℂ} (hC : C.IsHadamard) (z x : ι) (X : Matrix ι ι ℂ) :
    kap Cᵀ (-1) (-1) z x X =
      ∑ x', StepsSquareRange.Pab C 1 1 x' x * X * StepsSquareRange.Pab C 1 1 x' z := by
  have inv : ∀ a b, C a b ^ (-1 : ℤ) = conj (C a b) := fun a b => by
    rw [_root_.zpow_neg_one]; exact inv_eq_conj_of_unitary (hC.apply_mem a b)
  have e : ∀ a b, Pp Cᵀ (-1) (-1) a b = StepsSquareRange.Pab C 1 1 a b := fun a b => by
    ext i j
    simp only [Pp, sig, pw, Matrix.of_apply, transpose_apply, inv, StepsSquareRange.Pab, StepsSquareRange.rankOne,
      StepsSquareRange.rho, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, zpow_one, smul_eq_mul,
      Complex.conj_conj]
    simp only [Complex.star_def]
    ring
  simp only [kap, e]

/-- **`j_ψ` for the right side commutes with the passage of the left colour** (the last assertion of
Lemma 14.20 (c) with the sides exchanged): for `j_ψ(Z) = d^{-1/2} ∑ Z(y, ŷ) R_{ŷy} ψ`, if `𝕐` runs from `1`
to `1` and `ψ` is transparent to the left colour, then `L_{zx} j_ψ = j_ψ L_{zx}[𝕹]`, where `𝕹` is a displacement
wire of the right side carrying the array `κ_{zx}(X) = ∑_{x'} P_{x'x} X P_{x'z}` (`kap Cᵀ (-1) (-1)`,
`kap_transpose_neg`). -/
theorem jmap_comm_other_right [Nonempty ι] {C : Matrix ι ι ℂ} (hC : C.IsHadamard) {n₀ : ℕ} (hn₀ : 0 < n₀)
    (roots : ∀ x y, C x y ^ n₀ = 1) {L R : ι → ι → Matrix Y Y ℂ} (runs : RunsFrom C L R 1 1)
    (transp : ∀ z x, L z x *ᵥ ψ = if z = x then ψ else 0) (N : DisplacementWire A)
    (hmemN : ∀ z x g, kap Cᵀ (-1) (-1) z x (basis N g) ∈ Submodule.span ℂ (Set.range (basis N))) (z x : ι) :
    L z x * jmap R ψ N = jmap R ψ N * compression N Cᵀ (-1) (-1) z x := by
  have cop : (-1 : ℤ).natAbs.Coprime n₀ := by simp
  have runsT : RunsFrom Cᵀ R L (-1) (-1) :=
    (runsFrom_transpose_iff hC hn₀ roots cop cop L R).mpr (by simpa only [neg_neg] using runs)
  have hT : (pw Cᵀ (-1)).IsHadamard := pw_isHadamard hC.transpose hn₀ (fun a b => roots b a) _ cop
  exact jmap_comm_other hT runsT transp N hmemN z x

end SymPlGH.Paper.StepsBaseVectorMap
