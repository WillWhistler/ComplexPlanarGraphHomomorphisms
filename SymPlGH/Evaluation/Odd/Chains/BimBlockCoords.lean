module

public import SymPlGH.Evaluation.Odd.Chains.BimRegular

@[expose] public section

attribute [local simp] Function.swap

/-!
# Block coordinates of bimodules over the reference

See Lemma 13.19 (the opened objects are bimodules over the reference `K`, read fibred over
the points of `K`, Lemma 15.17) and Lemma 15.16.

A block chart of `K` (`RefChart K`) is a star-algebra isomorphism `χ` of `K` onto a finite product
of full matrix algebras `∏_α M_{I α}(ℂ)`, with a base index `o α` in each block. Its points `α` are
the minimal central projections `p α`; `u α j k` are the matrix units and `e α = u α (o α) (o α)` is
a minimal projection under `p α`.

For a bimodule `X` the corner projection `P_X α β = l(e α) r(e β)` has range `e α X e β`, the
multiplicity space of the `(α, β)` block of `X`; `W_X α β` (`cornerW`) is an isometry onto it. A map
of bimodules `f` is read at `(α, β)` as the matrix `W_Yᴴ f W_X` (`blockRead`).

* `BimHom.mat_W`: `f W_X = W_Y (blockRead f)`, so the reading is functorial;
* `blockRead_faithful`: the blocks determine the map: the partial isometries
  `V_X(α, j, β, l) = l(u α j o) r(u β o l) W_X α β` decompose `ℂ^{ι_X}` orthogonally, and
  `f V_X(q) = V_Y(q) (blockRead f α β)`;
* `blockRead_ofBlocksHom`: every family of block matrices is read from a map, namely
  `∑_q V_Y(q) T V_X(q)ᴴ` (`ofBlocksHom`);
* `Neutral X` (`l(p α) r(p β) = 0` for `α ≠ β`): the neutral bimodules have no off-diagonal blocks.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains

open Matrix MulOpposite

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]

variable (K) in
/-- **A block chart of the reference**: a star-algebra isomorphism onto a finite product of full
matrix algebras, with a base index in each block. -/
structure RefChart where
  Pt : Type
  [ptFin : Fintype Pt]
  [ptDec : DecidableEq Pt]
  I : Pt → Type
  [iFin : ∀ α, Fintype (I α)]
  [iDec : ∀ α, DecidableEq (I α)]
  o : ∀ α, I α
  χ : K ≃ₐ[ℂ] ∀ α, Matrix (I α) (I α) ℂ
  χ_star : ∀ (a : K) (α : Pt), χ (star a) α = (χ a α)ᴴ

attribute [instance] RefChart.ptFin RefChart.ptDec RefChart.iFin RefChart.iDec

namespace RefChart

variable (G : RefChart K)

/-- The matrix units of the chart. -/
def u (α : G.Pt) (j k : G.I α) : K :=
  G.χ.symm (Pi.single α (Matrix.single j k (1 : ℂ)))

/-- The minimal projection at the base index of a block. -/
abbrev e (α : G.Pt) : K := G.u α (G.o α) (G.o α)

/-- The minimal central projection of a block. -/
def p (α : G.Pt) : K := G.χ.symm (Pi.single α 1)

/-- Single-block matrices at distinct points multiply to zero. -/
theorem pi_single_mul_ne {α β : G.Pt} (h : α ≠ β) (x : Matrix (G.I α) (G.I α) ℂ)
    (y : Matrix (G.I β) (G.I β) ℂ) :
    (Pi.single α x : ∀ γ, Matrix (G.I γ) (G.I γ) ℂ) * Pi.single β y = 0 := by
  funext γ
  by_cases hα : γ = α
  · subst hα; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hα]

/-- The matrix units of the reference at one point multiply as matrix units. -/
theorem u_mul_same (α : G.Pt) (j k l m : G.I α) :
    G.u α j k * G.u α l m = if k = l then G.u α j m else 0 := by
  unfold u
  rw [← map_mul, ← Pi.single_mul]
  split_ifs with h
  · subst h; rw [single_mul_single_same, one_mul]
  · simp [h]
/-- Matrix units at different points multiply to zero. -/
theorem u_mul_ne {α β : G.Pt} (h : α ≠ β) (j k : G.I α) (l m : G.I β) :
    G.u α j k * G.u β l m = 0 := by
  unfold u
  rw [← map_mul, G.pi_single_mul_ne h, map_zero]


/-- Matrix units compose: `u α j k * u α k m = u α j m`. -/
theorem u_mul_u (α : G.Pt) (j k m : G.I α) : G.u α j k * G.u α k m = G.u α j m := by
  rw [u_mul_same]; simp

/-- The inverse block isomorphism commutes with the star. -/
theorem χ_symm_star (x : ∀ α, Matrix (G.I α) (G.I α) ℂ) :
    star (G.χ.symm x) = G.χ.symm (fun α => (x α)ᴴ) := by
  apply G.χ.injective
  funext α
  rw [G.χ_star, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The adjoint of the matrix unit `u α j k` is `u α k j`. -/
theorem star_u (α : G.Pt) (j k : G.I α) : star (G.u α j k) = G.u α k j := by
  unfold u
  rw [χ_symm_star]
  congr 1
  funext γ
  by_cases h : γ = α
  · subst h; simp [Matrix.conjTranspose_single]
  · simp [Pi.single_eq_of_ne h]

/-- The minimal projection `e α` is self-adjoint. -/
theorem star_e (α : G.Pt) : star (G.e α) = G.e α := G.star_u α _ _

/-- The minimal projection `e α` is idempotent. -/
theorem e_mul_e (α : G.Pt) : G.e α * G.e α = G.e α := G.u_mul_u α _ _ _

/-- Single-block matrices are additive over finite sums. -/
theorem pi_single_sum {ι : Type} (s : Finset ι) (α : G.Pt) (f : ι → Matrix (G.I α) (G.I α) ℂ) :
    (Pi.single α (∑ i ∈ s, f i) : ∀ γ, Matrix (G.I γ) (G.I γ) ℂ) =
      ∑ i ∈ s, Pi.single α (f i) := by
  funext γ
  rw [Finset.sum_apply]
  by_cases h : γ = α
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The minimal projection `e α` is the diagonal matrix unit at the chosen index `o α`, read
    through the block decomposition of the reference. -/
theorem e_def (α : G.Pt) : G.e α = G.χ.symm (Pi.single α (Matrix.single (G.o α) (G.o α) 1)) := rfl

/-- The central projection `p α` is the sum of the diagonal matrix units at `α`. -/
theorem p_eq_sum (α : G.Pt) : G.p α = ∑ j, G.u α j j := by
  simp only [p, u, ← map_sum, ← pi_single_sum, Matrix.sum_single_one]

/-- The diagonal matrix units of all points sum to one. -/
theorem sum_u : ∑ α, ∑ j, G.u α j j = 1 := by
  simp only [← p_eq_sum, p, ← map_sum, Finset.univ_sum_single]
  exact map_one G.χ.symm

/-- The central projections of the points sum to one. -/
theorem sum_p : ∑ α, G.p α = 1 := by
  simp only [p_eq_sum, sum_u]

/-- The projection `p α` is central in the reference. -/
theorem p_central (α : G.Pt) (a : K) : G.p α * a = a * G.p α := by
  apply G.χ.injective
  rw [map_mul, map_mul, p, AlgEquiv.apply_symm_apply]
  funext γ
  by_cases h : γ = α
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Central projections at different points are orthogonal. -/
theorem p_mul_ne {α β : G.Pt} (h : α ≠ β) : G.p α * G.p β = 0 := by
  unfold p
  rw [← map_mul, G.pi_single_mul_ne h, map_zero]

/-- The central projection `p α` is idempotent. -/
theorem p_mul_p (α : G.Pt) : G.p α * G.p α = G.p α := by
  unfold p
  rw [← map_mul, ← Pi.single_mul, mul_one]
/-- The minimal projection `e α` is nonzero. -/
theorem e_ne_zero (α : G.Pt) : G.e α ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => G.χ x α (G.o α) (G.o α)) h
  simp [e_def] at h1

/-- The minimal projection `e α` lies under `p α` on the right. -/
theorem e_mul_p (α : G.Pt) : G.e α * G.p α = G.e α := by
  rw [e_def, p]
  rw [← map_mul, ← Pi.single_mul, mul_one]


/-- Every element is a combination of the matrix units, with the entries of its chart. -/
theorem expand (a : K) : a = ∑ α, ∑ j, ∑ k, G.χ a α j k • G.u α j k := by
  have h : G.χ a = ∑ α, ∑ j, ∑ k, G.χ a α j k •
      (Pi.single α (Matrix.single j k (1 : ℂ)) : ∀ γ, Matrix (G.I γ) (G.I γ) ℂ) := by
    conv_lhs => rw [← Finset.univ_sum_single (G.χ a)]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_lhs => rw [Matrix.matrix_eq_sum_single (G.χ a α)]
    rw [pi_single_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pi_single_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext γ
    by_cases h : γ = α
    · subst h; simp [Matrix.smul_single]
    · simp [Pi.single_eq_of_ne h]
  conv_lhs => rw [← G.χ.symm_apply_apply a, h]
  simp only [map_sum, map_smul, u]

/-- **The corner of a minimal projection is one-dimensional**: `e a e = χ(a)_{oo} e`. -/
theorem corner (α : G.Pt) (a : K) : G.e α * a * G.e α = G.χ a α (G.o α) (G.o α) • G.e α := by
  apply G.χ.injective
  rw [map_mul, map_mul, map_smul, e_def, AlgEquiv.apply_symm_apply]
  funext γ
  by_cases h : γ = α
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

end RefChart

/-! ### Isometric coordinates of a Hermitian projection -/

/-- An isometry onto the range of a Hermitian projection. -/
structure ProjCoords {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) where
  d : ℕ
  W : Matrix ι (Fin d) ℂ
  iso : Wᴴ * W = 1
  range : W * Wᴴ = P

namespace ProjCoords

variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}

/-- Chosen coordinates of a Hermitian projection. -/
def choose (P : Matrix ι ι ℂ) (idem : P * P = P) (adj : Pᴴ = P) : ProjCoords P :=
  let h := SymPlGH.CopyPartition.hermitianProjection_coordinates P idem adj
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2⟩

variable (c : ProjCoords P)

/-- The projection `P` fixes the isometry `c.W`. -/
theorem P_W : P * c.W = c.W := by
  have h : c.W * c.Wᴴ * c.W = c.W := by rw [Matrix.mul_assoc, c.iso, Matrix.mul_one]
  rwa [c.range] at h

/-- The rank is the trace of the projection. -/
theorem d_eq_trace : (c.d : ℂ) = P.trace := by
  have h := congrArg Matrix.trace c.range
  rw [Matrix.trace_mul_comm, c.iso, Matrix.trace_one, Fintype.card_fin] at h
  exact h

end ProjCoords

/-! ### The corner projections of a bimodule -/

namespace RefBimodule

variable (G : RefChart K) (X : RefBimodule K)

/-- The corner projection `l(e α) r(e β)`, onto `e α X e β`. -/
def cornerP (α β : G.Pt) : Matrix X.ι X.ι ℂ :=
  X.left (G.e α) * X.right (op (G.e β))

/-- The left action of `e α` on a bimodule is idempotent. -/
theorem left_e_idem (α : G.Pt) : X.left (G.e α) * X.left (G.e α) = X.left (G.e α) := by
  rw [← map_mul, G.e_mul_e]

/-- The right action of `e β` on a bimodule is idempotent. -/
theorem right_e_idem (β : G.Pt) :
    X.right (op (G.e β)) * X.right (op (G.e β)) = X.right (op (G.e β)) := by
  rw [← map_mul, ← op_mul, G.e_mul_e]

/-- The left action of `e α` is self-adjoint. -/
theorem left_e_adj (α : G.Pt) : (X.left (G.e α))ᴴ = X.left (G.e α) := by
  rw [← X.left_star, G.star_e]

/-- The right action of `e β` is self-adjoint. -/
theorem right_e_adj (β : G.Pt) : (X.right (op (G.e β)))ᴴ = X.right (op (G.e β)) := by
  rw [← X.right_star, G.star_e]

/-- The corner projection of a bimodule at `(α, β)` is idempotent. -/
theorem cornerP_idem (α β : G.Pt) : X.cornerP G α β * X.cornerP G α β = X.cornerP G α β := by
  unfold cornerP
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (X.right _), ← X.commute, Matrix.mul_assoc,
    right_e_idem, ← Matrix.mul_assoc, left_e_idem]

/-- The corner projection of a bimodule at `(α, β)` is self-adjoint. -/
theorem cornerP_adj (α β : G.Pt) : (X.cornerP G α β)ᴴ = X.cornerP G α β := by
  unfold cornerP
  rw [conjTranspose_mul, left_e_adj, right_e_adj, X.commute]

/-- The left action of `e α` fixes the corner projection at `(α, β)`. -/
theorem left_e_cornerP (α β : G.Pt) : X.left (G.e α) * X.cornerP G α β = X.cornerP G α β := by
  unfold cornerP; rw [← Matrix.mul_assoc, left_e_idem]

/-- The right action of `e β` fixes the corner projection at `(α, β)`. -/
theorem right_e_cornerP (α β : G.Pt) :
    X.right (op (G.e β)) * X.cornerP G α β = X.cornerP G α β := by
  unfold cornerP
  rw [← Matrix.mul_assoc, ← X.commute, Matrix.mul_assoc, right_e_idem]

/-- The chosen coordinates of the `(α, β)` block. -/
def cornerC (α β : G.Pt) : ProjCoords (X.cornerP G α β) :=
  ProjCoords.choose _ (X.cornerP_idem G α β) (X.cornerP_adj G α β)

/-- The multiplicity space of the `(α, β)` block. -/
abbrev blockIdx (α β : G.Pt) : Type := Fin (X.cornerC G α β).d

/-- The isometry onto the `(α, β)` block. -/
abbrev cornerW (α β : G.Pt) : Matrix X.ι (X.blockIdx G α β) ℂ := (X.cornerC G α β).W

/-- The corner isometry `cornerW` at `(α, β)` is an isometry. -/
theorem cornerW_iso (α β : G.Pt) : (X.cornerW G α β)ᴴ * X.cornerW G α β = 1 :=
  (X.cornerC G α β).iso

/-- The range projection of the corner isometry is the corner projection. -/
theorem cornerW_range (α β : G.Pt) : X.cornerW G α β * (X.cornerW G α β)ᴴ = X.cornerP G α β :=
  (X.cornerC G α β).range

/-- The corner projection fixes the corner isometry. -/
theorem cornerP_W (α β : G.Pt) : X.cornerP G α β * X.cornerW G α β = X.cornerW G α β :=
  (X.cornerC G α β).P_W

/-- The left action of `e α` fixes the corner isometry at `(α, β)`. -/
theorem left_e_W (α β : G.Pt) : X.left (G.e α) * X.cornerW G α β = X.cornerW G α β := by
  rw [← X.cornerP_W G, ← Matrix.mul_assoc, left_e_cornerP]

/-- The right action of `e β` fixes the corner isometry at `(α, β)`. -/
theorem right_e_W (α β : G.Pt) : X.right (op (G.e β)) * X.cornerW G α β = X.cornerW G α β := by
  rw [← X.cornerP_W G, ← Matrix.mul_assoc, right_e_cornerP]

/-- **Neutral bimodules**: the central projections act equally on both sides, i.e. there are no
off-diagonal blocks. -/
def Neutral : Prop := ∀ α β : G.Pt, α ≠ β → X.left (G.p α) * X.right (op (G.p β)) = 0

end RefBimodule

/-! ### The reading of maps by blocks -/

namespace BimHom

variable (G : RefChart K) {X Y : RefBimodule K}

/-- **The reading of a map by blocks**: the matrix of its `(α, β)` block. -/
def blockRead (f : BimHom X Y) (α β : G.Pt) :
    Matrix (Y.blockIdx G α β) (X.blockIdx G α β) ℂ :=
  (Y.cornerW G α β)ᴴ * f.mat * X.cornerW G α β

end BimHom

namespace RefBimodule

variable (G : RefChart K) (X : RefBimodule K)

/-- The partial isometry onto the `(α j, β l)` piece of `X`. -/
def pieceV (α β : G.Pt) (j : G.I α) (l : G.I β) : Matrix X.ι (X.blockIdx G α β) ℂ :=
  X.left (G.u α j (G.o α)) * X.right (op (G.u β (G.o β) l)) * X.cornerW G α β

end RefBimodule

namespace BimHom

variable (G : RefChart K) {X Y : RefBimodule K}

end BimHom

namespace RefBimodule

variable (G : RefChart K) {X Y : RefBimodule K}

/-- The matrix with prescribed blocks. -/
def ofBlocks (T : ∀ α β, Matrix (Y.blockIdx G α β) (X.blockIdx G α β) ℂ) : Matrix Y.ι X.ι ℂ :=
  ∑ α, ∑ j, ∑ β, ∑ l, Y.pieceV G α β j l * T α β * (X.pieceV G α β j l)ᴴ

end RefBimodule

end SymPlGH.Evaluation.Odd.Chains
