module

public import SymPlGH.Evaluation.Odd.Fine.ComponentFusion
public import SymPlGH.Evaluation.Odd.Fine.GradedMatrix
public import SymPlGH.Evaluation.Odd.Codes.BlockReading

@[expose] public section

attribute [local simp] Function.swap

/-!
# The chart of the host at a unit component and the matching-cut algebra (Lemma 15.16, Lemma 15.17)

Lemma 15.16 (the chart: the fine host `D_R ⊗ D_L` is the algebra of
the cut), Lemma 15.16 (at a component the column is a full matrix algebra),
Lemma 15.17, in a `ℂ`-linear
monoidal category with a dagger read by blocks over the points of the reference (`BlockReading`).

* `GradedHost`: an object `H` with a product `m`, a unit `e` and graded projections `Π_g`
  (self-adjoint, orthogonal, resolving `H`) such that the product of grades `a` and `b` lies in grade
  `a + b`, the unit lies in grade `0`, and the column identity `m^* (1 ⊗ Π_b) m = σ` holds for one
  scalar `σ` (Lemma 15.16 on both factors). Its cup `e m^*` pairs grade `-b` with grade `b`
  (`GradedHost.cup_proj_sym`).
* `blockOp T`: on matrices over `Σ α, Fin (d α) × F α` (the unreduced coordinates: the points `α` of
  the reference, the matrix units of its block `M_(d α)` and the reduced coordinates `F α`), the
  operator acting by `T α β` on the reduced factor of the `(α, β)` block.
* `HostBlockChart B Hs`: the chart of the host read by blocks: unitary reduced coordinates `V α β` of
  the `(α, β)` blocks of `H`, the product read through the comparison at the middle point `γ` equal to
  `w γ` times the contraction of the reduced matrices, with `|w γ|² = d γ ρ` (the weights of the
  reduced blocks are the block sizes of the reference), and the unit read as `ν₁ / w α` times the
  identity of the reduced block `α`.
* `HostBlockChart.gradedProjections`: the grades `Q_g = blockOp (Vᴴ Π_g V)` satisfy the laws of
  `GradedProjections` on the unreduced matrices: the fusion and the unit of the host give the graded
  products and the unit, and the column identity read through the comparisons over all middle points
  gives the Gram identity. `HostBlockChart.matchingCutAlgebra` is the resulting `MatchingCutAlgebra`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Odd.Selection
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

/-- The adjoint of a tensor product of maps is the tensor product of the adjoints. -/
theorem adjoint_tensorHom' {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    D.adjoint (f ⊗ₘ g) = D.adjoint f ⊗ₘ D.adjoint g := by
  rw [MonoidalCategory.tensorHom_def, D.adjoint_comp, D.adjoint_whiskerRight, D.adjoint_whiskerLeft]
  exact (MonoidalCategory.tensorHom_def' _ _).symm

variable (D) in
/-- **A graded host** (Lemma 15.16 on both factors, Lemma 15.16): an object with a product and a unit
and graded projections, the product of grades `a`, `b` in grade `a + b`, the unit in grade `0`, and
the column identity `m^* (1 ⊗ Π_b) m = σ`. -/
structure GradedHost (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  H : C
  mul : H ⊗ H ⟶ H
  unit : 𝟙_ C ⟶ H
  proj : G → (H ⟶ H)
  adj : ∀ g, D.adjoint (proj g) = proj g
  orth : ∀ g h, proj g ≫ proj h = if g = h then proj g else 0
  sum : ∑ g, proj g = 𝟙 H
  fusion : ∀ a b, (proj a ⊗ₘ proj b) ≫ mul ≫ proj (a + b) = (proj a ⊗ₘ proj b) ≫ mul
  unit_zero : unit ≫ proj 0 = unit
  σ : ℂ
  column : ∀ b, D.adjoint mul ≫ (H ◁ proj b) ≫ mul = σ • 𝟙 H

namespace GradedHost

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G)

/-- The cup `e m^*` of the host. -/
def cup : 𝟙_ C ⟶ Hs.H ⊗ Hs.H := Hs.unit ≫ D.adjoint Hs.mul

/-- The coproduct form of the fusion: `Π_(a+b) m^* (Π_a ⊗ Π_b) = m^* (Π_a ⊗ Π_b)`. -/
theorem copy_fusion (a b : G) :
    Hs.proj (a + b) ≫ D.adjoint Hs.mul ≫ (Hs.proj a ⊗ₘ Hs.proj b) =
      D.adjoint Hs.mul ≫ (Hs.proj a ⊗ₘ Hs.proj b) := by
  have h := congrArg D.adjoint (Hs.fusion a b)
  simp only [D.adjoint_comp, adjoint_tensorHom', Hs.adj, Category.assoc] at h
  exact h

/-- The cup vanishes on grades `a`, `c` with `a + c ≠ 0`. -/
theorem cup_proj_zero {a c : G} (h : a + c ≠ 0) : Hs.cup ≫ (Hs.proj a ⊗ₘ Hs.proj c) = 0 := by
  unfold cup
  rw [← Hs.unit_zero]
  simp only [Category.assoc]
  rw [← Hs.copy_fusion a c, ← Category.assoc (Hs.proj 0), Hs.orth, ite_eq_right (Ne.symm h), Limits.zero_comp,
    Limits.comp_zero]

/-- **The cup pairs grade `-b` with grade `b`**: `η (Π_(-b) ⊗ 1) = η (Π_(-b) ⊗ Π_b) = η (1 ⊗ Π_b)`. -/
theorem cup_proj_sym (b : G) :
    Hs.cup ≫ (Hs.proj (-b) ⊗ₘ Hs.proj b) = Hs.cup ≫ (Hs.H ◁ Hs.proj b) := by
  rw [← MonoidalCategory.id_tensorHom, ← Hs.sum, CategoryTheory.sum_tensor, Preadditive.comp_sum,
    Finset.sum_eq_single (-b)]
  · intro a _ ha
    exact Hs.cup_proj_zero (fun h => ha (eq_neg_of_add_eq_zero_left h))
  · intro h; exact absurd (Finset.mem_univ _) h

end GradedHost

section BlockOps

variable {P : Type} [Fintype P] [DecidableEq P] (d : P → ℕ) (F : P → Type) [∀ α, Fintype (F α)]
  [∀ α, DecidableEq (F α)]

/-- **The unreduced coordinates**: a point `α` of the reference, a matrix unit index of its block
`M_(d α)` and a reduced coordinate. -/
abbrev BlockCoord := Σ α : P, Fin (d α) × F α

variable {d F}

/-- The reduced vector of the `(i, j)` matrix unit of the `(α, β)` block of a matrix. -/
def blk (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) (α : P) (i : Fin (d α)) (β : P)
    (j : Fin (d β)) : F α × F β → ℂ :=
  fun s => x ⟨α, (i, s.1)⟩ ⟨β, (j, s.2)⟩

/-- The entry of the block of `x` at `(α, i)`, `(β, j)` at `s` is the entry of `x` at `⟨α, (i,
    s.1)⟩`, `⟨β, (j, s.2)⟩`. -/
theorem blk_apply (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) (α : P) (i : Fin (d α)) (β : P)
    (j : Fin (d β)) (s : F α × F β) : blk x α i β j s = x ⟨α, (i, s.1)⟩ ⟨β, (j, s.2)⟩ := rfl

/-- Matrices in block coordinates are determined by their blocks. -/
theorem ext_blk {x y : Matrix (BlockCoord d F) (BlockCoord d F) ℂ}
    (h : ∀ α i β j, blk x α i β j = blk y α i β j) : x = y := by
  ext ⟨α, i, a⟩ ⟨β, j, b⟩
  exact congrFun (h α i β j) (a, b)

/-- **The block operator** of a family `T α β` of operators on the reduced blocks. -/
def blockOp (T : ∀ α β, Matrix (F α × F β) (F α × F β) ℂ) :
    Matrix (BlockCoord d F) (BlockCoord d F) ℂ →ₗ[ℂ] Matrix (BlockCoord d F) (BlockCoord d F) ℂ where
  toFun x := Matrix.of fun p q => ∑ r : F p.1 × F q.1, T p.1 q.1 (p.2.2, q.2.2) r *
    x ⟨p.1, (p.2.1, r.1)⟩ ⟨q.1, (q.2.1, r.2)⟩
  map_add' x y := by
    ext p q
    simp only [Matrix.of_apply, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext p q
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring

/-- The blocks of `blockOp T x` are the blocks of `x` transformed by `T`. -/
theorem blk_blockOp (T : ∀ α β, Matrix (F α × F β) (F α × F β) ℂ)
    (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) (α : P) (i : Fin (d α)) (β : P) (j : Fin (d β)) :
    blk (blockOp T x) α i β j = T α β *ᵥ blk x α i β j := by
  funext s
  rfl

/-- Block operators compose blockwise. -/
theorem blockOp_comp (T S : ∀ α β, Matrix (F α × F β) (F α × F β) ℂ)
    (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) :
    blockOp T (blockOp S x) = blockOp (fun α β => T α β * S α β) x := by
  apply ext_blk
  intro α i β j
  rw [blk_blockOp, blk_blockOp, blk_blockOp, Matrix.mulVec_mulVec]

/-- The block operator of identities is the identity. -/
theorem blockOp_one (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) :
    blockOp (fun _ _ => 1) x = x := by
  apply ext_blk
  intro α i β j
  rw [blk_blockOp, Matrix.one_mulVec]

/-- Block operators are additive. -/
theorem blockOp_sum {κ : Type} (s : Finset κ) (T : κ → ∀ α β, Matrix (F α × F β) (F α × F β) ℂ)
    (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) :
    ∑ k ∈ s, blockOp (T k) x = blockOp (fun α β => ∑ k ∈ s, T k α β) x := by
  apply ext_blk
  intro α i β j
  rw [blk_blockOp, Matrix.sum_mulVec]
  funext t
  simp only [blk_apply, Matrix.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => congrFun (blk_blockOp (T c) x α i β j) t

/-- Block operators depend only on the blocks. -/
theorem blockOp_congr {T S : ∀ α β, Matrix (F α × F β) (F α × F β) ℂ} (h : ∀ α β, T α β = S α β)
    (x : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) : blockOp T x = blockOp S x := by
  have : T = S := funext fun α => funext fun β => h α β
  rw [this]

/-- The Hilbert–Schmidt form of two matrices, block by block. -/
theorem trace_conjTranspose_mul_blk (x y : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) :
    (xᴴ * y).trace = ∑ α, ∑ i, ∑ β, ∑ j, ∑ s, star (blk x α i β j s) * blk y α i β j s := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, blk_apply]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- The adjoint of `T` moves across the inner product. -/
theorem star_dotProduct_mulVec {n : Type} [Fintype n] (T : Matrix n n ℂ) (u v : n → ℂ) :
    ∑ s, star ((T *ᵥ u) s) * v s = ∑ s, star (u s) * ((Tᴴ) *ᵥ v) s := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

/-- A block operator of self-adjoint blocks is self-adjoint for the Hilbert–Schmidt form. -/
theorem blockOp_selfAdjoint (T : ∀ α β, Matrix (F α × F β) (F α × F β) ℂ) (hT : ∀ α β, (T α β)ᴴ = T α β)
    (x y : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) :
    ((blockOp T x)ᴴ * y).trace = (xᴴ * blockOp T y).trace := by
  rw [trace_conjTranspose_mul_blk, trace_conjTranspose_mul_blk]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => ?_
  rw [blk_blockOp, blk_blockOp, star_dotProduct_mulVec, hT]

/-- The tensor of two reduced vectors. -/
def kvec {X Y : Type} (u : X → ℂ) (v : Y → ℂ) : X × Y → ℂ := fun q => u q.1 * v q.2

/-- `A ⊗ₖ B` acts on `u ⊗ v` factorwise. -/
theorem kronecker_mulVec_kvec {X Y : Type} [Fintype X] [Fintype Y] (A : Matrix X X ℂ)
    (B : Matrix Y Y ℂ) (u : X → ℂ) (v : Y → ℂ) : (A ⊗ₖ B) *ᵥ kvec u v = kvec (A *ᵥ u) (B *ᵥ v) := by
  funext q
  simp only [kvec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **The contraction of the reduced blocks** `(α, γ)` and `(γ, β)` at the middle point `γ`. -/
def contrMat (F : P → Type) [∀ α, Fintype (F α)] [∀ α, DecidableEq (F α)] (α γ β : P) :
    Matrix (F α × F β) ((F α × F γ) × (F γ × F β)) ℂ :=
  Matrix.of fun p q => if p.1 = q.1.1 ∧ q.1.2 = q.2.1 ∧ p.2 = q.2.2 then 1 else 0

/-- The contraction matrix sends `u ⊗ v` to the matrix product over the middle index. -/
theorem contrMat_mulVec_kvec (α γ β : P) (u : F α × F γ → ℂ) (v : F γ × F β → ℂ) (p : F α × F β) :
    (contrMat F α γ β *ᵥ kvec u v) p = ∑ c, u (p.1, c) * v (c, p.2) := by
  simp only [contrMat, kvec, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single p.1]
  · rw [Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c, Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro c' _ hc; simp [Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    simp [Ne.symm ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The product of two matrices, block by block**: the contraction over the middle points and
matrix units. -/
theorem blk_mul (x y : Matrix (BlockCoord d F) (BlockCoord d F) ℂ) (α : P) (i : Fin (d α)) (β : P)
    (j : Fin (d β)) :
    blk (x * y) α i β j =
      ∑ γ, ∑ k, contrMat F α γ β *ᵥ kvec (blk x α i γ k) (blk y γ k β j) := by
  funext s
  simp only [Finset.sum_apply, contrMat_mulVec_kvec, blk_apply, Matrix.mul_apply, Fintype.sum_sigma,
    Fintype.sum_prod_type]

end BlockOps

section Gram

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [AddCommGroup G] [Fintype G]
  [DecidableEq G]

/-- **The Gram sum of a self-adjoint projection in matrix units** is the partial trace
`(u, v) ↦ ∑_r (Q E_(r u))_(r v)`. -/
theorem GradedLaws.gram_eq (P : GradedLaws ι G) (b : G) :
    ∑ i, ∑ j, (P.Q b (single i j 1))ᴴ * P.Q b (single i j 1) =
      Matrix.of fun u v => ∑ r, P.Q b (single r u 1) r v := by
  have entry : ∀ (X : Matrix ι ι ℂ) (r u : ι), ((single r u (1 : ℂ))ᴴ * X).trace = X r u := by
    intro X r u
    rw [conjTranspose_single_one]
    simp [Matrix.trace, Matrix.mul_apply, single_apply, ite_and]
  have F2 : ∀ p q r u, star (P.Q b (single p q 1) r u) = P.Q b (single r u 1) p q := by
    intro p q r u
    rw [← entry (P.Q b (single p q 1)) r u, ← trace_conjTranspose, conjTranspose_mul,
      conjTranspose_conjTranspose, P.selfAdjoint, entry]
  have step : ∀ i j r u v, star (P.Q b (single i j 1) r u) * P.Q b (single i j 1) r v =
      P.Q b (single r u 1) i j * star (P.Q b (single r v 1) i j) := by
    intro i j r u v
    rw [F2, ← F2 i j r v, star_star]
  have tr : ∀ r u v, ∑ i, ∑ j, P.Q b (single r u 1) i j * star (P.Q b (single r v 1) i j) =
      P.Q b (single r u 1) r v := by
    intro r u v
    have h : ∑ i, ∑ j, P.Q b (single r u 1) i j * star (P.Q b (single r v 1) i j) =
        ((P.Q b (single r v 1))ᴴ * P.Q b (single r u 1)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [h, P.selfAdjoint, GradedLaws.idem, entry]
  have reorder : ∀ f : ι → ι → ι → ℂ, ∑ i, ∑ j, ∑ r, f i j r = ∑ r, ∑ i, ∑ j, f i j r := by
    intro f
    calc ∑ i, ∑ j, ∑ r, f i j r = ∑ i, ∑ r, ∑ j, f i j r :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  ext u v
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, step]
  rw [reorder]
  exact Finset.sum_congr rfl fun r _ => tr r u v

end Gram


/-- The identity of the reduced block `α`, as a column. -/
def oneColumn {Y : Type} [DecidableEq Y] : Matrix (Y × Y) Unit ℂ :=
  Matrix.of fun p _ => if p.1 = p.2 then 1 else 0

variable (B : Codes.BlockReading D)

/-- The column of ones on the unit at a point. -/
def unitColumn (α : B.Pt) : Matrix (B.idx (𝟙_ C) α α) Unit ℂ := Matrix.of fun _ _ => 1

/-- **The chart of the host read by blocks** (Lemma 15.16, Lemma 15.17): unitary reduced
coordinates of the blocks of the host, the product read at the middle point `γ` as `w γ` times the
contraction of the reduced blocks, with `|w γ|² = d γ ρ`, and the unit read as `ν₁ / w α` times the
identity of the reduced block `α`. The unreduced coordinates are `Σ α, Fin (d α) × F α`. -/
structure HostBlockChart {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (Hs : GradedHost D G) where
  d : B.Pt → ℕ
  F : B.Pt → Type
  [fin : ∀ α, Fintype (F α)]
  [dec : ∀ α, DecidableEq (F α)]
  V : ∀ α β, Matrix (B.idx Hs.H α β) (F α × F β) ℂ
  V_iso : ∀ α β, (V α β)ᴴ * V α β = 1
  V_coiso : ∀ α β, V α β * (V α β)ᴴ = 1
  w : B.Pt → ℂ
  w_ne : ∀ γ, w γ ≠ 0
  ρ : ℝ
  ρ_pos : 0 < ρ
  w_norm : ∀ γ, star (w γ) * w γ = (d γ : ℂ) * ρ
  chart_mul : ∀ α γ β, (V α β)ᴴ * (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) * (V α γ ⊗ₖ V γ β) =
    w γ • contrMat F α γ β
  ν₁ : ℂ
  ν₁_ne : ν₁ ≠ 0
  chart_one : ∀ α, (V α α)ᴴ * B.read Hs.unit α α * unitColumn B α = (ν₁ / w α) • oneColumn

namespace HostBlockChart

attribute [instance] HostBlockChart.fin HostBlockChart.dec

variable {B} {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {Hs : GradedHost D G}
  (K : HostBlockChart B Hs)

/-- The block reading of the zero map is zero. -/
theorem read_zero {X Y : C} (α β : B.Pt) : B.read (0 : X ⟶ Y) α β = 0 := by
  have h := B.read_add (0 : X ⟶ Y) 0 α β
  rw [add_zero] at h
  simpa using h

/-- The block reading of a finite sum is the sum. -/
theorem read_sum {X Y : C} {κ : Type} (s : Finset κ) (f : κ → (X ⟶ Y)) (α β : B.Pt) :
    B.read (∑ k ∈ s, f k) α β = ∑ k ∈ s, B.read (f k) α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact read_zero α β
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, B.read_add, ih]

/-- The grade projection `Π_g` on the reduced block `(α, β)`. -/
def M (g : G) (α β : B.Pt) : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ :=
  (K.V α β)ᴴ * B.read (Hs.proj g) α β * K.V α β

/-- Compression by the chart isometry is multiplicative. -/
theorem conj_mul (α β : B.Pt) (X Y : Matrix (B.idx Hs.H α β) (B.idx Hs.H α β) ℂ) :
    (K.V α β)ᴴ * X * K.V α β * ((K.V α β)ᴴ * Y * K.V α β) = (K.V α β)ᴴ * (X * Y) * K.V α β := by
  calc _ = (K.V α β)ᴴ * X * (K.V α β * (K.V α β)ᴴ) * Y * K.V α β := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [K.V_coiso, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- The grade projections of the chart at a point are orthogonal idempotents. -/
theorem M_mul (g h : G) (α β : B.Pt) :
    K.M g α β * K.M h α β = if g = h then K.M g α β else 0 := by
  unfold M
  rw [K.conj_mul, ← B.read_comp, Hs.orth h g]
  by_cases e : g = h
  · subst e; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (Ne.symm e), ite_eq_right e, read_zero, Matrix.mul_zero, Matrix.zero_mul]

/-- The grade projections of the chart sum to one at each pair of points. -/
theorem M_sum (α β : B.Pt) : ∑ g, K.M g α β = 1 := by
  unfold M
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← read_sum, Hs.sum, B.read_id, Matrix.mul_one, K.V_iso]

/-- The grade projections of the chart at a point are Hermitian. -/
theorem M_herm (g : G) (α β : B.Pt) : (K.M g α β)ᴴ = K.M g α β := by
  unfold M
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← B.read_adjoint, Hs.adj,
    Matrix.mul_assoc]

/-- Compression by a Kronecker product of isometries is the Kronecker product of the compressions. -/
theorem kron_conj {X Y X' Y' : Type} [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (A : Matrix X X' ℂ) (A' : Matrix Y Y' ℂ) (P : Matrix X X ℂ) (P' : Matrix Y Y ℂ) :
    (A ⊗ₖ A')ᴴ * (P ⊗ₖ P') * (A ⊗ₖ A') = (Aᴴ * P * A) ⊗ₖ (A'ᴴ * P' * A') := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

/-- The Kronecker product of two chart isometries is a coisometry. -/
theorem kron_coiso (α γ β : B.Pt) :
    (K.V α γ ⊗ₖ K.V γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, K.V_coiso, K.V_coiso, one_kronecker_one]

/-- The Kronecker product of two chart isometries is an isometry. -/
theorem kron_iso (α γ β : B.Pt) :
    (K.V α γ ⊗ₖ K.V γ β)ᴴ * (K.V α γ ⊗ₖ K.V γ β) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, K.V_iso, K.V_iso, one_kronecker_one]

/-- The product read at the middle point `γ`, in the reduced coordinates. -/
theorem read_mul_cmp (α γ β : B.Pt) :
    B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β =
      K.V α β * (K.w γ • contrMat K.F α γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ := by
  rw [← K.chart_mul]
  calc B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β
      = (K.V α β * (K.V α β)ᴴ) * (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
          ((K.V α γ ⊗ₖ K.V γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ) := by
        rw [K.V_coiso, K.kron_coiso, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **The fusion of the grades in the reduced blocks** (Lemma 15.16): the product of grades `a` and
`b`, contracted at the middle point `γ`, lies in grade `a + b`. -/
theorem fusion (a b : G) (α γ β : B.Pt) :
    K.M (a + b) α β * contrMat K.F α γ β * (K.M a α γ ⊗ₖ K.M b γ β) =
      contrMat K.F α γ β * (K.M a α γ ⊗ₖ K.M b γ β) := by
  have h := congrArg (fun f => B.read f α β * B.cmp Hs.H Hs.H α γ β) (Hs.fusion a b)
  simp only [B.read_comp, Matrix.mul_assoc] at h
  rw [B.read_tensor] at h
  have h' : B.read (Hs.proj (a + b)) α β * (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
      (B.read (Hs.proj a) α γ ⊗ₖ B.read (Hs.proj b) γ β) =
      (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
        (B.read (Hs.proj a) α γ ⊗ₖ B.read (Hs.proj b) γ β) := by
    simpa only [Matrix.mul_assoc] using h
  rw [K.read_mul_cmp] at h'
  have e := congrArg (fun X => (K.V α β)ᴴ * X * (K.V α γ ⊗ₖ K.V γ β)) h'
  simp only at e
  have lhs : (K.V α β)ᴴ * (B.read (Hs.proj (a + b)) α β *
      (K.V α β * (K.w γ • contrMat K.F α γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ) *
        (B.read (Hs.proj a) α γ ⊗ₖ B.read (Hs.proj b) γ β)) * (K.V α γ ⊗ₖ K.V γ β) =
      K.w γ • (K.M (a + b) α β * contrMat K.F α γ β * (K.M a α γ ⊗ₖ K.M b γ β)) := by
    rw [M, M, M, ← kron_conj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have rhs : (K.V α β)ᴴ * (K.V α β * (K.w γ • contrMat K.F α γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ *
        (B.read (Hs.proj a) α γ ⊗ₖ B.read (Hs.proj b) γ β)) * (K.V α γ ⊗ₖ K.V γ β) =
      K.w γ • (contrMat K.F α γ β * (K.M a α γ ⊗ₖ K.M b γ β)) := by
    rw [M, M, ← kron_conj]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (K.V α β)ᴴ, K.V_iso, Matrix.one_mul]
  rw [lhs, rhs] at e
  exact smul_right_injective _ (K.w_ne γ) e

/-- **The unit lies in grade `0`**, in the reduced block `α`. -/
theorem M_zero_one (α : B.Pt) : K.M 0 α α * oneColumn = oneColumn := by
  have hc : K.ν₁ / K.w α ≠ 0 := div_ne_zero K.ν₁_ne (K.w_ne α)
  have e : K.M 0 α α * ((K.V α α)ᴴ * B.read Hs.unit α α * unitColumn B α) =
      (K.V α α)ᴴ * B.read Hs.unit α α * unitColumn B α := by
    unfold M
    calc (K.V α α)ᴴ * B.read (Hs.proj 0) α α * K.V α α * ((K.V α α)ᴴ * B.read Hs.unit α α *
          unitColumn B α)
        = (K.V α α)ᴴ * B.read (Hs.proj 0) α α * (K.V α α * (K.V α α)ᴴ) * B.read Hs.unit α α *
            unitColumn B α := by simp only [Matrix.mul_assoc]
      _ = (K.V α α)ᴴ * (B.read (Hs.proj 0) α α * B.read Hs.unit α α) * unitColumn B α := by
          rw [K.V_coiso, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← B.read_comp, Hs.unit_zero]
  rw [K.chart_one, Matrix.mul_smul] at e
  exact smul_right_injective _ hc e

/-- The identity of a reduced block, as a vector. -/
def oneVec (Y : Type) [DecidableEq Y] : Y × Y → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- A matrix times a column is the matrix-vector product. -/
theorem mul_column_apply {X Y : Type} [Fintype Y] (A : Matrix X Y ℂ) (f : Y → ℂ) (x : X) :
    (A * Matrix.of fun y (_ : Unit) => f y) x () = (A *ᵥ f) x := by
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The grade zero projection fixes the identity vector at each point. -/
theorem M_zero_oneVec (α : B.Pt) : K.M 0 α α *ᵥ oneVec (K.F α) = oneVec (K.F α) := by
  have h := K.M_zero_one α
  funext p
  have hp := congrFun (congrFun h p) ()
  change (K.M 0 α α * Matrix.of fun y (_ : Unit) => oneVec (K.F α) y) p () = oneVec (K.F α) p at hp
  rwa [mul_column_apply] at hp

/-- **The column identity in the reduced blocks** (Lemma 15.16): read through the comparisons over all
middle points, `m^* (1 ⊗ Π_b) m = σ` is the `d`-weighted partial trace of the grade. -/
theorem column (b : G) (α β : B.Pt) :
    ∑ γ, ((K.d γ : ℂ) * K.ρ) • (contrMat K.F α γ β *
      ((1 : Matrix (K.F α × K.F γ) (K.F α × K.F γ) ℂ) ⊗ₖ K.M b γ β) * (contrMat K.F α γ β)ᴴ) =
      Hs.σ • (1 : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ) := by
  have h := congrArg (fun f => B.read f α β) (Hs.column b)
  simp only [B.read_comp, B.read_smul, B.read_id, B.read_adjoint] at h
  have hw : ∀ γ, B.read (Hs.H ◁ Hs.proj b) α β * B.cmp Hs.H Hs.H α γ β =
      B.cmp Hs.H Hs.H α γ β * ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ
        B.read (Hs.proj b) γ β) := by
    intro γ
    rw [← MonoidalCategory.id_tensorHom, B.read_tensor, B.read_id]
  have hsplit : B.read (Hs.H ◁ Hs.proj b) α β = ∑ γ, B.cmp Hs.H Hs.H α γ β *
      ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ B.read (Hs.proj b) γ β) *
        (B.cmp Hs.H Hs.H α γ β)ᴴ := by
    calc B.read (Hs.H ◁ Hs.proj b) α β = B.read (Hs.H ◁ Hs.proj b) α β *
          ∑ γ, B.cmp Hs.H Hs.H α γ β * (B.cmp Hs.H Hs.H α γ β)ᴴ := by
          rw [B.cmp_complete, Matrix.mul_one]
      _ = _ := by
          rw [Matrix.mul_sum]
          exact Finset.sum_congr rfl fun γ _ => by rw [← Matrix.mul_assoc, hw]
  have key : ∀ γ, (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β) *
      ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ B.read (Hs.proj b) γ β) *
        (B.read Hs.mul α β * B.cmp Hs.H Hs.H α γ β)ᴴ =
      K.V α β * ((star (K.w γ) * K.w γ) • (contrMat K.F α γ β *
        ((1 : Matrix (K.F α × K.F γ) (K.F α × K.F γ) ℂ) ⊗ₖ K.M b γ β) * (contrMat K.F α γ β)ᴴ)) *
        (K.V α β)ᴴ := by
    intro γ
    have hc : ∀ Z : Matrix ((K.F α × K.F γ) × (K.F γ × K.F β)) (K.F α × K.F β) ℂ,
        (K.V α γ ⊗ₖ K.V γ β)ᴴ * (((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ
          B.read (Hs.proj b) γ β) * ((K.V α γ ⊗ₖ K.V γ β) * Z)) =
        ((1 : Matrix (K.F α × K.F γ) (K.F α × K.F γ) ℂ) ⊗ₖ K.M b γ β) * Z := by
      intro Z
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, kron_conj, Matrix.mul_one, K.V_iso]
      rfl
    have hc' : (K.V α γ ⊗ₖ K.V γ β)ᴴ * ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ
        B.read (Hs.proj b) γ β) * (K.V α γ ⊗ₖ K.V γ β) =
        (1 : Matrix (K.F α × K.F γ) (K.F α × K.F γ) ℂ) ⊗ₖ K.M b γ β := by
      rw [kron_conj, Matrix.mul_one, K.V_iso]
      rfl
    rw [K.read_mul_cmp, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    calc K.V α β * (K.w γ • contrMat K.F α γ β) * (K.V α γ ⊗ₖ K.V γ β)ᴴ *
          ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ B.read (Hs.proj b) γ β) *
          ((K.V α γ ⊗ₖ K.V γ β) * ((K.w γ • contrMat K.F α γ β)ᴴ * (K.V α β)ᴴ))
        = K.V α β * (K.w γ • contrMat K.F α γ β) * ((K.V α γ ⊗ₖ K.V γ β)ᴴ *
          ((1 : Matrix (B.idx Hs.H α γ) (B.idx Hs.H α γ) ℂ) ⊗ₖ B.read (Hs.proj b) γ β) *
          (K.V α γ ⊗ₖ K.V γ β)) * ((K.w γ • contrMat K.F α γ β)ᴴ * (K.V α β)ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hc', conjTranspose_smul]
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  have total : B.read Hs.mul α β * B.read (Hs.H ◁ Hs.proj b) α β * (B.read Hs.mul α β)ᴴ =
      K.V α β * (∑ γ, ((K.d γ : ℂ) * K.ρ) • (contrMat K.F α γ β *
        ((1 : Matrix (K.F α × K.F γ) (K.F α × K.F γ) ℂ) ⊗ₖ K.M b γ β) * (contrMat K.F α γ β)ᴴ)) *
        (K.V α β)ᴴ := by
    rw [hsplit, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun γ _ => ?_
    have k := key γ
    rw [K.w_norm] at k
    rw [← k, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [total] at h
  have e := congrArg (fun X => (K.V α β)ᴴ * X * K.V α β) h
  have l : ∀ X : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ,
      (K.V α β)ᴴ * (K.V α β * X * (K.V α β)ᴴ) * K.V α β = X := by
    intro X
    simp only [Matrix.mul_assoc]
    rw [K.V_iso, Matrix.mul_one, ← Matrix.mul_assoc, K.V_iso, Matrix.one_mul]
  have r : (K.V α β)ᴴ * (Hs.σ • (1 : Matrix (B.idx Hs.H α β) (B.idx Hs.H α β) ℂ)) * K.V α β =
      Hs.σ • (1 : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ) := by
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, K.V_iso]
  simp only [l, r] at e
  exact e

/-- The blocks of the zero matrix are zero. -/
theorem blk_zero (α : B.Pt) (i : Fin (K.d α)) (β : B.Pt) (j : Fin (K.d β)) :
    blk (0 : Matrix (BlockCoord K.d K.F) (BlockCoord K.d K.F) ℂ) α i β j = 0 := rfl

/-- The off-diagonal blocks of the identity are zero. -/
theorem blk_one_ne {α β : B.Pt} (h : α ≠ β) (i : Fin (K.d α)) (j : Fin (K.d β)) :
    blk (1 : Matrix (BlockCoord K.d K.F) (BlockCoord K.d K.F) ℂ) α i β j = 0 := by
  funext s
  simp [blk_apply, h]

/-- The diagonal block of the identity at `(α, i)`, `(α, j)` is the identity vector when `i = j`,
    and `0` otherwise. -/
theorem blk_one_self (α : B.Pt) (i j : Fin (K.d α)) :
    blk (1 : Matrix (BlockCoord K.d K.F) (BlockCoord K.d K.F) ℂ) α i α j =
      if i = j then oneVec (K.F α) else 0 := by
  funext s
  by_cases h : i = j
  · subst h; simp [blk_apply, Matrix.one_apply, oneVec]
  · simp [blk_apply, h]

/-- The block operator of zeros is zero. -/
theorem blockOp_zero (x : Matrix (BlockCoord K.d K.F) (BlockCoord K.d K.F) ℂ) :
    blockOp (fun α β => (0 : Matrix (K.F α × K.F β) (K.F α × K.F β) ℂ)) x = 0 := by
  apply ext_blk
  intro α i β j
  rw [blk_blockOp, Matrix.zero_mulVec, blk_zero]

/-- **The graded laws of the cut algebra in the unreduced chart.** -/
def gradedLaws : GradedLaws (BlockCoord K.d K.F) G where
  Q g := blockOp (K.M g)
  comp g h x := by
    rw [blockOp_comp]
    by_cases e : g = h
    · subst e
      rw [ite_eq_left rfl]
      exact blockOp_congr (fun α β => by rw [K.M_mul, ite_eq_left rfl]) x
    · rw [ite_eq_right e, blockOp_congr (fun α β => by rw [K.M_mul, ite_eq_right e]) x, K.blockOp_zero]
  sum x := by
    rw [blockOp_sum, blockOp_congr (fun α β => K.M_sum α β) x, blockOp_one]
  selfAdjoint g x y := blockOp_selfAdjoint _ (K.M_herm g) x y
  mul a b x y := by
    apply ext_blk
    intro α i β j
    rw [blk_blockOp, blk_mul, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [blk_blockOp, blk_blockOp, ← kronecker_mulVec_kvec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      K.fusion, ← Matrix.mulVec_mulVec]
  one := by
    apply ext_blk
    intro α i β j
    rw [blk_blockOp]
    by_cases hαβ : α = β
    · subst hαβ
      rw [K.blk_one_self]
      by_cases hij : i = j
      · rw [ite_eq_left hij, K.M_zero_oneVec]
      · rw [ite_eq_right hij, Matrix.mulVec_zero]
    · rw [K.blk_one_ne hαβ, Matrix.mulVec_zero]

/-- The grade projections of the graded laws are block operators. -/
theorem gradedLaws_Q (g : G) : K.gradedLaws.Q g = blockOp (K.M g) := rfl

/-- The partial trace of the grade `b` over the reduced block of the middle point. -/
theorem column_entry (b : G) (β : B.Pt) (c c' : K.F β) :
    ∑ γ, ((K.d γ : ℂ) * K.ρ) * ∑ e : K.F γ, K.M b γ β (e, c) (e, c') =
      Hs.σ * (if c = c' then 1 else 0) := by
  have h := congrFun (congrFun (K.column b β β) (c, c)) (c, c')
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Prod.mk.injEq,
    true_and] at h
  rw [← h]
  refine Finset.sum_congr rfl fun γ _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, contrMat, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  simp [ite_and, apply_ite (starRingEnd ℂ), Finset.sum_ite_eq, Finset.sum_ite_eq']

/-- **The Gram identity of every grade in matrix units** (Lemma 15.16, Lemma 15.17), from the column
identity read through the comparisons. -/
theorem gramUnits (b : G) :
    ∑ i, ∑ j, (K.gradedLaws.Q b (single i j 1))ᴴ * K.gradedLaws.Q b (single i j 1) =
      (Hs.σ / K.ρ) • (1 : Matrix (BlockCoord K.d K.F) (BlockCoord K.d K.F) ℂ) := by
  rw [GradedLaws.gram_eq]
  have hρ : (K.ρ : ℂ) ≠ 0 := by exact_mod_cast K.ρ_pos.ne'
  ext ⟨β, j, c⟩ ⟨β', j', c'⟩
  simp only [Matrix.of_apply, gradedLaws_Q, Matrix.smul_apply, smul_eq_mul]
  have inner : ∀ (γ : B.Pt) (k : Fin (K.d γ)) (e : K.F γ),
      blockOp (K.M b) (single (⟨γ, (k, e)⟩ : BlockCoord K.d K.F) ⟨β, (j, c)⟩ 1) ⟨γ, (k, e)⟩
        ⟨β', (j', c')⟩ =
      if h : β' = β then (if j' = h ▸ j then K.M b γ β' (e, c') (e, h ▸ c) else 0) else 0 := by
    intro γ k e
    by_cases h : β' = β
    · subst h
      simp only [blockOp, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, single_apply,
        Sigma.mk.inj_iff, heq_iff_eq, Prod.mk.injEq, true_and, dite_true]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single e, Finset.sum_eq_single c]
      · by_cases hj : j' = j
        · simp [hj]
        · simp [hj, Ne.symm hj]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hn; exact absurd (Finset.mem_univ _) hn
      · intro z _ hz; simp [Ne.symm hz]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · simp [blockOp, single_apply, h, Ne.symm h]
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type, inner]
  by_cases h : β' = β
  · subst h
    have hcol := K.column_entry b β' c' c
    simp only [dite_true, Matrix.one_apply, Sigma.mk.inj_iff, heq_iff_eq, Prod.mk.injEq, true_and]
    by_cases hj : j' = j
    · subst hj
      simp only [ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e2 : ∀ (S : B.Pt → ℂ) (δ : ℂ), ∑ γ, (K.d γ : ℂ) * K.ρ * S γ = Hs.σ * δ →
          ∑ γ, (K.d γ : ℂ) * S γ = Hs.σ / K.ρ * δ := by
        intro S δ h
        have h' : (∑ γ, (K.d γ : ℂ) * S γ) * K.ρ = Hs.σ * δ := by
          rw [← h, Finset.sum_mul]
          exact Finset.sum_congr rfl fun γ _ => by ring
        rw [← mul_div_cancel_right₀ (∑ γ, (K.d γ : ℂ) * S γ) hρ, h']
        ring
      rw [e2 _ _ hcol]
      by_cases hc : c = c'
      · subst hc; simp
      · simp [hc, Ne.symm hc]
    · simp [hj, Ne.symm hj]
  · simp [h, Ne.symm h]

end HostBlockChart
