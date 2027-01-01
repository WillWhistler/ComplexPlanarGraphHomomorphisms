module

public import SymPlGH.Paper.Section15CentreWireTraces

@[expose] public section

attribute [local simp] Function.swap

/-!
# The marks of the numbered centre at the tower (Lemma 13.19, Lemma 15.17(b))

The host `(H, μ, v)` of a tower receives the passed algebra `(N, mN, ηN)` through a unital multiplicative map
`φ : N → H` (`HostEmbedding`) that turns the passages of `N` through the base reference and through itself into the
passages of the host (`φ` is natural for the passages of the letters, in carrier form), with `φᴴ φ = κ`, and the
host algebra in the standard form. Then at every stage `A` of the tower:

* `CentreTowerData.HostEmbedding.markMul_transport`: **`Ψ = 1 ⊗ φ` is an algebra map from the next stage
  `A ⋈ N` to the algebra of the marks `A ⋈ H`**, unital (`markUnit_eq`);
* `summand_eq`: the summand column of the copy `i` is `Ψ` of the wire column of `i`, the equality element of the
  copies `i` and `n` at the next stage; the equality elements beside the host are `Ψ` of their images
  (`leftAction_equal_kron`);
* so the marks satisfy the relations of the equality elements with a new copy at the next stage
  (`StageRelations`): `q_idem`, `q_comm`, `eq_comm`, `q_mul` (the triangle with the new copy), `q_adj` (an
  idempotent left multiplication whose column has norm its pairing with the unit is self-adjoint), and the trace
  of the host under the equality elements, `trace_q`;
* `FineCentreWire.q_*`, `FineCentreWire.trace_q`: the same at the centre-refined reference, in the forms of the
  fields of `ListRelations`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker ComplexOrder

/-! ### Entries of products with `1 ⊗ e` -/

section KronEntries

variable {I J X H N : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H]

theorem one_kron_mul_apply (e : Matrix H N ℂ) (B : Matrix (X × N) J ℂ) (x : X) (h : H) (j : J) :
    (((1 : Matrix X X ℂ) ⊗ₖ e) * B) (x, h) j = ∑ t, e h t * B (x, t) j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single x fun x' hx' => Finset.sum_eq_zero fun t _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, Ne.symm hx']]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem mul_one_kron_apply (A : Matrix I (X × H) ℂ) (e : Matrix H N ℂ) (i : I) (x : X) (a : N) :
    (A * ((1 : Matrix X X ℂ) ⊗ₖ e)) i (x, a) = ∑ h, A i (x, h) * e h a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Fintype.sum_eq_single x fun x' hx' => Finset.sum_eq_zero fun t _ => by
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx']]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem mul_kron_one_apply (A : Matrix I (H × X) ℂ) (e : Matrix H N ℂ) (i : I) (a : N) (x : X) :
    (A * (e ⊗ₖ (1 : Matrix X X ℂ))) i (a, x) = ∑ h, A i (h, x) * e h a := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Fintype.sum_eq_single x fun x' hx' => by simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hx']]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem mul_kron2_apply (A : Matrix I ((X × H) × (X × H)) ℂ) (e : Matrix H N ℂ) (i : I) (x₁ : X) (a₁ : N)
    (x₂ : X) (a₂ : N) :
    (A * (((1 : Matrix X X ℂ) ⊗ₖ e) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ e))) i ((x₁, a₁), (x₂, a₂)) =
      ∑ h₁, ∑ h₂, A i ((x₁, h₁), (x₂, h₂)) * (e h₁ a₁ * e h₂ a₂) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_eq_single x₁ fun y hy => by simp [hy]]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Fintype.sum_eq_single x₂ fun y hy => by simp [hy]]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  simp

theorem sum_swap3 {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

end KronEntries

/-! ### Transport of an opened product along a map of letters -/

section Transport

variable {X N H : Type} [Fintype X] [DecidableEq X] [Fintype N] [DecidableEq N] [Fintype H] [DecidableEq H]
  {m : Matrix X (X × X) ℂ} {ρ : Matrix (N × X) (X × N) ℂ} {mN : Matrix N (N × N) ℂ}
  {c : Matrix (H × X) (X × H) ℂ} {μ : Matrix H (H × H) ℂ} {e : Matrix H N ℂ}

/-- A map of letters natural for the passages turns the inverse passage of the source into that of the target. -/
theorem carrier_adjoint_transport (hc : c * ((1 : Matrix X X ℂ) ⊗ₖ e) = (e ⊗ₖ (1 : Matrix X X ℂ)) * ρ)
    (cu : cᴴ * c = 1) (ρu' : ρ * ρᴴ = 1) :
    cᴴ * (e ⊗ₖ (1 : Matrix X X ℂ)) = ((1 : Matrix X X ℂ) ⊗ₖ e) * ρᴴ := by
  calc cᴴ * (e ⊗ₖ (1 : Matrix X X ℂ)) = cᴴ * ((e ⊗ₖ (1 : Matrix X X ℂ)) * ρ) * ρᴴ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ρu', Matrix.mul_one]
    _ = cᴴ * c * ((1 : Matrix X X ℂ) ⊗ₖ e) * ρᴴ := by rw [← hc]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [cu, Matrix.one_mul]

/-- **An opened product transported along a multiplicative map of letters natural for the passages**:
`M (Ψ ⊗ Ψ) = Ψ E` for `Ψ = 1 ⊗ e`. -/
theorem openedMul_transport (hc : c * ((1 : Matrix X X ℂ) ⊗ₖ e) = (e ⊗ₖ (1 : Matrix X X ℂ)) * ρ)
    (cu : cᴴ * c = 1) (ρu' : ρ * ρᴴ = 1) (hμ : μ * (e ⊗ₖ e) = e * mN) :
    openedMul m cᴴ μ * (((1 : Matrix X X ℂ) ⊗ₖ e) ⊗ₖ ((1 : Matrix X X ℂ) ⊗ₖ e)) =
      ((1 : Matrix X X ℂ) ⊗ₖ e) * openedMul m ρᴴ mN := by
  have hc' := carrier_adjoint_transport hc cu ρu'
  have hca : ∀ (s : X) (y' : H) (a₁ : N) (x₂ : X),
      ∑ h₁, cᴴ (s, y') (h₁, x₂) * e h₁ a₁ = ∑ b, e y' b * ρᴴ (s, b) (a₁, x₂) := by
    intro s y' a₁ x₂
    have h := congrFun (congrFun hc' (s, y')) (a₁, x₂)
    rw [mul_kron_one_apply, one_kron_mul_apply] at h
    exact h
  have hμa : ∀ (h : H) (b a₂ : N),
      ∑ y', ∑ h₂, μ h (y', h₂) * (e y' b * e h₂ a₂) = ∑ t, e h t * mN t (b, a₂) := by
    intro h b a₂
    have h' := congrFun (congrFun hμ h) (b, a₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply] at h'
    exact h'
  ext ⟨x, h⟩ ⟨⟨x₁, a₁⟩, ⟨x₂, a₂⟩⟩
  rw [mul_kron2_apply, one_kron_mul_apply]
  simp only [openedMul, Matrix.of_apply]
  have L : ∑ h₁, ∑ h₂, (∑ s, ∑ y', m x (x₁, s) * cᴴ (s, y') (h₁, x₂) * μ h (y', h₂)) * (e h₁ a₁ * e h₂ a₂) =
      ∑ s, ∑ y', ∑ h₂, ∑ b, m x (x₁, s) * μ h (y', h₂) * e h₂ a₂ * (e y' b * ρᴴ (s, b) (a₁, x₂)) := by
    simp only [Finset.sum_mul]
    rw [sum_perm4]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Finset.mul_sum, ← hca, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have R : ∑ t, e h t * ∑ s, ∑ b, m x (x₁, s) * ρᴴ (s, b) (a₁, x₂) * mN t (b, a₂) =
      ∑ s, ∑ b, ∑ y', ∑ h₂, m x (x₁, s) * ρᴴ (s, b) (a₁, x₂) * (μ h (y', h₂) * (e y' b * e h₂ a₂)) := by
    simp only [Finset.mul_sum]
    rw [sum_swap3]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun b _ => ?_
    have := hμa h b a₂
    calc ∑ t, e h t * (m x (x₁, s) * ρᴴ (s, b) (a₁, x₂) * mN t (b, a₂))
        = m x (x₁, s) * ρᴴ (s, b) (a₁, x₂) * ∑ t, e h t * mN t (b, a₂) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [← this, Finset.mul_sum]; simp only [Finset.mul_sum]
  rw [L, R]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← sum_swap3]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Transport

/-! ### Left multiplications along an algebra map -/

section LeftTransport

variable {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G']
  {M : Matrix G (G × G) ℂ} {E : Matrix G' (G' × G') ℂ} {Ψ : Matrix G G' ℂ}

theorem leftAction_mul_columnTensor {Y : Type} [Fintype Y] [DecidableEq Y] (m : Matrix Y (Y × Y) ℂ)
    (a x : Matrix Y Unit ℂ) : frobeniusLeftAction m a * x = m * columnTensor a x := by
  ext i u
  simp only [Matrix.mul_apply, leftAction_apply, columnTensor_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- **An algebra map carries the left multiplications**: `L(Ψ u) Ψ w = Ψ (L(u) w)`. -/
theorem leftAction_transport (hT : M * (Ψ ⊗ₖ Ψ) = Ψ * E) (u w : Matrix G' Unit ℂ) :
    frobeniusLeftAction M (Ψ * u) * (Ψ * w) = Ψ * (frobeniusLeftAction E u * w) := by
  rw [leftAction_mul_columnTensor, leftAction_mul_columnTensor, ← kronecker_mul_columnTensor, ← Matrix.mul_assoc, hT,
    Matrix.mul_assoc]

/-- The left multiplications of images multiply as the images of the products. -/
theorem leftAction_transport_mul {u₀ : Matrix G Unit ℂ} (laws : SpecialDaggerFrobeniusMatrix M u₀ 1)
    (hT : M * (Ψ ⊗ₖ Ψ) = Ψ * E) (u w : Matrix G' Unit ℂ) :
    frobeniusLeftAction M (Ψ * u) * frobeniusLeftAction M (Ψ * w) =
      frobeniusLeftAction M (Ψ * (frobeniusLeftAction E u * w)) := by
  rw [← leftAction_leftAction laws, leftAction_transport hT]

end LeftTransport

/-! ### An idempotent left multiplication with the norm of its column is self-adjoint -/

section Herm

variable {G : Type} [Fintype G] [DecidableEq G] {M : Matrix G (G × G) ℂ} {u₀ : Matrix G Unit ℂ}

theorem trace_leftAction_adjoint_mul (laws : SpecialDaggerFrobeniusMatrix M u₀ 1)
    (std : ∀ a, (u₀ᴴ * a) () () = (frobeniusLeftAction M a).trace) (s : Matrix G Unit ℂ) :
    ((frobeniusLeftAction M s)ᴴ * frobeniusLeftAction M s).trace = (sᴴ * s) () () := by
  have hadj := frobeniusLeftAction_adjoint_point s laws conjTranspose_one (Matrix.one_mul M)
    (by rw [Matrix.one_kronecker_one, Matrix.mul_one]) (by rw [Matrix.one_kronecker_one, Matrix.mul_one])
  rw [← hadj, ← leftAction_leftAction laws, ← std, hadj, ← Matrix.mul_assoc, ← conjTranspose_mul,
    SymPlGH.Evaluation.Odd.Fine.leftAction_unit laws]

theorem star_norm_col (s : Matrix G Unit ℂ) : star ((sᴴ * s) () ()) = (sᴴ * s) () () := by
  have h := congrFun (congrFun (show (sᴴ * s)ᴴ = sᴴ * s by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]) ()) ()
  rw [Matrix.conjTranspose_apply] at h
  exact h

/-- **An idempotent left multiplication whose column has its pairing with the unit as squared norm is
self-adjoint**: `‖L(s) − L(s)ᴴ‖² = 2 ‖s‖² − 2 Re ⟨η, s⟩`. -/
theorem leftAction_herm_of_norm (laws : SpecialDaggerFrobeniusMatrix M u₀ 1)
    (std : ∀ a, (u₀ᴴ * a) () () = (frobeniusLeftAction M a).trace) (s : Matrix G Unit ℂ)
    (hidem : frobeniusLeftAction M s * frobeniusLeftAction M s = frobeniusLeftAction M s)
    (hn : (sᴴ * s) () () = (u₀ᴴ * s) () ()) :
    (frobeniusLeftAction M s)ᴴ = frobeniusLeftAction M s := by
  have htr : ((frobeniusLeftAction M s - (frobeniusLeftAction M s)ᴴ)ᴴ *
      (frobeniusLeftAction M s - (frobeniusLeftAction M s)ᴴ)).trace = 0 := by
    have e1 : (frobeniusLeftAction M s - (frobeniusLeftAction M s)ᴴ)ᴴ *
        (frobeniusLeftAction M s - (frobeniusLeftAction M s)ᴴ) =
        (frobeniusLeftAction M s)ᴴ * frobeniusLeftAction M s +
          frobeniusLeftAction M s * (frobeniusLeftAction M s)ᴴ -
          (frobeniusLeftAction M s * frobeniusLeftAction M s)ᴴ -
          frobeniusLeftAction M s * frobeniusLeftAction M s := by
      rw [conjTranspose_sub, conjTranspose_conjTranspose, conjTranspose_mul]
      noncomm_ring
    have e2 : (frobeniusLeftAction M s * (frobeniusLeftAction M s)ᴴ).trace =
        ((frobeniusLeftAction M s)ᴴ * frobeniusLeftAction M s).trace := Matrix.trace_mul_comm _ _
    rw [e1, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add, e2, hidem, Matrix.trace_conjTranspose,
      trace_leftAction_adjoint_mul laws std, ← std, ← hn, star_norm_col]
    ring
  have h0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr
  exact (sub_eq_zero.mp h0).symm

/-- A self-adjoint idempotent left multiplication: the squared norm of the column is its pairing with the unit. -/
theorem norm_of_leftAction_proj (laws : SpecialDaggerFrobeniusMatrix M u₀ 1) (s : Matrix G Unit ℂ)
    (hidem : frobeniusLeftAction M s * frobeniusLeftAction M s = frobeniusLeftAction M s)
    (hadj : (frobeniusLeftAction M s)ᴴ = frobeniusLeftAction M s) : sᴴ * s = u₀ᴴ * s := by
  have hu := SymPlGH.Evaluation.Odd.Fine.leftAction_unit laws s
  calc sᴴ * s = (frobeniusLeftAction M s * u₀)ᴴ * (frobeniusLeftAction M s * u₀) := by rw [hu]
    _ = u₀ᴴ * ((frobeniusLeftAction M s)ᴴ * frobeniusLeftAction M s) * u₀ := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = u₀ᴴ * s := by rw [hadj, hidem, Matrix.mul_assoc, hu]

end Herm

namespace CentreTowerData

variable (D : CentreTowerData)

/-- **A map of the passed algebra into the host**: unital and multiplicative for the host product, natural for the
passages of the algebra and of the host through the base reference and through the algebra (carrier form), with
`φᴴ φ = κ`, and the host algebra in the standard form. -/
structure HostEmbedding where
  κ : ℂ
  ref : (D.ℓ₀ D.host).c * ((1 : Matrix D.X₀ D.X₀ ℂ) ⊗ₖ D.emb) = (D.emb ⊗ₖ (1 : Matrix D.X₀ D.X₀ ℂ)) * D.E₀.ρ
  self : (D.pass D.host).cN * ((1 : Matrix D.N D.N ℂ) ⊗ₖ D.emb) =
    (D.emb ⊗ₖ (1 : Matrix D.N D.N ℂ)) * selfMat D.self
  mul : (D.ℓ₀ D.host).μ * (D.emb ⊗ₖ D.emb) = D.emb * D.E₀.mN
  unit : D.emb * D.E₀.ηN = (D.ℓ₀ D.host).v
  iso : D.embᴴ * D.emb = κ • (1 : Matrix D.N D.N ℂ)
  stdH : ∀ a, (((D.ℓ₀ D.host).v)ᴴ * a) () () = (frobeniusLeftAction (D.ℓ₀ D.host).μ a).trace

/-- **The relations of the equality elements at a stage**: commuting self-adjoint idempotent left multiplications
with the triangle. -/
structure StageRelations {n : ℕ} (A : CentreStage D n) : Prop where
  comm : ∀ i j k l, frobeniusLeftAction A.m (A.equal i j) * frobeniusLeftAction A.m (A.equal k l) =
    frobeniusLeftAction A.m (A.equal k l) * frobeniusLeftAction A.m (A.equal i j)
  idem : ∀ i j, frobeniusLeftAction A.m (A.equal i j) * frobeniusLeftAction A.m (A.equal i j) =
    frobeniusLeftAction A.m (A.equal i j)
  adj : ∀ i j, (frobeniusLeftAction A.m (A.equal i j))ᴴ = frobeniusLeftAction A.m (A.equal i j)
  tri : ∀ a b c, frobeniusLeftAction A.m (A.equal a c) * frobeniusLeftAction A.m (A.equal b c) =
    frobeniusLeftAction A.m (A.equal a b) * frobeniusLeftAction A.m (A.equal a c)
  symm : ∀ i j, frobeniusLeftAction A.m (A.equal i j) = frobeniusLeftAction A.m (A.equal j i)

theorem kron_one_mul {Y Q : Type} [Fintype Y] [DecidableEq Y] [Fintype Q] [DecidableEq Q] (A B : Matrix Y Y ℂ) :
    (A ⊗ₖ (1 : Matrix Q Q ℂ)) * (B ⊗ₖ (1 : Matrix Q Q ℂ)) = (A * B) ⊗ₖ (1 : Matrix Q Q ℂ) := by
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

namespace StageRelations

variable {D} {n : ℕ} {A : CentreStage D n} (R : StageRelations D A) (Q : Type) [Fintype Q] [DecidableEq Q]
include R

theorem kron_comm (i j k l : Fin n) :
    (frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        (frobeniusLeftAction A.m (A.equal k l) ⊗ₖ (1 : Matrix Q Q ℂ)) =
      (frobeniusLeftAction A.m (A.equal k l) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        (frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  rw [kron_one_mul, kron_one_mul, R.comm i j k l]

theorem kron_idem (i j : Fin n) :
    (frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        (frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ)) =
      frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ) := by
  rw [kron_one_mul, R.idem i j]

theorem kron_adj (i j : Fin n) :
    (frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ))ᴴ =
      frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, R.adj i j]

theorem kron_symm (i j : Fin n) :
    frobeniusLeftAction A.m (A.equal i j) ⊗ₖ (1 : Matrix Q Q ℂ) =
      frobeniusLeftAction A.m (A.equal j i) ⊗ₖ (1 : Matrix Q Q ℂ) := by
  rw [R.symm i j]

theorem kron_tri (a b c : Fin n) :
    (frobeniusLeftAction A.m (A.equal a c) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        (frobeniusLeftAction A.m (A.equal b c) ⊗ₖ (1 : Matrix Q Q ℂ)) =
      (frobeniusLeftAction A.m (A.equal a b) ⊗ₖ (1 : Matrix Q Q ℂ)) *
        (frobeniusLeftAction A.m (A.equal a c) ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  rw [kron_one_mul, kron_one_mul, R.tri a b c]

end StageRelations

/-- `1 ⊗ φ` on a type of coordinates. -/
abbrev Ψt (Y : Type) [Fintype Y] [DecidableEq Y] : Matrix (Y × D.H) (Y × D.N) ℂ :=
  (1 : Matrix Y Y ℂ) ⊗ₖ D.emb

/-- `Ψ = 1 ⊗ φ`, from the next stage to the algebra of the marks of the stage `n`. -/
abbrev Ψ (n : ℕ) : Matrix ((D.stage n).X × D.H) (D.stage (n + 1)).X ℂ := D.Ψt (D.stage n).X

variable {D}

namespace HostEmbedding

variable (φ : D.HostEmbedding)
include φ

/-- **The passage of the host through a stage is the image of the passage of the algebra.** -/
theorem stage_ref : ∀ n : ℕ, (D.stage n).c D.host * ((1 : Matrix (D.stage n).X (D.stage n).X ℂ) ⊗ₖ D.emb) =
      (D.emb ⊗ₖ (1 : Matrix (D.stage n).X (D.stage n).X ℂ)) * (D.stage n).ρ
  | 0 => φ.ref
  | n + 1 => successiveCablePassage_carrierNaturality _ _ _ _ D.emb (stage_ref n) φ.self

/-- **`Ψ` is an algebra map from the next stage to the algebra of the marks.** -/
theorem markMul_transport (n : ℕ) :
    (D.stage n).markMul * (D.Ψ n ⊗ₖ D.Ψ n) = D.Ψ n * (D.stage (n + 1)).m :=
  openedMul_transport (φ.stage_ref n) ((D.stage n).cu D.host) (D.stage n).ρu' φ.mul

theorem markUnit_eq' {n : ℕ} (A : CentreStage D n) : A.markUnit = D.Ψt A.X * A.E.extUnit := by
  show columnTensor A.η (D.ℓ₀ D.host).v = D.Ψt A.X * columnTensor A.η D.E₀.ηN
  rw [kronecker_mul_columnTensor, Matrix.one_mul, φ.unit]

/-- **`Ψ` is unital.** -/
theorem markUnit_eq (n : ℕ) : (D.stage n).markUnit = D.Ψ n * (D.stage (n + 1)).η :=
  φ.markUnit_eq' (D.stage n)

theorem Ψt_iso (Y : Type) [Fintype Y] [DecidableEq Y] :
    (D.Ψt Y)ᴴ * D.Ψt Y = φ.κ • (1 : Matrix (Y × D.N) (Y × D.N) ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, φ.iso,
    Matrix.kronecker_smul, Matrix.one_kronecker_one]

/-- `Ψᴴ Ψ = κ`. -/
theorem Ψ_iso (n : ℕ) : (D.Ψ n)ᴴ * D.Ψ n = φ.κ • (1 : Matrix (D.stage (n + 1)).X (D.stage (n + 1)).X ℂ) :=
  φ.Ψt_iso (D.stage n).X

theorem mark_eq_Ψ {n : ℕ} (A : CentreStage D n) : A.mark = D.Ψt (A.X × D.N) * A.newWire := by
  ext ⟨⟨x, a⟩, h⟩ u
  rw [one_kron_mul_apply]
  simp only [CentreStage.mark, CentreStage.newWire, CentreTowerData.hostCup, Matrix.of_apply]
  rw [one_kron_mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem lift_Ψ {n : ℕ} (A : CentreStage D n) (w : Matrix (A.X × D.N) Unit ℂ) :
    (A.E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.Ψt A.X * w) =
      D.Ψt (A.X × D.N) * ((A.E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * w) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

/-- **The summand column of a copy is `Ψ` of its wire column.** -/
theorem summand_eq : ∀ (n : ℕ) (i : Fin n), (D.stage n).summand i = D.Ψ n * D.wireCol n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      have h1 : (D.stage (n + 1)).summand (Fin.last n) = (D.stage n).mark := (D.stage n).succ_summand_last
      have h2 : D.wireCol (n + 1) (Fin.last n) = (D.stage n).newWire := (D.stage n).succ_wire_last
      rw [h1, h2]
      exact φ.mark_eq_Ψ (D.stage n)
    | cast i =>
      have h1 : (D.stage (n + 1)).summand i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.H D.H ℂ)) * (D.stage n).summand i :=
        (D.stage n).succ_summand_castSucc i
      have h2 : D.wireCol (n + 1) i.castSucc =
          ((D.stage n).E.extK ⊗ₖ (1 : Matrix D.N D.N ℂ)) * (D.stage n).wire i := (D.stage n).succ_wire_castSucc i
      rw [h1, h2, summand_eq n i]
      exact φ.lift_Ψ (D.stage n) ((D.stage n).wire i)

theorem Ψt_extK {n : ℕ} (A : CentreStage D n) (v : Matrix A.X Unit ℂ) :
    D.Ψt A.X * (A.E.extK * v) = columnTensor v (D.ℓ₀ D.host).v := by
  rw [PassedAlgebra.extK_mul_col, kronecker_mul_columnTensor, Matrix.one_mul, φ.unit]

/-- `Ψ` of a lifted column is the column beside the unit of the host. -/
theorem Ψ_extK (n : ℕ) (v : Matrix (D.stage n).X Unit ℂ) :
    D.Ψ n * D.extCol n v = columnTensor v (D.ℓ₀ D.host).v := φ.Ψt_extK (D.stage n) v

/-- **A left multiplication of the stage beside the host is the left multiplication by `Ψ` of its lift.** -/
theorem leftAction_kron (n : ℕ) (v : Matrix (D.stage n).X Unit ℂ) :
    frobeniusLeftAction (D.stage n).m v ⊗ₖ (1 : Matrix D.H D.H ℂ) =
      frobeniusLeftAction (D.stage n).markMul (D.Ψ n * D.extCol n v) := by
  rw [φ.Ψ_extK]
  exact ((D.stage n).letter D.host).opened_leftAction_columnTensor v |>.symm

/-- The left multiplications by the images under `Ψ` multiply as the images of the products. -/
theorem mark_mul (n : ℕ) (u w : Matrix (D.stage (n + 1)).X Unit ℂ) :
    frobeniusLeftAction (D.stage n).markMul (D.Ψ n * u) *
        frobeniusLeftAction (D.stage n).markMul (D.Ψ n * w) =
      frobeniusLeftAction (D.stage n).markMul (D.Ψ n * (frobeniusLeftAction (D.stage (n + 1)).m u * w)) :=
  leftAction_transport_mul (D.stage n).markMul_laws (φ.markMul_transport n) u w

/-- The trace of a left multiplication of the marks by an image. -/
theorem trace_mark (n : ℕ) (u : Matrix (D.stage (n + 1)).X Unit ℂ) :
    (frobeniusLeftAction (D.stage n).markMul (D.Ψ n * u)).trace =
      φ.κ * (((D.stage (n + 1)).ηᴴ * u) () ()) := by
  rw [← (D.stage n).markMul_std φ.stdH, φ.markUnit_eq, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (D.Ψ n)ᴴ, φ.Ψ_iso, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]

theorem wire_eq {n : ℕ} (i : Fin n) : (D.stage (n + 1)).equal i.castSucc (Fin.last n) = D.wireCol n i :=
  (D.stage n).succ_equal_castSucc_last i

theorem equal_cast {n : ℕ} (i j : Fin n) :
    (D.stage (n + 1)).equal i.castSucc j.castSucc = D.extCol n ((D.stage n).equal i j) :=
  (D.stage n).succ_equal_castSucc_castSucc i j

section Relations

variable {n : ℕ} (R : StageRelations D (D.stage (n + 1)))
include R

/-- The mark of a copy is the image of its equality with the new copy. -/
theorem mark_eq (i : Fin n) : frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) =
    frobeniusLeftAction (D.stage n).markMul (D.Ψ n * (D.stage (n + 1)).equal i.castSucc (Fin.last n)) := by
  rw [summand_eq φ n i, ← wire_eq φ]

omit R in
theorem equal_kron (i j : Fin n) : frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ
    (1 : Matrix D.H D.H ℂ) =
    frobeniusLeftAction (D.stage n).markMul (D.Ψ n * (D.stage (n + 1)).equal i.castSucc j.castSucc) := by
  rw [φ.leftAction_kron, ← equal_cast φ]

omit R in
theorem col_of_leftAction {u w u' w' : Matrix (D.stage (n + 1)).X Unit ℂ}
    (h : frobeniusLeftAction (D.stage (n + 1)).m u * frobeniusLeftAction (D.stage (n + 1)).m w =
      frobeniusLeftAction (D.stage (n + 1)).m u' * frobeniusLeftAction (D.stage (n + 1)).m w') :
    frobeniusLeftAction (D.stage (n + 1)).m u * w = frobeniusLeftAction (D.stage (n + 1)).m u' * w' := by
  have h' := congrArg (· * (D.stage (n + 1)).η) h
  simp only [Matrix.mul_assoc, SymPlGH.Evaluation.Odd.Fine.leftAction_unit (D.stage (n + 1)).laws] at h'
  exact h'

omit R in
theorem col_of_idem {u : Matrix (D.stage (n + 1)).X Unit ℂ}
    (h : frobeniusLeftAction (D.stage (n + 1)).m u * frobeniusLeftAction (D.stage (n + 1)).m u =
      frobeniusLeftAction (D.stage (n + 1)).m u) :
    frobeniusLeftAction (D.stage (n + 1)).m u * u = u := by
  have h' := congrArg (· * (D.stage (n + 1)).η) h
  simp only [Matrix.mul_assoc, SymPlGH.Evaluation.Odd.Fine.leftAction_unit (D.stage (n + 1)).laws] at h'
  exact h'

/-- **The marks are idempotent.** -/
theorem q_idem (i : Fin n) :
    frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) =
      frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) := by
  rw [φ.mark_eq R, φ.mark_mul, col_of_idem φ (R.idem i.castSucc (Fin.last n))]

/-- **The marks commute.** -/
theorem q_comm (i j : Fin n) :
    frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand j) =
      frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand j) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) := by
  rw [φ.mark_eq R, φ.mark_eq R, φ.mark_mul, φ.mark_mul,
    col_of_leftAction φ (R.comm i.castSucc (Fin.last n) j.castSucc (Fin.last n))]

/-- **The equality elements commute with the marks.** -/
theorem eq_comm (i j k : Fin n) :
    (frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ (1 : Matrix D.H D.H ℂ)) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand k) =
      frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand k) *
        (frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ (1 : Matrix D.H D.H ℂ)) := by
  rw [φ.mark_eq R, φ.equal_kron, φ.mark_mul, φ.mark_mul,
    col_of_leftAction φ (R.comm i.castSucc j.castSucc k.castSucc (Fin.last n))]

/-- **The mark relation**: `q_i q_j = e_{ij} q_i`, the triangle with the new copy. -/
theorem q_mul (i j : Fin n) :
    frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand j) =
      (frobeniusLeftAction (D.stage n).m ((D.stage n).equal i j) ⊗ₖ (1 : Matrix D.H D.H ℂ)) *
        frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) := by
  rw [φ.mark_eq R, φ.mark_eq R, φ.equal_kron, φ.mark_mul, φ.mark_mul,
    col_of_leftAction φ (R.tri i.castSucc j.castSucc (Fin.last n))]

/-- **The marks are self-adjoint.** -/
theorem q_adj (i : Fin n) :
    (frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i))ᴴ =
      frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) := by
  refine leftAction_herm_of_norm (D.stage n).markMul_laws ((D.stage n).markMul_std φ.stdH) _ (φ.q_idem R i) ?_
  have hw := norm_of_leftAction_proj (D.stage (n + 1)).laws _ (R.idem i.castSucc (Fin.last n))
    (R.adj i.castSucc (Fin.last n))
  rw [wire_eq φ] at hw
  rw [summand_eq φ n i, φ.markUnit_eq, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (D.Ψ n)ᴴ (D.Ψ n), φ.Ψ_iso, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_apply, Matrix.smul_apply, hw]

/-- **The host is independent of the equality elements under the trace**: `tr(q_i y) = |N|⁻¹ tr(y)` for `y` in the
algebra generated by the `L(e_{ab}) ⊗ 1`. -/
theorem trace_q (i : Fin n) (y : Matrix ((D.stage n).X × D.H) ((D.stage n).X × D.H) ℂ)
    (hy : y ∈ Algebra.adjoin ℂ {x | ∃ a b : Fin n,
      x = frobeniusLeftAction (D.stage n).m ((D.stage n).equal a b) ⊗ₖ (1 : Matrix D.H D.H ℂ)}) :
    (frobeniusLeftAction (D.stage n).markMul ((D.stage n).summand i) * y).trace =
      ((Fintype.card D.N : ℂ))⁻¹ * y.trace := by
  let T : Subalgebra ℂ (Matrix ((D.stage n).X × D.H) ((D.stage n).X × D.H) ℂ) :=
    { carrier := {M | ∃ v : Matrix (D.stage n).X Unit ℂ, M = frobeniusLeftAction (D.stage n).m v ⊗ₖ
        (1 : Matrix D.H D.H ℂ)}
      mul_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨frobeniusLeftAction (D.stage n).m v * w, by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, leftAction_leftAction (D.stage n).laws]⟩
      one_mem' := ⟨(D.stage n).η, by
        rw [show frobeniusLeftAction (D.stage n).m (D.stage n).η = 1 from (D.stage n).laws.leftUnit,
          Matrix.one_kronecker_one]⟩
      add_mem' := by
        rintro _ _ ⟨v, rfl⟩ ⟨w, rfl⟩
        exact ⟨v + w, by rw [leftAction_add_point, Matrix.add_kronecker]⟩
      zero_mem' := ⟨0, by
        rw [show frobeniusLeftAction (D.stage n).m 0 = 0 by ext p q; simp [leftAction_apply],
          Matrix.zero_kronecker]⟩
      algebraMap_mem' := fun r => ⟨r • (D.stage n).η, by
        rw [Algebra.algebraMap_eq_smul_one, leftAction_smul_point,
          show frobeniusLeftAction (D.stage n).m (D.stage n).η = 1 from (D.stage n).laws.leftUnit,
          Matrix.smul_kronecker, Matrix.one_kronecker_one]⟩ }
  have hle : Algebra.adjoin ℂ {x | ∃ a b : Fin n,
      x = frobeniusLeftAction (D.stage n).m ((D.stage n).equal a b) ⊗ₖ (1 : Matrix D.H D.H ℂ)} ≤ T :=
    Algebra.adjoin_le fun _ ⟨a, b, h⟩ => ⟨(D.stage n).equal a b, h⟩
  obtain ⟨v, rfl⟩ := hle hy
  rw [φ.leftAction_kron, summand_eq φ n i, φ.mark_mul, φ.trace_mark, φ.trace_mark]
  have e1 := D.unit_wire_extK n i v
  have e2 := D.unit_extK n v
  rw [e1, e2]
  have hN : (Fintype.card D.N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

end Relations
end HostEmbedding

end CentreTowerData

namespace FineCentreWire

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : SymPlGH.Evaluation.Odd.Fine.FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}
  (W : FineCentreWire c)

/-- **The relations of the numbered centre at the tower**, from the relations of the equality elements at the
centre-refined reference and one copy further, and the embedding of the centre into the host. -/
def wireRelations (φ : W.towerData.HostEmbedding)
    (R₀ : CentreTowerData.StageRelations W.towerData W.centreRef)
    (R₁ : CentreTowerData.StageRelations W.towerData (W.towerData.stage (W.z + 1))) : CentreWireRelations W where
  eL := towerEqual W
  qL := towerMark W
  e_comm i j k l := R₀.kron_comm W.host.Y i j k l
  q_comm i j := φ.q_comm R₁ i j
  eq_comm i j k := φ.eq_comm R₁ i j k
  e_idem i j := R₀.kron_idem W.host.Y i j
  e_adj i j := R₀.kron_adj W.host.Y i j
  e_symm i j := R₀.kron_symm W.host.Y i j
  e_tri a b c := R₀.kron_tri W.host.Y a b c
  q_idem i := φ.q_idem R₁ i
  q_adj i := φ.q_adj R₁ i
  q_mul i j _ := φ.q_mul R₁ i j
  trace_e i k hik y hy := W.trace_e i k hik y hy
  trace_q i y hy := by
    have h := φ.trace_q R₁ i y hy
    rw [show (Fintype.card W.towerData.N : ℂ) = (W.z : ℂ) by
      rw [show Fintype.card W.towerData.N = W.z from Fintype.card_fin W.z]] at h
    exact h
  eL_eq _ _ := rfl
  qL_eq _ := rfl

end FineCentreWire

end SymPlGH.Paper.Section15
