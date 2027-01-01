module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FibreNeutralVecUnits
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedSwap
public import SymPlGH.Evaluation.Ordinary.FibreLineAlpha

/-!
# The neutral isomorphism of a line on a fibre

See Section 17.

Let a word `Ll` have one coordinate at each pair of labels `(a, τ a)` of a permutation `τ` and none elsewhere, and let
`s : Ll ⊗ N → N ⊗ Ll` satisfy the laws of an exchange against a product `μ` and a unit `η` of `N` (`SwapLaws`). On the
fibre, with `t₀` the unit vector of `Ll` at `(a, τ a)`, the exchange carries `t₀ ⊗ y` to `α_a y ⊗ t₀` for a map
`α_a` from the fibre of `N` at `(τ a, τ a)` to that at `(a, a)` (`fibreLinePass`, `fibreLinePass_spec`), and every
`t ⊗ u_m` to `α_a u_{τ a} ⊗ t` (`fibreLinePass_passes`). The map `α_a` is multiplicative (`fibreLinePass_mul`),
unital (`fibreLinePass_unit`), bijective with the inverse read off the adjoint exchange (`fibreLinePass_inv`,
`inv_fibreLinePass`), isometric (`fibreLinePass_dot`), carries the star through the cup (`fibreLinePass_starL`) and,
for a grading under which the maps are even and `J` adds degrees, is even (`fibreLinePass_grading`).
No sign enters: the tensor structure carries no Koszul sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Algebra.Super (gradingOp sgn)
open SymPlGH.Evaluation.Ordinary.TypedRecord (SwapLaws)
open RegularFermionFibre (relTensorVec_smul_left relTensorVec_smul_right)
open scoped Matrix Kronecker BigOperators

namespace RegularFibre

local notation "gComp" => TypedRecord.GenHom.comp
local notation "gTensor" => TypedRecord.GenHom.tensor
local notation "gId" => TypedRecord.GenHom.id

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-! ## Relative tensor products -/

/-- The relative tensor is additive in its left factor. -/
theorem relTensorVec_add_left' {I₁ I₂ : Lab → Type} (b : Lab) (x x' : I₁ b → ℂ) (y : I₂ b → ℂ) :
    relTensorVec b (x + x') y = relTensorVec b x y + relTensorVec b x' y := by
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs <;> ring

/-- The relative tensor is additive in its right factor. -/
theorem relTensorVec_add_right' {I₁ I₂ : Lab → Type} (b : Lab) (x : I₁ b → ℂ) (y y' : I₂ b → ℂ) :
    relTensorVec b x (y + y') = relTensorVec b x y + relTensorVec b x y' := by
  funext p
  simp only [relTensorVec, Pi.add_apply]
  split_ifs <;> ring

/-- **The inner product of relative tensor products is the product of the inner products.** -/
alias relTensorVec_dot := SymPlGH.Evaluation.Ordinary.RegularFibre.relTensorVec_dot_self

/-- A unitary matrix preserves the inner product. -/
theorem dot_unitary {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (U : Matrix m n ℂ) (hU : Uᴴ * U = 1)
    (v w : n → ℂ) : star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w := by
  rw [dot_mulVec_adj, mulVec_mulVec, hU, one_mulVec]

/-- The fibre map of a composite. -/
alias map_gcomp := SymPlGH.Evaluation.Ordinary.RegularFibre.map_comp'

/-- The tensor isometry intertwines a map on the right factor. -/
theorem J_tensorR {X Y Y' : Word L} (g : F.homSpan Y Y') (a b c : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    R.map (gTensor (gId X) g) a c *ᵥ (R.J X Y a c *ᵥ
        relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y) =
      R.J X Y' a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y' m c) b x
        (R.map g b c *ᵥ y) :=
  (R.natR_map g a b c x y).symm

/-- The tensor isometry intertwines a map on the left factor. -/
theorem J_tensorL {X X' Y : Word L} (f : F.homSpan X X') (a b c : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    R.map (gTensor f (gId Y)) a c *ᵥ (R.J X Y a c *ᵥ
        relTensorVec (I₁ := fun m => R.Idx X a m) (I₂ := fun m => R.Idx Y m c) b x y) =
      R.J X' Y a c *ᵥ relTensorVec (I₁ := fun m => R.Idx X' a m) (I₂ := fun m => R.Idx Y m c) b
        (R.map f a b *ᵥ x) y :=
  (R.natL_map f a b c x y).symm

variable {Ll N : Word L} (τ : Lab ≃ Lab)
  (hL : ∀ b c, Fintype.card (R.Idx Ll b c) = if c = τ b then 1 else 0)

/-! ## The coordinate of the line -/

include hL in
/-- A line letter has exactly one index at each label. -/
theorem line_unique (a : Lab) : ∃ i : R.Idx Ll a (τ a), ∀ j, j = i :=
  Fintype.card_eq_one_iff.mp (by rw [hL, ite_eq_left rfl])

/-- The coordinate of the line at `(a, τ a)`. -/
def lineCoordIdx (a : Lab) : R.Idx Ll a (τ a) := (R.line_unique τ hL a).choose

/-- A line letter has a unique index at each label. -/
theorem line_eq (a : Lab) (j : R.Idx Ll a (τ a)) : j = R.lineCoordIdx τ hL a :=
  (R.line_unique τ hL a).choose_spec j

include hL in
/-- The right label of a line index is the image of the left label under the line transport. -/
theorem line_right (b c : Lab) (j : R.Idx Ll b c) : c = τ b := by
  by_contra h
  have h0 := hL b c
  rw [ite_eq_right h] at h0
  exact (Fintype.card_eq_zero_iff.mp h0).false j

/-- The unit vector of the line at `(a, τ a)`. -/
abbrev lineCoordVec (a : Lab) : R.Idx Ll a (τ a) → ℂ := Pi.single (R.lineCoordIdx τ hL a) 1

/-- Every vector on the line fibre is a multiple of the line coordinate vector. -/
theorem line_vec (a : Lab) (t : R.Idx Ll a (τ a) → ℂ) : t = t (R.lineCoordIdx τ hL a) • R.lineCoordVec τ hL a := by
  funext j
  obtain rfl := R.line_eq τ hL a j
  simp

/-- The line coordinate vector has norm one. -/
theorem lineCoordVec_dot (a : Lab) : star (R.lineCoordVec τ hL a) ⬝ᵥ R.lineCoordVec τ hL a = 1 := by
  simp [dotProduct, Pi.single_apply]

/-- **A vector of a word followed by the line at `(a, τ a)` is a vector at `(a, a)` beside the unit vector.** -/
theorem rel_line_right (a : Lab) (w : (Σ b : Lab, R.Idx N a b × R.Idx Ll b (τ a)) → ℂ) :
    w = relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a
      (fun j => w ⟨a, j, R.lineCoordIdx τ hL a⟩) (R.lineCoordVec τ hL a) := by
  funext ⟨b, j, k⟩
  obtain rfl : a = b := τ.injective (R.line_right τ hL b (τ a) k)
  obtain rfl := R.line_eq τ hL a k
  simp [relTensorVec]

/-- **A vector of the line at `(a, τ a)` followed by a word is the unit vector beside a vector at
`(τ a, τ a)`.** -/
theorem rel_line_left (a : Lab) (w : (Σ b : Lab, R.Idx Ll a b × R.Idx N b (τ a)) → ℂ) :
    w = relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a)
      (R.lineCoordVec τ hL a) (fun j => w ⟨τ a, R.lineCoordIdx τ hL a, j⟩) := by
  funext ⟨b, k, j⟩
  obtain rfl := R.line_right τ hL a b k
  obtain rfl := R.line_eq τ hL a k
  simp [relTensorVec]

/-- Tensoring with the line index is injective. -/
theorem rel_right_inj (a : Lab) {v v' : R.Idx N a a → ℂ}
    (h : R.J N Ll a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a v
        (R.lineCoordVec τ hL a) =
      R.J N Ll a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a v'
        (R.lineCoordVec τ hL a)) : v = v' := by
  have h2 := congrArg (fun w => (R.J N Ll a (τ a))ᴴ *ᵥ w) h
  simp only [mulVec_mulVec, (R.j_unitary N Ll a (τ a)).1, one_mulVec] at h2
  funext j
  have := congrFun h2 ⟨a, j, R.lineCoordIdx τ hL a⟩
  simpa [relTensorVec] using this

/-- Tensoring with the line index on the left is injective. -/
theorem rel_left_inj (a : Lab) {v v' : R.Idx N (τ a) (τ a) → ℂ}
    (h : R.J Ll N a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a)
        (R.lineCoordVec τ hL a) v =
      R.J Ll N a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a)
        (R.lineCoordVec τ hL a) v') : v = v' := by
  have h2 := congrArg (fun w => (R.J Ll N a (τ a))ᴴ *ᵥ w) h
  simp only [mulVec_mulVec, (R.j_unitary Ll N a (τ a)).1, one_mulVec] at h2
  funext j
  have := congrFun h2 ⟨τ a, R.lineCoordIdx τ hL a, j⟩
  simpa [relTensorVec] using this

/-! ## The neutral isomorphism -/

variable (s : F.homSpan (.tensor Ll N) (.tensor N Ll))

/-- **The neutral isomorphism of the line at `a`** (Lemma 17.19): `s (t₀ ⊗ y) = α_a y ⊗ t₀`. -/
def fibreLinePass (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) : R.Idx N a a → ℂ :=
  fun j => ((R.J N Ll a (τ a))ᴴ *ᵥ (R.map s a (τ a) *ᵥ (R.J Ll N a (τ a) *ᵥ
    relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a) (R.lineCoordVec τ hL a) y)))
      ⟨a, j, R.lineCoordIdx τ hL a⟩

/-- The neutral isomorphism of a line is characterized by passing the line. -/
theorem fibreLinePass_spec₀ (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) :
    R.map s a (τ a) *ᵥ (R.J Ll N a (τ a) *ᵥ
        relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a) (R.lineCoordVec τ hL a) y) =
      R.J N Ll a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a
        (R.fibreLinePass τ hL s a y) (R.lineCoordVec τ hL a) := by
  have e : ∀ w : R.Idx (.tensor N Ll) a (τ a) → ℂ, w = R.J N Ll a (τ a) *ᵥ ((R.J N Ll a (τ a))ᴴ *ᵥ w) :=
    fun w => by rw [mulVec_mulVec, (R.j_unitary N Ll a (τ a)).2, one_mulVec]
  rw [e (R.map s a (τ a) *ᵥ _)]
  exact congrArg _ (R.rel_line_right τ hL a _)

/-- **The exchange carries `t ⊗ y` to `α_a y ⊗ t`** for every vector `t` of the line at `(a, τ a)`. -/
theorem fibreLinePass_spec (a : Lab) (t : R.Idx Ll a (τ a) → ℂ) (y : R.Idx N (τ a) (τ a) → ℂ) :
    R.map s a (τ a) *ᵥ (R.J Ll N a (τ a) *ᵥ
        relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a) t y) =
      R.J N Ll a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a
        (R.fibreLinePass τ hL s a y) t := by
  rw [R.line_vec τ hL a t, relTensorVec_smul_left, relTensorVec_smul_right, mulVec_smul, mulVec_smul,
    mulVec_smul, R.fibreLinePass_spec₀]

/-- **The exchange carries `t ⊗ u_m` to `α_a u_{τ a} ⊗ t`** at every pair of labels (`PassesU` for the family
`a ↦ α_a u_{τ a}`): at `m ≠ τ a` the line has no coordinate. -/
theorem fibreLinePass_passes (u : ∀ b : Lab, R.Idx N b b → ℂ) (a m : Lab) (t : R.Idx Ll a m → ℂ) :
    R.map s a m *ᵥ (R.J Ll N a m *ᵥ
        relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b m) m t (u m)) =
      R.J N Ll a m *ᵥ relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b m) a
        (R.fibreLinePass τ hL s a (u (τ a))) t := by
  by_cases hm : m = τ a
  · subst hm
    exact R.fibreLinePass_spec τ hL s a t (u (τ a))
  · have hE : IsEmpty (R.Idx Ll a m) := Fintype.card_eq_zero_iff.mp (by rw [hL, ite_eq_right hm])
    have h1 : relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b m) m t (u m) = 0 := by
      funext ⟨b, k, j⟩
      simp only [relTensorVec, Pi.zero_apply]
      split_ifs with h
      · subst h
        exact (hE.false k).elim
      · rfl
    have h2 : relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b m) a
        (R.fibreLinePass τ hL s a (u (τ a))) t = 0 := by
      funext ⟨b, j, k⟩
      simp only [relTensorVec, Pi.zero_apply]
      split_ifs with h
      · subst h
        exact (hE.false k).elim
      · rfl
    rw [h1, h2, mulVec_zero, mulVec_zero, mulVec_zero]

/-! ## The laws of the neutral isomorphism -/

variable {s} {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N} (hS : SwapLaws s μ η)

include hS in
/-- **The neutral isomorphism is multiplicative** (Lemmas 17.19 and 17.8). -/
theorem fibreLinePass_mul (a : Lab) (y y' : R.Idx N (τ a) (τ a) → ℂ) :
    R.fibreLinePass τ hL s a (R.leftMul μ y (τ a) y') =
      R.leftMul μ (R.fibreLinePass τ hL s a y) a (R.fibreLinePass τ hL s a y') := by
  have key : gComp (gTensor (gId Ll) μ) s =
      gComp (assocInvW F Ll N N) (gComp (gTensor s (gId N))
        (gComp (assocRead F N Ll N) (gComp (gTensor (gId N) s)
          (gComp (assocInvW F N N Ll) (gTensor μ (gId Ll)))))) :=
    Subtype.ext hS.1
  have v := congrArg (fun g => R.map g a (τ a)) key
  simp only [map_gcomp] at v
  refine R.rel_right_inj τ hL a ?_
  have hv := congrArg (· *ᵥ (R.J Ll (.tensor N N) a (τ a) *ᵥ
    relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx (.tensor N N) b (τ a)) (τ a)
      (R.lineCoordVec τ hL a) (R.J N N (τ a) (τ a) *ᵥ
        relTensorVec (I₁ := fun b => R.Idx N (τ a) b) (I₂ := fun b => R.Idx N b (τ a)) (τ a) y y'))) v
  simp only [← mulVec_mulVec] at hv
  rw [R.J_tensorR, R.fibreLinePass_spec₀] at hv
  rw [R.map_assocInvW_J, R.J_tensorL, R.fibreLinePass_spec₀, R.J_assoc', R.J_tensorR, R.fibreLinePass_spec₀,
    R.map_assocInvW_J, R.J_tensorL] at hv
  exact hv

include hS in
/-- **The neutral isomorphism is unital** (Lemmas 17.19 and 17.8). -/
theorem fibreLinePass_unit (a : Lab) : R.fibreLinePass τ hL s a (R.unitVec η (τ a)) = R.unitVec η a := by
  have key : gComp (gComp (unitRInvW F Ll) (gTensor (gId Ll) η)) s =
      gComp (unitLInvW F Ll) (gTensor η (gId Ll)) :=
    Subtype.ext ((Matrix.mul_assoc _ _ _).symm.trans hS.2.1)
  have hmap := congrArg (fun g => R.map g a (τ a) *ᵥ R.lineCoordVec τ hL a) key
  simp only [map_gcomp, ← mulVec_mulVec] at hmap
  rw [R.map_unitRInvW_mulVec, R.J_tensorR, R.fibreLinePass_spec₀, R.map_unitLInvW_mulVec, R.J_tensorL] at hmap
  exact R.rel_right_inj τ hL a hmap

include hS in
/-- The fibre of the swap is a coisometry. -/
theorem map_swap_mul_adj (a c : Lab) : R.map s a c * (R.map s a c)ᴴ = 1 := by
  rw [← R.map_adjoint, ← R.map_comp, ← R.map_one (.tensor N Ll) a c]
  exact R.map_congr_val hS.2.2.2 _ _ a c

include hS in
/-- The fibre of the swap is an isometry. -/
theorem map_adj_mul_swap (a c : Lab) : (R.map s a c)ᴴ * R.map s a c = 1 := by
  rw [← R.map_adjoint, ← R.map_comp, ← R.map_one (.tensor Ll N) a c]
  exact R.map_congr_val hS.2.2.1 _ _ a c

variable (s) in
/-- **The inverse of the neutral isomorphism**, read off the adjoint exchange. -/
def fibreLineUnpass (a : Lab) (v : R.Idx N a a → ℂ) : R.Idx N (τ a) (τ a) → ℂ :=
  fun j => ((R.J Ll N a (τ a))ᴴ *ᵥ ((R.map s a (τ a))ᴴ *ᵥ (R.J N Ll a (τ a) *ᵥ
    relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a v (R.lineCoordVec τ hL a))))
      ⟨τ a, R.lineCoordIdx τ hL a, j⟩

/-- The characterization of unpassing a line. -/
theorem fibreLineUnpass_spec (a : Lab) (v : R.Idx N a a → ℂ) :
    (R.map s a (τ a))ᴴ *ᵥ (R.J N Ll a (τ a) *ᵥ
        relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a v (R.lineCoordVec τ hL a)) =
      R.J Ll N a (τ a) *ᵥ relTensorVec (I₁ := fun b => R.Idx Ll a b) (I₂ := fun b => R.Idx N b (τ a)) (τ a)
        (R.lineCoordVec τ hL a) (R.fibreLineUnpass τ hL s a v) := by
  have e : ∀ w : R.Idx (.tensor Ll N) a (τ a) → ℂ, w = R.J Ll N a (τ a) *ᵥ ((R.J Ll N a (τ a))ᴴ *ᵥ w) :=
    fun w => by rw [mulVec_mulVec, (R.j_unitary Ll N a (τ a)).2, one_mulVec]
  rw [e ((R.map s a (τ a))ᴴ *ᵥ _)]
  exact congrArg _ (R.rel_line_left τ hL a _)

include hS in
/-- Unpassing then passing a line is the identity. -/
theorem fibreLinePass_inv (a : Lab) (v : R.Idx N a a → ℂ) :
    R.fibreLinePass τ hL s a (R.fibreLineUnpass τ hL s a v) = v := by
  refine R.rel_right_inj τ hL a ?_
  rw [← R.fibreLinePass_spec₀, ← R.fibreLineUnpass_spec, mulVec_mulVec, R.map_swap_mul_adj hS, one_mulVec]

include hS in
/-- Passing then unpassing a line is the identity. -/
theorem inv_fibreLinePass (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) :
    R.fibreLineUnpass τ hL s a (R.fibreLinePass τ hL s a y) = y := by
  refine R.rel_left_inj τ hL a ?_
  rw [← R.fibreLineUnpass_spec, ← R.fibreLinePass_spec₀, mulVec_mulVec, R.map_adj_mul_swap hS, one_mulVec]

include hS in
/-- **The neutral isomorphism is isometric** (Lemma 17.19). -/
theorem fibreLinePass_dot (a : Lab) (y y' : R.Idx N (τ a) (τ a) → ℂ) :
    star (R.fibreLinePass τ hL s a y) ⬝ᵥ R.fibreLinePass τ hL s a y' = star y ⬝ᵥ y' := by
  have h := dot_unitary (R.J N Ll a (τ a)) (R.j_unitary N Ll a (τ a)).1
    (relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a (R.fibreLinePass τ hL s a y)
      (R.lineCoordVec τ hL a))
    (relTensorVec (I₁ := fun b => R.Idx N a b) (I₂ := fun b => R.Idx Ll b (τ a)) a (R.fibreLinePass τ hL s a y')
      (R.lineCoordVec τ hL a))
  rw [← R.fibreLinePass_spec₀, ← R.fibreLinePass_spec₀, dot_unitary _ (R.map_adj_mul_swap hS a (τ a)),
    dot_unitary _ (R.j_unitary Ll N a (τ a)).1, relTensorVec_dot, relTensorVec_dot, lineCoordVec_dot] at h
  simpa using h.symm

variable (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hfrob : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

include hS hηL hηR hfrob in
/-- **The neutral isomorphism preserves the star** (Lemma 17.19: it intertwines the two left regular representations
unitarily, and these are faithful star representations). -/
theorem fibreLinePass_starL (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) :
    R.fibreLinePass τ hL s a (R.starL (R.cupVec μ η) y) = R.starL (R.cupVec μ η) (R.fibreLinePass τ hL s a y) := by
  have key : ∀ z w : R.Idx N a a → ℂ,
      star z ⬝ᵥ R.leftMul μ (R.fibreLinePass τ hL s a (R.starL (R.cupVec μ η) y)) a w =
        star z ⬝ᵥ R.leftMul μ (R.starL (R.cupVec μ η) (R.fibreLinePass τ hL s a y)) a w := by
    intro z w
    rw [← R.fibreLinePass_inv τ hL hS a z, ← R.fibreLinePass_inv τ hL hS a w, ← R.fibreLinePass_mul τ hL hS,
      R.fibreLinePass_dot τ hL hS,
      ← R.leftMulMat_mulVec, ← R.leftMulMat_conjTranspose_cup hηL hfrob, ← dot_mulVec_adj, R.leftMulMat_mulVec,
      ← R.fibreLinePass_dot τ hL hS, R.fibreLinePass_mul τ hL hS, ← R.leftMulMat_mulVec, dot_mulVec_adj,
      R.leftMulMat_conjTranspose_cup hηL hfrob, R.leftMulMat_mulVec]
  have hw := fun z => key z (R.unitVec η a)
  simp only [R.leftMul_unitVec_right μ η hηR] at hw
  funext j
  simpa [dotProduct, Pi.single_apply] using hw (Pi.single j 1)

/-! ## The grading -/

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

/-- The grading operator squares to the identity on vectors. -/
theorem gradingOp_sq {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) :
    gradingOp p *ᵥ (gradingOp p *ᵥ v) = v := by
  funext i
  simp only [gradingOp, mulVec_diagonal, ← mul_assoc]
  rw [SymPlGH.Algebra.Super.sgn_mul_self, one_mul]

/-- The even part `(v + Γ v) / 2` of a vector. -/
def evenPartV {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) : n → ℂ :=
  (1 / 2 : ℂ) • (v + gradingOp p *ᵥ v)

/-- The odd part `(v - Γ v) / 2` of a vector. -/
def oddPartV {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) : n → ℂ :=
  (1 / 2 : ℂ) • (v - gradingOp p *ᵥ v)

/-- The even part of a vector is fixed by the grading. -/
theorem evenPartV_eig {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) :
    gradingOp p *ᵥ evenPartV p v = (1 : ℂ) • evenPartV p v := by
  rw [one_smul, evenPartV, mulVec_smul, mulVec_add, gradingOp_sq, add_comm]

/-- The odd part of a vector is negated by the grading. -/
theorem oddPartV_eig {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) :
    gradingOp p *ᵥ oddPartV p v = (-1 : ℂ) • oddPartV p v := by
  rw [oddPartV, mulVec_smul, mulVec_sub, gradingOp_sq, smul_comm, neg_one_smul, neg_sub]

/-- A vector is the sum of its even and odd parts. -/
theorem v_split {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) :
    v = evenPartV p v + oddPartV p v := by
  funext i
  simp only [evenPartV, oddPartV, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The grading of a vector is the difference of its even and odd parts. -/
theorem gv_split {n : Type} [Fintype n] [DecidableEq n] (p : n → ZMod 2) (v : n → ℂ) :
    gradingOp p *ᵥ v = evenPartV p v - oddPartV p v := by
  funext i
  simp only [evenPartV, oddPartV, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

include hparJ in
/-- **`J` carries the gradings of the factors to the grading of the tensor word.** -/
alias grading_J := SymPlGH.Evaluation.Ordinary.RegularFibre.gradingOp_J

include hparMap hparJ in
/-- **The neutral isomorphism is even.** -/
theorem fibreLinePass_grading (a : Lab) (y : R.Idx N (τ a) (τ a) → ℂ) :
    gradingOp (par N a a) *ᵥ R.fibreLinePass τ hL s a y =
      R.fibreLinePass τ hL s a (gradingOp (par N (τ a) (τ a)) *ᵥ y) := by
  have hl : gradingOp (par Ll a (τ a)) *ᵥ R.lineCoordVec τ hL a =
      sgn (par Ll a (τ a) (R.lineCoordIdx τ hL a)) • R.lineCoordVec τ hL a := by
    funext j
    simp only [gradingOp, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have hsgn : sgn (par Ll a (τ a) (R.lineCoordIdx τ hL a)) ≠ 0 := fun h0 => by
    have := SymPlGH.Algebra.Super.sgn_mul_self (par Ll a (τ a) (R.lineCoordIdx τ hL a))
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have hcomm : ∀ v, gradingOp (par (.tensor N Ll) a (τ a)) *ᵥ (R.map s a (τ a) *ᵥ v) =
      R.map s a (τ a) *ᵥ (gradingOp (par (.tensor Ll N) a (τ a)) *ᵥ v) := fun v => by
    rw [mulVec_mulVec, ← hparMap s, ← mulVec_mulVec]
  have h1 := R.grading_J par hparJ N Ll a (τ a) a (R.fibreLinePass τ hL s a y) (R.lineCoordVec τ hL a)
  rw [hl, relTensorVec_smul_right, mulVec_smul] at h1
  have h2 := h1
  rw [← R.fibreLinePass_spec₀, hcomm, R.grading_J par hparJ, hl, relTensorVec_smul_left, mulVec_smul, mulVec_smul,
    R.fibreLinePass_spec₀] at h2
  refine (R.rel_right_inj τ hL a ?_)
  exact (smul_right_injective _ hsgn h2).symm

end RegularFibre

end SymPlGH.Evaluation.Ordinary
