module

public import SymPlGH.Evaluation.Ordinary.QueerOddFacts
public import SymPlGH.Evaluation.Ordinary.Record.GeneratedSwap

@[expose] public section

attribute [local simp] Function.swap

/-!
# The transport of the neutral fibre along a line

Lemma 17.27 (a transported odd central involution is the target one times a sign), Lemma 17.8 (the exchange
of the strand past a field line is natural for the product), Lemma 17.16.

Let `σ : ℓ ⊗ N → N ⊗ ℓ` be a unitary exchange of the strand past a line letter `ℓ` whose fibre from `a` is one
coordinate `j` at the single label `m`. Then `σ` carries `t ⊗ x` to `α x ⊗ t` for a map `α` from the fibre of `N` at
`(m, m)` to that at `(a, a)` (`lineAlphaF`, `map_swap_eq`). When `σ` is natural for the product `μ` and unital
(`α (x y) = α x α y`, `lineAlphaF_mul`, `lineAlphaF_unit`), it is a bijection preserving the grading. When the odd
generators at `m` and at `a` are central on subspaces `Nm` and `Na` with `Na` the transport of `Nm` (Lemma 17.19: `α`
restricts to the neutral fibres), the sign of the line is central on `Na` (`lineSign_central`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

open RegularFermionFibre (relTensorVec_sum_left relTensorVec_sum_right)
open SymPlGH.Evaluation.Ordinary.TypedRecord (SwapLaws)

local notation "gComp" => TypedRecord.GenHom.comp
local notation "gTen" => TypedRecord.GenHom.tensor
local notation "gAdj" => TypedRecord.GenHom.adj
local notation "gId" => TypedRecord.GenHom.id
local notation "gAssoc" => TypedRecord.GenHom.assoc
local notation "gUnitR" => TypedRecord.GenHom.unitR
local notation "gUnitL" => TypedRecord.GenHom.unitL

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {ℓ N : Word L} (σ : F.homSpan (.tensor ℓ N) (.tensor N ℓ)) {a m : Lab} (j : R.Idx ℓ a m)

/-- **The transport of the fibre of `N` along the line**: the coefficient of `t ⊗ x` after the exchange. -/
def lineAlphaF (x : R.Idx N m m → ℂ) : R.Idx N a a → ℂ :=
  fun i => ((R.J N ℓ a m)ᴴ *ᵥ (R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ
    relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x))) ⟨a, (i, j)⟩

variable (hj : ∀ j' : R.Idx ℓ a m, j' = j) (hR : ∀ c, c ≠ a → IsEmpty (R.Idx ℓ c m))

include hj hR in
/-- A vector of the relative tensor product with `ℓ` on the right is the pure tensor of its coefficients with the
coordinate of the line. -/
theorem relTensor_line_eq (p : (Σ c : Lab, R.Idx N a c × R.Idx ℓ c m) → ℂ) :
    p = relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a
      (fun i => p ⟨a, (i, j)⟩) (Pi.single j 1) := by
  funext ⟨c, i, k⟩
  by_cases hc : c = a
  · subst hc
    rw [hj k]
    simp [relTensorVec]
  · exact (hR c hc).elim k

include hj hR in
/-- **The exchange carries `t ⊗ x` to `α x ⊗ t`.** -/
theorem map_swap_eq (x : R.Idx N m m → ℂ) :
    R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m
        (Pi.single j 1) x) =
      R.J N ℓ a m *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a
        (R.lineAlphaF σ j x) (Pi.single j 1) := by
  set v := R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k)
    (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x) with hv
  have h := R.relTensor_line_eq j hj hR ((R.J N ℓ a m)ᴴ *ᵥ v)
  have h2 := congrArg (fun w => R.J N ℓ a m *ᵥ w) h
  simp only [mulVec_mulVec, (R.j_unitary N ℓ a m).2, one_mulVec] at h2
  exact h2

include hj hR in
/-- The pure tensors with the coordinate of the line are separated by their coefficients. -/
theorem J_line_injective {x y : R.Idx N a a → ℂ}
    (h : R.J N ℓ a m *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a x
        (Pi.single j 1) =
      R.J N ℓ a m *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a y
        (Pi.single j 1)) : x = y := by
  have h2 := congrArg (fun w => (R.J N ℓ a m)ᴴ *ᵥ w) h
  simp only [mulVec_mulVec, (R.j_unitary N ℓ a m).1, one_mulVec] at h2
  funext i
  have := congrFun h2 ⟨a, (i, j)⟩
  simpa [relTensorVec] using this

section Natural

/-- The naturality of an exchange satisfying the swap laws, as an identity of generated maps. -/
theorem swapLaws_nat {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N} (hsw : SwapLaws σ μ η) :
    gComp (gTen (gId ℓ) μ) σ =
      gComp (gAdj (gAssoc ℓ N N)) (gComp (gTen σ (gId N))
        (gComp (gAssoc N ℓ N) (gComp (gTen (gId N) σ)
          (gComp (gAdj (gAssoc N N ℓ)) (gTen μ (gId ℓ)))))) := by
  apply Subtype.ext
  simp only [TypedRecord.GenHom.comp, TypedRecord.GenHom.tensor, TypedRecord.GenHom.adj, TypedRecord.GenHom.id,
    TypedRecord.GenHom.assoc]
  rw [hsw.1]

/-- The unit law of an exchange satisfying the swap laws, as an identity of generated maps. -/
theorem swapLaws_unit {μ : F.homSpan (.tensor N N) N} {η : F.homSpan .empty N} (hsw : SwapLaws σ μ η) :
    gComp (gComp (gAdj (gUnitR ℓ)) (gTen (gId ℓ) η)) σ =
      gComp (gAdj (gUnitL ℓ)) (gTen η (gId ℓ)) := by
  apply Subtype.ext
  simp only [TypedRecord.GenHom.comp, TypedRecord.GenHom.tensor, TypedRecord.GenHom.adj, TypedRecord.GenHom.id,
    TypedRecord.GenHom.unitR, TypedRecord.GenHom.unitL]
  rw [← Matrix.mul_assoc, hsw.2.1]

/-- The fibre map of a composite is the product of the fibre maps. -/
theorem map_comp' {X Y Z : Word L} (f : F.homSpan X Y) (g : F.homSpan Y Z) (a b : Lab) :
    R.map (gComp f g) a b = R.map g a b * R.map f a b := R.map_comp f g a b

variable (μ : F.homSpan (.tensor N N) N)
  (hnat : gComp (gTen (gId ℓ) μ) σ =
    gComp (assocInv ℓ N N) (gComp (gTen σ (gId N)) (gComp (gAssoc N ℓ N)
      (gComp (gTen (gId N) σ) (gComp (assocInv N N ℓ) (gTen μ (gId ℓ)))))))

include hj hR hnat in
/-- **The transport along the line is multiplicative** Lemma 17.8. -/
theorem lineAlphaF_mul (x y : R.Idx N m m → ℂ) :
    R.lineAlphaF σ j (R.leftMul μ x m y) = R.leftMul μ (R.lineAlphaF σ j x) a (R.lineAlphaF σ j y) := by
  apply R.J_line_injective j hj hR
  rw [← R.map_swap_eq σ j hj hR]
  have hm := congrArg (fun f => R.map f a m) hnat
  simp only [map_comp'] at hm
  have h0 := R.j_natural (gId ℓ) μ a m m (Pi.single j 1)
    (R.J N N m m *ᵥ relTensorVec (I₁ := fun k => R.Idx N m k) (I₂ := fun k => R.Idx N k m) m x y)
  erw [R.map_one, one_mulVec] at h0
  show R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ relTensorVec m (Pi.single j 1)
      (R.map μ m m *ᵥ (R.J N N m m *ᵥ relTensorVec m x y))) = _
  erw [← h0, mulVec_mulVec]
  erw [hm]
  simp only [← mulVec_mulVec]
  erw [R.assocInv_mulVec ℓ N N a m m m (Pi.single j 1) x y]
  have h1 := R.j_natural σ (gId N) a m m
    (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x) y
  erw [R.map_one, one_mulVec, R.map_swap_eq σ j hj hR] at h1
  erw [h1, R.J_assoc N ℓ N a a m m (R.lineAlphaF σ j x) (Pi.single j 1) y]
  have h2 := R.j_natural (gId N) σ a m a (R.lineAlphaF σ j x)
    (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) y)
  erw [R.map_one, one_mulVec, R.map_swap_eq σ j hj hR] at h2
  erw [h2, R.assocInv_mulVec N N ℓ a a a m (R.lineAlphaF σ j x) (R.lineAlphaF σ j y) (Pi.single j 1)]
  have h3 := R.j_natural μ (gId ℓ) a m a
    (R.J N N a a *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) a
      (R.lineAlphaF σ j x) (R.lineAlphaF σ j y)) (Pi.single j 1)
  erw [R.map_one, one_mulVec] at h3
  erw [h3]
  rfl

/-- The inverse left unitor joins the unit point on the left. -/
theorem adjUnitL_mulVec (X : Word L) (a' c : Lab) (x : R.Idx X a' c → ℂ) :
    R.map (gAdj (gUnitL X)) a' c *ᵥ x = R.J .empty X a' c *ᵥ relTensorVec a' (Pi.single (R.unitPt a') 1) x := by
  conv_lhs => rw [← R.J_unitL X a' c x]
  rw [mulVec_mulVec]
  erw [R.map_ofEquiv_inv_mul _ (F.read_mem (.unitL X)) a' c]
  rw [one_mulVec]

variable (η : F.homSpan .empty N)
  (hunit : gComp (gComp (unitRInv ℓ) (gTen (gId ℓ) η)) σ =
    gComp (gAdj (gUnitL ℓ)) (gTen η (gId ℓ)))

include hj hR hunit in
/-- **The transport along the line is unital.** -/
theorem lineAlphaF_unit : R.lineAlphaF σ j (R.unitVec η m) = R.unitVec η a := by
  apply R.J_line_injective j hj hR
  rw [← R.map_swap_eq σ j hj hR]
  have hm := congrArg (fun f => R.map f a m *ᵥ (Pi.single j 1 : R.Idx ℓ a m → ℂ)) hunit
  simp only [map_comp', ← mulVec_mulVec] at hm
  rw [R.unitRInv_mulVec, R.adjUnitL_mulVec] at hm
  have h0 := R.j_natural (gId ℓ) η a m m (Pi.single j 1) (Pi.single (R.unitPt m) 1)
  have h1 := R.j_natural η (gId ℓ) a m a (Pi.single (R.unitPt a) 1) (Pi.single j 1)
  erw [R.map_one, one_mulVec] at h0 h1
  erw [h0, h1] at hm
  exact hm

end Natural

section Unitary

variable (hσ : σ.1ᴴ * σ.1 = 1 ∧ σ.1 * σ.1ᴴ = 1)

/-- An isometry preserves inner products. -/
theorem dot_unitary_mulVec {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (M : Matrix κ ι ℂ) (hM : Mᴴ * M = 1)
    (v w : ι → ℂ) : star (M *ᵥ v) ⬝ᵥ (M *ᵥ w) = star v ⬝ᵥ w := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hM, one_mulVec]

include hσ in
/-- The fibre of the swap past a line is unitary. -/
theorem map_swap_unitary : (R.map σ a m)ᴴ * R.map σ a m = 1 ∧ R.map σ a m * (R.map σ a m)ᴴ = 1 := by
  rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp]
  constructor
  · rw [show (⟨σ.1ᴴ * σ.1, _⟩ : F.homSpan (.tensor ℓ N) (.tensor ℓ N)) = ⟨1, F.one_mem _⟩ from
      Subtype.ext hσ.1, R.map_one]
  · rw [show (⟨σ.1 * σ.1ᴴ, _⟩ : F.homSpan (.tensor N ℓ) (.tensor N ℓ)) = ⟨1, F.one_mem _⟩ from
      Subtype.ext hσ.2, R.map_one]

include hj hR hσ in
/-- **The transport along the line is isometric.** -/
theorem lineAlphaF_dot (x y : R.Idx N m m → ℂ) :
    star (R.lineAlphaF σ j x) ⬝ᵥ R.lineAlphaF σ j y = star x ⬝ᵥ y := by
  have h := dot_unitary_mulVec (R.map σ a m) (R.map_swap_unitary σ hσ).1
    (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x)
    (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) y)
  rw [R.map_swap_eq σ j hj hR, R.map_swap_eq σ j hj hR, dot_unitary_mulVec _ (R.j_unitary N ℓ a m).1,
    dot_unitary_mulVec _ (R.j_unitary ℓ N a m).1, relTensorVec_dot_self, relTensorVec_dot_self] at h
  simpa [dotProduct, Pi.single_apply] using h

variable (hL : ∀ c, c ≠ m → IsEmpty (R.Idx ℓ a c))

include hj hL in
/-- Every vector on the line-tensored fibre is a relative tensor with the line index. -/
theorem relTensor_line_eq_left (p : (Σ c : Lab, R.Idx ℓ a c × R.Idx N c m) → ℂ) :
    p = relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m
      (Pi.single j 1) (fun i => p ⟨m, (j, i)⟩) := by
  funext ⟨c, k, i⟩
  by_cases hc : c = m
  · subst hc
    rw [hj k]
    simp [relTensorVec]
  · exact (hL c hc).elim k

include hj hR hσ hL in
/-- **The transport along the line is onto.** -/
theorem lineAlphaF_surj (z : R.Idx N a a → ℂ) : ∃ x, R.lineAlphaF σ j x = z := by
  set p := (R.J ℓ N a m)ᴴ *ᵥ ((R.map σ a m)ᴴ *ᵥ (R.J N ℓ a m *ᵥ
    relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a z (Pi.single j 1))) with hp
  refine ⟨fun i => p ⟨m, (j, i)⟩, R.J_line_injective j hj hR ?_⟩
  rw [← R.map_swap_eq σ j hj hR, ← R.relTensor_line_eq_left j hj hL p, hp, mulVec_mulVec (M := R.J ℓ N a m),
    (R.j_unitary ℓ N a m).2, one_mulVec, mulVec_mulVec (M := R.map σ a m), (R.map_swap_unitary σ hσ).2, one_mulVec]

include hj hR hσ hL in
/-- **The transport maps the range of a projection onto the range of another** when it intertwines them. -/
theorem lineAlphaF_onto_of_comm (Pm : Matrix (R.Idx N m m) (R.Idx N m m) ℂ) (Pa : Matrix (R.Idx N a a) (R.Idx N a a) ℂ)
    (hPm : Pm * Pm = Pm) (hc : ∀ z, R.lineAlphaF σ j (Pm *ᵥ z) = Pa *ᵥ R.lineAlphaF σ j z)
    (z : R.Idx N a a → ℂ) (hz : Pa *ᵥ z = z) : ∃ z', Pm *ᵥ z' = z' ∧ R.lineAlphaF σ j z' = z := by
  obtain ⟨z'', rfl⟩ := R.lineAlphaF_surj σ j hj hR hσ hL z
  exact ⟨Pm *ᵥ z'', by rw [mulVec_mulVec, hPm], by rw [hc]; exact hz⟩

end Unitary

/-- The adjoint identity `⟨A z, w⟩ = ⟨z, Aᴴ w⟩` for the standard inner product. -/
theorem star_mulVec_dot {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) (z : ι → ℂ) (w : κ → ℂ) :
    star (A *ᵥ z) ⬝ᵥ w = star z ⬝ᵥ (Aᴴ *ᵥ w) := by
  rw [star_mulVec, ← dotProduct_mulVec]

/-- Matrices with the same sesquilinear form are equal. -/
theorem matrix_ext_dot {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (h : ∀ z w : ι → ℂ, star z ⬝ᵥ (A *ᵥ w) = star z ⬝ᵥ (B *ᵥ w)) : A = B := by
  ext i k
  have := h (Pi.single i 1) (Pi.single k 1)
  simpa [dotProduct, mulVec, Pi.single_apply] using this

section Star

variable (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hnat : gComp (gTen (gId ℓ) μ) σ =
    gComp (assocInv ℓ N N) (gComp (gTen σ (gId N)) (gComp (gAssoc N ℓ N)
      (gComp (gTen (gId N) σ) (gComp (assocInv N N ℓ) (gTen μ (gId ℓ)))))))
  (hσ : σ.1ᴴ * σ.1 = 1 ∧ σ.1 * σ.1ᴴ = 1) (hL : ∀ c, c ≠ m → IsEmpty (R.Idx ℓ a c))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))

include hj hR hnat hσ hL hηL hF in
/-- **The transport along the line carries the adjoint of a multiplication to the adjoint.** -/
theorem leftMulMat_lineAlphaF_adj (x : R.Idx N m m → ℂ) :
    (R.leftMulMat μ (R.lineAlphaF σ j x) a)ᴴ = R.leftMulMat μ (R.lineAlphaF σ j (R.fibreStar μ η x)) a := by
  apply matrix_ext_dot
  intro z w
  obtain ⟨z', rfl⟩ := R.lineAlphaF_surj σ j hj hR hσ hL z
  obtain ⟨w', rfl⟩ := R.lineAlphaF_surj σ j hj hR hσ hL w
  rw [← star_mulVec_dot, R.leftMulMat_mulVec, R.leftMulMat_mulVec, ← R.lineAlphaF_mul σ j hj hR μ hnat,
    ← R.lineAlphaF_mul σ j hj hR μ hnat, R.lineAlphaF_dot σ j hj hR hσ, R.lineAlphaF_dot σ j hj hR hσ,
    ← R.leftMulMat_mulVec, ← R.leftMulMat_mulVec, star_mulVec_dot,
    R.leftMulMat_conjTranspose_star μ η μ hηL hF x m]

include hj hR hnat hσ hL hηL hηR hF in
/-- **The transport along the line preserves the star.** -/
theorem fibreStar_lineAlphaF (x : R.Idx N m m → ℂ) :
    R.fibreStar μ η (R.lineAlphaF σ j x) = R.lineAlphaF σ j (R.fibreStar μ η x) := by
  have h := (R.leftMulMat_conjTranspose_star μ η μ hηL hF (R.lineAlphaF σ j x) a).symm.trans
    (R.leftMulMat_lineAlphaF_adj σ j hj hR μ η hnat hσ hL hηL hF x)
  have h2 := congrArg (fun M => M *ᵥ R.unitVec η a) h
  simp only [R.leftMulMat_mulVec_unit μ η hηR] at h2
  exact h2

end Star

section Grading

open SymPlGH.Algebra.Super (gradingOp sgn)

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

include hj hR hparMap hparJ in
/-- **The transport along the line preserves the grading.** -/
theorem lineAlphaF_grading (x : R.Idx N m m → ℂ) :
    R.lineAlphaF σ j (gradingOp (par N m m) *ᵥ x) = gradingOp (par N a a) *ᵥ R.lineAlphaF σ j x := by
  set c := sgn (par ℓ a m j) with hc
  have hct : gradingOp (par ℓ a m) *ᵥ (Pi.single j 1 : R.Idx ℓ a m → ℂ) = c • Pi.single j 1 :=
    gradingOp_mulVec_single _ _
  have hc0 : c ≠ 0 := by
    intro h0
    have := SymPlGH.Algebra.Super.sgn_mul_self (par ℓ a m j)
    rw [← hc, h0, zero_mul] at this
    exact zero_ne_one this
  apply R.J_line_injective j hj hR
  have e1 := R.gradingOp_J par hparJ ℓ N a m m (Pi.single j 1) x
  have e2 := R.gradingOp_J par hparJ N ℓ a m a (R.lineAlphaF σ j x) (Pi.single j 1)
  rw [hct, RegularFermionFibre.relTensorVec_smul_left, mulVec_smul] at e1
  rw [hct, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul] at e2
  have e3 : R.map σ a m *ᵥ (gradingOp (par (.tensor ℓ N) a m) *ᵥ (R.J ℓ N a m *ᵥ
      relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x)) =
      gradingOp (par (.tensor N ℓ) a m) *ᵥ (R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ
        relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m (Pi.single j 1) x)) := by
    rw [mulVec_mulVec, hparMap, ← mulVec_mulVec]
  rw [e1, R.map_swap_eq σ j hj hR, e2, mulVec_smul, R.map_swap_eq σ j hj hR] at e3
  exact (smul_right_injective _ hc0 e3)

end Grading

/-- The line transport is homogeneous. -/
theorem lineAlphaF_smul (c : ℂ) (x : R.Idx N m m → ℂ) : R.lineAlphaF σ j (c • x) = c • R.lineAlphaF σ j x := by
  funext i
  simp [lineAlphaF, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul]

/-- **The transport along the line is linear**: the matrix of its values at the coordinate vectors. -/
theorem lineAlphaF_eq_mulVec (x : R.Idx N m m → ℂ) :
    R.lineAlphaF σ j x = (Matrix.of fun i k => R.lineAlphaF σ j (Pi.single k 1) i) *ᵥ x := by
  conv_lhs => rw [show x = ∑ k, x k • (Pi.single k 1 : R.Idx N m m → ℂ) by
    funext t; simp [Finset.sum_apply, Pi.single_apply]]
  funext i
  simp only [lineAlphaF, relTensorVec_sum_right, RegularFermionFibre.relTensorVec_smul_right, mulVec_sum,
    mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm (x k) _

/-- **The transport along the line intertwines two operators when it does on the coordinate vectors.** -/
theorem lineAlphaF_comm_of_single (Pm : Matrix (R.Idx N m m) (R.Idx N m m) ℂ)
    (Pa : Matrix (R.Idx N a a) (R.Idx N a a) ℂ)
    (h : ∀ k, R.lineAlphaF σ j (Pm *ᵥ Pi.single k 1) = Pa *ᵥ R.lineAlphaF σ j (Pi.single k 1))
    (z : R.Idx N m m → ℂ) : R.lineAlphaF σ j (Pm *ᵥ z) = Pa *ᵥ R.lineAlphaF σ j z := by
  rw [R.lineAlphaF_eq_mulVec σ j (Pm *ᵥ z), R.lineAlphaF_eq_mulVec σ j z, mulVec_mulVec, mulVec_mulVec]
  congr 1
  refine Matrix.ext_of_mulVec_single fun k => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← R.lineAlphaF_eq_mulVec, ← R.lineAlphaF_eq_mulVec]
  exact h k

section Ratio

open SymPlGH.Algebra.Super (gradingOp sgn)

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))
  (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N)
  (hμ : μ.1 * (μ.1 ⊗ₖ (1 : Mat F.dim N N)) =
    μ.1 * ((1 : Mat F.dim N N) ⊗ₖ μ.1) * ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)))
  (hnat : gComp (gTen (gId ℓ) μ) σ =
    gComp (assocInv ℓ N N) (gComp (gTen σ (gId N)) (gComp (gAssoc N ℓ N)
      (gComp (gTen (gId N) σ) (gComp (assocInv N N ℓ) (gTen μ (gId ℓ)))))))
  (hunit : gComp (gComp (unitRInv ℓ) (gTen (gId ℓ) η)) σ =
    gComp (gAdj (gUnitL ℓ)) (gTen η (gId ℓ)))
  (hσ : σ.1ᴴ * σ.1 = 1 ∧ σ.1 * σ.1ᴴ = 1) (hL : ∀ c, c ≠ m → IsEmpty (R.Idx ℓ a c))
  (hηL : μ.1 * (η.1 ⊗ₖ (1 : Mat F.dim N N)) = ofEquiv (Equiv.uniqueProd (Index F.dim N) Unit))
  (hηR : μ.1 * ((1 : Mat F.dim N N) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim N) Unit))
  (hF : μ.1ᴴ * μ.1 = ((1 : Mat F.dim N N) ⊗ₖ μ.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim N)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim N N))))
  {um : R.Idx N m m → ℂ} {ua : R.Idx N a a → ℂ}
  (hum : gradingOp (par N m m) *ᵥ um = -um) (hua : gradingOp (par N a a) *ᵥ ua = -ua)
  {Nm : (R.Idx N m m → ℂ) → Prop} {Na : (R.Idx N a a → ℂ) → Prop}
  (hcm : ∀ v, Nm v → R.leftMul μ um m v = R.leftMul μ v m um)
  (hca : ∀ v, Na v → R.leftMul μ ua a v = R.leftMul μ v a ua)
  (hαN : ∀ z, Na z → ∃ z', Nm z' ∧ R.lineAlphaF σ j z' = z) (hNa : Na ua)
  (hsm : R.leftMul μ um m um = R.unitVec η m) (hsa : R.leftMul μ ua a ua = R.unitVec η a)
  (hstm : R.fibreStar μ η um = um) (hsta : R.fibreStar μ η ua = ua)

/-- **The sign of the line** (Lemma 17.27): the transported odd generator times the odd generator at the
target label. -/
def lineSign : R.Idx N a a → ℂ := R.leftMul μ (R.lineAlphaF σ j um) a ua

include hj hR hnat hcm hαN in
/-- The transported odd generator is central on `Na`, the transport of `Nm`. -/
theorem lineAlphaF_central (z : R.Idx N a a → ℂ) (hz : Na z) :
    R.leftMul μ (R.lineAlphaF σ j um) a z = R.leftMul μ z a (R.lineAlphaF σ j um) := by
  obtain ⟨z', hz', rfl⟩ := hαN z hz
  rw [← R.lineAlphaF_mul σ j hj hR μ hnat, ← R.lineAlphaF_mul σ j hj hR μ hnat, hcm z' hz']

include hj hR hnat hunit hσ hL hηL hηR hμ hcm hca hsm hsa in
/-- **The sign of the line carries the odd generator at the target to the transported one.** -/
theorem lineSign_mul : R.leftMul μ (R.lineSign σ j μ (um := um) (ua := ua)) a ua = R.lineAlphaF σ j um := by
  rw [lineSign, ← R.leftMul_assoc μ hμ, hsa]
  exact R.leftMul_unitVec_right μ η hηR _

include hj hR hnat hunit hσ hL hηL hηR hμ hcm hca hsm hsa hαN in
/-- **The sign of the line is central on `Na`.** -/
theorem lineSign_central (z : R.Idx N a a → ℂ) (hz : Na z) :
    R.leftMul μ (R.lineSign σ j μ (um := um) (ua := ua)) a z =
      R.leftMul μ z a (R.lineSign σ j μ (um := um) (ua := ua)) := by
  rw [lineSign, ← R.leftMul_assoc μ hμ, hca z hz, R.leftMul_assoc μ hμ,
    R.lineAlphaF_central σ j (hj := hj) (hR := hR) (μ := μ) (hnat := hnat) (hcm := hcm) (hαN := hαN) z hz,
    ← R.leftMul_assoc μ hμ]

include hj hR hnat hunit hσ hL hηL hηR hμ hcm hca hsm hsa hαN hNa in
/-- **The sign of the line is an involution.** -/
theorem lineSign_sq :
    R.leftMul μ (R.lineSign σ j μ (um := um) (ua := ua)) a (R.lineSign σ j μ (um := um) (ua := ua)) =
      R.unitVec η a := by
  have hc := R.lineSign_central σ j (hj := hj) (hR := hR) (μ := μ) (η := η) (hμ := hμ) (hnat := hnat)
    (hunit := hunit) (hσ := hσ) (hL := hL) (hηL := hηL) (hηR := hηR) (hcm := hcm) (hca := hca) (hsm := hsm)
    (hsa := hsa) (hαN := hαN) ua hNa
  have hm := R.lineSign_mul σ j (hj := hj) (hR := hR) (μ := μ) (η := η) (hμ := hμ) (hnat := hnat)
    (hunit := hunit) (hσ := hσ) (hL := hL) (hηL := hηL) (hηR := hηR) (hcm := hcm) (hca := hca) (hsm := hsm)
    (hsa := hsa)
  calc R.leftMul μ (R.lineSign σ j μ (um := um) (ua := ua)) a (R.lineSign σ j μ (um := um) (ua := ua))
      = R.leftMul μ (R.lineAlphaF σ j um) a (R.leftMul μ ua a (R.lineSign σ j μ (um := um) (ua := ua))) :=
        (R.leftMul_assoc μ hμ _ _ a _).symm
    _ = R.leftMul μ (R.lineAlphaF σ j um) a (R.lineAlphaF σ j um) := by rw [← hc, hm]
    _ = R.unitVec η a := by
        rw [← R.lineAlphaF_mul σ j hj hR μ hnat, hsm, R.lineAlphaF_unit σ j hj hR η hunit]

include hj hR hnat hunit hσ hL hηL hηR hμ hcm hca hsm hsa in
/-- **The exchange passes the odd generator** (Lemma 17.27): `t ⊗ u m` goes to `(s ⋆ u a) ⊗ t`. -/
theorem map_swap_oddGen (t : R.Idx ℓ a m → ℂ) :
    R.map σ a m *ᵥ (R.J ℓ N a m *ᵥ relTensorVec (I₁ := fun k => R.Idx ℓ a k) (I₂ := fun k => R.Idx N k m) m t um) =
      R.J N ℓ a m *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx ℓ k m) a
        (R.leftMul μ (R.lineSign σ j μ (um := um) (ua := ua)) a ua) t := by
  have ht : t = t j • (Pi.single j 1 : R.Idx ℓ a m → ℂ) := by
    funext k
    rw [hj k]
    simp
  rw [ht, RegularFermionFibre.relTensorVec_smul_left, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul,
    mulVec_smul, mulVec_smul, R.map_swap_eq σ j hj hR,
    R.lineSign_mul σ j (hj := hj) (hR := hR) (μ := μ) (η := η) (hμ := hμ) (hnat := hnat) (hunit := hunit)
      (hσ := hσ) (hL := hL) (hηL := hηL) (hηR := hηR) (hcm := hcm) (hca := hca) (hsm := hsm) (hsa := hsa)]

include hηL hηR hμ hF in
/-- The star of the fibre reverses products. -/
theorem fibreStar_leftMul (x y : R.Idx N a a → ℂ) :
    R.fibreStar μ η (R.leftMul μ x a y) = R.leftMul μ (R.fibreStar μ η y) a (R.fibreStar μ η x) := by
  have h : R.leftMulMat μ (R.fibreStar μ η (R.leftMul μ x a y)) a =
      R.leftMulMat μ (R.leftMul μ (R.fibreStar μ η y) a (R.fibreStar μ η x)) a := by
    rw [← R.leftMulMat_conjTranspose_star μ η μ hηL hF, ← R.leftMulMat_mul μ hμ, ← R.leftMulMat_mul μ hμ,
      Matrix.conjTranspose_mul, R.leftMulMat_conjTranspose_star μ η μ hηL hF,
      R.leftMulMat_conjTranspose_star μ η μ hηL hF]
  have h2 := congrArg (fun M => M *ᵥ R.unitVec η a) h
  simp only [R.leftMulMat_mulVec_unit μ η hηR] at h2
  exact h2

include hj hR hnat hunit hσ hL hηL hηR hμ hcm hca hsm hsa hF hstm hsta hαN hNa in
/-- **The sign of the line is self-adjoint.** -/
theorem fibreStar_lineSign :
    R.fibreStar μ η (R.lineSign σ j μ (um := um) (ua := ua)) = R.lineSign σ j μ (um := um) (ua := ua) := by
  rw [lineSign, R.fibreStar_leftMul μ η hμ hηL hηR hF, hsta,
    R.fibreStar_lineAlphaF σ j hj hR μ η hnat hσ hL hηL hηR hF, hstm]
  exact (R.lineAlphaF_central σ j (hj := hj) (hR := hR) (μ := μ) (hnat := hnat) (hcm := hcm) (hαN := hαN) ua hNa).symm

include hparMap hparJ in
/-- The grading of the fibre is multiplicative. -/
theorem gradingOp_leftMul (x y : R.Idx N a a → ℂ) :
    gradingOp (par N a a) *ᵥ R.leftMul μ x a y =
      R.leftMul μ (gradingOp (par N a a) *ᵥ x) a (gradingOp (par N a a) *ᵥ y) := by
  rw [← R.leftMulMat_mulVec, ← R.leftMulMat_mulVec, ← R.leftMulMat_grading par hparMap hparJ μ x a,
    mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, SymPlGH.Algebra.Super.gradingOp_mul_self,
    Matrix.mul_one]

include hj hR hparMap hparJ hum hua in
/-- **The sign of the line is even.** -/
theorem gradingOp_lineSign :
    gradingOp (par N a a) *ᵥ R.lineSign σ j μ (um := um) (ua := ua) = R.lineSign σ j μ (um := um) (ua := ua) := by
  rw [lineSign, R.gradingOp_leftMul par hparMap hparJ μ, ← R.lineAlphaF_grading σ j hj hR par hparMap hparJ, hum,
    hua, show -um = (-1 : ℂ) • um by simp, R.lineAlphaF_smul, R.leftMul_smul_left]
  simp only [leftMul, show -ua = (-1 : ℂ) • ua by simp, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul,
    smul_smul]
  norm_num

end Ratio

end RegularFibre

end SymPlGH.Evaluation.Ordinary
