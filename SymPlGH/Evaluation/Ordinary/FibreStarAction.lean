module

public import SymPlGH.Evaluation.Ordinary.FermionPairOddGen
public import SymPlGH.Evaluation.Ordinary.FibreWordAct

/-!
# The adjoint of a left multiplication in a regular fibre

Lemma 17.16 (the fibre `F'(N)_(b,b)` as a superalgebra with involution), Lemma 17.8 (the left regular
representations are faithful star representations), Theorem 17.23 (the cup of `A` is the coproduct of the unit).

Let `μ` be a product on `N` with unit `η`, and `act : N ⊗ Y → Y` a unital action satisfying the Frobenius law
`act† act = (1 ⊗ act) α (μ† ⊗ 1)`. In a regular fibre the coproduct of the unit at a label `a` has coefficients
`unitCoprod` on the pairs of coordinates through an intermediate label. The adjoint of the action applied to a vector
is the coproduct of the unit with its second factor acting (`map_adjoint_act_mulVec`). Pairing the first factor with
`x` gives the star `fibreStar x` of a vector at `(a, a)`, and the adjoint of the multiplication by `x` is the
multiplication by its star (`leftMulMat_conjTranspose_star`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open scoped Kronecker

namespace RegularFibre

open RegularFermionFibre (relTensorVec_sum_left relTensorVec_sum_right)

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)

/-- The inner product of two relative tensors is the product of the inner products of their
    factors. -/
theorem relTensorVec_dot_self {I₁ I₂ : Lab → Type} [∀ k, Fintype (I₁ k)] [∀ k, Fintype (I₂ k)] (b : Lab)
    (x x' : I₁ b → ℂ) (y y' : I₂ b → ℂ) :
    star (relTensorVec b x y) ⬝ᵥ relTensorVec b x' y' = (star x ⬝ᵥ x') * (star y ⬝ᵥ y') := by
  simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply, relTensorVec]
  rw [Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ b) h)]
  simp only [dite_true, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [star_mul']; ring

/-- Relative tensors at distinct middle labels are orthogonal. -/
theorem relTensorVec_dot_ne {I₁ I₂ : Lab → Type} [∀ k, Fintype (I₁ k)] [∀ k, Fintype (I₂ k)] {b c : Lab}
    (h : c ≠ b) (x : I₁ b → ℂ) (y : I₂ b → ℂ) (x' : I₁ c → ℂ) (y' : I₂ c → ℂ) :
    star (relTensorVec b x y) ⬝ᵥ relTensorVec c x' y' = 0 := by
  simp only [dotProduct, Fintype.sum_sigma, Pi.star_apply, relTensorVec]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun p _ => ?_
  by_cases hm : m = b
  · subst hm
    simp [Ne.symm h]
  · simp [hm]

/-- The conjugate of a matrix applied to a vector, entrywise. -/
theorem star_mulVec_apply_eq {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix m n ℂ) (v : n → ℂ)
    (k : m) : star ((M *ᵥ v) k) = star v ⬝ᵥ (Mᴴ *ᵥ Pi.single k 1) := by
  simp [mulVec, dotProduct, conjTranspose_apply, Pi.single_apply, star_sum, mul_comm]

/-- Left multiplication in a regular fibre is additive over finite sums in the multiplier. -/
theorem leftMul_sum_left {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} {ι : Type} (s : Finset ι)
    (x : ι → R.Idx N a m → ℂ) (b : Lab) (v : R.Idx A m b → ℂ) :
    R.leftMul μ (∑ k ∈ s, x k) b v = ∑ k ∈ s, R.leftMul μ (x k) b v := by
  simp only [leftMul, relTensorVec_sum_left, mulVec_sum]

/-- Left multiplication in a regular fibre is homogeneous in the multiplier. -/
theorem leftMul_smul_left {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a m : Lab} (c : ℂ)
    (x : R.Idx N a m → ℂ) (b : Lab) (v : R.Idx A m b → ℂ) :
    R.leftMul μ (c • x) b v = c • R.leftMul μ x b v := by
  simp only [leftMul, RegularFermionFibre.relTensorVec_smul_left, mulVec_smul]

/-- Right multiplication in a regular fibre is additive over finite sums in the multiplier. -/
theorem rightMul_sum_left {N A : Word L} (ν : F.homSpan (.tensor A N) A) {m b : Lab} {ι : Type} (s : Finset ι)
    (x : ι → R.Idx N m b → ℂ) (a : Lab) (v : R.Idx A a m → ℂ) :
    R.rightMul ν (∑ k ∈ s, x k) a v = ∑ k ∈ s, R.rightMul ν (x k) a v := by
  simp only [rightMul, relTensorVec_sum_right, mulVec_sum]

/-- Right multiplication in a regular fibre is homogeneous in the multiplier. -/
theorem rightMul_smul_left {N A : Word L} (ν : F.homSpan (.tensor A N) A) {m b : Lab} (c : ℂ)
    (x : R.Idx N m b → ℂ) (a : Lab) (v : R.Idx A a m → ℂ) :
    R.rightMul ν (c • x) a v = c • R.rightMul ν x a v := by
  simp only [rightMul, RegularFermionFibre.relTensorVec_smul_right, mulVec_smul]

/-- **The coefficients of the coproduct of the unit at a label**, on the pairs of coordinates through an
intermediate label. -/
def unitCoprod {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (a : Lab) :
    (Σ c : Lab, R.Idx N a c × R.Idx N c a) → ℂ :=
  (R.J N N a a)ᴴ *ᵥ ((R.map μ a a)ᴴ *ᵥ (R.map η a a *ᵥ Pi.single (R.unitPt a) 1))

/-- **The star of a vector of the fibre at `(a, a)`**: the coproduct of the unit with its first factor paired with
the vector. -/
def fibreStar {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) {a : Lab}
    (x : R.Idx N a a → ℂ) : R.Idx N a a → ℂ :=
  fun j => ∑ i, star (x i) * R.unitCoprod μ η a ⟨a, (i, j)⟩

section Frobenius

variable {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (act : F.homSpan (.tensor N Y) Y)
  (hη : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
  (hF : act.1ᴴ * act.1 = ((1 : Mat F.dim N N) ⊗ₖ act.1) *
    (ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)) * (μ.1ᴴ ⊗ₖ (1 : Mat F.dim Y Y))))
  (Pr : F.homSpan Y Y)
  (hηP : act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)) = Pr.1 * ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit))
  (hPa : Pr.1ᴴ * act.1 = act.1)

include hηP in
/-- **The unit vector multiplies as the projection `Pr` through an action unital up to `Pr`.** -/
theorem leftMul_act_unit_proj (a b : Lab) (v : R.Idx Y a b → ℂ) :
    R.leftMul act (R.map η a a *ᵥ Pi.single (R.unitPt a) 1) b v = R.map Pr a b *ᵥ v := by
  simp only [leftMul]
  have h1 := R.j_natural η ⟨1, F.one_mem Y⟩ a b a (Pi.single (R.unitPt a) 1) v
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  have e : (⟨act.1 * (η.1 ⊗ₖ (1 : Mat F.dim Y Y)), F.comp_mem (F.tensor_mem η.2 (F.one_mem Y)) act.2⟩ :
      F.homSpan (.tensor .empty Y) Y) =
        ⟨Pr.1 * (⟨ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit), F.read_mem (.unitL Y)⟩ :
          F.homSpan (.tensor .empty Y) Y).1,
          F.comp_mem (⟨ofEquiv (Equiv.uniqueProd (Index F.dim Y) Unit), F.read_mem (.unitL Y)⟩ :
            F.homSpan (.tensor .empty Y) Y).2 Pr.2⟩ :=
    Subtype.ext hηP
  rw [e, R.map_comp, ← mulVec_mulVec, R.J_unitL]

include hηP hPa hF in
/-- **The adjoint of a Frobenius action unital up to a projection it absorbs, applied to a vector**, is the coproduct
of the unit with its second factor acting on the vector. -/
theorem map_adjoint_act_mulVec_proj (a b : Lab) (z : R.Idx Y a b → ℂ) :
    (R.map act a b)ᴴ *ᵥ z = R.J N Y a b *ᵥ ∑ p : (Σ c : Lab, R.Idx N a c × R.Idx N c a),
      R.unitCoprod μ η a p • relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx Y k b) p.1
        (Pi.single p.2.1 1) (R.leftMul act (Pi.single p.2.2 1) b z) := by
  set e := R.map η a a *ᵥ Pi.single (R.unitPt a) 1 with he
  have hz : R.map Pr a b *ᵥ z = R.map act a b *ᵥ (R.J N Y a b *ᵥ relTensorVec (I₁ := fun k => R.Idx N a k)
      (I₂ := fun k => R.Idx Y k b) a e z) := (R.leftMul_act_unit_proj η act Pr hηP a b z).symm
  have hA : (R.map act a b)ᴴ *ᵥ z = (R.map act a b)ᴴ *ᵥ (R.map Pr a b *ᵥ z) := by
    have e : (R.map Pr a b)ᴴ * R.map act a b = R.map act a b := by
      rw [← R.map_adjoint, ← R.map_comp]
      exact congrArg (fun f => R.map f a b) (Subtype.ext hPa)
    have h3 := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h3
    rw [mulVec_mulVec, h3]
  have hFm : (R.map act a b)ᴴ * R.map act a b =
      R.map (⟨(1 : Mat F.dim N N) ⊗ₖ act.1, F.tensor_mem (F.one_mem N) act.2⟩ :
          F.homSpan (.tensor N (.tensor N Y)) (.tensor N Y)) a b *
        (R.map (⟨ofEquiv (Equiv.prodAssoc (Index F.dim N) (Index F.dim N) (Index F.dim Y)),
          F.read_mem (.assoc N N Y)⟩ : F.homSpan (.tensor (.tensor N N) Y) (.tensor N (.tensor N Y))) a b *
        R.map (⟨μ.1ᴴ ⊗ₖ (1 : Mat F.dim Y Y), F.tensor_mem (F.adjoint_mem μ.2) (F.one_mem Y)⟩ :
          F.homSpan (.tensor N Y) (.tensor (.tensor N N) Y)) a b) := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext hF
  have hw : (R.map μ a a)ᴴ *ᵥ e = R.J N N a a *ᵥ R.unitCoprod μ η a := by
    simp only [he, unitCoprod, mulVec_mulVec, ← Matrix.mul_assoc, (R.j_unitary N N a a).2, Matrix.one_mul]
  have hsplit : R.unitCoprod μ η a = ∑ p : (Σ c : Lab, R.Idx N a c × R.Idx N c a),
      R.unitCoprod μ η a p • relTensorVec (I₁ := fun k => R.Idx N a k) (I₂ := fun k => R.Idx N k a) p.1
        (Pi.single p.2.1 1) (Pi.single p.2.2 1) := by
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · obtain ⟨c, i, j⟩ := q
      simp [relTensorVec]
    · intro p _ hpq
      obtain ⟨c, i, j⟩ := p
      obtain ⟨c', i', j'⟩ := q
      simp only [Pi.smul_apply, relTensorVec, smul_eq_mul]
      split_ifs with h
      · subst h
        simp only [Pi.single_apply]
        split_ifs with h1 h2 <;> simp_all
      · simp
    · intro h
      exact absurd (Finset.mem_univ q) h
  rw [hA, hz]
  conv_lhs => rw [mulVec_mulVec, hFm, ← mulVec_mulVec, ← mulVec_mulVec]
  have h1 := R.j_natural ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩ ⟨1, F.one_mem Y⟩ a b a e z
  rw [R.map_adjoint, R.map_one, one_mulVec, hw, hsplit, mulVec_sum, relTensorVec_sum_left] at h1
  erw [h1]
  simp only [mulVec_smul, RegularFermionFibre.relTensorVec_smul_left, mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨c, i, j⟩ := p
  have h2 := R.J_assoc N N Y a c a b (Pi.single i 1) (Pi.single j 1) z
  have h3 := R.j_natural ⟨1, F.one_mem N⟩ act a b c (Pi.single i 1)
    (R.J N Y c b *ᵥ relTensorVec (I₁ := fun k => R.Idx N c k) (I₂ := fun k => R.Idx Y k b) a (Pi.single j 1) z)
  rw [R.map_one, one_mulVec] at h3
  congr 1
  erw [h2, h3]
  rfl

include hηP hPa hF in
/-- **The adjoint of the multiplication by a vector is the multiplication by its star**, for an action unital up to a
projection it absorbs. -/
theorem leftMulMat_conjTranspose_star_proj {a : Lab} (x : R.Idx N a a → ℂ) (b : Lab) :
    (R.leftMulMat act x b)ᴴ = R.leftMulMat act (R.fibreStar μ η x) b := by
  ext j k
  simp only [conjTranspose_apply, leftMulMat, of_apply]
  rw [leftMul, mulVec_mulVec, star_mulVec_apply_eq, conjTranspose_mul, ← mulVec_mulVec,
    R.map_adjoint_act_mulVec_proj μ η act hF Pr hηP hPa a b, mulVec_mulVec, (R.j_unitary N Y a b).1, one_mulVec,
    dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [Fintype.sum_sigma, Finset.sum_eq_single a (fun c _ hc => Finset.sum_eq_zero fun q _ => by
    rw [relTensorVec_dot_ne hc, mul_zero]) (fun h => absurd (Finset.mem_univ a) h)]
  simp only [relTensorVec_dot_self]
  have hx : R.fibreStar μ η x = ∑ j', R.fibreStar μ η x j' • (Pi.single j' 1 : R.Idx N a a → ℂ) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, leftMul_sum_left, Finset.sum_apply]
  simp only [leftMul_smul_left, Pi.smul_apply, smul_eq_mul, fibreStar, Finset.sum_mul, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
  simp [dotProduct, Pi.single_apply]
  ring

include hη hF in
/-- **The adjoint of the multiplication by a vector is the multiplication by its star** (Lemma 17.16). -/
theorem leftMulMat_conjTranspose_star {a : Lab} (x : R.Idx N a a → ℂ) (b : Lab) :
    (R.leftMulMat act x b)ᴴ = R.leftMulMat act (R.fibreStar μ η x) b :=
  R.leftMulMat_conjTranspose_star_proj μ η act hF ⟨1, F.one_mem Y⟩ (by rw [hη, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul]) x b

end Frobenius

/-- **The right star of a vector of the fibre at `(b, b)`**: the coproduct of the unit with its second factor paired
with the vector. -/
def fibreStarR {N : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) {b : Lab}
    (x : R.Idx N b b → ℂ) : R.Idx N b b → ℂ :=
  fun i => ∑ j, star (x j) * R.unitCoprod μ η b ⟨b, (i, j)⟩

section FrobeniusRight

variable {N Y : Word L} (μ : F.homSpan (.tensor N N) N) (η : F.homSpan .empty N) (ν : F.homSpan (.tensor Y N) Y)
  (hη : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
  (hF : ν.1ᴴ * ν.1 = (ν.1 ⊗ₖ (1 : Mat F.dim N N)) *
    ((ofEquiv (Equiv.prodAssoc (Index F.dim Y) (Index F.dim N) (Index F.dim N)))ᴴ * ((1 : Mat F.dim Y Y) ⊗ₖ μ.1ᴴ)))
  (Pr : F.homSpan Y Y)
  (hηP : ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1) = Pr.1 * ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit))
  (hPa : Pr.1ᴴ * ν.1 = ν.1)

include hηP in
/-- **The unit vector multiplies on the right as the projection `Pr` through a right action unital up to `Pr`.** -/
theorem rightMul_act_unit_proj (a b : Lab) (v : R.Idx Y a b → ℂ) :
    R.rightMul ν (R.map η b b *ᵥ Pi.single (R.unitPt b) 1) a v = R.map Pr a b *ᵥ v := by
  simp only [rightMul]
  have h1 := R.j_natural ⟨1, F.one_mem Y⟩ η a b b v (Pi.single (R.unitPt b) 1)
  rw [R.map_one, one_mulVec] at h1
  rw [← h1, mulVec_mulVec, ← R.map_comp]
  have e : (⟨ν.1 * ((1 : Mat F.dim Y Y) ⊗ₖ η.1), F.comp_mem (F.tensor_mem (F.one_mem Y) η.2) ν.2⟩ :
      F.homSpan (.tensor Y .empty) Y) =
        ⟨Pr.1 * (⟨ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit), F.read_mem (.unitR Y)⟩ :
          F.homSpan (.tensor Y .empty) Y).1,
          F.comp_mem (⟨ofEquiv (Equiv.prodUnique (Index F.dim Y) Unit), F.read_mem (.unitR Y)⟩ :
            F.homSpan (.tensor Y .empty) Y).2 Pr.2⟩ :=
    Subtype.ext hηP
  rw [e, R.map_comp, ← mulVec_mulVec, R.J_unitR]

include hηP hPa hF in
/-- **The adjoint of a Frobenius right action unital up to a projection it absorbs, applied to a vector**, is the
coproduct of the unit with its first factor acting on the vector. -/
theorem map_adjoint_actR_mulVec_proj (a b : Lab) (z : R.Idx Y a b → ℂ) :
    (R.map ν a b)ᴴ *ᵥ z = R.J Y N a b *ᵥ ∑ p : (Σ c : Lab, R.Idx N b c × R.Idx N c b),
      R.unitCoprod μ η b p • relTensorVec (I₁ := fun k => R.Idx Y a k) (I₂ := fun k => R.Idx N k b) p.1
        (R.rightMul ν (Pi.single p.2.1 1) a z) (Pi.single p.2.2 1) := by
  set e := R.map η b b *ᵥ Pi.single (R.unitPt b) 1 with he
  have hz : R.map Pr a b *ᵥ z = R.map ν a b *ᵥ (R.J Y N a b *ᵥ relTensorVec (I₁ := fun k => R.Idx Y a k)
      (I₂ := fun k => R.Idx N k b) b z e) := (R.rightMul_act_unit_proj η ν Pr hηP a b z).symm
  have hA : (R.map ν a b)ᴴ *ᵥ z = (R.map ν a b)ᴴ *ᵥ (R.map Pr a b *ᵥ z) := by
    have e : (R.map Pr a b)ᴴ * R.map ν a b = R.map ν a b := by
      rw [← R.map_adjoint, ← R.map_comp]
      exact congrArg (fun f => R.map f a b) (Subtype.ext hPa)
    have h3 := congrArg Matrix.conjTranspose e
    rw [conjTranspose_mul, conjTranspose_conjTranspose] at h3
    rw [mulVec_mulVec, h3]
  have hFm : (R.map ν a b)ᴴ * R.map ν a b =
      R.map (⟨ν.1 ⊗ₖ (1 : Mat F.dim N N), F.tensor_mem ν.2 (F.one_mem N)⟩ :
          F.homSpan (.tensor (.tensor Y N) N) (.tensor Y N)) a b *
        (R.map (assocInv Y N N) a b *
        R.map (⟨(1 : Mat F.dim Y Y) ⊗ₖ μ.1ᴴ, F.tensor_mem (F.one_mem Y) (F.adjoint_mem μ.2)⟩ :
          F.homSpan (.tensor Y N) (.tensor Y (.tensor N N))) a b) := by
    rw [← R.map_adjoint, ← R.map_comp, ← R.map_comp, ← R.map_comp]
    congr 1
    exact Subtype.ext hF
  have hw : (R.map μ b b)ᴴ *ᵥ e = R.J N N b b *ᵥ R.unitCoprod μ η b := by
    simp only [he, unitCoprod, mulVec_mulVec, ← Matrix.mul_assoc, (R.j_unitary N N b b).2, Matrix.one_mul]
  have hsplit : R.unitCoprod μ η b = ∑ p : (Σ c : Lab, R.Idx N b c × R.Idx N c b),
      R.unitCoprod μ η b p • relTensorVec (I₁ := fun k => R.Idx N b k) (I₂ := fun k => R.Idx N k b) p.1
        (Pi.single p.2.1 1) (Pi.single p.2.2 1) := by
    funext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · obtain ⟨c, i, j⟩ := q
      simp [relTensorVec]
    · intro p _ hpq
      obtain ⟨c, i, j⟩ := p
      obtain ⟨c', i', j'⟩ := q
      simp only [Pi.smul_apply, relTensorVec, smul_eq_mul]
      split_ifs with h
      · subst h
        simp only [Pi.single_apply]
        split_ifs with h1 h2 <;> simp_all
      · simp
    · intro h
      exact absurd (Finset.mem_univ q) h
  rw [hA, hz]
  conv_lhs => rw [mulVec_mulVec, hFm, ← mulVec_mulVec, ← mulVec_mulVec]
  have h1 := R.j_natural ⟨1, F.one_mem Y⟩ ⟨μ.1ᴴ, F.adjoint_mem μ.2⟩ a b b z e
  rw [R.map_adjoint, R.map_one, one_mulVec, hw, hsplit, mulVec_sum, relTensorVec_sum_right] at h1
  erw [h1]
  simp only [mulVec_smul, RegularFermionFibre.relTensorVec_smul_right, mulVec_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨c, i, j⟩ := p
  congr 1
  have h2 := R.assocInv_mulVec Y N N a b c b z (Pi.single i 1) (Pi.single j 1)
  have h3 := R.j_natural ν ⟨1, F.one_mem N⟩ a b c
    (R.J Y N a c *ᵥ relTensorVec (I₁ := fun k => R.Idx Y a k) (I₂ := fun k => R.Idx N k c) b z (Pi.single i 1))
    (Pi.single j 1)
  rw [R.map_one, one_mulVec] at h3
  erw [h2, h3]
  rfl

include hηP hPa hF in
/-- **The adjoint of a right multiplication by a vector is the right multiplication by its right star**, for a right
action unital up to a projection it absorbs. -/
theorem rightMulMat_conjTranspose_star_proj {b : Lab} (x : R.Idx N b b → ℂ) (a : Lab) :
    (R.rightMulMat ν x a)ᴴ = R.rightMulMat ν (R.fibreStarR μ η x) a := by
  ext j k
  simp only [conjTranspose_apply, rightMulMat, of_apply]
  rw [rightMul, mulVec_mulVec, star_mulVec_apply_eq, conjTranspose_mul, ← mulVec_mulVec,
    R.map_adjoint_actR_mulVec_proj μ η ν hF Pr hηP hPa a b, mulVec_mulVec, (R.j_unitary Y N a b).1, one_mulVec,
    dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [Fintype.sum_sigma, Finset.sum_eq_single b (fun c _ hc => Finset.sum_eq_zero fun q _ => by
    rw [relTensorVec_dot_ne hc, mul_zero]) (fun h => absurd (Finset.mem_univ b) h)]
  simp only [relTensorVec_dot_self]
  have hx : R.fibreStarR μ η x = ∑ i', R.fibreStarR μ η x i' • (Pi.single i' 1 : R.Idx N b b → ℂ) := by
    funext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, rightMul_sum_left, Finset.sum_apply]
  simp only [rightMul_smul_left, Pi.smul_apply, smul_eq_mul, fibreStarR, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j' _ => ?_
  simp [dotProduct, Pi.single_apply]
  ring

include hη hF in
/-- **The adjoint of a right multiplication by a vector is the right multiplication by its right star.** -/
theorem rightMulMat_conjTranspose_star {b : Lab} (x : R.Idx N b b → ℂ) (a : Lab) :
    (R.rightMulMat ν x a)ᴴ = R.rightMulMat ν (R.fibreStarR μ η x) a :=
  R.rightMulMat_conjTranspose_star_proj μ η ν hF ⟨1, F.one_mem Y⟩ (by rw [hη, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul]) x a

end FrobeniusRight

section Grading

open SymPlGH.Algebra.Super (gradingOp sgn)

variable (par : ∀ W a b, R.Idx W a b → ZMod 2)
  (hparMap : ∀ {X Y : Word L} (f : F.homSpan X Y) (a b : Lab),
    R.map f a b * gradingOp (par X a b) = gradingOp (par Y a b) * R.map f a b)
  (hparJ : ∀ (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) (s t : ℂ),
    gradingOp (par X a b) *ᵥ x = s • x → gradingOp (par Y b c) *ᵥ y = t • y →
      gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
        (s * t) • (R.J X Y a c *ᵥ relTensorVec b x y))

/-- The grading operator multiplies the basis vector at `i` by the sign of its parity. -/
theorem gradingOp_mulVec_single {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ZMod 2) (i : ι) :
    gradingOp pr *ᵥ Pi.single i 1 = sgn (pr i) • Pi.single i 1 := by
  funext k
  simp [gradingOp, mulVec_single, Pi.single_apply]

include hparJ in
/-- **The tensor structure of a graded fibre carries the grading of the factors.** -/
theorem gradingOp_J (X Y : Word L) (a c b : Lab) (x : R.Idx X a b → ℂ) (y : R.Idx Y b c → ℂ) :
    gradingOp (par (.tensor X Y) a c) *ᵥ (R.J X Y a c *ᵥ relTensorVec b x y) =
      R.J X Y a c *ᵥ relTensorVec b (gradingOp (par X a b) *ᵥ x) (gradingOp (par Y b c) *ᵥ y) := by
  have hv : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ), v = ∑ i, v i • (Pi.single i 1 : ι → ℂ) :=
    fun v => by funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv x, hv y]
  conv_rhs => rw [hv x, hv y]
  simp only [relTensorVec_sum_left, relTensorVec_sum_right, RegularFermionFibre.relTensorVec_smul_left,
    RegularFermionFibre.relTensorVec_smul_right, mulVec_sum, mulVec_smul, Finset.smul_sum, smul_smul,
    gradingOp_mulVec_single]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hparJ X Y a c b _ _ _ _ (gradingOp_mulVec_single _ _) (gradingOp_mulVec_single _ _), smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

include hparMap hparJ in
/-- **The multiplications of a graded fibre are graded** (`Γ L_x Γ = L_(Γ x)`). -/
theorem leftMulMat_grading {N A : Word L} (μ : F.homSpan (.tensor N A) A) {a : Lab} (x : R.Idx N a a → ℂ)
    (b : Lab) :
    gradingOp (par A a b) * R.leftMulMat μ x b * gradingOp (par A a b) =
      R.leftMulMat μ (gradingOp (par N a a) *ᵥ x) b := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, R.leftMulMat_mulVec, R.leftMulMat_mulVec, leftMul, leftMul,
    mulVec_mulVec (M := gradingOp (par A a b)), ← hparMap, ← mulVec_mulVec, R.gradingOp_J par hparJ,
    mulVec_mulVec (M := gradingOp (par A a b)) (N := gradingOp (par A a b)),
    SymPlGH.Algebra.Super.gradingOp_mul_self, one_mulVec]

end Grading

end RegularFibre

end SymPlGH.Evaluation.Ordinary
