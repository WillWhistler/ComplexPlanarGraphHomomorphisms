module

public import SymPlGH.Algebra.SuperStar.CentreColumn

@[expose] public section

attribute [local simp] Function.swap

/-!
# A unital even anti-homomorphism up to signs covers every graded block

Section 17: on each receiving graded-simple block the map is a unital even star homomorphism from one input
block, zero on the others, and all blocks have one dimension. The kernel of the even unital star homomorphism
obtained after undoing the supertranspose is a graded ideal, so a nonzero restriction to a source block is
injective, hence onto by equal dimensions.

Let `ψ` be a linear endomorphism of a finite `*`-superalgebra `A` commuting with the parity, fixing the unit and
reversing products of homogeneous elements up to scalars, and let the graded blocks of `A` have one dimension. For a
block unit `z`, the elements `x` with `ψ(x) z = 0` form a graded two-sided ideal, a sum of blocks
(`gradedIdeal_eq_blocks`), which does not contain the unit. On a block outside it `x ↦ ψ(x) z` is injective into the
block of `z`, of the same dimension, hence onto: every `w z` is some `ψ(n) z` (`exists_anti_mul_block`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra

open Matrix

variable {A : FinSuperStarAlgebra}

/-- An element is homogeneous. -/
def Homog (A : FinSuperStarAlgebra) (x : Fin A.N → ℂ) : Prop := A.γ *ᵥ x = x ∨ A.γ *ᵥ x = -x

/-- The even part of an element. -/
abbrev evenPt (A : FinSuperStarAlgebra) (x : Fin A.N → ℂ) : Fin A.N → ℂ := (1 / 2 : ℂ) • (x + A.γ *ᵥ x)

/-- The odd part of an element. -/
abbrev oddPt (A : FinSuperStarAlgebra) (x : Fin A.N → ℂ) : Fin A.N → ℂ := (1 / 2 : ℂ) • (x - A.γ *ᵥ x)

/-- The even part of an element is homogeneous. -/
theorem evenPt_homog (x : Fin A.N → ℂ) : A.Homog (A.evenPt x) :=
  Or.inl (by rw [evenPt, mulVec_smul, mulVec_add, γ_γ, add_comm])

/-- The odd part of an element is homogeneous. -/
theorem oddPt_homog (x : Fin A.N → ℂ) : A.Homog (A.oddPt x) :=
  Or.inr (by rw [oddPt, mulVec_smul, mulVec_sub, γ_γ, ← smul_neg, neg_sub])

/-- Every element is the sum of its even and odd parts. -/
theorem evenPt_add_oddPt (x : Fin A.N → ℂ) : A.evenPt x + A.oddPt x = x := by
  rw [evenPt, oddPt, ← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
  norm_num

/-- The block subspace of a block unit: the elements it fixes by left multiplication. -/
def blockRange (A : FinSuperStarAlgebra) (z : Fin A.N → ℂ) : Submodule ℂ (Fin A.N → ℂ) where
  carrier := {x | A.mul z x = x}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [mul_add, hx, hy]
  zero_mem' := by simp only [Set.mem_ofPred_eq]; exact mul_zero _
  smul_mem' c x hx := by simp only [Set.mem_ofPred_eq] at *; rw [mul_smul, hx]

/-- An element lies in the block range of `z` exactly when left multiplication by `z` fixes it. -/
theorem mem_blockRange {z x : Fin A.N → ℂ} : x ∈ A.blockRange z ↔ A.mul z x = x := Iff.rfl

namespace EvenBlocks

variable (Z : A.EvenBlocks)

/-- Left multiplication by a block idempotent is idempotent. -/
theorem mul_z_idem (l : Fin Z.r) (x : Fin A.N → ℂ) : A.mul (Z.z l) (A.mul (Z.z l) x) = A.mul (Z.z l) x := by
  rw [← mul_assoc', Z.orth, ite_eq_left rfl]

/-- The block range of the `l`-th block idempotent has dimension `Z.k l`. -/
theorem finrank_blockRange (l : Fin Z.r) : Module.finrank ℂ (A.blockRange (Z.z l)) = Z.k l := by
  have hrange : A.blockRange (Z.z l) = LinearMap.range (Matrix.toLin' (Z.V l)) := by
    ext x
    rw [mem_blockRange, LinearMap.mem_range]
    constructor
    · intro hx
      refine ⟨(Z.V l)ᴴ *ᵥ x, ?_⟩
      rw [Matrix.toLin'_apply, mulVec_mulVec, Z.range, leftMat_mulVec, hx]
    · rintro ⟨v, rfl⟩
      rw [Matrix.toLin'_apply, ← leftMat_mulVec, ← Z.range, mulVec_mulVec, Matrix.mul_assoc, Z.iso,
        Matrix.mul_one]
  have hinj : Function.Injective (Matrix.toLin' (Z.V l)) := fun v w h => by
    have h' := congrArg (fun t => (Z.V l)ᴴ *ᵥ t) h
    simp only [Matrix.toLin'_apply, mulVec_mulVec, Z.iso, one_mulVec] at h'
    exact h'
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

end EvenBlocks

variable (Z : A.EvenBlocks) (ψ : (Fin A.N → ℂ) →ₗ[ℂ] (Fin A.N → ℂ))
  (hγ : ∀ x, ψ (A.γ *ᵥ x) = A.γ *ᵥ ψ x) (hu : ψ A.u = A.u)
  (hanti : ∀ x y, A.Homog x → A.Homog y → ∃ c : ℂ, ψ (A.mul x y) = c • A.mul (ψ y) (ψ x))

/-- The kernel of `x ↦ ψ(x) z` at a block unit `z`. -/
def antiKer (l : Fin Z.r) : Submodule ℂ (Fin A.N → ℂ) where
  carrier := {x | A.mul (ψ x) (Z.z l) = 0}
  add_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, add_mul, hx, hy, add_zero]
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero]; exact zero_mul _
  smul_mem' c x hx := by simp only [Set.mem_ofPred_eq] at *; rw [map_smul, smul_mul, hx, smul_zero]

include hγ in
/-- The anti-kernel of block `l` is stable under the grading. -/
theorem antiKer_γ (l : Fin Z.r) (x : Fin A.N → ℂ) (hx : x ∈ antiKer Z ψ l) : A.γ *ᵥ x ∈ antiKer Z ψ l := by
  change A.mul (ψ (A.γ *ᵥ x)) (Z.z l) = 0
  have h := congrArg (A.γ *ᵥ ·) (show A.mul (ψ x) (Z.z l) = 0 from hx)
  simp only [mulVec_zero, γ_mul, (Z.central l).1] at h
  rw [hγ, h]

include hγ in
/-- The anti-kernel of block `l` contains the even parts of its elements. -/
theorem antiKer_evenPt (l : Fin Z.r) {x : Fin A.N → ℂ} (hx : x ∈ antiKer Z ψ l) : A.evenPt x ∈ antiKer Z ψ l :=
  (antiKer Z ψ l).smul_mem _ ((antiKer Z ψ l).add_mem hx (antiKer_γ Z ψ hγ l x hx))

include hγ in
/-- The anti-kernel of block `l` contains the odd parts of its elements. -/
theorem antiKer_oddPt (l : Fin Z.r) {x : Fin A.N → ℂ} (hx : x ∈ antiKer Z ψ l) : A.oddPt x ∈ antiKer Z ψ l :=
  (antiKer Z ψ l).smul_mem _ ((antiKer Z ψ l).sub_mem hx (antiKer_γ Z ψ hγ l x hx))

/-- Splitting both factors into homogeneous parts. -/
theorem mem_of_homog_parts (I : Submodule ℂ (Fin A.N → ℂ)) (f : (Fin A.N → ℂ) → (Fin A.N → ℂ) → (Fin A.N → ℂ))
    (hfl : ∀ x x' y, f (x + x') y = f x y + f x' y) (hfr : ∀ x y y', f x (y + y') = f x y + f x y')
    (x y : Fin A.N → ℂ) (h : ∀ x' y', (x' = A.evenPt x ∨ x' = A.oddPt x) → A.Homog x' → A.Homog y' → f x' y' ∈ I) :
    f x y ∈ I := by
  rw [← evenPt_add_oddPt x, ← evenPt_add_oddPt y, hfl, hfr, hfr]
  exact I.add_mem (I.add_mem (h _ _ (Or.inl rfl) (evenPt_homog x) (evenPt_homog y))
      (h _ _ (Or.inl rfl) (evenPt_homog x) (oddPt_homog y)))
    (I.add_mem (h _ _ (Or.inr rfl) (oddPt_homog x) (evenPt_homog y))
      (h _ _ (Or.inr rfl) (oddPt_homog x) (oddPt_homog y)))

include hγ hanti in
/-- The anti-kernel of block `l` is a left ideal. -/
theorem antiKer_mul_left (l : Fin Z.r) (x : Fin A.N → ℂ) (hx : x ∈ antiKer Z ψ l) (y : Fin A.N → ℂ) :
    A.mul y x ∈ antiKer Z ψ l := by
  refine mem_of_homog_parts (antiKer Z ψ l) (fun a b => A.mul b a) (fun a a' b => mul_add b a a')
    (fun a b b' => add_mul b b' a) x y fun x' y' hx' hxh hyh => ?_
  have hk : x' ∈ antiKer Z ψ l := by
    rcases hx' with rfl | rfl
    · exact antiKer_evenPt Z ψ hγ l hx
    · exact antiKer_oddPt Z ψ hγ l hx
  obtain ⟨c, hc⟩ := hanti y' x' hyh hxh
  change A.mul (ψ (A.mul y' x')) (Z.z l) = 0
  rw [hc, smul_mul, mul_assoc', (Z.central l).2, ← mul_assoc', show A.mul (ψ x') (Z.z l) = 0 from hk, zero_mul,
    smul_zero]

include hγ hanti in
/-- The anti-kernel of block `l` is a right ideal. -/
theorem antiKer_mul_right (l : Fin Z.r) (x : Fin A.N → ℂ) (hx : x ∈ antiKer Z ψ l) (y : Fin A.N → ℂ) :
    A.mul x y ∈ antiKer Z ψ l := by
  refine mem_of_homog_parts (antiKer Z ψ l) (fun a b => A.mul a b) (fun a a' b => add_mul a a' b)
    (fun a b b' => mul_add a b b') x y fun x' y' hx' hxh hyh => ?_
  have hk : x' ∈ antiKer Z ψ l := by
    rcases hx' with rfl | rfl
    · exact antiKer_evenPt Z ψ hγ l hx
    · exact antiKer_oddPt Z ψ hγ l hx
  obtain ⟨c, hc⟩ := hanti x' y' hxh hyh
  change A.mul (ψ (A.mul x' y')) (Z.z l) = 0
  rw [hc, smul_mul, mul_assoc', show A.mul (ψ x') (Z.z l) = 0 from hk, mul_zero, smul_zero]

include hγ hu hanti in
/-- **Every element of a block is the image of an element under `ψ` followed by the block unit**, when all blocks
have one dimension (Section 17). -/
theorem exists_anti_mul_block (hk : ∀ l l', Z.k l = Z.k l') (l : Fin Z.r) (w : Fin A.N → ℂ) :
    ∃ n, A.mul (ψ n) (Z.z l) = A.mul w (Z.z l) := by
  obtain ⟨S, hS⟩ := gradedIdeal_eq_blocks Z.orth Z.ne Z.span (antiKer Z ψ l) (antiKer_mul_left Z ψ hγ hanti l)
    (antiKer_mul_right Z ψ hγ hanti l) (antiKer_γ Z ψ hγ l)
  -- some block lies outside the kernel
  obtain ⟨m, hm⟩ : ∃ m, m ∉ S := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    have huK : A.u ∈ antiKer Z ψ l := by
      rw [hS, show S = Finset.univ from Finset.eq_univ_of_forall hall, Z.sum, mul_one']
    have h0 : A.mul (ψ A.u) (Z.z l) = 0 := huK
    rw [hu, one_mul'] at h0
    exact Z.ne l h0
  -- the map `x ↦ ψ(x) z_l` from the block of `z_m` to the block of `z_l`
  let f : A.blockRange (Z.z m) →ₗ[ℂ] A.blockRange (Z.z l) :=
    { toFun := fun x => ⟨A.mul (ψ x.1) (Z.z l), by
        rw [mem_blockRange, (Z.central l).2, Z.mul_z_idem]⟩
      map_add' := fun x y => Subtype.ext (by simp only [Submodule.coe_add, map_add, add_mul])
      map_smul' := fun c x => Subtype.ext (by simp only [Submodule.coe_smul, map_smul, smul_mul, RingHom.id_apply]) }
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    have hxK : x.1 ∈ antiKer Z ψ l := congrArg Subtype.val hx
    have h1 := (hS x.1).mp hxK
    have hxm : A.mul (Z.z m) x.1 = x.1 := x.2
    rw [← hxm, ← mul_assoc', sum_mul, Finset.sum_eq_zero fun l' hl' => by
      have hne : l' ≠ m := fun h => hm (h ▸ hl')
      rw [Z.orth]; simp [hne], zero_mul] at h1
    rw [← hxm]
    exact h1.symm
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Z.finrank_blockRange, Z.finrank_blockRange, hk])]
    exact hinj
  obtain ⟨x, hx⟩ := hsurj ⟨A.mul w (Z.z l), by rw [mem_blockRange, (Z.central l).2, Z.mul_z_idem]⟩
  exact ⟨x.1, congrArg Subtype.val hx⟩

end SymPlGH.Algebra.SuperStar.FinSuperStarAlgebra
