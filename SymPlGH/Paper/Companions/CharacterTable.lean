module

public import SymPlGH.Paper.Statement.Defs
public import SymPlGH.Paper.Example.Defs

@[expose] public section

attribute [local simp] Function.swap

/-!
# Character tables of finite abelian groups

A square matrix `H` over the algebraic numbers is the character table of a finite abelian group
`Ξ` when its columns are the elements of `Ξ`, its rows are all the characters `Ξ → Q̄ˣ`, and
`H(i, k) = χᵢ(gₖ)`. For such a matrix that is Hadamard, the sum of a character over the group is
the order of the group for the trivial character and `0` for every other one.

The character table of `𝔽₂ᵏ`, with the entries `(-1)^(a · g)`, is a real Hadamard matrix of
order `2ᵏ` (the Sylvester matrix `H₂^{⊗k}`): every character of `𝔽₂ᵏ` is `g ↦ (-1)^(a · g)` for
one `a`.
-/

namespace SymPlGH.Paper.Companions

open PlanarCounting.Statement SymPlGH.Paper SymPlGH.Paper.Example

/-- **The character table of a finite abelian group**: the columns of `H` are the elements of a
commutative group `Ξ` (through `σ`), its rows are all the homomorphisms `Ξ → Q̄ˣ` (through `χ`),
and `H(i, k) = χᵢ(σ k)`. -/
def IsAbelianCharacterTable {n : ℕ} (H : Matrix (Fin n) (Fin n) Qbar) : Prop :=
  ∃ (Ξ : Type) (_ : CommGroup Ξ) (σ : Fin n ≃ Ξ) (χ : Fin n ≃ (Ξ →* Qbarˣ)),
    ∀ i k, H i k = (χ i (σ k) : Qbar)

section Sums

variable {n : ℕ} {H : Matrix (Fin n) (Fin n) Qbar} {Ξ : Type} [CommGroup Ξ] {σ : Fin n ≃ Ξ}
  {χ : Fin n ≃ (Ξ →* Qbarˣ)}

open Classical in
/-- In a Hadamard character table, the sum of a character over the group is `n` for the
trivial character and `0` otherwise. -/
theorem sum_character_eq (hH : IsButsonHadamard H) (hχ : ∀ i k, H i k = (χ i (σ k) : Qbar))
    (ψ : Ξ →* Qbarˣ) :
    ∑ k, (ψ (σ k) : Qbar) = if ψ = 1 then (n : Qbar) else 0 := by
  have h := hH.2 (χ.symm ψ) (χ.symm 1)
  simp only [hχ, Equiv.apply_symm_apply, MonoidHom.one_apply, Units.val_one, inv_one,
    mul_one] at h
  rw [h]
  by_cases hψ : ψ = 1
  · simp [hψ]
  · have h' : χ.symm ψ ≠ χ.symm 1 := fun h' => hψ (χ.symm.injective h')
    simp [hψ, h']

end Sums

/-! ### The character table of `𝔽₂ᵏ` -/

section Sylvester

/-- The sign `(-1)^x` of a bit. -/
def bitSign (x : ZMod 2) : ℤ := if x = 0 then 1 else -1

theorem bitSign_add (x y : ZMod 2) : bitSign (x + y) = bitSign x * bitSign y := by
  revert x y; decide

theorem bitSign_mul_self (x : ZMod 2) : bitSign x * bitSign x = 1 := by
  revert x; decide

theorem bitSign_eq (x : ZMod 2) : bitSign x = 1 ∨ bitSign x = -1 := by
  revert x; decide

variable (k : ℕ)

/-- The entry `(-1)^(a · g)` of the character table of `𝔽₂ᵏ`. -/
def dotSign (a g : Fin k → ZMod 2) : ℤ := ∏ l, bitSign (a l * g l)

variable {k}

theorem dotSign_mul_left (a b g : Fin k → ZMod 2) :
    dotSign k a g * dotSign k b g = dotSign k (a + b) g := by
  rw [dotSign, dotSign, dotSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, add_mul, bitSign_add]

theorem dotSign_mul_right (a g h : Fin k → ZMod 2) :
    dotSign k a g * dotSign k a h = dotSign k a (g + h) := by
  rw [dotSign, dotSign, dotSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Pi.add_apply, mul_add, bitSign_add]

theorem dotSign_mul_self (a g : Fin k → ZMod 2) : dotSign k a g * dotSign k a g = 1 := by
  rw [dotSign, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun l _ => bitSign_mul_self _

/-- The character sum: `∑_g (-1)^(a · g)` is `2ᵏ` for `a = 0` and `0` otherwise. -/
theorem sum_dotSign (a : Fin k → ZMod 2) :
    ∑ g, dotSign k a g = if a = 0 then 2 ^ k else 0 := by
  simp only [dotSign]
  rw [← Fintype.prod_sum (fun l x => bitSign (a l * x))]
  have h : ∀ l, ∑ x : ZMod 2, bitSign (a l * x) = if a l = 0 then 2 else 0 := by
    intro l
    generalize a l = y
    revert y; decide
  simp_rw [h]
  split_ifs with ha
  · simp [ha]
  · obtain ⟨l, hl⟩ : ∃ l, a l ≠ 0 := by
      by_contra hc
      push Not at hc
      exact ha (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (ite_eq_right_iff.mpr fun h => absurd h hl)

/-- The character `g ↦ (-1)^(a · g)` of `𝔽₂ᵏ`, written multiplicatively, with values in `Q̄ˣ`. -/
noncomputable def dotCharacter (a : Fin k → ZMod 2) : Multiplicative (Fin k → ZMod 2) →* Qbarˣ where
  toFun g := Units.mkOfMulEqOne ((dotSign k a g.toAdd : ℤ) : Qbar) ((dotSign k a g.toAdd : ℤ) : Qbar)
    (by rw [← Int.cast_mul, dotSign_mul_self, Int.cast_one])
  map_one' := by
    ext
    simp [dotSign, bitSign]
  map_mul' g h := by
    ext
    simp only [toAdd_mul, Units.val_mul, Units.val_mkOfMulEqOne]
    rw [← Int.cast_mul, dotSign_mul_right]

theorem dotCharacter_apply (a g : Fin k → ZMod 2) :
    (dotCharacter a (Multiplicative.ofAdd g) : Qbar) = (dotSign k a g : Qbar) := rfl

theorem dotSign_single (a : Fin k → ZMod 2) (l : Fin k) :
    dotSign k a (Pi.single l 1) = bitSign (a l) := by
  rw [dotSign, Finset.prod_eq_single l]
  · simp
  · intro l' _ hl'
    simp [hl', bitSign]
  · simp

/-- Every character of `𝔽₂ᵏ` is `g ↦ (-1)^(a · g)` for exactly one `a`. -/
theorem dotCharacter_bijective : Function.Bijective (dotCharacter (k := k)) := by
  constructor
  · intro a b hab
    funext l
    have h := congrArg (fun ψ : Multiplicative (Fin k → ZMod 2) →* Qbarˣ =>
      (ψ (Multiplicative.ofAdd (Pi.single l 1)) : Qbar)) hab
    simp only [dotCharacter_apply, dotSign_single, Int.cast_inj] at h
    revert h
    generalize a l = x
    generalize b l = y
    revert x y; decide
  · intro ψ
    have hsq : ∀ g, (ψ g : Qbar) = 1 ∨ (ψ g : Qbar) = -1 := by
      intro g
      have h1 : (ψ g : Qbar) * (ψ g : Qbar) = 1 := by
        rw [← Units.val_mul, ← map_mul]
        have : g * g = 1 := by
          rw [← toAdd_eq_zero, toAdd_mul]
          funext l
          simp only [Pi.add_apply, Pi.zero_apply]
          generalize (Multiplicative.toAdd g) l = x
          revert x; decide
        rw [this, map_one, Units.val_one]
      exact mul_self_eq_one_iff.mp h1
    classical
    let a : Fin k → ZMod 2 := fun l =>
      if ψ (Multiplicative.ofAdd (Pi.single l 1)) = 1 then 0 else 1
    refine ⟨a, MonoidHom.ext fun g => Units.ext ?_⟩
    have hg : g = ∏ l, Multiplicative.ofAdd (Pi.single l (Multiplicative.toAdd g l) :
        Fin k → ZMod 2) := by
      rw [← ofAdd_sum, Finset.univ_sum_single]
      rfl
    have hval : ∀ (c : Fin k → ZMod 2) (h : Multiplicative (Fin k → ZMod 2)),
        ((dotCharacter c h : Qbarˣ) : Qbar) = ((dotSign k c (Multiplicative.toAdd h) : ℤ) : Qbar) :=
      fun _ _ => rfl
    rw [hg, map_prod, map_prod, Units.coe_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [hval, toAdd_ofAdd]
    generalize Multiplicative.toAdd g l = x
    have hx : x = 0 ∨ x = 1 := by revert x; decide
    rcases hx with rfl | rfl
    · simp [dotSign, bitSign]
    · rw [dotSign_single]
      rcases hsq (Multiplicative.ofAdd (Pi.single l 1)) with h | h
      · have hu : ψ (Multiplicative.ofAdd (Pi.single l 1)) = 1 := Units.val_eq_one.mp h
        simp [a, hu, bitSign]
      · have hu : ψ (Multiplicative.ofAdd (Pi.single l 1)) ≠ 1 := by
          intro hu
          rw [hu, Units.val_one] at h
          norm_num at h
        simp [a, hu, bitSign, h]

end Sylvester

/-! ### Real Hadamard matrices as complex Hadamard matrices -/

/-- A real Hadamard matrix, read over the algebraic numbers, is a complex Hadamard matrix with
root-of-unity entries. -/
theorem isButsonHadamard_of_isRealHadamard {q : ℕ} {H : Matrix (Fin q) (Fin q) ℤ}
    (hH : IsRealHadamard H) : IsButsonHadamard (H.map (Int.cast : ℤ → Qbar)) := by
  have hinv : ∀ a b, ((H a b : ℤ) : Qbar)⁻¹ = (H a b : Qbar) := by
    intro a b
    rcases hH.entry a b with h | h <;> simp [h]
  refine ⟨fun a b => ⟨2, two_pos, ?_⟩, fun a b => ?_⟩
  · rcases hH.entry a b with h | h <;> simp [h]
  · have h := congrArg (fun M : Matrix (Fin q) (Fin q) ℤ => ((M a b : ℤ) : Qbar)) hH.mul_transpose
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Int.cast_sum, Int.cast_mul] at h
    simp only [Matrix.map_apply, hinv, h]
    split_ifs <;> simp

/-! ### The Sylvester matrix of order `2ᵏ` -/

/-- A numbering of `𝔽₂ᵏ` by `Fin (2ᵏ)`. -/
noncomputable def cubeEquiv (k : ℕ) : Fin (2 ^ k) ≃ (Fin k → ZMod 2) :=
  (Fintype.equivFinOfCardEq (by simp [ZMod.card])).symm

/-- The Sylvester matrix `H₂^{⊗k}`: the character table of `𝔽₂ᵏ`, with the entries
`(-1)^(a · g)`, on `Fin (2ᵏ)`. -/
noncomputable def sylvester (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ :=
  fun i j => dotSign k (cubeEquiv k i) (cubeEquiv k j)

theorem isRealHadamard_sylvester (k : ℕ) : IsRealHadamard (sylvester k) where
  entry a b := mul_self_eq_one_iff.mp (dotSign_mul_self _ _)
  mul_transpose := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sylvester, dotSign_mul_left,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [(cubeEquiv k).sum_comp (fun g => dotSign k (cubeEquiv k a + cubeEquiv k b) g),
      sum_dotSign]
    have : cubeEquiv k a + cubeEquiv k b = 0 ↔ a = b := by
      rw [← (cubeEquiv k).injective.eq_iff]
      constructor
      · intro h
        funext l
        have hl := congrFun h l
        simp only [Pi.add_apply, Pi.zero_apply] at hl
        revert hl
        generalize cubeEquiv k a l = x
        generalize cubeEquiv k b l = y
        revert x y; decide
      · intro h
        rw [h]
        funext l
        simp only [Pi.add_apply, Pi.zero_apply]
        generalize cubeEquiv k b l = x
        revert x; decide
    simp only [this]
    split_ifs <;> simp

/-- The Sylvester matrix is the character table of `𝔽₂ᵏ`. -/
theorem isAbelianCharacterTable_sylvester (k : ℕ) :
    IsAbelianCharacterTable ((sylvester k).map (Int.cast : ℤ → Qbar)) :=
  ⟨Multiplicative (Fin k → ZMod 2), inferInstance, (cubeEquiv k).trans Multiplicative.ofAdd,
    (cubeEquiv k).trans (Equiv.ofBijective _ dotCharacter_bijective), fun _ _ => rfl⟩

end SymPlGH.Paper.Companions
