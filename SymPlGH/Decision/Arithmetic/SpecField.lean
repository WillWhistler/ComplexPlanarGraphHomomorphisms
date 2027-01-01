module

public import SymPlGH.Decision.Arithmetic.SpecRel
public import SymPlGH.Structure.Tools.Specialization
public import SymPlGH.Problem.TwoSorted.TwoSortedBlock

/-!
# The specialization inside the field of the edge

See Section 40. The specialized numbers of
`SpecRel` lie in the field of the edge: with `z = φ ∘ a` for a field
embedding `φ`, `spec z U V F = φ ∘ specK a U V F` (`map_specK`), where the
torsion generators are products of the entries and the free ones are
Fermat numbers.

Equal relations give zero-preserving specializations in the sense of
Section 18: for zero-free tables directly (`izps_of_rel`), and for
the symmetric block of a rectangular table, whose zeros are exactly the
same-side positions (`izps_symmetricBlock`).
-/

@[expose] public section

namespace SymPlGH.Decision.Arithmetic

open SymPlGH.Structure.Tools SymPlGH.TwoSorted

variable {n : ℕ} {K : Type} [Field K]

/-- The generators in the field. -/
def genK (a : Fin n → K) (U : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n)) (k : Fin n) : K :=
  if k ∈ F then ((target k : ℕ) : K) else ∏ i, a i ^ U i k

/-- The specialized numbers in the field. -/
def specK (a : Fin n → K) (U V : Matrix (Fin n) (Fin n) ℤ) (F : Finset (Fin n)) (i : Fin n) : K :=
  ∏ k, genK a U F k ^ V k i

/-- Specialization commutes with a field embedding `φ : K → ℂ`: applying `φ` to the specialization
    `specK a U V F` inside `K` gives the complex specialization of `φ ∘ a`. -/
theorem map_specK (φ : K →+* ℂ) (a : Fin n → K) (U V : Matrix (Fin n) (Fin n) ℤ)
    (F : Finset (Fin n)) (i : Fin n) :
    φ (specK a U V F i) = spec (fun i => φ (a i)) U V F i := by
  unfold specK spec specVal
  rw [map_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_zpow₀]
  congr 1
  unfold genK
  split_ifs
  · simp
  · rw [map_prod]
    simp only [map_zpow₀]
    rfl

/-! ### Zero-preserving specializations from relations -/

/-- For nonzero `Aᵢ`, the product of `Aᵢ^(mᵢ - nᵢ)` is the quotient of the products of `Aᵢ^mᵢ` and
    `Aᵢ^nᵢ`. -/
theorem prod_zpow_sub_nat {ι : Type*} [Fintype ι] (A : ι → K) (hA : ∀ i, A i ≠ 0) (m n : ι → ℕ) :
    ∏ i, A i ^ ((m i : ℤ) - n i) = (∏ i, A i ^ m i) / ∏ i, A i ^ n i := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_sub₀ (hA i), zpow_natCast, zpow_natCast]

/-- Zero-free tables with the relations of the source in the target. -/
theorem izps_of_rel {ι : Type} [Fintype ι] (A B : ι → K) (hA : ∀ i, A i ≠ 0) (hB : ∀ i, B i ≠ 0)
    (hrel : ∀ v : ι → ℤ, ∏ i, A i ^ v i = 1 → ∏ i, B i ^ v i = 1) :
    IsZeroPreservingSpecialization A B := by
  refine ⟨fun i h => absurd h (hA i), fun m n _ h => ?_⟩
  have hv := hrel (fun i => (m i : ℤ) - n i) (by
    rw [prod_zpow_sub_nat A hA, h, div_self]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hA i))
  rw [prod_zpow_sub_nat B hB, div_eq_one_iff_eq
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hB i))] at hv
  exact hv

variable {l r : ℕ}

/-- A product of powers of the entries of the symmetric block splits into the products over its
    four blocks. -/
theorem prod_symmetricBlock (B : Fin l → Fin r → K) (m : Fin (l + r) × Fin (l + r) → ℕ) :
    ∏ p, symmetricBlock B p.1 p.2 ^ m p =
      ((∏ x : Fin l, ∏ x' : Fin l, (0 : K) ^ m (Fin.castAdd r x, Fin.castAdd r x')) *
        ∏ y : Fin r, ∏ y' : Fin r, (0 : K) ^ m (Fin.natAdd l y, Fin.natAdd l y')) *
      ∏ x, ∏ y, B x y ^ (m (Fin.castAdd r x, Fin.natAdd l y) + m (Fin.natAdd l y, Fin.castAdd r x)) := by
  rw [Fintype.prod_prod_type, Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, symmetricBlock_left_left, symmetricBlock_left_right,
    symmetricBlock_right_left, symmetricBlock_right_right, Finset.prod_mul_distrib, pow_add]
  rw [Finset.prod_comm (s := (Finset.univ : Finset (Fin r))) (t := (Finset.univ : Finset (Fin l)))
    (f := fun y x => B x y ^ m (Fin.natAdd l y, Fin.castAdd r x))]
  ring

/-- Same-side positions carry exponent zero. -/
def SameZero (m : Fin (l + r) × Fin (l + r) → ℕ) : Prop :=
  (∀ x x' : Fin l, m (Fin.castAdd r x, Fin.castAdd r x') = 0) ∧
    ∀ y y' : Fin r, m (Fin.natAdd l y, Fin.natAdd l y') = 0

/-- If a product of powers of the entries of the symmetric block is nonzero, the exponents vanish
    on its zero blocks. -/
theorem sameZero_of_ne (B : Fin l → Fin r → K) (m : Fin (l + r) × Fin (l + r) → ℕ)
    (h : ∏ p, symmetricBlock B p.1 p.2 ^ m p ≠ 0) : SameZero m := by
  rw [prod_symmetricBlock] at h
  have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul h)
  have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  refine ⟨fun x x' => ?_, fun y y' => ?_⟩
  · by_contra hm
    apply h1
    exact Finset.prod_eq_zero (Finset.mem_univ x)
      (Finset.prod_eq_zero (Finset.mem_univ x') (zero_pow hm))
  · by_contra hm
    apply h2
    exact Finset.prod_eq_zero (Finset.mem_univ y)
      (Finset.prod_eq_zero (Finset.mem_univ y') (zero_pow hm))

/-- When the exponents vanish on the zero blocks, the product of powers of the symmetric block is a
    product of powers of `B`. -/
theorem prod_symmetricBlock_of_sameZero (B : Fin l → Fin r → K)
    (m : Fin (l + r) × Fin (l + r) → ℕ) (h : SameZero m) :
    ∏ p, symmetricBlock B p.1 p.2 ^ m p =
      ∏ x, ∏ y, B x y ^ (m (Fin.castAdd r x, Fin.natAdd l y) + m (Fin.natAdd l y, Fin.castAdd r x)) := by
  rw [prod_symmetricBlock]
  simp [h.1, h.2]

/-- **Symmetric blocks**: a zero-free rectangular table whose relations hold
in a zero-free target. -/
theorem izps_symmetricBlock (B B' : Fin l → Fin r → K) (hB : ∀ x y, B x y ≠ 0)
    (hB' : ∀ x y, B' x y ≠ 0)
    (hrel : ∀ v : Fin l → Fin r → ℤ, ∏ x, ∏ y, B x y ^ v x y = 1 → ∏ x, ∏ y, B' x y ^ v x y = 1) :
    IsZeroPreservingSpecialization (fun p : Fin (l + r) × Fin (l + r) => symmetricBlock B p.1 p.2)
      (fun p => symmetricBlock B' p.1 p.2) := by
  refine ⟨fun p hp => ?_, fun m n hm h => ?_⟩
  · obtain ⟨i, j⟩ := p
    revert hp
    refine Fin.addCases (fun x => ?_) (fun y => ?_) i <;>
      refine Fin.addCases (fun x' => ?_) (fun y' => ?_) j
    all_goals intro hp
    all_goals simp_all
  · have sm := sameZero_of_ne B m hm
    have sn := sameZero_of_ne B n (h ▸ hm)
    rw [prod_symmetricBlock_of_sameZero B m sm, prod_symmetricBlock_of_sameZero B n sn] at h
    rw [prod_symmetricBlock_of_sameZero B' m sm, prod_symmetricBlock_of_sameZero B' n sn]
    set fm : Fin l → Fin r → ℕ := fun x y =>
      m (Fin.castAdd r x, Fin.natAdd l y) + m (Fin.natAdd l y, Fin.castAdd r x)
    set fn : Fin l → Fin r → ℕ := fun x y =>
      n (Fin.castAdd r x, Fin.natAdd l y) + n (Fin.natAdd l y, Fin.castAdd r x)
    have key : ∀ (C : Fin l → Fin r → K), (∀ x y, C x y ≠ 0) →
        ∏ x, ∏ y, C x y ^ ((fm x y : ℤ) - fn x y) =
          (∏ x, ∏ y, C x y ^ fm x y) / ∏ x, ∏ y, C x y ^ fn x y := by
      intro C hC
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_
      rw [zpow_sub₀ (hC x y), zpow_natCast, zpow_natCast]
    have ne : ∀ (C : Fin l → Fin r → K), (∀ x y, C x y ≠ 0) → ∀ f : Fin l → Fin r → ℕ,
        ∏ x, ∏ y, C x y ^ f x y ≠ 0 := fun C hC f =>
      Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ => pow_ne_zero _ (hC x y)
    have hv := hrel (fun x y => (fm x y : ℤ) - fn x y) (by
      rw [key B hB, h, div_self (ne B hB fn)])
    rw [key B' hB', div_eq_one_iff_eq (ne B' hB' fn)] at hv
    exact hv

end SymPlGH.Decision.Arithmetic
