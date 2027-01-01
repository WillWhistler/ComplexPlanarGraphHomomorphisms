module

public import SymPlGH.Evaluation.Odd.Fine.OpenedBimodule

/-!
# A map natural for the opened right actions is carried across the passage by a right-equivariant map
Lemma 13.19, Lemma 15.17

Lemma 13.19 (`F(Y) = K ⊗ Y` with the right action `r_Y = (m ⊗ I)(I ⊗ c_Y^{-1})`), Lemma 15.17 (the
structural maps are natural for the passages of the extra words), Lemma 15.17.

For a special dagger Frobenius reference `K` with algebra of left multiplications `A`, a unitary passage
`c : K ⊗ Y → Y ⊗ K`, a map `Ψ : Y ⊗ K → Z` and an endomorphism `T` of `Z`:

* `mirrorSubalgebra`: the elements `t` of `A` whose right multiplication beside `Y` is carried by `Ψ` to an
  endomorphism of `Z` commuting with `T`; it is a subalgebra;
* `mirror_of_openedRight`: **if a map `Ê` of `K ⊗ Y` commutes with the opened right actions `cᴴ (1 ⊗ R_t) c`, and
  the elements carried by `Ψ` generate `A`, then `T (Ψ c) = (Ψ c) Ê` as soon as it holds on the unit column**
  `1 ⊗ η` of `Y ⊗ K`: the columns `cᴴ (1 ⊗ t η)` exhaust `K ⊗ Y`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1)
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

/-- Right multiplication by the point `t η` beside `Y`. -/
abbrev besideRight (m : Matrix X (X × X) ℂ) (η : Matrix X Unit ℂ) (t : Matrix X X ℂ) :
    Matrix (Y × X) (Y × X) ℂ :=
  (1 : Matrix Y Y ℂ) ⊗ₖ frobRight m (t * η)

include laws in
/-- `R_η = 1` beside `Y`. -/
theorem besideRight_one : besideRight (Y := Y) m η 1 = 1 := by
  unfold besideRight
  rw [Matrix.one_mul, frobRight_unit laws, one_kronecker_one]

/-- `R_((s t) η) = R_(t η) R_(s η)` beside `Y`, for `s ∈ A`. -/
theorem besideRight_mul {s t : Matrix X X ℂ} (hs : s ∈ regularAlg m laws) :
    besideRight (Y := Y) m η (s * t) = besideRight m η t * besideRight m η s := by
  have hs' : s = frobeniusLeftAction m (s * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one s) hs
  have e : s * t * η = frobeniusLeftAction m (s * η) * (t * η) := by
    conv_lhs => rw [Matrix.mul_assoc, hs']
  unfold besideRight
  rw [e, frobRight_mul laws, ← mul_kronecker_mul, Matrix.one_mul]

/-- Placing a matrix beside on the right is additive. -/
theorem besideRight_add (s t : Matrix X X ℂ) :
    besideRight (Y := Y) m η (s + t) = besideRight m η s + besideRight m η t := by
  unfold besideRight
  rw [Matrix.add_mul, frobRight_add, kronecker_add]

/-- Placing a matrix beside on the right commutes with scalar multiplication. -/
theorem besideRight_smul (a : ℂ) (t : Matrix X X ℂ) :
    besideRight (Y := Y) m η (a • t) = a • besideRight m η t := by
  unfold besideRight
  rw [Matrix.smul_mul, frobRight_smul, kronecker_smul]

variable (m η) in
/-- **An element carried by `Ψ` to an endomorphism commuting with `T`**: the right multiplication by its point beside
`Y`, followed by `Ψ`, is `Ψ` followed by an endomorphism `ρ` of `Z` commuting with `T`. -/
def MirrorCarried (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) (t : Matrix X X ℂ) : Prop :=
  ∃ ρ : Matrix Z Z ℂ, HMul.hMul (α := Matrix Z (Y × X) ℂ) (β := Matrix (Y × X) (Y × X) ℂ)
      (γ := Matrix Z (Y × X) ℂ) Ψ (besideRight m η t) =
    HMul.hMul (α := Matrix Z Z ℂ) (β := Matrix Z (Y × X) ℂ) (γ := Matrix Z (Y × X) ℂ) ρ Ψ ∧
    HMul.hMul (α := Matrix Z Z ℂ) (β := Matrix Z Z ℂ) (γ := Matrix Z Z ℂ) T ρ =
      HMul.hMul (α := Matrix Z Z ℂ) (β := Matrix Z Z ℂ) (γ := Matrix Z Z ℂ) ρ T

/-- The elements of the regular algebra carried through the mirror by `Ψ` and `T` are closed under
    products. -/
theorem mirrorCarried_mul (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) {s t : Matrix X X ℂ}
    (hs0 : s ∈ regularAlg m laws) (hs : MirrorCarried m η Ψ T s) (ht : MirrorCarried m η Ψ T t) :
    MirrorCarried m η Ψ T (s * t) := by
  obtain ⟨ρs, hs1, hs2⟩ := hs
  obtain ⟨ρt, ht1, ht2⟩ := ht
  refine ⟨ρt * ρs, ?_, ?_⟩
  · rw [besideRight_mul laws hs0, ← Matrix.mul_assoc, ht1, Matrix.mul_assoc, hs1, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, ht2, Matrix.mul_assoc, hs2, Matrix.mul_assoc]

/-- Elements carried through the mirror by `Ψ` and `T` are closed under sums. -/
theorem mirrorCarried_add (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) {s t : Matrix X X ℂ}
    (hs : MirrorCarried m η Ψ T s) (ht : MirrorCarried m η Ψ T t) : MirrorCarried m η Ψ T (s + t) := by
  obtain ⟨ρs, hs1, hs2⟩ := hs
  obtain ⟨ρt, ht1, ht2⟩ := ht
  refine ⟨ρs + ρt, ?_, ?_⟩
  · rw [besideRight_add, Matrix.mul_add, hs1, ht1, Matrix.add_mul]
  · rw [Matrix.mul_add, Matrix.add_mul, hs2, ht2]

include laws in
/-- Every scalar multiple of the identity is carried through the mirror. -/
theorem mirrorCarried_smul_one (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) (a : ℂ) :
    MirrorCarried m η Ψ T (a • 1) := by
  refine ⟨a • 1, ?_, ?_⟩
  · rw [besideRight_smul, besideRight_one laws, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

variable (m η) in
/-- **The elements carried by `Ψ` to endomorphisms commuting with `T`**, a subalgebra of `A`. -/
def mirrorSubalgebra (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) : Subalgebra ℂ (regularAlg m laws) where
  carrier := {t | MirrorCarried m η Ψ T (t : Matrix X X ℂ)}
  mul_mem' {s t} hs ht := mirrorCarried_mul laws Ψ T s.2 hs ht
  add_mem' {s t} hs ht := mirrorCarried_add Ψ T hs ht
  algebraMap_mem' a := by
    change MirrorCarried m η Ψ T (algebraMap ℂ (Matrix X X ℂ) a)
    rw [Algebra.algebraMap_eq_smul_one]
    exact mirrorCarried_smul_one laws Ψ T a

/-- **A map natural for the opened right actions is carried across the passage** Lemma 13.19, Lemma 15.17: if `Ê`
commutes with `cᴴ (1 ⊗ R_t) c` for every `t ∈ A`, the elements of a set generating `A` are carried by `Ψ` to
endomorphisms commuting with `T`, and `T Ψ = Ψ c Ê cᴴ` on the unit column `1 ⊗ η`, then `T (Ψ c) = (Ψ c) Ê`. -/
theorem mirror_of_openedRight (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (cu' : c * cᴴ = 1)
    (Ψ : Matrix Z (Y × X) ℂ) (T : Matrix Z Z ℂ) (Eh : Matrix (X × Y) (X × Y) ℂ)
    (hN : ∀ t : regularAlg m laws, Eh * openedRight m η c (t : Matrix X X ℂ) = openedRight m η c t * Eh)
    (S : Set (regularAlg m laws)) (hgen : Algebra.adjoin ℂ S = ⊤)
    (hS : ∀ t ∈ S, MirrorCarried m η Ψ T (t : Matrix X X ℂ))
    (h0 : T * Ψ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = Ψ * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η)) :
    T * (Ψ * c) = Ψ * c * Eh := by
  have hle : Algebra.adjoin ℂ S ≤ mirrorSubalgebra m η laws Ψ T := Algebra.adjoin_le fun t ht => hS t ht
  have hall : ∀ t : regularAlg m laws, MirrorCarried m η Ψ T (t : Matrix X X ℂ) :=
    fun t => hle (hgen ▸ Algebra.mem_top)
  set D := T * (Ψ * c) - Ψ * c * Eh with hDdef
  -- `c` carries the opened right action to the right multiplication.
  have hc : ∀ t : Matrix X X ℂ, c * openedRight m η c t = besideRight (Y := Y) m η t * c := by
    intro t
    unfold openedRight besideRight
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cu', Matrix.one_mul]
  have hcH : ∀ t : Matrix X X ℂ, openedRight m η c t * cᴴ = cᴴ * besideRight (Y := Y) m η t := by
    intro t
    unfold openedRight besideRight
    rw [Matrix.mul_assoc, cu', Matrix.mul_one]
  have hD : ∀ t : regularAlg m laws, ∃ ρ : Matrix Z Z ℂ, D * openedRight m η c (t : Matrix X X ℂ) = ρ * D := by
    intro t
    obtain ⟨ρ, h1, h2⟩ := hall t
    refine ⟨ρ, ?_⟩
    rw [hDdef, Matrix.sub_mul, Matrix.mul_sub]
    congr 1
    · rw [Matrix.mul_assoc T, Matrix.mul_assoc Ψ, hc, ← Matrix.mul_assoc Ψ, h1, Matrix.mul_assoc ρ,
        ← Matrix.mul_assoc T, h2, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc (Ψ * c), hN t, ← Matrix.mul_assoc, Matrix.mul_assoc Ψ c, hc, ← Matrix.mul_assoc Ψ, h1]
      simp only [Matrix.mul_assoc]
  have h1 : D * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = 0 := by
    rw [hDdef, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc T (Ψ * c), Matrix.mul_assoc Ψ c, cu', Matrix.mul_one,
      h0, sub_self]
  have h2 : ∀ a : Matrix X Unit ℂ, D * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ a) = 0 := by
    intro a
    have ht : frobeniusLeftAction m a ∈ regularAlg m laws :=
      frobeniusLeftAction_intertwines m a laws.assoc
    obtain ⟨ρ, hρ⟩ := hD ⟨frobeniusLeftAction m a, ht⟩
    have hu : frobeniusLeftAction m a * η = a := leftAction_unit laws a
    have hR : frobRight m a * η = a := by
      rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.one_mul]
    have ea : (1 : Matrix Y Y ℂ) ⊗ₖ a =
        besideRight (Y := Y) m η (frobeniusLeftAction m a) * ((1 : Matrix Y Y ℂ) ⊗ₖ η) := by
      unfold besideRight
      rw [← mul_kronecker_mul, Matrix.one_mul, hu, hR]
    rw [ea, ← Matrix.mul_assoc, Matrix.mul_assoc D, ← hcH, ← Matrix.mul_assoc]
    change D * openedRight m η c ((⟨frobeniusLeftAction m a, ht⟩ : regularAlg m laws) : Matrix X X ℂ) * cᴴ *
      ((1 : Matrix Y Y ℂ) ⊗ₖ η) = 0
    rw [hρ, Matrix.mul_assoc ρ, Matrix.mul_assoc ρ, h1, Matrix.mul_zero]
  have h3 : D * cᴴ = 0 := by
    ext i ⟨y, x⟩
    have hk : ∀ q : Y × X,
        ((1 : Matrix Y Y ℂ) ⊗ₖ (Matrix.of fun j (_ : Unit) => if j = x then (1 : ℂ) else 0)) q (y, ()) =
          if q = (y, x) then 1 else 0 := by
      rintro ⟨y', x'⟩
      rw [kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply]
      by_cases hy : y' = y <;> by_cases hx : x' = x <;> simp [hy, hx]
    have e := congrFun (congrFun (h2 (Matrix.of fun j (_ : Unit) => if j = x then (1 : ℂ) else 0)) i) (y, ())
    rw [Matrix.mul_apply] at e
    simp only [hk, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e]
    rfl
  have h4 : D = 0 := by
    rw [← Matrix.mul_one D, ← cu, ← Matrix.mul_assoc, h3, Matrix.zero_mul]
  exact sub_eq_zero.mp h4

section UnitColumn

variable {Xo : Type} [Fintype Xo] [DecidableEq Xo]

/-- The passage of the unit is unitary. -/
theorem unitCarrierPassage_mul_adj :
    unitCarrierPassage (H := Y) * (unitCarrierPassage (H := Y))ᴴ = 1 := by
  ext ⟨a, u⟩ ⟨b, v⟩
  simp only [unitCarrierPassage, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Fintype.univ_punit, Finset.sum_singleton]
  by_cases h : a = b <;> simp [h]

/-- **The unit column through a tie with the old frame** (Lemmas 13.19 and 15.17): if the passage `c` passes the
unit `η = K u`, the map `Ê` is `f` along `K` and `c` is `cY'` along `K`, then `Ψ c Ê cᴴ (1 ⊗ η)` is
`Ψ (1 ⊗ K) cY' f (u ⊗ 1)` read back through the passage of the unit. -/
theorem unitCol_of_tie (c : Matrix (Y × X) (X × Y) ℂ) (cu : cᴴ * c = 1) (Ψ : Matrix Z (Y × X) ℂ)
    (T : Matrix Z Z ℂ) (Eh : Matrix (X × Y) (X × Y) ℂ) (K : Matrix X Xo ℂ) (u : Matrix Xo Unit ℂ)
    (cY' : Matrix (Y × Xo) (Xo × Y) ℂ) (f : Matrix (Xo × Y) (Xo × Y) ℂ)
    (hpu : c * (η ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ η) * unitCarrierPassage (H := Y))
    (hW : Eh * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * f) (hη : K * u = η)
    (htie : c * (K ⊗ₖ (1 : Matrix Y Y ℂ)) = ((1 : Matrix Y Y ℂ) ⊗ₖ K) * cY')
    (h : T * Ψ * (((1 : Matrix Y Y ℂ) ⊗ₖ K) * ((1 : Matrix Y Y ℂ) ⊗ₖ u)) =
      Ψ * (((1 : Matrix Y Y ℂ) ⊗ₖ K) * cY') * (f * ((u ⊗ₖ (1 : Matrix Y Y ℂ)) *
        (unitCarrierPassage (H := Y))ᴴ))) :
    T * Ψ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = Ψ * c * Eh * cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) := by
  have kη : (1 : Matrix Y Y ℂ) ⊗ₖ η = ((1 : Matrix Y Y ℂ) ⊗ₖ K) * ((1 : Matrix Y Y ℂ) ⊗ₖ u) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hη]
  have kη' : η ⊗ₖ (1 : Matrix Y Y ℂ) = (K ⊗ₖ (1 : Matrix Y Y ℂ)) * (u ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hη]
  have e1 : (1 : Matrix Y Y ℂ) ⊗ₖ η = c * ((η ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitCarrierPassage (H := Y))ᴴ) := by
    rw [← Matrix.mul_assoc, hpu, Matrix.mul_assoc, unitCarrierPassage_mul_adj, Matrix.mul_one]
  have e2 : cᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ η) = (η ⊗ₖ (1 : Matrix Y Y ℂ)) * (unitCarrierPassage (H := Y))ᴴ := by
    conv_lhs => rw [e1]
    rw [← Matrix.mul_assoc, cu, Matrix.one_mul]
  rw [Matrix.mul_assoc (Ψ * c * Eh), e2, kη', Matrix.mul_assoc (K ⊗ₖ (1 : Matrix Y Y ℂ)),
    ← Matrix.mul_assoc (Ψ * c * Eh), Matrix.mul_assoc (Ψ * c), hW, ← Matrix.mul_assoc (Ψ * c),
    Matrix.mul_assoc Ψ c, htie]
  conv_lhs => rw [kη]
  rw [h]
  simp only [Matrix.mul_assoc]

end UnitColumn

end SymPlGH.Evaluation.Odd.Fine
