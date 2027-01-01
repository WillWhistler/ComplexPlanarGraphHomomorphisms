module

public import SymPlGH.Core.FusionSelector
public import SymPlGH.Tensor.Symmetry.Changed
public import SymPlGH.Literature.CompactOpeningSquareBounds
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import SymPlGH.Util.SharedFacts

/-!
# The fusion table from closed reads

See Lemma 17.15. The argument is carried out in any linear monoidal
dagger category whose closed arrows are read by a faithful positive functional, with a
self-dual strand `V` (an exact pairing `(V, V)`), orthogonal self-adjoint projections `P_a`
resolving `V`, and a COPY `Δ`.

* The cup table `U(a, b) = read(η (P_a ⊗ P_b) η†)` is a nonnegative table with rows `d` and the
  vacuum entry `d`; finitely many rays of its pointwise powers make it a permutation `j`, and then
  `η (P_a ⊗ 1) = η (1 ⊗ P_(j a))` (`cupTable`): the mate of `P_a` is `P_(j a)`.
* The Gram `G(c, a, b) = read(η ((X X†) ⊗ 1) η†)` of `X = P_c Δ (P_a ⊗ P_b)` is nonnegative, its
  sums over `b` and over `a` are `d / s` (the exposed rows and the closure), and the vacuum gives
  `G(c, a, 0) = [c = a] d / s`. Finitely many rays of its pointwise powers make it `d / s` times a
  zero-one table with exactly one `b` for each `(c, a)` and exactly one `a` for each `(c, b)`.
* Bending the second output of `S_ab = Δ (P_a ⊗ P_b)` by the cap gives `(1 ⊗ P_b') Δ† P_a`
  (Frobenius), which is nonzero by the second Latin property; so every `S_ab` is nonzero and the
  counting of supports leaves exactly one `c` with `P_c S_ab ≠ 0` (`exists_off_of_reads`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory SymPlGH.ComplexDagger
open scoped ComplexOrder

section Pairing

variable {C : Type*} [Category C] [MonoidalCategory C] {V : C} [ExactPairing V V]

/-- The mate of an endomorphism of a self-dual strand. -/
def pairMate (f : V ⟶ V) : V ⟶ V :=
  (ρ_ V).inv ≫ V ◁ η_ V V ≫ V ◁ (f ▷ V) ≫ (α_ V V V).inv ≫ ε_ V V ▷ V ≫ (λ_ V).hom

/-- The pair mate is the right adjoint mate. -/
theorem pairMate_eq (f : V ⟶ V) :
    pairMate f = @rightAdjointMate C _ _ V V ⟨V⟩ ⟨V⟩ f := rfl

/-- The cup slides a map to its pair mate. -/
theorem cup_pairMate (f : V ⟶ V) : η_ V V ≫ V ◁ pairMate f = η_ V V ≫ f ▷ V := by
  rw [pairMate_eq]
  exact @coevaluation_comp_rightAdjointMate C _ _ V V ⟨V⟩ ⟨V⟩ f

/-- The cap slides the pair mate back to the map. -/
theorem pairMate_cap (f : V ⟶ V) : (pairMate f ▷ V) ≫ ε_ V V = (V ◁ f) ≫ ε_ V V := by
  rw [pairMate_eq]
  exact @rightAdjointMate_comp_evaluation C _ _ V V ⟨V⟩ ⟨V⟩ f

/-- The cup determines an endomorphism on its second leg. -/
theorem cup_whiskerLeft_injective {f g : V ⟶ V} (h : η_ V V ≫ V ◁ f = η_ V V ≫ V ◁ g) : f = g := by
  let e := tensorLeftHomEquiv (𝟙_ C) V V V
  have comparison (k : V ⟶ V) : e ((ρ_ V).hom ≫ k) = η_ V V ≫ V ◁ k := by
    unfold e tensorLeftHomEquiv
    simp only [Equiv.coe_fn_mk]
    monoidal
  apply (cancel_epi (ρ_ V).hom).mp
  apply e.injective
  rw [comparison, comparison, h]

/-- The cup determines a map on its first leg. -/
theorem cup_whiskerRight_injective {W : C} {f g : V ⟶ W}
    (h : η_ V V ≫ f ▷ V = η_ V V ≫ g ▷ V) : f = g := by
  let e := tensorRightHomEquiv (𝟙_ C) V V W
  have comparison (k : V ⟶ W) : e ((λ_ V).hom ≫ k) = η_ V V ≫ k ▷ V := by
    unfold e tensorRightHomEquiv
    simp only [Equiv.coe_fn_mk, comp_whiskerRight]
    monoidal
  apply (cancel_epi (λ_ V).hom).mp
  apply e.injective
  rw [comparison, comparison, h]

/-- An endomorphism on the second leg of the cup is the mate of one on the first leg. -/
theorem eq_pairMate_of_cup {f g : V ⟶ V} (h : η_ V V ≫ f ▷ V = η_ V V ≫ V ◁ g) :
    g = pairMate f :=
  cup_whiskerLeft_injective (h.symm.trans (cup_pairMate f).symm)

end Pairing

section Powers

/-- Finitely many rays of pointwise powers pass to a reindexed and rescaled table. -/
theorem finitePowers_reindex {α β : Type*} (u : α → ℂ) (π : β → α) (c : ℂ) (hc : c ≠ 0)
    (h : (projectiveRay ℂ '' Set.range (fun n : ℕ => u ^ (n + 1))).Finite) :
    (projectiveRay ℂ '' Set.range (fun n : ℕ => (fun b => c * u (π b)) ^ (n + 1))).Finite := by
  let L : (α → ℂ) →ₗ[ℂ] (β → ℂ) := LinearMap.funLeft ℂ ℂ π
  apply (finite_projectiveRay_image ℂ L _ h).subset
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨(c ^ (n + 1))⁻¹ • (fun b => c * u (π b)) ^ (n + 1), ⟨u ^ (n + 1), ⟨n, rfl⟩, ?_⟩, ?_⟩
  · funext b
    simp only [L, LinearMap.funLeft_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc), one_mul]
  · exact projectiveRay_smul_nonzero ℂ _ (inv_ne_zero (pow_ne_zero _ hc)) _

end Powers

section Core

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (D : MonoidalDagger C)

/-- **A faithful positive read of the closed arrows** (Sections 14 and 17, on a unit component):
a linear functional on the closed arrows, one at the identity, nonnegative on adjoint squares and
vanishing on them only at zero. On a common unit component of the fine opening the closed arrows
are the centre of the corner of the reference, which need not be scalar; only the closed values in
the passing centre are scalars there, and the fusion argument uses no more. -/
structure PositiveRead where
  read : (𝟙_ C ⟶ 𝟙_ C) →ₗ[ℂ] ℂ
  read_id : read (𝟙 (𝟙_ C)) = 1
  nonneg : ∀ {X : C} (f : 𝟙_ C ⟶ X), 0 ≤ read (f ≫ D.adjoint f)
  faithful : ∀ {X : C} (f : 𝟙_ C ⟶ X), read (f ≫ D.adjoint f) = 0 → f = 0

/-- **A faithful positive read of scalar closed arrows** (Section 17 on a unit component): a
positive read for which every closed arrow is its read times the identity. -/
structure ClosedRead extends PositiveRead D where
  eq_smul : ∀ f, f = read f • 𝟙 (𝟙_ C)

variable {D}


/-- A real nonnegative complex number is its real part. -/
alias eq_re_of_nonneg := SymPlGH.Shared.eq_re_of_nonneg

variable (R : PositiveRead D) {V : C} [ExactPairing V V]
  {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → (V ⟶ V))

/-- A positive reading of `c` times the identity is `c`. -/
theorem PositiveRead.read_smul_id (c : ℂ) : R.read (c • 𝟙 (𝟙_ C)) = c := by
  rw [map_smul, R.read_id, smul_eq_mul, mul_one]

/-- The cup table. -/
def cupRead (a b : ι) : ℂ := R.read (η_ V V ≫ (P a ⊗ₘ P b) ≫ D.adjoint (η_ V V))

/-- The Gram of `P_c Δ (P_a ⊗ P_b)` closed by the cup. -/
def gramRead (Δ : V ⟶ V ⊗ V) (p : ι × ι × ι) : ℂ :=
  R.read (η_ V V ≫ ((P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2)) ≫
    D.adjoint (P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2))) ▷ V ≫ D.adjoint (η_ V V))

variable (hadj : ∀ a, D.adjoint (P a) = P a)
  (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)

include hadj hmul in
/-- Tensor products of projections are self-adjoint idempotents. -/
theorem tensor_proj_adjoint_idem (a b : ι) :
    D.adjoint (P a ⊗ₘ P b) = P a ⊗ₘ P b ∧ (P a ⊗ₘ P b) ≫ (P a ⊗ₘ P b) = P a ⊗ₘ P b := by
  refine ⟨by rw [SymPlGH.Tensor.Symmetry.adjoint_tensorHom D, hadj, hadj], ?_⟩
  rw [tensorHom_comp_tensorHom, hmul, hmul, ite_eq_left rfl, ite_eq_left rfl]

include hadj hmul in
/-- The cup reading on two projections is a map composed with its adjoint. -/
theorem cupRead_square (a b : ι) :
    η_ V V ≫ (P a ⊗ₘ P b) ≫ D.adjoint (η_ V V) =
      (η_ V V ≫ (P a ⊗ₘ P b)) ≫ D.adjoint (η_ V V ≫ (P a ⊗ₘ P b)) := by
  obtain ⟨h1, h2⟩ := tensor_proj_adjoint_idem P hadj hmul a b
  rw [D.adjoint_comp, h1, Category.assoc, ← Category.assoc (P a ⊗ₘ P b), h2]

/-- The Gram reading of a split is a map composed with its adjoint. -/
theorem gramRead_square (Δ : V ⟶ V ⊗ V) (p : ι × ι × ι) :
    η_ V V ≫ ((P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2)) ≫
      D.adjoint (P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2))) ▷ V ≫ D.adjoint (η_ V V) =
    (η_ V V ≫ (P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2)) ▷ V) ≫
      D.adjoint (η_ V V ≫ (P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2)) ▷ V) := by
  simp only [D.adjoint_comp, D.adjoint_whiskerRight, comp_whiskerRight, Category.assoc]

include hadj hmul in
/-- The cup readings are nonnegative. -/
theorem cupRead_nonneg (a b : ι) : 0 ≤ cupRead R P a b := by
  unfold cupRead
  rw [cupRead_square P hadj hmul]
  exact R.nonneg _

/-- The Gram readings are nonnegative. -/
theorem gramRead_nonneg (Δ : V ⟶ V ⊗ V) (p : ι × ι × ι) : 0 ≤ gramRead R P Δ p := by
  unfold gramRead
  rw [gramRead_square]
  exact R.nonneg _

include hadj hmul in
/-- A cup reading of zero kills the cup on those projections. -/
theorem cup_proj_eq_zero (a b : ι) (h : cupRead R P a b = 0) : η_ V V ≫ (P a ⊗ₘ P b) = 0 := by
  apply R.faithful
  unfold cupRead at h
  rwa [cupRead_square P hadj hmul] at h

/-- A vanishing Gram read kills the projected split. -/
theorem split_eq_zero_of_gram (Δ : V ⟶ V ⊗ V) (p : ι × ι × ι) (h : gramRead R P Δ p = 0) :
    P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2) = 0 := by
  have z : η_ V V ≫ (P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2)) ▷ V = 0 := by
    apply R.faithful
    unfold gramRead at h
    rwa [gramRead_square] at h
  apply cup_whiskerRight_injective
  rw [z, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]

/-- A vanishing split gives a zero Gram reading. -/
theorem gramRead_eq_zero_of_split (Δ : V ⟶ V ⊗ V) (p : ι × ι × ι)
    (h : P p.1 ≫ Δ ≫ (P p.2.1 ⊗ₘ P p.2.2) = 0) : gramRead R P Δ p = 0 := by
  unfold gramRead
  rw [h, Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp,
    Limits.comp_zero, map_zero]

include hadj hmul in
/-- The Gram read is the closure of `P_c M_ab P_c` with `M_ab = Δ (P_a ⊗ P_b) Δ†`. -/
theorem gramRead_eq (Δ : V ⟶ V ⊗ V) (c a b : ι) :
    gramRead R P Δ (c, a, b) =
      R.read (η_ V V ≫ (P c ≫ (Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) ≫ P c) ▷ V ≫ D.adjoint (η_ V V)) := by
  obtain ⟨h1, h2⟩ := tensor_proj_adjoint_idem P hadj hmul a b
  unfold gramRead
  congr 3
  simp only [D.adjoint_comp, h1, hadj, Category.assoc]
  rw [← Category.assoc (P a ⊗ₘ P b) (P a ⊗ₘ P b), h2]

/-- The closure is linear in the closed endomorphism. -/
def closureRead (R : PositiveRead D) (Y : V ⟶ V) : ℂ :=
  R.read (η_ V V ≫ Y ▷ V ≫ D.adjoint (η_ V V))

/-- The closure reading is additive over finite sums. -/
theorem closureRead_sum {κ : Type*} (s : Finset κ) (Y : κ → (V ⟶ V)) :
    closureRead R (∑ k ∈ s, Y k) = ∑ k ∈ s, closureRead R (Y k) := by
  unfold closureRead
  rw [CategoryTheory.sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum, map_sum]

/-- The closure reading is homogeneous. -/
theorem closureRead_smul (c : ℂ) (Y : V ⟶ V) :
    closureRead R (c • Y) = c * closureRead R Y := by
  unfold closureRead
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul]

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [Fintype ι]
  [DecidableEq ι] in
/-- Bending the second output of a split by the cap. -/
theorem bend_split (Δ : V ⟶ V ⊗ V) (f g g' : V ⟶ V) (cap : (g ▷ V) ≫ ε_ V V = (V ◁ g') ≫ ε_ V V) :
    ((Δ ≫ (f ⊗ₘ g)) ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom =
      (V ◁ g') ≫ ((Δ ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom) ≫ f := by
  rw [MonoidalCategory.tensorHom_def', comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality,
    associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, cap, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc, whisker_exchange_assoc]

section Real

variable (Δ : V ⟶ V ⊗ V) (s : ℕ) (d : ℝ) (vac : ι)

/-- **The fusion table on a unit component from closed reads** (Lemma 17.15), with every split
nonzero at its output and the Gram values; the closure is given by its read, a positive real. -/
theorem exists_fusion_of_closureReads
    (hadj : ∀ a, D.adjoint (P a) = P a)
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)
    (hs : 0 < s) (hd : 0 < d)
    (closure : ∀ a, closureRead R (P a) = (d : ℂ))
    (exposed : ∀ a, Δ ≫ (P a ▷ V) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (vacuum : ∀ a, Δ ≫ (P a ⊗ₘ P vac) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • P a)
    (cupVacuum : η_ V V ≫ (P vac ▷ V) = η_ V V ≫ (V ◁ P vac))
    (frobenius : (Δ ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom = D.adjoint Δ)
    (bent : ∀ b, Δ ≫ (V ◁ pairMate (P b)) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (powersU : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι => cupRead R P p.1 p.2) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι × ι => gramRead R P Δ p) ^ (n + 1))).Finite) :
    ∃ out : ι → ι → ι, (∀ a b c, c ≠ out a b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0) ∧
      (∀ a, out a vac = a) ∧ (∀ a b, P (out a b) ≫ (Δ ≫ (P a ⊗ₘ P b)) ≠ 0) ∧
      ∀ c a b, gramRead R P Δ (c, a, b) = if c = out a b then (d : ℂ) * ((s : ℂ))⁻¹ else 0 := by
  classical
  have dpos : (0 : ℝ) < d := hd
  have spos : (0 : ℝ) < s := by exact_mod_cast hs
  have dne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have sne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hsq (a : ι) : P a ≫ P a = P a := (hmul a a).trans (ite_eq_left rfl)
  -- closure reads
  have closureVal (a : ι) : closureRead R (P a) = d := closure a
  have Pne (a : ι) : P a ≠ 0 := by
    intro h
    have := closureVal a
    rw [h] at this
    unfold closureRead at this
    rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, map_zero] at this
    exact dne this.symm
  -- Step 1: the cup table
  have Urow (a : ι) : ∑ b, cupRead R P a b = d := by
    have e : ∑ b, cupRead R P a b = closureRead R (P a) := by
      unfold cupRead closureRead
      rw [← map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.tensor_sum,
        hsum, MonoidalCategory.tensorHom_id]
    rw [e, closureVal]
  have Uanchor : cupRead R P vac vac = d := by
    have e : η_ V V ≫ (P vac ⊗ₘ P vac) = η_ V V ≫ (P vac ▷ V) := by
      rw [MonoidalCategory.tensorHom_def, ← Category.assoc, cupVacuum, Category.assoc, ← whiskerLeft_comp, hmul,
        ite_eq_left rfl, ← cupVacuum]
    unfold cupRead
    rw [← Category.assoc, e, Category.assoc]
    exact closure vac
  let tU : ι × ι × ι → ℝ := fun p => (cupRead R P p.1 p.2.2).re / d
  have tU_eq (p : ι × ι × ι) : ((tU p : ℝ) : ℂ) = (d : ℂ)⁻¹ * cupRead R P p.1 p.2.2 := by
    simp only [tU, Complex.ofReal_div]
    rw [← eq_re_of_nonneg (cupRead_nonneg R P hadj hmul _ _), div_eq_inv_mul]
  have hU' : (projectiveRay ℂ '' Set.range
      (fun k : ℕ => (fun p => ((tU p : ℝ) : ℂ)) ^ (k + 1))).Finite := by
    have h := finitePowers_reindex (fun p : ι × ι => cupRead R P p.1 p.2)
      (fun p : ι × ι × ι => (p.1, p.2.2)) (d : ℂ)⁻¹ (inv_ne_zero dne) powersU
    have e : (fun p => ((tU p : ℝ) : ℂ)) = (fun p => (d : ℂ)⁻¹ * cupRead R P p.1 p.2.2) :=
      funext tU_eq
    rw [e]
    exact h
  obtain ⟨jj, hj⟩ := SymPlGH.exists_fusionSelector_of_finitePowers tU vac hU'
    (by
      simp only [tU, Uanchor, Complex.ofReal_re]
      exact div_self dpos.ne')
    (fun p => div_nonneg (Complex.nonneg_iff.mp (cupRead_nonneg R P hadj hmul _ _)).1 dpos.le)
    (fun a b => by
      simp only [tU]
      rw [← Finset.sum_div, ← Complex.re_sum, Urow, Complex.ofReal_re, div_self dpos.ne'])
  let j : ι → ι := fun a => jj a vac
  have Uval (a c : ι) : cupRead R P a c = if c = j a then (d : ℂ) else 0 := by
    have h := hj a vac c
    have e := tU_eq (a, vac, c)
    rw [h] at e
    split_ifs at e ⊢ with hc
    · rw [Complex.ofReal_one] at e
      field_simp at e
      exact e.symm
    · rw [Complex.ofReal_zero] at e
      exact ((mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero dne))
  have cupSplit (a c : ι) (hc : c ≠ j a) : η_ V V ≫ (P a ⊗ₘ P c) = 0 :=
    cup_proj_eq_zero R P hadj hmul a c ((Uval a c).trans (ite_eq_right hc))
  have cupLeft (a : ι) : η_ V V ≫ (P a ▷ V) = η_ V V ≫ (P a ⊗ₘ P (j a)) := by
    rw [← MonoidalCategory.tensorHom_id, ← hsum, CategoryTheory.tensor_sum, Preadditive.comp_sum,
      Finset.sum_eq_single (j a)]
    · intro c _ hc; exact cupSplit a c hc
    · intro h; exact absurd (Finset.mem_univ _) h
  have jsurj : Function.Surjective j := by
    intro b
    by_contra hb
    push Not at hb
    have z : η_ V V ≫ (V ◁ P b) = 0 := by
      rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.comp_sum]
      exact Finset.sum_eq_zero (fun a _ => cupSplit a b (Ne.symm (hb a)))
    apply Pne b
    apply cup_whiskerLeft_injective
    rw [z, MonoidalPreadditive.whiskerLeft_zero, Limits.comp_zero]
  have jbij : Function.Bijective j := ⟨Finite.injective_iff_surjective.mpr jsurj, jsurj⟩
  have cupRight (b : ι) : η_ V V ≫ (V ◁ P b) = η_ V V ≫ (P (Function.surjInv jsurj b) ⊗ₘ P b) := by
    rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.comp_sum,
      Finset.sum_eq_single (Function.surjInv jsurj b)]
    · intro a _ ha
      apply cupSplit
      intro e
      exact ha (jbij.1 (e.symm.trans (Function.surjInv_eq jsurj b).symm))
    · intro h; exact absurd (Finset.mem_univ _) h
  have cupId (a : ι) : η_ V V ≫ (P a ▷ V) = η_ V V ≫ (V ◁ P (j a)) := by
    rw [cupLeft, cupRight]
    have : Function.surjInv jsurj (j a) = a := jbij.1 (Function.surjInv_eq jsurj (j a))
    rw [this]
  have mateP (a : ι) : pairMate (P a) = P (j a) := (eq_pairMate_of_cup (cupId a)).symm
  -- Step 2: the column marginal
  have column (b : ι) : Δ ≫ (V ◁ P b) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V := by
    obtain ⟨a, rfl⟩ := jsurj b
    rw [← mateP]
    exact bent a
  -- Step 3: the Gram table
  let κ : ℂ := (d : ℂ) * ((s : ℂ))⁻¹
  have κne : κ ≠ 0 := mul_ne_zero dne (inv_ne_zero sne)
  have Mrow (a : ι) : ∑ b, Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.tensor_sum, hsum,
      MonoidalCategory.tensorHom_id, exposed]
  have Mcol (b : ι) : ∑ a, Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← CategoryTheory.sum_tensor, hsum,
      MonoidalCategory.id_tensorHom, column]
  have gramSum (c : ι) (M : ι → (V ⟶ V)) (hM : ∑ k, M k = ((s : ℂ))⁻¹ • 𝟙 V) :
      ∑ k, closureRead R (P c ≫ M k ≫ P c) = κ := by
    rw [← closureRead_sum]
    have e : ∑ k, P c ≫ M k ≫ P c = ((s : ℂ))⁻¹ • P c := by
      rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, hM, Linear.smul_comp, Category.id_comp,
        Linear.comp_smul, hmul, ite_eq_left rfl]
    rw [e, closureRead_smul, closureVal, mul_comm]
  have Gform (c a b : ι) : gramRead R P Δ (c, a, b) =
      closureRead R (P c ≫ (Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) ≫ P c) :=
    gramRead_eq R P hadj hmul Δ c a b
  have Grow (c a : ι) : ∑ b, gramRead R P Δ (c, a, b) = κ := by
    simp only [Gform]
    exact gramSum c _ (Mrow a)
  have Gcol (c b : ι) : ∑ a, gramRead R P Δ (c, a, b) = κ := by
    simp only [Gform]
    exact gramSum c (fun a => Δ ≫ (P a ⊗ₘ P b) ≫ D.adjoint Δ) (Mcol b)
  have Gvac (c a : ι) : gramRead R P Δ (c, a, vac) = if c = a then κ else 0 := by
    rw [Gform, vacuum, Linear.smul_comp, Linear.comp_smul, closureRead_smul]
    by_cases h : c = a
    · subst h
      have e : P c ≫ P c ≫ P c = P c := by rw [hsq, hsq]
      rw [e, closureVal, ite_eq_left rfl, mul_comm]
    · have e : P c ≫ P a ≫ P c = 0 := by
        rw [← Category.assoc, hmul, ite_eq_right h, Limits.zero_comp]
      rw [e, show closureRead R (0 : V ⟶ V) = 0 by
        unfold closureRead
        rw [MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero, map_zero],
        mul_zero, ite_eq_right h]
  have κre : ((κ.re : ℝ) : ℂ) = κ := by
    simp [κ, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  have κpos : 0 < κ.re := by
    simp only [κ, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re]
    exact mul_pos dpos (by positivity)
  let tG : ι × ι × ι → ℝ := fun p => (gramRead R P Δ p).re / κ.re
  have tG_eq (p : ι × ι × ι) : ((tG p : ℝ) : ℂ) = κ⁻¹ * gramRead R P Δ p := by
    simp only [tG, Complex.ofReal_div]
    rw [← eq_re_of_nonneg (gramRead_nonneg R P Δ p), κre, div_eq_inv_mul]
  have hG' : (projectiveRay ℂ '' Set.range
      (fun k : ℕ => (fun p => ((tG p : ℝ) : ℂ)) ^ (k + 1))).Finite := by
    have h := finitePowers_reindex (fun p : ι × ι × ι => gramRead R P Δ p) id κ⁻¹
      (inv_ne_zero κne) powersG
    have e : (fun p => ((tG p : ℝ) : ℂ)) = (fun p => κ⁻¹ * gramRead R P Δ (id p)) :=
      funext tG_eq
    rw [e]
    exact h
  obtain ⟨φ, hφ⟩ := SymPlGH.exists_fusionSelector_of_finitePowers tG vac hG'
    (by
      simp only [tG]
      rw [Gvac, ite_eq_left rfl, div_self κpos.ne'])
    (fun p => div_nonneg (Complex.nonneg_iff.mp (gramRead_nonneg R P Δ p)).1 κpos.le)
    (fun c a => by
      simp only [tG]
      rw [← Finset.sum_div, ← Complex.re_sum, Grow, div_self κpos.ne'])
  -- supports
  have Gread (p : ι × ι × ι) : gramRead R P Δ p = if p.2.2 = φ p.1 p.2.1 then κ else 0 := by
    have e := tG_eq p
    rw [hφ] at e
    split_ifs at e ⊢
    · rw [Complex.ofReal_one] at e
      field_simp at e
      exact e.symm
    · rw [Complex.ofReal_zero] at e
      exact ((mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero κne))
  have support (c a b : ι) : P c ≫ Δ ≫ (P a ⊗ₘ P b) ≠ 0 ↔ b = φ c a := by
    constructor
    · intro h
      by_contra hb
      exact h (split_eq_zero_of_gram R P Δ (c, a, b) ((Gread (c, a, b)).trans (ite_eq_right hb)))
    · intro hb h
      have := gramRead_eq_zero_of_split R P Δ (c, a, b) h
      rw [Gread, ite_eq_left hb] at this
      exact κne this
  -- column Latin property
  have colUnique (c b : ι) : ∃! a, φ c a = b := by
    have h := Gcol c b
    simp only [Gread] at h
    have e : (∑ x, if b = φ c x then κ else 0) =
        ((Finset.univ.filter (fun a => b = φ c a)).card : ℂ) * κ := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcount : ((Finset.univ.filter (fun a => b = φ c a)).card : ℂ) * κ = κ := e.symm.trans h
    have h1 : (Finset.univ.filter (fun a => b = φ c a)).card = 1 := by
      have := mul_right_cancel₀ κne (hcount.trans (one_mul κ).symm)
      exact_mod_cast this
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
    refine ⟨a, ?_, ?_⟩
    · have : a ∈ Finset.univ.filter (fun a => b = φ c a) := by rw [ha]; exact Finset.mem_singleton_self a
      exact ((Finset.mem_filter.mp this).2).symm
    · intro a' ha'
      have : a' ∈ Finset.univ.filter (fun a => b = φ c a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'.symm⟩
      rw [ha] at this
      exact Finset.mem_singleton.mp this
  -- Step 4: every split is nonzero
  have capId (b : ι) : (P b ▷ V) ≫ ε_ V V =
      (V ◁ P (Function.surjInv jsurj b)) ≫ ε_ V V := by
    have e := pairMate_cap (P (Function.surjInv jsurj b))
    rwa [mateP, Function.surjInv_eq jsurj b] at e
  have splitNe (a b : ι) : Δ ≫ (P a ⊗ₘ P b) ≠ 0 := by
    intro hz
    set b' := Function.surjInv jsurj b
    have bend : (V ◁ P b') ≫ D.adjoint Δ ≫ P a = 0 := by
      have e : ((Δ ≫ (P a ⊗ₘ P b)) ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom =
          (V ◁ P b') ≫ D.adjoint Δ ≫ P a := by
        rw [bend_split Δ (P a) (P b) (P b') (capId b), frobenius]
      rw [← e, hz, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]
    have adj : P a ≫ Δ ≫ (V ◁ P b') = 0 := by
      have := congrArg D.adjoint bend
      rw [D.adjoint_comp, D.adjoint_comp, D.adjoint_adjoint, D.adjoint_whiskerLeft, hadj, hadj,
        map_zero, Category.assoc] at this
      exact this
    obtain ⟨c, hc, _⟩ := colUnique a b'
    have e : P a ≫ Δ ≫ (V ◁ P b') = P a ≫ Δ ≫ (P c ⊗ₘ P b') := by
      rw [← MonoidalCategory.id_tensorHom, ← hsum, CategoryTheory.sum_tensor, Preadditive.comp_sum,
        Preadditive.comp_sum, Finset.sum_eq_single c]
      · intro c' _ hc'
        by_contra h
        have := (support a c' b').mp h
        exact hc' ((colUnique a b').unique this.symm hc)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [e] at adj
    exact (support a c b').mpr hc.symm adj
  -- Step 5: counting
  have someC (a b : ι) : ∃ c, P c ≫ Δ ≫ (P a ⊗ₘ P b) ≠ 0 := by
    by_contra h
    push Not at h
    apply splitNe a b
    rw [← Category.id_comp (Δ ≫ _), ← hsum, Preadditive.sum_comp]
    exact Finset.sum_eq_zero (fun c _ => h c)
  -- for fixed a, the map c ↦ φ c a is surjective, hence injective
  have phiSurj (a : ι) : Function.Surjective (fun c => φ c a) := by
    intro b
    obtain ⟨c, hc⟩ := someC a b
    exact ⟨c, ((support c a b).mp hc).symm⟩
  have phiInj (a : ι) : Function.Injective (fun c => φ c a) :=
    Finite.injective_iff_surjective.mpr (phiSurj a)
  let out : ι → ι → ι := fun a b => Function.surjInv (phiSurj a) b
  have offOut : ∀ a b c, c ≠ out a b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0 := by
    intro a b c hc
    by_contra h
    have hb := (support c a b).mp h
    apply hc
    apply phiInj a
    change φ c a = φ (out a b) a
    rw [← hb]
    exact (Function.surjInv_eq (phiSurj a) b).symm
  have nzOut (a b : ι) : P (out a b) ≫ (Δ ≫ (P a ⊗ₘ P b)) ≠ 0 := by
    obtain ⟨c, hc⟩ := someC a b
    by_cases e : c = out a b
    · rw [← e]; exact hc
    · exact absurd (offOut a b c e) hc
  refine ⟨out, offOut, fun a => ?_, nzOut, fun c a b => ?_⟩
  · apply phiInj a
    change φ (out a vac) a = φ a a
    rw [Function.surjInv_eq (phiSurj a) vac]
    have h := Gvac a a
    rw [ite_eq_left rfl, Gread] at h
    dsimp only at h
    by_contra hne
    rw [ite_eq_right hne] at h
    exact κne h.symm
  · rw [Gread (c, a, b)]
    dsimp only
    by_cases h : c = out a b
    · have hb : b = φ c a := (support c a b).mp (by rw [h]; exact nzOut a b)
      rw [ite_eq_left hb, ite_eq_left h]
    · have hb : ¬ b = φ c a := fun hb => (support c a b).mpr hb (offOut a b c h)
      rw [ite_eq_right hb, ite_eq_right h]


/-- **The fusion table on a unit component from closed reads** (Lemma 17.15), the closure read being a
positive real. -/
theorem exists_off_of_closureReads
    (hadj : ∀ a, D.adjoint (P a) = P a)
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)
    (hs : 0 < s) (hd : 0 < d)
    (closure : ∀ a, closureRead R (P a) = (d : ℂ))
    (exposed : ∀ a, Δ ≫ (P a ▷ V) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (vacuum : ∀ a, Δ ≫ (P a ⊗ₘ P vac) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • P a)
    (cupVacuum : η_ V V ≫ (P vac ▷ V) = η_ V V ≫ (V ◁ P vac))
    (frobenius : (Δ ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom = D.adjoint Δ)
    (bent : ∀ b, Δ ≫ (V ◁ pairMate (P b)) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (powersU : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι => cupRead R P p.1 p.2) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι × ι => gramRead R P Δ p) ^ (n + 1))).Finite) :
    ∃ out : ι → ι → ι, (∀ a b c, c ≠ out a b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0) ∧
      ∀ a, out a vac = a := by
  obtain ⟨out, h1, h2, -⟩ := exists_fusion_of_closureReads R P Δ s d vac hadj hmul hsum hs hd closure
    exposed vacuum cupVacuum frobenius bent powersU powersG
  exact ⟨out, h1, h2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A closure equal to a scalar multiple of the identity reads as that scalar. -/
theorem closureRead_of_eq_smul {Y : V ⟶ V} {c : ℂ}
    (h : η_ V V ≫ (Y ▷ V) ≫ D.adjoint (η_ V V) = c • 𝟙 _) : closureRead R Y = c := by
  unfold closureRead
  rw [h, R.read_smul_id]

end Real

section Nat

variable (Δ : V ⟶ V ⊗ V) (s d : ℕ) (vac : ι)

/-- **The fusion table on a unit component from closed reads** (Lemma 17.15), with every split
nonzero at its output and the Gram values. -/
theorem exists_fusion_of_reads
    (hadj : ∀ a, D.adjoint (P a) = P a)
    (hmul : ∀ a b, P a ≫ P b = if a = b then P a else 0) (hsum : ∑ a, P a = 𝟙 V)
    (hs : 0 < s) (hd : 0 < d)
    (closure : ∀ a, η_ V V ≫ (P a ▷ V) ≫ D.adjoint (η_ V V) = (d : ℂ) • 𝟙 _)
    (exposed : ∀ a, Δ ≫ (P a ▷ V) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (vacuum : ∀ a, Δ ≫ (P a ⊗ₘ P vac) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • P a)
    (cupVacuum : η_ V V ≫ (P vac ▷ V) = η_ V V ≫ (V ◁ P vac))
    (frobenius : (Δ ▷ V) ≫ (α_ V V V).hom ≫ (V ◁ ε_ V V) ≫ (ρ_ V).hom = D.adjoint Δ)
    (bent : ∀ b, Δ ≫ (V ◁ pairMate (P b)) ≫ D.adjoint Δ = ((s : ℂ))⁻¹ • 𝟙 V)
    (powersU : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι => cupRead R P p.1 p.2) ^ (n + 1))).Finite)
    (powersG : (projectiveRay ℂ '' Set.range
      (fun n : ℕ => (fun p : ι × ι × ι => gramRead R P Δ p) ^ (n + 1))).Finite) :
    ∃ out : ι → ι → ι, (∀ a b c, c ≠ out a b → P c ≫ (Δ ≫ (P a ⊗ₘ P b)) = 0) ∧
      (∀ a, out a vac = a) ∧ (∀ a b, P (out a b) ≫ (Δ ≫ (P a ⊗ₘ P b)) ≠ 0) ∧
      ∀ c a b, gramRead R P Δ (c, a, b) = if c = out a b then (d : ℂ) * ((s : ℂ))⁻¹ else 0 := by
  have h := exists_fusion_of_closureReads R P Δ s (d : ℝ) vac hadj hmul hsum hs (by exact_mod_cast hd)
    (fun a => by rw [closureRead_of_eq_smul R (closure a)]; push_cast; rfl)
    exposed vacuum cupVacuum frobenius bent powersU powersG
  push_cast at h
  exact h

end Nat

end Core

end SymPlGH.Evaluation.Symmetric
