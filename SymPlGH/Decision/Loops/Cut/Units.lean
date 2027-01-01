module

public import SymPlGH.Decision.Loops.Cut.Cups
public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Core.MonoidalUnitDaggerAlgebra

/-!
# Simple units and nonzero maps out of the unit (Theorem 44.3)

Section 44: the unit `K` may split into finitely many simple units, the minimal projections of
`End_C(K)`; the position cuts commute with the chains, so every vertex lies under one position (Theorem 44.3); bending
gives a nonzero map `a → Y Xᵛ` at their left unit `a`, hence an isometric inclusion after scaling.

* `UnitSplit`: the simple units, orthogonal with sum one (`exists_unitSplit`, from `exists_simpleUnits`).
* `exists_under_of_simple`, `under_zero_of_orth`: a simple unit lies under exactly one projection of an
  orthogonal family of unit projections with sum one (the endomorphisms of the unit commute).
* `RowIso.exists_ne_zero`: a nonzero object embedded in an orthogonal sum has a nonzero map to some summand.
* `exists_ne_zero_dual`, `exists_ne_zero_bend`: a nonzero map out of the unit into an object gives one into its
  dual; a nonzero map out of an object with a dual bends to a nonzero map out of the unit.
* `CutSetting.nz_iff`, `CutSetting.nz_dual`: an occurrence is nonzero exactly when its cut projection is, and the
  reversed occurrence of a nonzero occurrence is nonzero.
* `CutSetting.exists_iso_of_ne_zero`: a nonzero map out of the unit supported on a simple unit `o_a` gives, after
  scaling, an isometry out of the range of `o_a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Loops.Cut

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- The cut `a X b` of an object by two unit projections, as a self-adjoint range. -/
abbrev cutRng {a b : 𝟙_ C ⟶ 𝟙_ C} (ha : UnitProj d a) (hb : UnitProj d b) (X : C) : TargetRanges d :=
  rng d X (cutP a b X) (cutP_idem ha hb X) (cutP_sa ha hb X)

/-! ### Simple units -/

variable (d) in
/-- **The simple units** (Section 44): minimal self-adjoint idempotents of the unit, orthogonal, with sum one. -/
structure UnitSplit where
  m : ℕ
  o : Fin m → (𝟙_ C ⟶ 𝟙_ C)
  simple : ∀ i, SimpleUnit d (o i)
  orth : ∀ i j, i ≠ j → o i ≫ o j = 0
  sum : ∑ i, o i = 𝟙 (𝟙_ C)

/-- **The unit splits into at most `dim End(𝟙)` simple units** (Section 44), with faithful positive
states and finite-dimensional Hom spaces. -/
theorem exists_unitSplit (rows : ∀ A : C, d.RowState A) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) :
    ∃ Us : UnitSplit d, Us.m ≤ Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) := by
  obtain ⟨m, o, hs, horth, hsum, hle⟩ := exists_simpleUnits rows fin
  exact ⟨⟨m, o, hs, horth, hsum⟩, hle⟩

/-- Every unit of a split is minimal: it cuts every unit endomorphism to a scalar multiple of
    itself. -/
theorem UnitSplit.o_min (Us : UnitSplit d) : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, Us.o i ≫ f ≫ Us.o i = c • Us.o i :=
  fun i f => (Us.simple i).minimal f

/-- Every unit of a split is nonzero. -/
theorem UnitSplit.o_ne (Us : UnitSplit d) : ∀ i, Us.o i ≠ 0 := fun i => (Us.simple i).ne_zero

/-- The endomorphisms of the unit commute. -/
theorem unit_comm (a b : 𝟙_ C ⟶ 𝟙_ C) : a ≫ b = b ≫ a := SymPlGH.MonoidalUnit.scalar_comp_comm a b

/-- **A simple unit lies under a projection of an orthogonal family with sum one** (Theorem 44.3). -/
theorem exists_under_of_simple {ι : Type*} [Fintype ι] {o : 𝟙_ C ⟶ 𝟙_ C} (ho : SimpleUnit d o)
    {z : ι → (𝟙_ C ⟶ 𝟙_ C)} (hz : ∀ c, UnitProj d (z c)) (hsum : ∑ c, z c = 𝟙 (𝟙_ C)) :
    ∃ c, o ≫ z c = o := by
  have hs : ∑ c, o ≫ z c = o := by rw [← Preadditive.comp_sum, hsum, Category.comp_id]
  obtain ⟨c, hc⟩ : ∃ c, o ≫ z c ≠ 0 := by
    by_contra h
    push Not at h
    apply ho.ne_zero
    rw [← hs]
    exact Finset.sum_eq_zero fun c _ => h c
  refine ⟨c, ?_⟩
  obtain ⟨l, hl⟩ := ho.minimal (z c)
  have e1 : o ≫ z c ≫ o = o ≫ z c := by
    rw [unit_comm (z c) o, ← Category.assoc, ho.proj.idem]
  rw [e1] at hl
  have hl0 : l ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hl
    exact hc hl
  have hidem : (o ≫ z c) ≫ (o ≫ z c) = o ≫ z c := by
    rw [Category.assoc, ← Category.assoc (z c), unit_comm (z c) o, Category.assoc, (hz c).idem,
      ← Category.assoc, ho.proj.idem]
  rw [hl, Linear.smul_comp, Linear.comp_smul, ho.proj.idem, smul_smul] at hidem
  have h2 : (l * l - l) • o = 0 := by rw [sub_smul, hidem, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · have : l = 1 := by
      have h' : l * (l - 1) = 0 := by rw [mul_sub, mul_one]; exact h
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' hl0
      · exact sub_eq_zero.1 h''
    rw [hl, this, one_smul]
  · exact absurd h ho.ne_zero

/-- A simple unit under `z c` is orthogonal to the other projections of an orthogonal family. -/
theorem under_zero_of_orth {ι : Type*} {o : 𝟙_ C ⟶ 𝟙_ C} {z : ι → (𝟙_ C ⟶ 𝟙_ C)}
    (horth : ∀ c c', c ≠ c' → z c ≫ z c' = 0) {c c' : ι} (hc : o ≫ z c = o) (hne : c ≠ c') :
    o ≫ z c' = 0 := by
  rw [← hc, Category.assoc, horth c c' hne, Limits.comp_zero]

/-! ### Nonzero summands and nonzero maps out of the unit -/

/-- **A nonzero object embedded in an orthogonal sum has a nonzero map to some summand.** -/
theorem RowIso.exists_ne_zero {ι : Type*} {A : C} {F : ι → C} {xs : List ι} (h : RowIso d A F xs)
    (hA : 𝟙 A ≠ 0) : ∃ x ∈ xs, ∃ f : A ⟶ F x, f ≠ 0 := by
  obtain ⟨fs, hfs, hg⟩ := h
  by_contra hne
  push Not at hne
  apply hA
  rw [← hg]
  unfold gram
  apply List.sum_eq_zero
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
  rw [hne p.1 (hfs ▸ List.mem_map_of_mem hp) p.2, Limits.zero_comp]

/-- **A nonzero map followed by an isometry is nonzero.** -/
theorem comp_iso_ne_zero {D : Type*} [Category D] [Preadditive D] [MonoidalCategory D] [Linear ℂ D]
    {dD : MonoidalDagger D} {X Y Z : D} {f : X ⟶ Y} {e : Y ⟶ Z} (he : IsIsometry dD e) (hf : f ≠ 0) :
    f ≫ e ≠ 0 := by
  intro h
  apply hf
  rw [← Category.comp_id f, ← he, ← Category.assoc, h, Limits.zero_comp]

section Pairing

variable {D : Type*} [Category D] [MonoidalCategory D] [Preadditive D] [MonoidalPreadditive D]

/-- **A nonzero map out of the unit into an object gives one into its dual** (the mate followed by the adjoint). -/
theorem exists_ne_zero_dual [Linear ℂ D] (dD : MonoidalDagger D) {A B : D} [ExactPairing A B]
    {f : 𝟙_ D ⟶ A} (hf : f ≠ 0) : ∃ g : 𝟙_ D ⟶ B, g ≠ 0 := by
  set h := (tensorLeftHomEquiv (𝟙_ D) A B (𝟙_ D)).symm (f ≫ (ρ_ A).inv) with hh
  have hh0 : h ≠ 0 := by
    intro h0
    apply hf
    have e := (tensorLeftHomEquiv (𝟙_ D) A B (𝟙_ D)).apply_symm_apply (f ≫ (ρ_ A).inv)
    rw [← hh, h0] at e
    have e' : f ≫ (ρ_ A).inv = 0 := by
      rw [← e]
      simp [tensorLeftHomEquiv]
    have := congrArg (· ≫ (ρ_ A).hom) e'
    simpa using this
  refine ⟨dD.adjoint ((ρ_ B).inv ≫ h), fun h0 => hh0 ?_⟩
  have e := congrArg dD.adjoint h0
  rw [dD.adjoint_adjoint, map_zero] at e
  have := congrArg ((ρ_ B).hom ≫ ·) e
  simpa using this

/-- **Bending a nonzero map out of an object with a dual gives a nonzero map out of the unit.** -/
theorem exists_ne_zero_bend {A A' B : D} [ExactPairing A A'] {φ : A ⟶ B} (hφ : φ ≠ 0) :
    ∃ g : 𝟙_ D ⟶ B ⊗ A', g ≠ 0 := by
  refine ⟨tensorRightHomEquiv (𝟙_ D) A A' B ((λ_ A).hom ≫ φ), fun h0 => hφ ?_⟩
  have e := (tensorRightHomEquiv (𝟙_ D) A A' B).symm_apply_apply ((λ_ A).hom ≫ φ)
  rw [h0] at e
  have e' : (λ_ A).hom ≫ φ = 0 := by
    rw [← e]
    simp [tensorRightHomEquiv]
  have := congrArg ((λ_ A).inv ≫ ·) e'
  simpa using this

end Pairing

/-! ### Nonzero occurrences -/

namespace CutSetting

variable {g : LoopGraph} (S : CutSetting g d)

/-- **An occurrence is nonzero exactly when its cut projection is.** -/
theorem nz_iff (t : Tok S.m S.Γ) : S.NZ t ↔ S.tproj t ≠ 0 := by
  unfold NZ
  constructor
  · intro h h0
    exact h (und_injective (by rw [und_id]; exact h0))
  · intro h h0
    exact h (by have := congrArg und h0; rwa [und_id] at this)

variable {S}

/-- **The reversed occurrence of a nonzero occurrence is nonzero** (its duality, `tokPairing`). -/
theorem nz_dual (D : LetterDuals S) {t : Tok S.m S.Γ} (h : S.NZ t) : S.NZ t.dual := by
  let _ : ExactPairing (S.obj t) (S.obj t.dual) := tokPairing D t
  have hc := (pairing_ne_zero (A := S.obj t) (B := S.obj t.dual) h).1
  intro h0
  apply hc
  rw [← Category.comp_id (η_ (S.obj t) (S.obj t.dual)), tensor_id_zero_right h0, Limits.comp_zero]

/-- The adjoint of the inclusion of the unit into the range of `o`, followed by that inclusion, is the identity of
the range. -/
theorem unitIn_adj_comp {o : 𝟙_ C ⟶ 𝟙_ C} (ho : UnitProj d o) :
    (DaggerKaroubi.monoidalDagger d).adjoint (unitIn ho) ≫ unitIn ho = 𝟙 (unitObj ho) := by
  apply und_injective
  change d.adjoint o ≫ o = o
  rw [ho.sa, ho.idem]

/-- **A nonzero map out of the unit supported on a simple unit gives an isometry out of its range**, after scaling
(Theorem 44.3). -/
theorem exists_iso_of_ne_zero (o_min : ∀ i (f : 𝟙_ C ⟶ 𝟙_ C), ∃ c : ℂ, S.o i ≫ f ≫ S.o i = c • S.o i)
    (o_ne : ∀ i, S.o i ≠ 0) (τ : d.toComplexDagger.RowState (𝟙_ C)) {a : Fin S.m} {T : TargetRanges d}
    {f : 𝟙_ (TargetRanges d) ⟶ T} (hf : unitK d (S.o a) ≫ f = f) (hne : f ≠ 0) :
    ∃ i : unitObj (S.o_proj a) ⟶ T, IsIsometry (DaggerKaroubi.monoidalDagger d) i := by
  let D := DaggerKaroubi.monoidalDagger d
  obtain ⟨κ, hκ, hg⟩ := gram_pos o_min o_ne τ hf hne
  let j : unitObj (S.o_proj a) ⟶ T := D.adjoint (unitIn (S.o_proj a)) ≫ f
  have hj : j ≫ D.adjoint j = (κ : ℂ) • 𝟙 (unitObj (S.o_proj a)) := by
    have e1 : j ≫ D.adjoint j = D.adjoint (unitIn (S.o_proj a)) ≫ (f ≫ D.adjoint f) ≫ unitIn (S.o_proj a) := by
      simp only [j, D.adjoint_comp, D.adjoint_adjoint, Category.assoc]
    rw [e1, hg, Linear.smul_comp, Linear.comp_smul]
    congr 1
    apply und_injective
    change d.adjoint (S.o a) ≫ S.o a ≫ S.o a = S.o a
    rw [(S.o_proj a).sa, (S.o_proj a).idem, (S.o_proj a).idem]
  set c : ℂ := (((Real.sqrt κ)⁻¹ : ℝ) : ℂ) with hc
  refine ⟨c • j, ?_⟩
  unfold IsIsometry
  have hadj : D.adjoint (c • j) = c • D.adjoint j := by
    rw [map_smulₛₗ]
    congr 1
    rw [hc, Complex.conj_ofReal]
  rw [hadj, Linear.smul_comp, Linear.comp_smul, hj, smul_smul, smul_smul]
  have hk : c * c * (κ : ℂ) = 1 := by
    rw [hc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have hs : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ.le
    have hs0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 hκ).ne'
    field_simp
    linarith [hs]
  rw [hk, one_smul]

end CutSetting

end SymPlGH.Decision.Loops.Cut
