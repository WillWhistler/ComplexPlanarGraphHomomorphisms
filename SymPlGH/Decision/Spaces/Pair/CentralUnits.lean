module

public import SymPlGH.Decision.Spaces.Pair.SimpleUnits
public import SymPlGH.Decision.Spaces.Pair.Central
public import SymPlGH.Decision.Spaces.Pair.UnitAction
public import SymPlGH.Core.ScalarCompComm

/-!
# Central components of the unit

Section 17 (the component is generated on words of the strand, with unit points
joined whenever the block of a strand between them is nonzero), Section 43 (on each
connected unit component the component projections commute across the generating strand) and
Lemma 43.6 (the pair criterion, possibly component by component).

An endomorphism `f` of the unit acts on every object `Y` on the left, `λ⁻¹ (f ▷ Y) λ`, and on the right,
`ρ⁻¹ (Y ◁ f) ρ` (`unitLeftAct`, `unitRightAct`); both actions are natural in `Y` and multiplicative, and the
endomorphisms of the unit commute (`unitEnd_comm`). `f` is **central** when the two actions agree on every
object (`IsCentralUnit`); central endomorphisms are closed under composition, sums and scalars. Every
endomorphism of the unit is a combination of the simple units (`eq_sum_simpleUnits`), and the
eigenprojections of a central one are central (`isCentralUnit_eigen`).

A **central unit component** is a nonzero central self-adjoint idempotent `c` on which every central
endomorphism of the unit is a scalar (`CentralUnit`). It exists as soon as the unit is nonzero: a minimal
nonempty set of simple units with a central sum (`exists_centralUnit`). In the corner of `c`, every central
endomorphism of the unit is a scalar (`CentralUnit.corner_scalar`), the hypothesis `PairSetup.hcu` of the
pair criterion.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-! ### The two actions of the endomorphisms of the unit -/

/-- **The endomorphisms of the unit commute** (Eckmann–Hilton). -/
theorem unitEnd_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f :=
  SymPlGH.MonoidalUnit.scalar_comp_comm f g

/-- The action of an endomorphism of the unit on the left of an object, `λ⁻¹ (f ▷ Y) λ` (`lact`). -/
def unitLeftAct (f : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y := lact f Y

/-- The action of an endomorphism of the unit on the right of an object, `ρ⁻¹ (Y ◁ f) ρ` (`ract`). -/
def unitRightAct (f : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y := ract f Y

/-- The left action of a unit endomorphism is natural. -/
theorem unitLeftAct_natural (f : 𝟙_ C ⟶ 𝟙_ C) {Y Y' : C} (h : Y ⟶ Y') :
    unitLeftAct f Y ≫ h = h ≫ unitLeftAct f Y' :=
  lact_natural f h

/-- The left unit action of a composite is the composite of the actions. -/
theorem unitLeftAct_comp (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : unitLeftAct (f ≫ g) Y = unitLeftAct f Y ≫ unitLeftAct g Y :=
  (lact_comp f g Y).symm

/-- The right unit action of a composite is the composite of the actions. -/
theorem unitRightAct_comp (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) :
    unitRightAct (f ≫ g) Y = unitRightAct f Y ≫ unitRightAct g Y :=
  (ract_comp f g Y).symm

/-- The left unit action of the identity is the identity. -/
theorem unitLeftAct_id (Y : C) : unitLeftAct (𝟙 (𝟙_ C)) Y = 𝟙 Y := by
  simp only [unitLeftAct, lact, id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

/-- The right unit action of the identity is the identity. -/
theorem unitRightAct_id (Y : C) : unitRightAct (𝟙 (𝟙_ C)) Y = 𝟙 Y := by
  simp only [unitRightAct, ract, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- The left unit action of zero is zero. -/
theorem unitLeftAct_zero (Y : C) : unitLeftAct (0 : 𝟙_ C ⟶ 𝟙_ C) Y = 0 := by
  simp only [unitLeftAct, lact, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, Limits.comp_zero]

/-- The right unit action of zero is zero. -/
theorem unitRightAct_zero (Y : C) : unitRightAct (0 : 𝟙_ C ⟶ 𝟙_ C) Y = 0 := by
  simp only [unitRightAct, ract, MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]

/-- The left unit action is additive. -/
theorem unitLeftAct_add (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : unitLeftAct (f + g) Y = unitLeftAct f Y + unitLeftAct g Y := by
  simp only [unitLeftAct, lact, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]

/-- The right unit action is additive. -/
theorem unitRightAct_add (f g : 𝟙_ C ⟶ 𝟙_ C) (Y : C) :
    unitRightAct (f + g) Y = unitRightAct f Y + unitRightAct g Y := by
  simp only [unitRightAct, ract, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]

/-- The left unit action commutes with scalars. -/
theorem unitLeftAct_smul (a : ℂ) (f : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : unitLeftAct (a • f) Y = a • unitLeftAct f Y := by
  simp only [unitLeftAct, lact, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- The right unit action commutes with scalars. -/
theorem unitRightAct_smul (a : ℂ) (f : 𝟙_ C ⟶ 𝟙_ C) (Y : C) : unitRightAct (a • f) Y = a • unitRightAct f Y := by
  simp only [unitRightAct, ract, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- The left unit action commutes with finite sums. -/
theorem unitLeftAct_sum {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ C ⟶ 𝟙_ C)) (Y : C) :
    unitLeftAct (∑ i ∈ s, f i) Y = ∑ i ∈ s, unitLeftAct (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, unitLeftAct_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, unitLeftAct_add, ih]

/-- The right unit action commutes with finite sums. -/
theorem unitRightAct_sum {ι : Type*} (s : Finset ι) (f : ι → (𝟙_ C ⟶ 𝟙_ C)) (Y : C) :
    unitRightAct (∑ i ∈ s, f i) Y = ∑ i ∈ s, unitRightAct (f i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, unitRightAct_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, unitRightAct_add, ih]

/-! ### Central endomorphisms of the unit -/

/-- **A central endomorphism of the unit** acts in the same way on both sides of every object. -/
def IsCentralUnit (f : 𝟙_ C ⟶ 𝟙_ C) : Prop := ∀ Y : C, unitLeftAct f Y = unitRightAct f Y

/-- The identity of the unit is a central unit. -/
theorem isCentralUnit_id : IsCentralUnit (𝟙 (𝟙_ C)) := fun Y => by rw [unitLeftAct_id, unitRightAct_id]

/-- Central unit endomorphisms are closed under composition. -/
theorem IsCentralUnit.comp {f g : 𝟙_ C ⟶ 𝟙_ C} (hf : IsCentralUnit f) (hg : IsCentralUnit g) :
    IsCentralUnit (f ≫ g) := fun Y => by rw [unitLeftAct_comp, unitRightAct_comp, hf Y, hg Y]

/-- Central unit endomorphisms are closed under finite sums. -/
theorem IsCentralUnit.sum {ι : Type*} (s : Finset ι) {f : ι → (𝟙_ C ⟶ 𝟙_ C)}
    (hf : ∀ i ∈ s, IsCentralUnit (f i)) : IsCentralUnit (∑ i ∈ s, f i) := fun Y => by
  rw [unitLeftAct_sum, unitRightAct_sum]
  exact Finset.sum_congr rfl fun i hi => hf i hi Y

/-- A central endomorphism of the unit from the cabled half-braiding of the empty word. -/
theorem isCentralUnit_of_crossing {f : 𝟙_ C ⟶ 𝟙_ C}
    (h : ∀ Y : C, f ▷ Y ≫ (λ_ Y).hom ≫ (ρ_ Y).inv = ((λ_ Y).hom ≫ (ρ_ Y).inv) ≫ Y ◁ f) :
    IsCentralUnit f := fun Y => by
  have e := congrArg (fun k => (λ_ Y).inv ≫ k ≫ (ρ_ Y).hom) (h Y)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at e
  exact e

/-! ### The simple units and the eigenprojections -/

variable {d : MonoidalDagger C}

/-- **Every endomorphism of the unit is a combination of the simple units** of a decomposition of
the unit. -/
theorem eq_sum_simpleUnits {k : ℕ} {o : Fin k → (𝟙_ C ⟶ 𝟙_ C)} (hs : ∀ i, SimpleUnit d (o i))
    (hsum : ∑ i, o i = 𝟙 (𝟙_ C)) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ∃ a : Fin k → ℂ, f = ∑ i, a i • o i := by
  choose a ha using fun i => (hs i).minimal f
  refine ⟨a, ?_⟩
  calc f = f ≫ ∑ i, o i := by rw [hsum, Category.comp_id]
    _ = ∑ i, f ≫ o i := Preadditive.comp_sum _ _ _
    _ = ∑ i, a i • o i := Finset.sum_congr rfl fun i _ =>
        calc f ≫ o i = f ≫ (o i ≫ o i) := by rw [(hs i).proj.idem]
          _ = (o i ≫ f) ≫ o i := by rw [← Category.assoc, unitEnd_comm f (o i)]
          _ = o i ≫ f ≫ o i := Category.assoc _ _ _
          _ = a i • o i := ha i

/-- **The eigenprojections of a central endomorphism of the unit are central.** -/
theorem isCentralUnit_eigen {k : ℕ} {o : Fin k → (𝟙_ C ⟶ 𝟙_ C)} (hs : ∀ i, SimpleUnit d (o i))
    (horth : ∀ i j, i ≠ j → o i ≫ o j = 0) (hsum : ∑ i, o i = 𝟙 (𝟙_ C)) (a : Fin k → ℂ)
    (hf : IsCentralUnit (∑ i, a i • o i)) (μ : ℂ) :
    IsCentralUnit (∑ i ∈ Finset.univ.filter (fun i => a i = μ), o i) := by
  classical
  intro Y
  set L : Fin k → (Y ⟶ Y) := fun i => unitLeftAct (o i) Y with hL
  set R : Fin k → (Y ⟶ Y) := fun i => unitRightAct (o i) Y with hR
  have hLL : ∀ i j, L i ≫ L j = if i = j then L i else 0 := fun i j => by
    simp only [hL, ← unitLeftAct_comp]
    split_ifs with h
    · subst h; rw [(hs i).proj.idem]
    · rw [horth i j h, unitLeftAct_zero]
  have hRR : ∀ i j, R i ≫ R j = if i = j then R i else 0 := fun i j => by
    simp only [hR, ← unitRightAct_comp]
    split_ifs with h
    · subst h; rw [(hs i).proj.idem]
    · rw [horth i j h, unitRightAct_zero]
  have hLs : ∑ i, L i = 𝟙 Y := by simp only [hL, ← unitLeftAct_sum, hsum, unitLeftAct_id]
  have hRs : ∑ i, R i = 𝟙 Y := by simp only [hR, ← unitRightAct_sum, hsum, unitRightAct_id]
  have hLR : ∀ i j, L i ≫ R j = R j ≫ L i := fun i j => unitLeftAct_natural _ _
  have hcen : ∑ l, a l • L l = ∑ l, a l • R l := by
    have h := hf Y
    rw [unitLeftAct_sum, unitRightAct_sum] at h
    simpa only [unitLeftAct_smul, unitRightAct_smul, hL, hR] using h
  -- the blocks `L i R j` vanish unless `a i = a j`
  have hblock : ∀ i j, a i ≠ a j → L i ≫ R j = 0 := fun i j hij => by
    have e1 : (L i ≫ R j) ≫ ∑ l, a l • L l = a i • (L i ≫ R j) := by
      rw [Preadditive.comp_sum]
      rw [Finset.sum_eq_single i]
      · rw [Linear.comp_smul, Category.assoc, ← hLR i j, ← Category.assoc, hLL i i, ite_eq_left rfl, hLR]
      · intro l _ hl
        rw [Linear.comp_smul, Category.assoc, ← hLR l j, ← Category.assoc, hLL i l, ite_eq_right (Ne.symm hl),
          Limits.zero_comp, smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have e2 : (L i ≫ R j) ≫ ∑ l, a l • R l = a j • (L i ≫ R j) := by
      rw [Preadditive.comp_sum]
      rw [Finset.sum_eq_single j]
      · rw [Linear.comp_smul, Category.assoc, hRR j j, ite_eq_left rfl]
      · intro l _ hl
        rw [Linear.comp_smul, Category.assoc, hRR j l, ite_eq_right (Ne.symm hl), Limits.comp_zero, smul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    have e3 : a i • (L i ≫ R j) = a j • (L i ≫ R j) := by rw [← e1, ← e2, hcen]
    have e4 : (a i - a j) • (L i ≫ R j) = 0 := by rw [sub_smul, e3, sub_self]
    exact (smul_eq_zero.mp e4).resolve_left (sub_ne_zero.mpr hij)
  set F := Finset.univ.filter (fun i => a i = μ) with hF
  have hleft : unitLeftAct (∑ i ∈ F, o i) Y = ∑ i ∈ F, ∑ j ∈ F, L i ≫ R j := by
    rw [unitLeftAct_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    calc unitLeftAct (o i) Y = L i ≫ ∑ j, R j := by rw [hRs, Category.comp_id]
      _ = ∑ j, L i ≫ R j := Preadditive.comp_sum _ _ _
      _ = ∑ j ∈ F, L i ≫ R j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => a j = μ)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun j => ¬ a j = μ)) fun j hj => hblock i j (by
          rw [Finset.mem_filter] at hi hj; rw [hi.2]; exact Ne.symm hj.2), add_zero]
  have hright : unitRightAct (∑ i ∈ F, o i) Y = ∑ i ∈ F, ∑ j ∈ F, L i ≫ R j := by
    rw [unitRightAct_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    calc unitRightAct (o j) Y = (∑ i, L i) ≫ R j := by rw [hLs, Category.id_comp]
      _ = ∑ i, L i ≫ R j := Preadditive.sum_comp _ _ _
      _ = ∑ i ∈ F, L i ≫ R j := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => a i = μ)]
        rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun i => ¬ a i = μ)) fun i hi => hblock i j (by
          rw [Finset.mem_filter] at hi hj; rw [hj.2]; exact hi.2), add_zero]
  rw [hleft, hright]

/-! ### Central unit components -/

variable (d) in
/-- **A central unit component**: a nonzero central self-adjoint idempotent of the unit on which every
central endomorphism of the unit is a scalar. -/
structure CentralUnit (c : 𝟙_ C ⟶ 𝟙_ C) : Prop where
  proj : UnitProj d c
  ne_zero : c ≠ 0
  central : IsCentralUnit c
  minimal : ∀ f : 𝟙_ C ⟶ 𝟙_ C, IsCentralUnit f → ∃ a : ℂ, c ≫ f ≫ c = a • c

variable (rows : ∀ A : C, d.RowState A) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))

include rows fin in
/-- **A central unit component exists** when the unit is nonzero: a minimal nonempty set of simple
units whose sum is central. -/
theorem exists_centralUnit (hunit : 𝟙 (𝟙_ C) ≠ 0) : ∃ c, CentralUnit d c := by
  classical
  obtain ⟨k, o, hs, horth, hsum, -⟩ := exists_simpleUnits rows fin
  have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hunit
    rw [← hsum, h, Finset.sum_empty]
  -- the sets of simple units with a central sum
  let good : Finset (Finset (Fin k)) :=
    Finset.univ.filter fun S => S.Nonempty ∧ IsCentralUnit (∑ i ∈ S, o i)
  have hgood : good.Nonempty :=
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, by rw [hsum]; exact isCentralUnit_id⟩⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image good Finset.card hgood
  obtain ⟨-, hSne, hScen⟩ := Finset.mem_filter.mp hS
  -- products of the simple units
  have hoo : ∀ i j, o i ≫ o j = if i = j then o i else 0 := fun i j => by
    split_ifs with h
    · subst h; exact (hs i).proj.idem
    · exact horth i j h
  have hprod : ∀ (A B : Finset (Fin k)), (∑ i ∈ A, o i) ≫ (∑ j ∈ B, o j) = ∑ i ∈ A ∩ B, o i := by
    intro A B
    rw [Preadditive.sum_comp]
    rw [← Finset.sum_filter_add_sum_filter_not A (fun i => i ∈ B)]
    have h1 : ∀ i ∈ A.filter (fun i => i ∈ B), o i ≫ ∑ j ∈ B, o j = o i := fun i hi => by
      rw [Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [hoo, ite_eq_left rfl]
      · intro j _ hj; rw [hoo, ite_eq_right (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_filter.mp hi).2 h
    have h2 : ∀ i ∈ A.filter (fun i => i ∉ B), o i ≫ ∑ j ∈ B, o j = 0 := fun i hi => by
      rw [Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j hj => by
        rw [hoo, ite_eq_right]; rintro rfl; exact (Finset.mem_filter.mp hi).2 hj
    rw [Finset.sum_congr rfl h1, Finset.sum_eq_zero h2, add_zero, Finset.filter_mem_eq_inter]
  set c := ∑ i ∈ S, o i with hc
  have hidem : c ≫ c = c := by rw [hc, hprod, Finset.inter_self]
  have hsa : d.adjoint c = c := by
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hs i).proj.sa
  have hne : c ≠ 0 := by
    obtain ⟨i, hi⟩ := hSne
    intro h0
    apply (hs i).ne_zero
    have e : o i ≫ c = o i := by
      rw [hc, Preadditive.comp_sum, Finset.sum_eq_single i]
      · rw [hoo, ite_eq_left rfl]
      · intro j _ hj; rw [hoo, ite_eq_right (Ne.symm hj)]
      · intro h; exact absurd hi h
    rw [← e, h0, Limits.comp_zero]
  refine ⟨c, ⟨hidem, hsa⟩, hne, hScen, fun f hf => ?_⟩
  obtain ⟨a, rfl⟩ := eq_sum_simpleUnits hs hsum f
  obtain ⟨i₀, hi₀⟩ := hSne
  refine ⟨a i₀, ?_⟩
  -- every coefficient on `S` is `a i₀`
  have hall : ∀ i ∈ S, a i = a i₀ := by
    intro j hjS
    by_contra hj
    have hE := isCentralUnit_eigen hs horth hsum a hf (a i₀)
    have hcen' : IsCentralUnit (∑ i ∈ S ∩ Finset.univ.filter (fun i => a i = a i₀), o i) := by
      rw [← hprod]; exact hScen.comp hE
    have hmem : S ∩ Finset.univ.filter (fun i => a i = a i₀) ∈ good :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i₀, Finset.mem_inter.mpr ⟨hi₀,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩, hcen'⟩
    have hlt : (S ∩ Finset.univ.filter (fun i => a i = a i₀)).card < S.card := by
      refine Finset.card_lt_card ⟨Finset.inter_subset_left, fun h => ?_⟩
      have := h hjS
      rw [Finset.mem_inter, Finset.mem_filter] at this
      exact hj this.2.2
    exact absurd (hmin _ hmem) (not_le.mpr hlt)
  have hcf : c ≫ (∑ i, a i • o i) = ∑ i ∈ S, a i • o i := by
    rw [hc, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [Linear.comp_smul, hoo, ite_eq_left rfl]
    · intro j _ hj; rw [Linear.comp_smul, hoo, ite_eq_right (Ne.symm hj), smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [← Category.assoc, hcf, Preadditive.sum_comp, hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Linear.smul_comp, Preadditive.comp_sum, Finset.sum_eq_single i, hoo, ite_eq_left rfl, hall i hi]
  · intro j _ hj; rw [hoo, ite_eq_right (Ne.symm hj)]
  · intro h; exact absurd hi h

/-! ### The corner of a central unit component -/

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

variable {c : 𝟙_ C ⟶ 𝟙_ C}

/-- The left action of a central unit is idempotent. -/
theorem CentralUnit.unitLeftAct_idem (hc : CentralUnit d c) (X : C) :
    unitLeftAct c X ≫ unitLeftAct c X = unitLeftAct c X := by
  rw [← unitLeftAct_comp, hc.proj.idem]

/-- The left action of a central unit is self-adjoint. -/
theorem CentralUnit.unitLeftAct_adjoint (hc : CentralUnit d c) (X : C) :
    d.adjoint (unitLeftAct c X) = unitLeftAct c X := by
  have hinv : d.adjoint (λ_ X).inv = (λ_ X).hom := by
    have h := d.adjoint_adjoint (λ_ X).hom
    rwa [d.adjoint_leftUnitor] at h
  unfold unitLeftAct lact
  rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_leftUnitor, d.adjoint_whiskerRight, hc.proj.sa, hinv,
    Category.assoc]

/-- A central unit is absorbed by its action through the left unitor. -/
theorem CentralUnit.absorbs_left (hc : CentralUnit d c) (X : C) :
    (c ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom = (λ_ X).hom ≫ unitLeftAct c X := by
  have h1 : c ▷ X ≫ (λ_ X).hom = (λ_ X).hom ≫ unitLeftAct c X := by
    simp only [unitLeftAct, lact, Iso.hom_inv_id_assoc]
  calc (c ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom = c ▷ X ≫ (λ_ X).hom ≫ unitLeftAct c X := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [Category.assoc, leftUnitor_naturality]
    _ = (λ_ X).hom ≫ unitLeftAct c X ≫ unitLeftAct c X := by rw [← Category.assoc, h1, Category.assoc]
    _ = (λ_ X).hom ≫ unitLeftAct c X := by rw [hc.unitLeftAct_idem]

/-- A central unit is absorbed by its action through the right unitor. -/
theorem CentralUnit.absorbs_right (hc : CentralUnit d c) (X : C) :
    (unitLeftAct c X ⊗ₘ c) ≫ (ρ_ X).hom = (ρ_ X).hom ≫ unitLeftAct c X := by
  have h1 : X ◁ c ≫ (ρ_ X).hom = (ρ_ X).hom ≫ unitLeftAct c X := by
    rw [hc.central X]
    simp only [unitRightAct, ract, Iso.hom_inv_id_assoc]
  calc (unitLeftAct c X ⊗ₘ c) ≫ (ρ_ X).hom = X ◁ c ≫ (ρ_ X).hom ≫ unitLeftAct c X := by
        rw [MonoidalCategory.tensorHom_def']
        simp only [Category.assoc, rightUnitor_naturality]
    _ = (ρ_ X).hom ≫ unitLeftAct c X ≫ unitLeftAct c X := by rw [← Category.assoc, h1, Category.assoc]
    _ = (ρ_ X).hom ≫ unitLeftAct c X := by rw [hc.unitLeftAct_idem]

/-- The range of the left action of a central unit component on an object, an object of the corner. -/
def CentralUnit.cutObj (hc : CentralUnit d c) (X : C) : Corner d c :=
  ⟨⟨⟨X, unitLeftAct c X, hc.unitLeftAct_idem X⟩, hc.unitLeftAct_adjoint X⟩, hc.absorbs_left X, hc.absorbs_right X⟩

/-- **In the corner of a central unit component every central endomorphism of the unit is a scalar**
(the hypothesis `PairSetup.hcu` of the pair criterion, Lemma 43.6; Section 43). -/
theorem CentralUnit.corner_scalar [Fact (UnitProj d c)] (hc : CentralUnit d c)
    (f : 𝟙_ (Corner d c) ⟶ 𝟙_ (Corner d c)) (hf : IsCentralUnit f) : ∃ a : ℂ, f = a • 𝟙 _ := by
  set g : 𝟙_ C ⟶ 𝟙_ C := f.hom.hom.f with hg
  have hcg : c ≫ g = g := Karoubi.p_comp f.hom.hom
  have hgc : g ≫ c = g := Karoubi.comp_p f.hom.hom
  have hcgc : c ≫ g ≫ c = g := by rw [hgc, hcg]
  -- `g` is central in `C`: compare the two actions of `f` on the corner object of `X`
  have hcen : IsCentralUnit g := fun X => by
    have e := congrArg (fun k : hc.cutObj X ⟶ hc.cutObj X => k.hom.hom.f) (hf (hc.cutObj X))
    change (unitLeftAct c X ≫ (λ_ X).inv) ≫ (g ⊗ₘ unitLeftAct c X) ≫ ((c ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom) =
      (unitLeftAct c X ≫ (ρ_ X).inv) ≫ (unitLeftAct c X ⊗ₘ g) ≫ ((unitLeftAct c X ⊗ₘ c) ≫ (ρ_ X).hom) at e
    have hl : (unitLeftAct c X ≫ (λ_ X).inv) ≫ (g ⊗ₘ unitLeftAct c X) ≫ ((c ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom) =
        unitLeftAct g X :=
      calc (unitLeftAct c X ≫ (λ_ X).inv) ≫ (g ⊗ₘ unitLeftAct c X) ≫ ((c ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom)
          = (unitLeftAct c X ≫ (λ_ X).inv) ≫ ((g ≫ c) ⊗ₘ (unitLeftAct c X ≫ unitLeftAct c X)) ≫ (λ_ X).hom := by
            rw [tensorHom_comp_tensorHom_assoc]
        _ = (unitLeftAct c X ≫ (λ_ X).inv) ≫ (g ⊗ₘ unitLeftAct c X) ≫ (λ_ X).hom := by
            rw [hgc, hc.unitLeftAct_idem]
        _ = unitLeftAct c X ≫ unitLeftAct g X ≫ unitLeftAct c X := by
            rw [MonoidalCategory.tensorHom_def]
            simp only [unitLeftAct, lact, Category.assoc, leftUnitor_naturality]
        _ = unitLeftAct (c ≫ g ≫ c) X := by rw [unitLeftAct_comp, unitLeftAct_comp]
        _ = unitLeftAct g X := by rw [hcgc]
    have hr : (unitLeftAct c X ≫ (ρ_ X).inv) ≫ (unitLeftAct c X ⊗ₘ g) ≫ ((unitLeftAct c X ⊗ₘ c) ≫ (ρ_ X).hom) =
        unitRightAct g X :=
      calc (unitLeftAct c X ≫ (ρ_ X).inv) ≫ (unitLeftAct c X ⊗ₘ g) ≫ ((unitLeftAct c X ⊗ₘ c) ≫ (ρ_ X).hom)
          = (unitLeftAct c X ≫ (ρ_ X).inv) ≫ ((unitLeftAct c X ≫ unitLeftAct c X) ⊗ₘ (g ≫ c)) ≫ (ρ_ X).hom := by
            rw [tensorHom_comp_tensorHom_assoc]
        _ = (unitRightAct c X ≫ (ρ_ X).inv) ≫ (unitRightAct c X ⊗ₘ g) ≫ (ρ_ X).hom := by
            rw [hgc, hc.unitLeftAct_idem, hc.central X]
        _ = unitRightAct c X ≫ unitRightAct g X ≫ unitRightAct c X := by
            rw [MonoidalCategory.tensorHom_def']
            simp only [unitRightAct, ract, Category.assoc, rightUnitor_naturality]
        _ = unitRightAct (c ≫ g ≫ c) X := by rw [unitRightAct_comp, unitRightAct_comp]
        _ = unitRightAct g X := by rw [hcgc]
    rw [← hl, ← hr]
    exact e
  obtain ⟨a, ha⟩ := hc.minimal g hcen
  refine ⟨a, Corner.hom_ext' ?_⟩
  change g = a • c
  rw [← ha, hcgc]

end SymPlGH.Decision.Spaces.Pair
