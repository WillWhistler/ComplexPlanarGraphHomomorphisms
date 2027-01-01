module

public import SymPlGH.Paper.Section13AdjoinCoordsSectors

/-!
# Lemma 13.33(i): a full small calculus

Let the small calculus be *full* in the large one: every map of the large calculus between two wires
of the small calculus is a map of the small calculus (`PassingFull`). Then the closed diagrams of the
result are those of the large calculus (`passing_closed_eq_source`), and they are numbers
(`passing_closed_scalar`).

The argument: by clause (j) a closed diagram of the result is a sum of terms `t (v_{S_k}(ξ) ⊗ 1)` with
`t` a map of the large calculus from `S_k` to the empty wire; for a simple wire `S_k` other than the
empty wire, `t` is a map of the small calculus from `S_k` to the empty wire by fullness, hence zero;
and a term of the empty wire is a map of the large calculus (`of_unitSector_eq_source`). The closed
diagrams of the small calculus are numbers, so by fullness so are those of the large calculus.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OneSided

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.General SymPlGH.CompactOpening
open SymPlGH.ComplexDagger SymPlGH.NeutralReconstruction SymPlGH.Tensor.Symmetry
open Functor.LaxMonoidal (ε)
open Functor.OplaxMonoidal (η)
open scoped ComplexOrder DirectSum TensorProduct

section Generic

universe uS vS uC vC uJ

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [Preadditive S] [Linear ℂ S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {I : S ⥤ C} [I.Monoidal] [I.Additive] [I.Linear ℂ]
  {F : S ⥤ ModuleCat.{0} ℂ} [F.Monoidal] [F.Additive] [F.Linear ℂ]
variable {J : Type uJ} {γ : J → S} {i : J} {X Y : C}

/-- **A term of the empty wire is a map of the large calculus**: for the simple sector `γ i`
isomorphic to the unit, `of (γ i) t ξ` is the source of its trivial-sector projection. -/
theorem of_unitSector_eq_source (D : SectorDecomposition γ) (h : γ i ≅ 𝟙_ S)
    (t : I.obj (γ i) ⊗ X ⟶ Y) (ξ : F.obj (γ i)) :
    of (γ i) t ξ = source (I := I) (F := F) (expect D h (of (γ i) t ξ)) := by
  rw [expect_of_unit, source_smul]
  -- move to the unit sector
  have e1 : of (I := I) (F := F) (X := X) (Y := Y) (γ i) t ξ =
      of (𝟙_ S) ((I.map h.inv ▷ X) ≫ t) (F.map h.hom ξ) := by
    rw [← of_balance h.hom]
    congr 1
    rw [← comp_whiskerRight_assoc, ← I.map_comp, h.hom_inv_id, I.map_id, id_whiskerRight,
      Category.id_comp]
  -- the fibre of the unit is spanned by `ε 1`
  have e2 : F.map h.hom ξ = unitFibreMap (F := F) h ξ • ε F (1 : ℂ) := by
    have : ε F (η F (F.map h.hom ξ)) = F.map h.hom ξ := by
      change (η F ≫ ε F) (F.map h.hom ξ) = _
      rw [Functor.Monoidal.η_ε]
      rfl
    rw [← this]
    change ε F (unitFibreMap (F := F) h ξ) = unitFibreMap (F := F) h ξ • ε F (1 : ℂ)
    rw [← map_smul, smul_eq_mul, mul_one]
  rw [e1, e2, of_smul_right]
  congr 1
  unfold source sourceCoefficient unitCoefficientMap
  congr 1
  have e3 : η I ▷ X ≫ (λ_ X).hom ≫ (λ_ X).inv ≫ (ε I ≫ I.map h.inv) ▷ X ≫ t =
      (I.map h.inv ▷ X) ≫ t := by
    rw [Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, ← Category.assoc (η I),
      Functor.Monoidal.η_ε, Category.id_comp]
  rw [← e3]
  simp only [Linear.leftComp, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]

end Generic

universe u v

variable {L : Type} {A : RangeAlphabet L}
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] SymPlGH.IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

variable {d : MonoidalDagger C} (R : PassingRealization A d)

/-- **The small calculus is full in the large one**: every map of the large calculus between two
wires of the small calculus is a map of the small calculus. -/
def PassingFull : Prop :=
  ∀ (X Y : Ranges A)
    (f : (centralImage (largeCentral R)).obj X ⟶ (centralImage (largeCentral R)).obj Y),
    ∃ g : X ⟶ Y, (centralImage (largeCentral R)).map g = f

/-- At a full small calculus, a map of the large calculus from a simple wire other than the empty
wire to the empty wire is zero. -/
theorem passingFull_coefficient_zero (full : PassingFull R) {k : SimpleSector (Ranges A)}
    (hk : k ≠ realUnitSector (A := A))
    (t : (centralImage (largeCentral R)).obj k.obj ⊗ 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d)) :
    t = 0 := by
  let e : 𝟙_ (LargeRanges d) ⟶ (centralImage (largeCentral R)).obj (realUnitSector (A := A)).obj :=
    ε (centralImage (largeCentral R)) ≫
      (centralImage (largeCentral R)).map (passingUnitIso (A := A)).inv
  let e' : (centralImage (largeCentral R)).obj (realUnitSector (A := A)).obj ⟶ 𝟙_ (LargeRanges d) :=
    (centralImage (largeCentral R)).map (passingUnitIso (A := A)).hom ≫
      η (centralImage (largeCentral R))
  have hee' : e ≫ e' = 𝟙 _ := by
    simp only [e, e', Category.assoc]
    rw [← (centralImage (largeCentral R)).map_comp_assoc, Iso.inv_hom_id,
      (centralImage (largeCentral R)).map_id, Category.id_comp,
      Functor.Monoidal.ε_η (F := centralImage (largeCentral R))]
  obtain ⟨g, hg⟩ := full k.obj (realUnitSector (A := A)).obj ((ρ_ _).inv ≫ t ≫ e)
  have g0 : g = 0 := (realSectors (A := A)).hom_zero k _ hk g
  have h0 : (ρ_ _).inv ≫ t ≫ e = 0 := by rw [← hg, g0, (centralImage (largeCentral R)).map_zero]
  have : t = (ρ_ _).hom ≫ ((ρ_ _).inv ≫ t ≫ e) ≫ e' := by
    simp only [Category.assoc, hee', Category.comp_id, Iso.hom_inv_id_assoc]
  rw [this, h0, Limits.zero_comp, Limits.comp_zero]

/-- A term of a simple wire, as a closed diagram, is the source of its projection `old`. -/
theorem passing_term_eq_source (full : PassingFull R) (k : SimpleSector (Ranges A))
    (t : (centralImage (largeCentral R)).obj k.obj ⊗ 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d))
    (ξ : (General.fibre A).obj k.obj) :
    of (I := centralImage (largeCentral R)) (F := General.fibre A) k.obj t ξ =
      source (I := centralImage (largeCentral R)) (F := General.fibre A)
        (passingOld R _ _ (of k.obj t ξ)) := by
  by_cases hk : k = realUnitSector (A := A)
  · subst hk
    exact of_unitSector_eq_source (realSectors (A := A)) (passingUnitIso (A := A)) t ξ
  · rw [passingFull_coefficient_zero R full hk t, of_zero_left, map_zero]
    have := source_smul (I := centralImage (largeCentral R)) (F := General.fibre A) (0 : ℂ)
      (0 : 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d))
    rw [zero_smul, zero_smul] at this
    exact this.symm

/-- **Lemma 13.33(i), first part**: at a full small calculus every closed diagram of the result is a
closed diagram of the large calculus, namely the one that the projection `old` gives. -/
theorem passing_closed_eq_source (full : PassingFull R)
    (b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      (𝟙_ (LargeRanges d))) :
    b = source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (passingOld R _ _ b) := by
  have hzero : source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (0 : 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d)) = 0 := by
    have := source_smul (I := centralImage (largeCentral R)) (F := General.fibre A) (0 : ℂ)
      (0 : 𝟙_ (LargeRanges d) ⟶ 𝟙_ (LargeRanges d))
    rwa [zero_smul, zero_smul] at this
  induction b using hom_induction with
  | zero => rw [map_zero, hzero]
  | add f g hf hg => rw [map_add, source_add, ← hf, ← hg]
  | pure B s x =>
    rw [of_eq_sum_sectors (realSectors (A := A)) B s x, map_sum]
    induction (Finset.univ : Finset (Fin ((realSectors (A := A)).size B))) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, hzero]
    | insert j T hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, source_add, ← ih]
      congr 1
      exact passing_term_eq_source R full _ _ _

/-- **Lemma 13.33(i), second part**: at a full small calculus the closed diagrams of the large
calculus, and so those of the result, are numbers. -/
theorem passing_closed_scalar (full : PassingFull R)
    (b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
      (𝟙_ (LargeRanges d))) :
    ∃ c : ℂ, b = c • source (I := centralImage (largeCentral R)) (F := General.fibre A)
      (𝟙 (𝟙_ (LargeRanges d))) := by
  let f := passingOld R _ _ b
  let e : 𝟙_ (LargeRanges d) ⟶ (centralImage (largeCentral R)).obj (𝟙_ (Ranges A)) :=
    ε (centralImage (largeCentral R))
  let e' : (centralImage (largeCentral R)).obj (𝟙_ (Ranges A)) ⟶ 𝟙_ (LargeRanges d) :=
    η (centralImage (largeCentral R))
  have hee' : e ≫ e' = 𝟙 _ := Functor.Monoidal.ε_η (F := centralImage (largeCentral R))
  obtain ⟨g, hg⟩ := full (𝟙_ (Ranges A)) (𝟙_ (Ranges A)) (e' ≫ f ≫ e)
  obtain ⟨c, hc⟩ := General.unit_scalarSimple.scalar g
  have hf : f = c • 𝟙 _ := by
    have : f = e ≫ (e' ≫ f ≫ e) ≫ e' := by
      calc f = (e ≫ e') ≫ f ≫ (e ≫ e') := by rw [hee', Category.id_comp, Category.comp_id]
        _ = e ≫ (e' ≫ f ≫ e) ≫ e' := by simp only [Category.assoc]
    rw [this, ← hg, hc, (centralImage (largeCentral R)).map_smul, (centralImage (largeCentral R)).map_id, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, hee']
  refine ⟨c, ?_⟩
  rw [passing_closed_eq_source R full b, show passingOld R _ _ b = f from rfl, hf, source_smul]

/-- **Lemma 13.33(i)** (closed diagrams): if the small calculus is full in the large one, the closed
diagrams of the result are those of the large calculus, and they are numbers. -/
theorem passingAdjoinedVectors_i_closed (full : PassingFull R) :
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)),
      b = source (I := centralImage (largeCentral R)) (F := General.fibre A) (passingOld R _ _ b)) ∧
    (∀ b : Hom (centralImage (largeCentral R)) (General.fibre A) (𝟙_ (LargeRanges d))
        (𝟙_ (LargeRanges d)),
      ∃ c : ℂ, b = c • source (I := centralImage (largeCentral R)) (F := General.fibre A)
        (𝟙 (𝟙_ (LargeRanges d)))) :=
  ⟨passing_closed_eq_source R full, passing_closed_scalar R full⟩

end SymPlGH.Paper.OneSided
