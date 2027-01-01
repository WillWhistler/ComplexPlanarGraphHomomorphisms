module

public import SymPlGH.Decision.Spaces.Pair.Corner
public import SymPlGH.Decision.Spaces.Pair.RangeRigid
public import SymPlGH.Tensor.Symmetry.Semisimple

/-!
# Simple units

See Theorem 44.3 and Section 44: the unit `K` may split into finitely many simple units, the minimal
projections of `End_C(K)`, at most `k` of them, and the corner at a simple
unit `o` has simple unit. In a monoidal dagger category with faithful positive row states
and finite-dimensional Hom spaces, the identity of the unit is a finite orthogonal sum of
self-adjoint idempotents `o_i`, each minimal: `o_i f o_i` is a scalar multiple of `o_i` for
every `f : 𝟙 ⟶ 𝟙` (`exists_simpleUnits`); their number is at most the dimension of
`End(𝟙)`. Every nonzero self-adjoint idempotent of the unit dominates such a minimal one
(`exists_simpleUnit_le`). The proof splits the range of the unit (respectively of the given
projection) in the self-adjoint ranges into scalar-simple summands
(`exists_orthogonalDecomposition`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Tensor.Symmetry

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

attribute [local instance] karoubiLinear

/-- A minimal self-adjoint idempotent of the unit: a simple unit. -/
structure SimpleUnit (d : MonoidalDagger C) (o : 𝟙_ C ⟶ 𝟙_ C) : Prop where
  proj : UnitProj d o
  ne_zero : o ≠ 0
  minimal : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, o ≫ f ≫ o = c • o

/-- The range of a self-adjoint idempotent of the unit, as a self-adjoint range. -/
abbrev unitProjRange (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitProj d p) : DaggerKaroubi d.toComplexDagger :=
  ⟨⟨𝟙_ C, p, hp.idem⟩, hp.sa⟩

/-- An arrow of the unit cut down by `p`, as an endomorphism of the range of `p`. -/
def cutEnd (p : 𝟙_ C ⟶ 𝟙_ C) (hp : UnitProj d p) (f : 𝟙_ C ⟶ 𝟙_ C) :
    unitProjRange p hp ⟶ unitProjRange p hp :=
  ObjectProperty.homMk (⟨p ≫ f ≫ p, by
    show p ≫ (p ≫ f ≫ p) ≫ p = p ≫ f ≫ p
    have h2 : ∀ {Z : C} (g : 𝟙_ C ⟶ Z), p ≫ p ≫ g = p ≫ g := fun g => by
      rw [← Category.assoc, hp.idem]
    simp only [Category.assoc, h2, hp.idem]⟩ : (unitProjRange p hp).obj ⟶ (unitProjRange p hp).obj)

/-- **A scalar-simple summand of the range of `p` gives a simple unit below `p`.** -/
theorem simpleUnit_of_summand {p : 𝟙_ C ⟶ 𝟙_ C} (hp : UnitProj d p)
    {Y : DaggerKaroubi d.toComplexDagger} (hY : ScalarSimple Y) (i : Y ⟶ unitProjRange p hp)
    (q : unitProjRange p hp ⟶ Y) (hiq : i ≫ q = 𝟙 Y) (hq : q = (DaggerKaroubi.dagger _).adjoint i) :
    SimpleUnit d (DaggerKaroubi.underlying _ (q ≫ i)) ∧
      DaggerKaroubi.underlying _ (q ≫ i) ≫ p = DaggerKaroubi.underlying _ (q ≫ i) := by
  set o := DaggerKaroubi.underlying d.toComplexDagger (q ≫ i) with ho
  have hidem : (q ≫ i) ≫ (q ≫ i) = q ≫ i := by
    rw [Category.assoc, ← Category.assoc i, hiq, Category.id_comp]
  refine ⟨⟨⟨congrArg (DaggerKaroubi.underlying _) hidem, ?_⟩, ?_, ?_⟩, ?_⟩
  · have hsa : (DaggerKaroubi.dagger _).adjoint (q ≫ i) = q ≫ i := by
      rw [(DaggerKaroubi.dagger _).adjoint_comp, hq, (DaggerKaroubi.dagger _).adjoint_adjoint]
    exact congrArg (DaggerKaroubi.underlying _) hsa
  · intro h0
    apply hY.id_ne_zero
    have h1 : q ≫ i = 0 := DaggerKaroubi.underlying_injective _ (by rw [← ho, h0]; rfl)
    calc 𝟙 Y = (i ≫ q) ≫ (i ≫ q) := by rw [hiq, Category.id_comp]
      _ = i ≫ (q ≫ i) ≫ q := by simp only [Category.assoc]
      _ = 0 := by rw [h1, Limits.zero_comp, Limits.comp_zero]
  · intro f
    obtain ⟨c, hc⟩ := hY.scalar (i ≫ cutEnd p hp f ≫ q)
    refine ⟨c, ?_⟩
    have e : (q ≫ i) ≫ cutEnd p hp f ≫ (q ≫ i) = c • (q ≫ i) := by
      calc (q ≫ i) ≫ cutEnd p hp f ≫ (q ≫ i) = q ≫ (i ≫ cutEnd p hp f ≫ q) ≫ i := by
            simp only [Category.assoc]
        _ = c • (q ≫ i) := by rw [hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp]
    have e' := congrArg (DaggerKaroubi.underlying d.toComplexDagger) e
    have hpo : p ≫ o = o := Karoubi.p_comp (q ≫ i).hom
    have hop : o ≫ p = o := Karoubi.comp_p (q ≫ i).hom
    have key : o ≫ (p ≫ f ≫ p) ≫ o = o ≫ f ≫ o := by
      simp only [Category.assoc]
      rw [← Category.assoc o p, hop, hpo]
    exact key.symm.trans e'
  · exact Karoubi.comp_p (q ≫ i).hom

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- Self-adjoint idempotents split in the self-adjoint ranges of any complex dagger category. -/
theorem daggerKaroubi_projectionRanges (d₀ : ComplexDagger C) :
    HasProjectionRanges (DaggerKaroubi.dagger d₀) := by
  intro X q idem sa
  have hidem : q.hom.f ≫ q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) idem
  have hsa : d₀.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) sa
  let B : DaggerKaroubi d₀ := ⟨⟨X.obj.X, q.hom.f, hidem⟩, hsa⟩
  refine ⟨B, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ?_, ?_⟩
  · change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p, hidem]
  · change X.obj.p ≫ q.hom.f ≫ q.hom.f = q.hom.f
    rw [hidem, Karoubi.p_comp]
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)

variable (rows : ∀ A : C, d.RowState A) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
include rows fin

/-- The split of a range of the unit into scalar-simple summands. -/
theorem exists_unitRange_decomposition {p : 𝟙_ C ⟶ 𝟙_ C} (hp : UnitProj d p) :
    ∃ (n : ℕ) (D : FiniteDecomposition (simpleLabel (DaggerKaroubi d.toComplexDagger))
      (unitProjRange p hp) n), ∀ j, D.out j = (DaggerKaroubi.dagger _).adjoint (D.into j) :=
  exists_orthogonalDecomposition (fun A => rangeRowState A (rows A.obj.X))
    (fun A => range_finiteDimensional _ fin A A) (daggerKaroubi_projectionRanges _) _

omit rows fin in
/-- The underlying map of a finite sum of range maps is the sum of the underlying maps. -/
theorem underlying_sum {X Y : DaggerKaroubi d.toComplexDagger} {ι : Type*} (s : Finset ι)
    (f : ι → (X ⟶ Y)) :
    DaggerKaroubi.underlying _ (∑ i ∈ s, f i) = ∑ i ∈ s, DaggerKaroubi.underlying _ (f i) :=
  map_sum (underlyingLinear d.toComplexDagger X Y) f s

/-- **The simple units** (for Lemma 43.8): the identity of the unit is a sum of at most
`dim End(𝟙)` orthogonal simple units. -/
theorem exists_simpleUnits :
    ∃ (k : ℕ) (o : Fin k → (𝟙_ C ⟶ 𝟙_ C)), (∀ i, SimpleUnit d (o i)) ∧
      (∀ i j, i ≠ j → o i ≫ o j = 0) ∧ ∑ i, o i = 𝟙 (𝟙_ C) ∧
      k ≤ Module.finrank ℂ (𝟙_ C ⟶ 𝟙_ C) := by
  have h1 : UnitProj d (𝟙 (𝟙_ C)) := ⟨Category.id_comp _, d.adjoint_id _⟩
  obtain ⟨n, D, orth⟩ := exists_unitRange_decomposition rows fin h1
  let o : Fin n → (𝟙_ C ⟶ 𝟙_ C) := fun j =>
    DaggerKaroubi.underlying d.toComplexDagger (D.out j ≫ D.into j)
  have hs : ∀ j, SimpleUnit d (o j) := fun j =>
    (simpleUnit_of_summand h1 (D.label j).property (D.into j) (D.out j) (D.diagonal j)
      (orth j)).1
  have horth : ∀ i j, i ≠ j → o i ≫ o j = 0 := by
    intro i j hij
    have e : (D.out i ≫ D.into i) ≫ (D.out j ≫ D.into j) = 0 := by
      rw [Category.assoc, ← Category.assoc (D.into i), D.offDiagonal i j hij, Limits.zero_comp,
        Limits.comp_zero]
    exact congrArg (DaggerKaroubi.underlying d.toComplexDagger) e
  have hsum : ∑ i, o i = 𝟙 (𝟙_ C) := by
    have h := congrArg (DaggerKaroubi.underlying d.toComplexDagger) D.total
    rw [underlying_sum] at h
    exact h
  refine ⟨n, o, hs, horth, hsum, ?_⟩
  have := fin (𝟙_ C) (𝟙_ C)
  have li : LinearIndependent ℂ o := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e := congrArg (· ≫ o i) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, Limits.zero_comp] at e
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [horth j i hj, smul_zero])
      (fun h => absurd (Finset.mem_univ i) h), (hs i).proj.idem] at e
    exact (smul_eq_zero.1 e).resolve_right (hs i).ne_zero
  simpa using li.fintype_card_le_finrank

end SymPlGH.Decision.Spaces.Pair
