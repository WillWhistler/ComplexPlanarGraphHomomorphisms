module

public import SymPlGH.Paper.OddMomentSquaresGeneral
public import SymPlGH.Decision.Spaces.Pair.CompressLetters
public import SymPlGH.Decision.Spaces.Pair.CornerPair
public import SymPlGH.Decision.Spaces.Pair.CornerSums
public import SymPlGH.Decision.Spaces.Pair.RangeFrobenius
public import SymPlGH.Decision.Spaces.Pair.FrobeniusDual
public import SymPlGH.Decision.Compile.Bal.Univ.KarLetters

/-!
# Lemma 43.6 on each central component of the scalars

The scalars of the family may have several minimal projections, and the scalars that commute with every wire on both
sides (the central scalars) may be more than the numbers. The family is then the orthogonal sum of its corners at
the central unit components `c` (`CentralUnit`), the minimal central projections of the scalars: a wire `X` has the
part `c X = X c`, and the products of parts at two different components vanish. In the corner of `c` the central
scalars are the numbers (`CentralUnit.corner_scalar`), while the scalars of the corner may still have several
minimal projections, joined by the wires between them.

The data of the family pass to the corner: faithful positive functionals, finite dimension, orthogonal sums
(`corner_has_orth_sums`), ranges of projections (`corner_ranges`), duals (`corner_pair`), the generating wires and
their self-dualities cut by `c` (`cmpPair`), the passages of the wires `Z` cut by `c` (`cmpLetters`), the
isometries `P P → Z_P P` (`cornerPairData`) and the sizes. So Lemma 43.6 holds on every central component
(`lemma_43_6`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.OddMoment

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Sharp SymPlGH.Decision.Spaces.Fibres SymPlGH.IdempotentCompletion

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {c : 𝟙_ C ⟶ 𝟙_ C} [Fact (UnitProj d c)]

/-- **The corner has the ranges of its projections**: the range of a projection of a corner object is absorbed by
the unit projection on both sides. -/
theorem corner_ranges : HasProjectionRanges (Corner.dagger (d := d) (o := c)).toComplexDagger := by
  intro X q idem sa
  have hidem : q.hom.hom.f ≫ q.hom.hom.f = q.hom.hom.f := congrArg (fun k : X ⟶ X => k.hom.hom.f) idem
  have hsa : d.adjoint q.hom.hom.f = q.hom.hom.f := congrArg (fun k : X ⟶ X => k.hom.hom.f) sa
  have hpq : X.obj.obj.p ≫ q.hom.hom.f = q.hom.hom.f := Karoubi.p_comp q.hom.hom
  have hqp : q.hom.hom.f ≫ X.obj.obj.p = q.hom.hom.f := Karoubi.comp_p q.hom.hom
  let B0 : TargetRanges d := ⟨⟨X.obj.obj.X, q.hom.hom.f, hidem⟩, hsa⟩
  have hB : Absorbs d c B0 := by
    refine ⟨?_, ?_⟩
    · change (c ⊗ₘ q.hom.hom.f) ≫ (λ_ X.obj.obj.X).hom = (λ_ X.obj.obj.X).hom ≫ q.hom.hom.f
      calc (c ⊗ₘ q.hom.hom.f) ≫ (λ_ X.obj.obj.X).hom
          = (c ⊗ₘ X.obj.obj.p) ≫ (𝟙 _ ⊗ₘ q.hom.hom.f) ≫ (λ_ X.obj.obj.X).hom := by
            rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hpq]
        _ = (λ_ X.obj.obj.X).hom ≫ q.hom.hom.f := by
            rw [id_tensorHom, leftUnitor_naturality, ← Category.assoc, X.property.1, Category.assoc, hpq]
    · change (q.hom.hom.f ⊗ₘ c) ≫ (ρ_ X.obj.obj.X).hom = (ρ_ X.obj.obj.X).hom ≫ q.hom.hom.f
      calc (q.hom.hom.f ⊗ₘ c) ≫ (ρ_ X.obj.obj.X).hom
          = (X.obj.obj.p ⊗ₘ c) ≫ (q.hom.hom.f ⊗ₘ 𝟙 _) ≫ (ρ_ X.obj.obj.X).hom := by
            rw [← Category.assoc, tensorHom_comp_tensorHom, Category.comp_id, hpq]
        _ = (ρ_ X.obj.obj.X).hom ≫ q.hom.hom.f := by
            rw [tensorHom_id, rightUnitor_naturality, ← Category.assoc, X.property.2, Category.assoc, hpq]
  let B : Corner d c := ⟨B0, hB⟩
  refine ⟨B, ObjectProperty.homMk (ObjectProperty.homMk ⟨q.hom.hom.f, ?_⟩),
    ObjectProperty.homMk (ObjectProperty.homMk ⟨q.hom.hom.f, ?_⟩), ?_, ?_⟩
  · change q.hom.hom.f ≫ q.hom.hom.f ≫ X.obj.obj.p = q.hom.hom.f
    rw [hqp, hidem]
  · change X.obj.obj.p ≫ q.hom.hom.f ≫ q.hom.hom.f = q.hom.hom.f
    rw [hidem, hpq]
  · exact Corner.hom_ext' hidem
  · exact Corner.hom_ext' hidem

/-- The self-adjoint ranges have the ranges of their projections. -/
theorem targetRanges_hasProjectionRanges :
    HasProjectionRanges (DaggerKaroubi.monoidalDagger d).toComplexDagger := by
  intro X q idem sa
  have hidem : q.hom.f ≫ q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) idem
  have hsa : d.adjoint q.hom.f = q.hom.f := congrArg (fun k : X ⟶ X => k.hom.f) sa
  let B : TargetRanges d := ⟨⟨X.obj.X, q.hom.f, hidem⟩, hsa⟩
  refine ⟨B, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ObjectProperty.homMk ⟨q.hom.f, ?_⟩, ?_, ?_⟩
  · change q.hom.f ≫ q.hom.f ≫ X.obj.p = q.hom.f
    rw [Karoubi.comp_p, hidem]
  · change X.obj.p ≫ q.hom.f ≫ q.hom.f = q.hom.f
    rw [hidem, Karoubi.p_comp]
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)
  · exact ObjectProperty.hom_ext _ (Karoubi.hom_ext _ _ hidem)

/-- **Every wire of the corner has a dual**, when every wire of the family has one: the dual of the underlying wire,
restricted to the range and cut by the unit projection. -/
theorem corner_pair (rows : ∀ A : C, d.toComplexDagger.RowState A) (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    (hpair : ∀ X : C, Nonempty (ConjugatePair d X)) (X : Corner d c) :
    Nonempty (ConjugatePair (Corner.dagger (d := d) (o := c)) X) := by
  have finR : ∀ A B : TargetRanges d, FiniteDimensional ℂ (A ⟶ B) := range_finiteDimensional _ fin
  have rowsR : ∀ A : TargetRanges d, (DaggerKaroubi.monoidalDagger d).toComplexDagger.RowState A :=
    fun A => rangeRowState A (rows A.obj.X)
  -- the range `X.obj` in the range of the identity of its underlying wire
  let j : X.obj ⟶ incl d X.obj.obj.X := ObjectProperty.homMk ⟨X.obj.obj.p, by
    change X.obj.obj.p ≫ X.obj.obj.p ≫ 𝟙 _ = X.obj.obj.p
    rw [Category.comp_id, X.obj.obj.idem]⟩
  have hj : j ≫ (DaggerKaroubi.monoidalDagger d).adjoint j = 𝟙 _ := by
    apply DaggerKaroubi.underlying_injective
    change X.obj.obj.p ≫ d.adjoint X.obj.obj.p = X.obj.obj.p
    rw [show d.adjoint X.obj.obj.p = X.obj.obj.p from X.obj.property, X.obj.obj.idem]
  obtain ⟨Q⟩ := exists_pair_of_isometry rowsR targetRanges_hasProjectionRanges
    (inclPair (hpair X.obj.obj.X).some) j hj
  -- the corner object in its compression
  let u : X ⟶ cmp c X.obj := ObjectProperty.homMk ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι c X.obj))
  have hu : u ≫ (Corner.dagger (d := d) (o := c)).adjoint u = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (DaggerKaroubi.monoidalDagger d).adjoint (cmpι c X.obj) ≫
      (DaggerKaroubi.monoidalDagger d).adjoint ((DaggerKaroubi.monoidalDagger d).adjoint (cmpι c X.obj)) = 𝟙 _
    rw [(DaggerKaroubi.monoidalDagger d).adjoint_adjoint, cmpι_proj, cproj, lact_corner, ract_corner,
      Category.comp_id]
  have : ∀ A B : Corner d c, FiniteDimensional ℂ (A ⟶ B) := Corner.finiteDimensional fin
  exact exists_pair_of_isometry (Corner.rowState rows) corner_ranges (cmpPair c Q) u hu

/-- The unit of the corner of a nonzero unit projection is nonzero. -/
theorem corner_unit_ne (hc : c ≠ 0) : 𝟙 (𝟙_ (Corner d c)) ≠ 0 := fun h =>
  hc (congrArg (fun f : 𝟙_ (Corner d c) ⟶ 𝟙_ (Corner d c) => f.hom.hom.f) h)

/-- The size of a corner object: the size of its underlying wire. -/
def cornerSize (sz : C → ℕ) (X : Corner d c) : ℕ := sz X.obj.obj.X

theorem cornerSize_tensor (sz : C → ℕ) (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y) (X Y : Corner d c) :
    cornerSize sz (X ⊗ Y) ≤ cornerSize sz X * cornerSize sz Y :=
  hszt X.obj.obj.X Y.obj.obj.X

theorem finrank_corner_le (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B)) (sz : C → ℕ)
    (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) (X : Corner d c) :
    Module.finrank ℂ (𝟙_ (Corner d c) ⟶ X) ≤ cornerSize sz X := by
  have := fin (𝟙_ C) X.obj.obj.X
  exact (LinearMap.finrank_le_finrank_of_injective (f := Corner.underlyingLinear (𝟙_ (Corner d c)) X)
    Corner.underlying_injective).trans (hhom _)

/-- **Lemma 43.6, squares reduce**, for a family of maps between strings closed under composition, juxtaposition,
adjoints, linear combinations and the ranges of its projections (`rows`, `fin`, `ranges`, `sums`), whose scalars
may have several minimal projections, on each central unit component `c` of its scalars (`hc`). Let the family be
generated, as to its wires, by finitely many wires `P` (`Pc`, `hgen`), each dual to itself by cups of the family
that satisfy the two zigzag identities (`selfDual`), any two of which can be reordered by a unitary map. For each
`P` let there be a wire `Z_P` (`Zl (lt P)`) that every wire passes by unitary maps with which all maps of the family
commute, two of the wires `Z` passing each other twice trivially (`Z`), and an isometry `P P → Z_P P` (`hPD`); the
wires have sizes bounding their vectors (`sz`, the dimension). Cut by `c`, let `Y` be the sum of the wires `Z_P` and
their duals, with balanced cups (`S`). Then the three clauses (a) to (c) of the print hold in the corner of `c`, the
exchangeable wire being read on each minimal projection of the scalars of the corner. -/
theorem lemma_43_6 (rows : ∀ A : C, d.toComplexDagger.RowState A) (fin : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B))
    (ranges : HasProjectionRanges d.toComplexDagger) (sums : HasOrthSums d) (hc : CentralUnit d c)
    {Γ : Type} [Fintype Γ] [LinearOrder Γ] (Pc : Γ → C) (selfDual : ∀ p, ExactPairing (Pc p) (Pc p))
    (hgen : GeneratedByWires d Pc) {Λ : Type} {Zl : Λ → C} (Z : CentralLetters Zl d) (lt : Γ → Λ)
    (hPD : PairData d Pc (fun p => Zl (lt p))) (sz : C → ℕ) (hszt : ∀ X Y : C, sz (X ⊗ Y) ≤ sz X * sz Y)
    (hhom : ∀ X : C, Module.finrank ℂ (𝟙_ C ⟶ X) ≤ sz X) :
    ∃ S : StandardPairs (Corner.dagger (d := d) (o := c)),
      SquaresReducePrinted
        (genSetup (Corner.rowState rows) (Corner.finiteDimensional fin) (corner_unit_ne hc.ne_zero)
          (fun f hf => hc.corner_scalar f hf)
          (centralWithDuals (cmpLetters c (rangeLetters d Z)) S)
          (withDualsDuals (cmpLetters c (rangeLetters d Z)) S))
        (Sum.map lt lt) (corner_has_orth_sums sums) (fun p => cmp c (incl d (Pc p))) Sum.inl := by
  have : ∀ A B : C, FiniteDimensional ℂ (A ⟶ B) := fin
  have hpair := exists_pair_of_generated rows ranges sums Pc selfDual hgen
  exact squares_reduce_of_duals (Corner.rowState rows) (Corner.finiteDimensional fin) corner_ranges
    (corner_has_orth_sums sums) (corner_unit_ne hc.ne_zero) (fun f hf => hc.corner_scalar f hf)
    (corner_pair rows fin hpair) (fun p => cmp c (incl d (Pc p)))
    (fun p => (cmpPair c (inclPair (letI := selfDual p;
      ConjugatePair.ofExactPairing (d := d) (X := Pc p) (Pc p)))).exactPairing)
    (cmpLetters c (rangeLetters d Z)) lt
    (cornerPairData (lift_pair_data hPD) (fun p => hc.lact_eq_ract _) (fun z => hc.lact_eq_ract _))
    (cornerSize sz) (cornerSize_tensor sz hszt) (finrank_corner_le fin sz hhom)

end SymPlGH.Paper.OddMoment
