module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.LiftPair
public import SymPlGH.Evaluation.Odd.Chains.PositionCommute
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WireMates

/-!
# The detector data of the odd branch on the total-zero lifts (Section 44)

See Section 44. The detector data of the sorted branch with an odd tag
(`OddDetectorData`) from the total-zero lifts of the chains: the detectors are the lift ranges with their
own passages, the chains the probes of their sides, the inclusions of the ranges into `P P`
(`liftι`), the pair data (`liftChainPairData`), and the old positions `z_c = z^L_l z^R_r` (`liftPosition`),
natural for every detector (`liftPosition_natural`) with every chain diagonal at them (`liftChain_diag`, by
Section 15) (`liftDetectorData`); and the conjugates of its detector ranges (`liftCentralDuals`) and the orthogonal
sums of its ambient (`liftAmbient_sums`), the remaining detector inputs of `oddShape_exists`.

The inputs, each named after its place in the text:
* `law`: the anchor rule of Lemma 15.16 for the passage of each lift;
* `symm`: the symmetry of the crossings of the lifts (Section 44);
* `hut`, `hru`, `fix`: the realized units pass the chains literally, the units are isometries up to an
  invertible scalar, and the projections of the lifts fix the tensors of units (Section 44);
* `hn`: the lifts lie on the square `P P` of their chain (Section 44);
* `gram`: the identity of Lemma 15.16(b) at the full chain (Section 44);
* `mate`: each lift projection is its own mate under the Frobenius cup (for the conjugates);
* the realizations of the probes with the projection rule of the full probe at the realization
  (Section 44): the chain bridge `B`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces.Pair (lact ract)

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

variable {D : ChainData d act} {Pk : Type} {S : Pk → D.ProbeSide} [D.FamilyLaws S] (B : FamBridge D S)
  (ru : ∀ b, (S b).probe.obj ⟶ 𝟙_ C) {Ξ : Type} [Fintype Ξ] [LinearOrder Ξ] {side : Ξ → Pk}
  (X : ∀ x, TotalZeroLift (S (side x)))
  (hru : ∀ b, (S b).probe.unit ≫ ru b = 𝟙 _)
  (fix : ∀ x, (S (side x)).unitPow (X x).n ≫ (X x).proj = (S (side x)).unitPow (X x).n)
  (hut : ∀ a b, (D.probeWordPassage (S a) (B.real b).word).Transparent
    ((S b).probe.unit ≫ (B.real b).incl))
  (law : ∀ x, AnchorLaw (X x).wordPassage) (symm : LiftSymm B.real X) (hn : ∀ x, (X x).n = 2)

section Central

variable (real : ∀ b, ProbeRealization D (S b))
  (hut' : ∀ a b, (D.probeWordPassage (S a) (real b).word).Transparent
    ((S b).probe.unit ≫ (real b).incl))

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A scalar passing the unit passage of an object commutes with it. -/
theorem unitCommutes_of_unitPass {Y : C} {z : 𝟙_ C ⟶ 𝟙_ C}
    (e : Y ◁ z ≫ (ρ_ Y).hom ≫ (λ_ Y).inv = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ z ▷ Y) : UnitCommutes z Y := by
  unfold UnitCommutes
  have e' := congrArg (fun g => (ρ_ Y).inv ≫ g ≫ (λ_ Y).hom) e
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc] at e'
  exact e'.symm

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- A scalar commuting with an object passes its unit passage. -/
theorem unitPass_of_unitCommutes {Y : C} {z : 𝟙_ C ⟶ 𝟙_ C} (h : UnitCommutes z Y) :
    Y ◁ z ≫ (ρ_ Y).hom ≫ (λ_ Y).inv = (ρ_ Y).hom ≫ (λ_ Y).inv ≫ z ▷ Y := by
  unfold UnitCommutes at h
  have e := congrArg (fun g => (ρ_ Y).hom ≫ g ≫ (λ_ Y).inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at e
  exact e.symm

/-- **The naturality equation for a scalar** (Section 44): an endomorphism of the unit is natural for the detector of
a lift exactly when it commutes with the range of the lift. -/
theorem natural_unit_iff (y : Ξ) (z : 𝟙_ C ⟶ 𝟙_ C) :
    (wdet real ru X hru fix hut' law y).Natural
        (InducedCategory.homMk z : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X))) ↔
      UnitCommutes z (X y).range := by
  unfold SymPlGH.Decision.Spaces.Pair.DetectorPassage.Natural
  rw [(wdet real ru X hru fix hut' law y).unit]
  constructor
  · intro h
    have e := congrArg InducedCategory.Hom.hom h
    simp only [InducedCategory.comp_hom, AWords.whiskerLeft_hom, AWords.whiskerRight_hom,
      AWords.rightUnitor_hom_hom, AWords.leftUnitor_inv_hom, Category.assoc] at e
    exact unitCommutes_of_unitPass e
  · intro h
    apply InducedCategory.hom_ext
    simp only [InducedCategory.comp_hom, AWords.whiskerLeft_hom, AWords.whiskerRight_hom,
      AWords.rightUnitor_hom_hom, AWords.leftUnitor_inv_hom, Category.assoc]
    exact unitPass_of_unitCommutes h

end Central

/-! ### The old positions -/

/-- **The old positions** `z_c = z^L_l z^R_r` (Section 15) as endomorphisms of the unit of the ambient of words. -/
def liftPosition (c : Fin D.hL × Fin D.hR) : 𝟙_ (AAmbient (lobj X)) ⟶ 𝟙_ (AAmbient (lobj X)) :=
  (Mat_.embedding (AWords (lobj X))).map
    (InducedCategory.homMk (D.zL c.1 ≫ D.zR c.2) : 𝟙_ (AWords (lobj X)) ⟶ 𝟙_ (AWords (lobj X)))

/-- **The old positions are natural for every lift detector** (Sections 44 and 15): they commute with the range of
every lift. -/
theorem liftPosition_natural (c : Fin D.hL × Fin D.hR) (y : Ξ) :
    (liftXs B.real ru X hru fix hut law y).Natural (liftPosition X c) :=
  aAmbient_natural _ _ ((natural_unit_iff (ru := ru) (X := X) (hru := hru) (fix := fix) (law := law)
    (real := B.real) (hut' := hut) y (D.zL c.1 ≫ D.zR c.2)).2 (lift_position_unitCommutes (X y) c.1 c.2))

/-- **Every chain is diagonal at the old positions** (Sections 44 and 15): the products of positions commute
with the probes, so they act equally on both sides of every chain of the ambient. -/
theorem liftChain_diag (p : Ξ) (c : Fin D.hL × Fin D.hR) :
    lact (liftPosition X c) (liftChain X p).obj = ract (liftPosition X c) (liftChain X p).obj :=
  amb_lact_eq_ract _ _ (unitCommutes_of_span (side p) (Submodule.subset_span ⟨c, rfl⟩))

/-- **The detector data of the odd branch on the total-zero lifts** (Section 44), at the old positions. -/
def liftDetectorData (gram : Gram X hn) : OddDetectorData (aAmbientDagger d (lobj X)) :=
  liftOddDetectorData B.real ru X hru fix hut law symm (liftι B.real ru X hru fix hut law symm hn)
    (liftι_iso B.real ru X hru fix hut law symm hn) (liftChainPairData B ru X hru fix hut law symm hn gram)
    (liftPosition X) (liftPosition_natural B ru X hru fix hut law) (liftChain_diag X)

end SymPlGH.Evaluation.Odd.Detectors.Alpha
