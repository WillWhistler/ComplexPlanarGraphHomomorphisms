module

public import SymPlGH.Decision.Spaces.Pair.StrandDetectors
public import SymPlGH.Decision.Spaces.Pair.StrandBound
public import SymPlGH.Decision.Spaces.Pair.StrandPasses
public import SymPlGH.Decision.Spaces.Pair.GradedStrand

/-!
# The detector data of the ordinary branch from the passage of the strand

See Section 43. The inputs are a graded strand (`GradedStrand`: the opened
strand with its grades, e.g. from an opened strand on a unit component with its position group), and a
unitary passage of the strand through every object
(the opened self-exchange), natural for itself, for the product, unit and grades of the strand, such that
the grade-zero pairs commute with the cabled passage and have trivial double braiding
(`StrandDetectorData`). From these:

* the two detectors (the strand's passage and its cable on `A A`), the generators `{A}` and the detector
  ranges, with range `0` at the strand and the grade-zero pairs at the cable (`StrandDetectorData.R`);
* at every unit projection `o` of `Tc`, the pair data of the compressed strand with the compressed
  aggregate (`StrandDetectorData.pairData`): the isometry of the pair criterion holds with the identity as inclusion,
  and `o` passes the strand because the strand's passage is a detector;
* in every realization of the corner, the bound `p²` on the realized central letters from the bound `p`
  on the compressed strand (`StrandDetectorData.letter_card_le`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.Decision.Spaces.Words
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Symmetric

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

/-- A detector passage on a given object. -/
abbrev mkPassage {d : MonoidalDagger C} (A : C) (pass : ∀ T : C, A ⊗ T ⟶ T ⊗ A)
    (tensor : ∀ T T' : C, pass (T ⊗ T') =
      (α_ _ _ _).inv ≫ pass T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass T' ≫ (α_ _ _ _).inv)
    (unit : pass (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv)
    (unitary : ∀ T : C, d.adjoint (pass T) ≫ pass T = 𝟙 _)
    (unitary' : ∀ T : C, pass T ≫ d.adjoint (pass T) = 𝟙 _) : DetectorPassage d :=
  ⟨A, pass, tensor, unit, unitary, unitary'⟩

variable (d : MonoidalDagger C) in
/-- **The detector data of the ordinary branch** (Section 43): a graded strand, and the opened
self-exchange of the strand as a unitary passage through every
object, natural for itself and for the product, unit and grades of the strand, with the grade-zero pairs
commuting with the cabled passage and with trivial double braiding. -/
structure StrandDetectorData where
  K : GradedStrand d
  pass : ∀ T : C, K.A.obj ⊗ T ⟶ T ⊗ K.A.obj
  ptensor : ∀ T T' : C, pass (T ⊗ T') =
    (α_ _ _ _).inv ≫ pass T ▷ T' ≫ (α_ _ _ _).hom ≫ T ◁ pass T' ≫ (α_ _ _ _).inv
  punit : pass (𝟙_ C) = (ρ_ _).hom ≫ (λ_ _).inv
  punitary : ∀ T : C, d.adjoint (pass T) ≫ pass T = 𝟙 _
  punitary' : ∀ T : C, pass T ≫ d.adjoint (pass T) = 𝟙 _
  hself : ∀ T : C, (mkPassage K.A.obj pass ptensor punit punitary punitary').Natural (pass T)
  hm : (mkPassage K.A.obj pass ptensor punit punitary punitary').Natural K.A.mul
  hu : (mkPassage K.A.obj pass ptensor punit punitary punitary').Natural K.A.unit
  hp : ∀ a, (mkPassage K.A.obj pass ptensor punit punitary punitary').Natural (K.proj a)
  hpass : ∀ T : C, gradeZeroPairs K.proj ▷ T ≫
      ((mkPassage K.A.obj pass ptensor punit punitary punitary').cable
        (mkPassage K.A.obj pass ptensor punit punitary punitary')).pass T =
    ((mkPassage K.A.obj pass ptensor punit punitary punitary').cable
        (mkPassage K.A.obj pass ptensor punit punitary punitary')).pass T ≫ T ◁ gradeZeroPairs K.proj
  hsymm : (gradeZeroPairs K.proj ⊗ₘ gradeZeroPairs K.proj) ≫
      ((mkPassage K.A.obj pass ptensor punit punitary punitary').cable
        (mkPassage K.A.obj pass ptensor punit punitary punitary')).pass (K.A.obj ⊗ K.A.obj) ≫
      ((mkPassage K.A.obj pass ptensor punit punitary punitary').cable
        (mkPassage K.A.obj pass ptensor punit punitary punitary')).pass (K.A.obj ⊗ K.A.obj) =
    gradeZeroPairs K.proj ⊗ₘ gradeZeroPairs K.proj

namespace StrandDetectorData

variable {d : MonoidalDagger C} (D : StrandDetectorData d)

/-- The passage of the strand. -/
abbrev P : DetectorPassage d := mkPassage D.K.A.obj D.pass D.ptensor D.punit D.punitary D.punitary'

/-- The two detectors. -/
abbrev Xs : Bool → DetectorPassage d := strandXs D.P

/-- The generators: the strand. -/
def gens : Set (NaturalCat D.Xs) := {⟨D.K.A.obj⟩}

/-- The algebra of the strand is a generator. -/
theorem mem_gens : (⟨D.K.A.obj⟩ : NaturalCat D.Xs) ∈ D.gens := rfl

/-- The grade projections are idempotent. -/
theorem grades_idem (a : D.K.ι) : D.K.proj a ≫ D.K.proj a = D.K.proj a := D.K.idem a

/-- Different grade projections are orthogonal. -/
theorem grades_orth (a b : D.K.ι) (h : a ≠ b) : D.K.proj a ≫ D.K.proj b = 0 := D.K.orth a b h

/-- **The detector ranges** (Section 43). -/
def R : DetectorRanges D.Xs D.gens :=
  strandRanges D.P D.gens D.mem_gens D.hself (gradeZeroPairs D.K.proj)
    (gradeZero_natural D.K.proj D.P D.hp) (gradeZero_idem D.K.proj D.grades_idem D.grades_orth)
    (gradeZero_sa D.K.proj D.K.adj) D.hpass D.hsymm

/-- The product of the strand algebra is natural for every detector. -/
theorem hm' : ∀ x, (D.Xs x).Natural D.K.A.mul := strandXs_natural D.P D.hm
/-- The unit of the strand algebra is natural for every detector. -/
theorem hu' : ∀ x, (D.Xs x).Natural D.K.A.unit := strandXs_natural D.P D.hu
/-- Every grade projection of the strand algebra is natural for every detector. -/
theorem hp' : ∀ a x, (D.Xs x).Natural (D.K.proj a) := fun a => strandXs_natural D.P (D.hp a)
/-- The strand algebra object lies in the natural component. -/
theorem hT : tcObj D.Xs D.gens ⟨D.K.A.obj⟩ := TcProp.gen D.mem_gens

/-- The strand as a Frobenius algebra of `Tc`. -/
abbrev A : FrobeniusAlgebra (tcDagger D.Xs D.gens) := strandTc D.K.A D.hm' D.hu' D.hT

/-- The detector projection at `false` is zero. -/
theorem proj_false : D.R.proj false = 0 := rfl

/-- The isometry of the pair criterion with the identity as inclusion. -/
theorem exists_ι : ∃ ι : D.R.letter true ⟶ incl (tcDagger D.Xs D.gens) D.A.obj ⊗
      incl (tcDagger D.Xs D.gens) D.A.obj,
    ι ≫ (DaggerKaroubi.monoidalDagger (tcDagger D.Xs D.gens)).adjoint ι = 𝟙 _ ∧
    (DaggerKaroubi.monoidalDagger (tcDagger D.Xs D.gens)).adjoint ι ≫ ι =
      gradeZeroPairs (inclGrades D.A fun a => strandEnd D.K.A D.hm' D.hu' D.hT (D.K.proj a) (D.hp' a)) :=
  exists_gradedRangeι D.R D.K D.hm' D.hu' D.hp' D.hT true (𝟙 (D.K.A.obj ⊗ D.K.A.obj))
    (fun x => DetectorPassage.natural_id _)
    (by
      show 𝟙 (D.K.A.obj ⊗ D.K.A.obj) ≫ d.adjoint (𝟙 (D.K.A.obj ⊗ D.K.A.obj)) = 𝟙 _
      rw [d.adjoint_id, Category.id_comp])
    (by
      show d.adjoint (𝟙 (D.K.A.obj ⊗ D.K.A.obj)) ≫ gradeZeroPairs D.K.proj ≫ 𝟙 _ = _
      rw [d.adjoint_id, Category.id_comp, Category.comp_id])

variable {o : 𝟙_ (NaturalComponent D.Xs D.gens) ⟶ 𝟙_ (NaturalComponent D.Xs D.gens)}
  [Fact (UnitProj (tcDagger D.Xs D.gens) o)]

/-- `o` passes the strand: the strand's passage is a detector. -/
theorem lact_eq_ract :
    lact (unitK (tcDagger D.Xs D.gens) o) (incl (tcDagger D.Xs D.gens) D.A.obj) =
      ract (unitK (tcDagger D.Xs D.gens) o) (incl (tcDagger D.Xs D.gens) D.A.obj) :=
  strand_lact_eq_ract D.K.A D.hm' D.hu' D.hT o (detector_lact_eq_ract D.P (o.hom.property false))

/-- **The pair data of the compressed strand** (Section 43). -/
theorem pairData : PairData (Ltr := Unit) (Corner.dagger (d := tcDagger D.Xs D.gens) (o := o))
    (fun _ => cmp o (incl (tcDagger D.Xs D.gens) D.A.obj)) (fun _ => cmp o (D.R.letter true)) := by
  obtain ⟨ι, iso, range⟩ := D.exists_ι
  exact graded_detectorPairData D.R D.K D.hm' D.hu' D.hp' D.hT true ι iso range D.lact_eq_ract

/-- **The realized central letters are at most the square of the compressed strand** (Theorem 43.9). -/
theorem letter_card_le {K : Type} [Ring K] [Algebra ℂ K] [StarRing K]
    {F : SymPlGH.Evaluation.Odd.Chains.RefFrobenius K}
    (G : BimFunctor (Corner.dagger (d := tcDagger D.Xs D.gens) (o := o)) F) {p : ℕ}
    (hp : Fintype.card (G.obj (cmp o (incl (tcDagger D.Xs D.gens) D.A.obj))).bim.ι ≤ p) :
    ∀ x, Fintype.card (G.obj (cmp o (D.R.letter x))).bim.ι ≤ p * p
  | true => by
    obtain ⟨ι, iso, -⟩ := D.exists_ι
    exact strand_letter_card_le D.R G ι iso D.lact_eq_ract hp
  | false => by
    rw [zeroLetter_card D.R G D.proj_false]
    exact Nat.zero_le _

end StrandDetectorData

end SymPlGH.Decision.Spaces.Pair
