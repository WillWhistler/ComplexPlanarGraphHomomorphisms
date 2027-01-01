module

public import SymPlGH.Decision.Spaces.Pair.StrandRange

@[expose] public section

attribute [local simp] Function.swap

/-!
# Graded strands

See Section 43: the map `J = 1_K ⊗ √s (P_zero ⊗ 1)(1 ⊗ μ^*)` is isometric by the graded coisometry law in
the physical grade coordinates (Section 17).

A graded strand (`GradedStrand`) is a special dagger Frobenius algebra `A` with orthogonal self-adjoint grade
projections `Π_a` resolving the identity, indexed by a finite abelian group, such that `√s m (Π_c ⊗ Π_e) m^*`
is `Π_(c+e)` (the graded coisometry law), the unit lies in grade zero, and the coproduct of grades `a, b`
lands in grade `a + b` (the fusion law). An opened strand on a unit component gives one with its position
group (`GradedStrand.ofStrandComponent`). The pair data of the compressed strand at a simple-unit corner
(`graded_detectorPairData`), the inclusion of a detector range on its grade-zero pairs
(`exists_gradedRangeι`) and the transpose rule `Π_a^t = Π_(-a)` under `m^* e` (`graded_cup_transpose`) hold
for every graded strand.
-/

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

variable (d : MonoidalDagger C) in
/-- **A graded strand** (Sections 43 and 17): a special dagger Frobenius algebra with
orthogonal self-adjoint grade projections in a finite abelian group, the graded coisometry law, the unit in
grade zero and the fusion law. -/
structure GradedStrand where
  A : FrobeniusAlgebra d
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  [grp : AddCommGroup ι]
  proj : ι → (A.obj ⟶ A.obj)
  adj : ∀ a, d.adjoint (proj a) = proj a
  mul : ∀ a b, proj a ≫ proj b = if a = b then proj a else 0
  sum : ∑ a, proj a = 𝟙 A.obj
  coiso : ∀ c e, d.adjoint A.mul ≫ (proj c ⊗ₘ proj e) ≫ A.mul =
    ((Fintype.card ι : ℂ))⁻¹ • proj (c + e)
  unit_zero : A.unit ≫ proj 0 = A.unit
  fusion : ∀ a b, proj (a + b) ≫ d.adjoint A.mul ≫ (proj a ⊗ₘ proj b) = d.adjoint A.mul ≫ (proj a ⊗ₘ proj b)

namespace GradedStrand

attribute [instance] GradedStrand.fin GradedStrand.dec GradedStrand.grp

variable {d : MonoidalDagger C}

/-- **The graded strand of an opened strand on a unit component**, with its position group. -/
def ofStrandComponent {Rd : PositiveRead d} (K : StrandComponent Rd) : GradedStrand d :=
  letI : AddCommGroup K.ι := K.positionGroup
  { A := K.A
    ι := K.ι
    grp := K.positionGroup
    proj := K.proj
    adj := K.adj
    mul := K.mul
    sum := K.sum
    coiso := fun c e => by
      rw [show (Fintype.card K.ι : ℂ) = K.s by exact_mod_cast K.card_eq_s]
      exact K.coiso_of_split K.positionGroup_spec.2.2 c e
    unit_zero := by rw [K.positionGroup_spec.1]; exact K.unit_vac
    fusion := fun a b => K.positionGroup_spec.2.1 a b }

variable (K : GradedStrand d)

/-- Every grade projection is idempotent. -/
theorem idem (a : K.ι) : K.proj a ≫ K.proj a = K.proj a := (K.mul a a).trans (ite_eq_left rfl)

/-- Distinct grade projections are orthogonal. -/
theorem orth (a b : K.ι) (h : a ≠ b) : K.proj a ≫ K.proj b = 0 :=
  (K.mul a b).trans (ite_eq_right_iff.2 fun e => absurd e h)

/-- The cup cut by grade projections whose grades do not sum to zero vanishes. -/
theorem cup_tensorProj_eq_zero {a c : K.ι} (h : a + c ≠ 0) :
    (K.A.unit ≫ d.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj c) = 0 := by
  rw [Category.assoc, ← K.fusion, ← K.unit_zero, Category.assoc, ← Category.assoc (K.proj 0), K.mul]
  simp [Ne.symm h]

/-- **The transpose of a grade under the Frobenius cup** (Section 43). -/
theorem cup_transpose (a : K.ι) :
    (K.A.unit ≫ d.adjoint K.A.mul) ≫ K.proj a ▷ K.A.obj =
      (K.A.unit ≫ d.adjoint K.A.mul) ≫ K.A.obj ◁ K.proj (-a) := by
  classical
  have h1 : (K.A.unit ≫ d.adjoint K.A.mul) ≫ K.proj a ▷ K.A.obj =
      (K.A.unit ≫ d.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj (-a)) := by
    rw [← tensorHom_id, ← K.sum, tensor_sum, Preadditive.comp_sum, Finset.sum_eq_single (-a)]
    · intro c _ hc
      exact K.cup_tensorProj_eq_zero (fun h => hc (eq_neg_of_add_eq_zero_right h))
    · simp
  have h2 : (K.A.unit ≫ d.adjoint K.A.mul) ≫ K.A.obj ◁ K.proj (-a) =
      (K.A.unit ≫ d.adjoint K.A.mul) ≫ (K.proj a ⊗ₘ K.proj (-a)) := by
    rw [← id_tensorHom, ← K.sum, sum_tensor, Preadditive.comp_sum, Finset.sum_eq_single a]
    · intro b _ hb
      exact K.cup_tensorProj_eq_zero (fun h => hb (by rw [← sub_eq_zero, ← h]; abel))
    · simp
  rw [h1, h2]

end GradedStrand

variable {d : MonoidalDagger C} {Ξ : Type} {Xs : Ξ → DetectorPassage d} {gens : Set (NaturalCat Xs)}
variable (R : DetectorRanges Xs gens)
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)}
  [Fact (UnitProj (tcDagger Xs gens) o)]

/-- **The pair data of a graded strand at a simple-unit corner of `Tc`** (Lemma 43.6). -/
theorem graded_detectorPairData (K : GradedStrand d)
    (hm : ∀ x, (Xs x).Natural K.A.mul) (hu : ∀ x, (Xs x).Natural K.A.unit)
    (hp : ∀ a x, (Xs x).Natural (K.proj a)) (h : tcObj Xs gens ⟨K.A.obj⟩) (x₀ : Ξ)
    (ι : R.letter x₀ ⟶ incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj ⊗
      incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj)
    (iso : ι ≫ (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint ι = 𝟙 _)
    (range : (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint ι ≫ ι =
      gradeZeroPairs (inclGrades (strandTc K.A hm hu h) fun a => strandEnd K.A hm hu h (K.proj a) (hp a)))
    (hA : lact (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj) =
      ract (unitK (tcDagger Xs gens) o) (incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj)) :
    PairData (Ltr := Unit) (Corner.dagger (d := tcDagger Xs gens) (o := o))
      (fun _ => cmp o (incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj))
      (fun _ => cmp o (R.letter x₀)) := by
  refine gradedCornerPairData (strandTc K.A hm hu h) (fun a => strandEnd K.A hm hu h (K.proj a) (hp a))
    (fun a => tc_hom_ext (K.idem a)) (fun a => tc_hom_ext (K.adj a))
    (fun a b hab => tc_hom_ext ((K.orth a b hab).trans rfl)) ?_ (fun c e => ?_) ι iso range
    (R.tcRangeCentralLetters.hb x₀ _)
    ⟨R.tcRangeCentralLetters.unitary' x₀ _, R.tcRangeCentralLetters.unitary x₀ _⟩ hA
    (letter_central R.tcRangeCentralLetters x₀)
  · apply tc_hom_ext
    change tcUnderlying _ _ (∑ a, strandEnd K.A hm hu h (K.proj a) (hp a)) = 𝟙 K.A.obj
    rw [map_sum]
    exact K.sum
  · apply tc_hom_ext
    change d.adjoint K.A.mul ≫ (K.proj c ⊗ₘ K.proj e) ≫ K.A.mul =
      tcUnderlying _ _ (((Fintype.card K.ι : ℂ))⁻¹ • strandEnd K.A hm hu h (K.proj (c + e)) (hp (c + e)))
    rw [K.coiso c e]
    rfl

/-- **The detector range on the grade-zero pairs of a graded strand** (Section 43, the isometry of Lemma 43.6). -/
theorem exists_gradedRangeι (K : GradedStrand d) (hm : ∀ x, (Xs x).Natural K.A.mul)
    (hu : ∀ x, (Xs x).Natural K.A.unit)
    (hp : ∀ a x, (Xs x).Natural (K.proj a)) (h : tcObj Xs gens ⟨K.A.obj⟩) (x₀ : Ξ)
    (e : (Xs x₀).obj ⟶ K.A.obj ⊗ K.A.obj) (he : ∀ x, (Xs x).Natural e)
    (hiso : e ≫ d.adjoint e = 𝟙 _)
    (hproj : d.adjoint e ≫ R.proj x₀ ≫ e = gradeZeroPairs K.proj) :
    ∃ ι : R.letter x₀ ⟶ incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj ⊗
        incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj,
      ι ≫ (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint ι = 𝟙 _ ∧
      (DaggerKaroubi.monoidalDagger (tcDagger Xs gens)).adjoint ι ≫ ι =
        gradeZeroPairs (inclGrades (strandTc K.A hm hu h)
          fun a => strandEnd K.A hm hu h (K.proj a) (hp a)) := by
  let E : R.tcObjOf x₀ ⟶ (strandTc K.A hm hu h).obj ⊗ (strandTc K.A hm hu h).obj :=
    ObjectProperty.homMk ⟨e, he⟩
  let ι : R.letter x₀ ⟶ incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj ⊗
      incl (tcDagger Xs gens) (strandTc K.A hm hu h).obj :=
    ObjectProperty.homMk ⟨R.tcProj x₀ ≫ E, by
      change R.tcProj x₀ ≫ (R.tcProj x₀ ≫ E) ≫ (𝟙 _ ⊗ₘ 𝟙 _) = R.tcProj x₀ ≫ E
      rw [id_tensorHom_id, Category.comp_id, ← Category.assoc, R.tcProj_idem]⟩
  have hsum : tcRangeUnderlying _ _ (gradeZeroPairs (inclGrades (strandTc K.A hm hu h)
      fun a => strandEnd K.A hm hu h (K.proj a) (hp a))) = gradeZeroPairs K.proj := by
    unfold gradeZeroPairs
    rw [map_sum]
    rfl
  refine ⟨ι, ?_, ?_⟩
  · apply tcRange_hom_ext
    change (R.proj x₀ ≫ e) ≫ d.adjoint (R.proj x₀ ≫ e) = R.proj x₀
    rw [d.adjoint_comp, R.sa, Category.assoc, ← Category.assoc e, hiso, Category.id_comp, R.idem]
  · apply tcRange_hom_ext
    refine Eq.trans ?_ hsum.symm
    change d.adjoint (R.proj x₀ ≫ e) ≫ R.proj x₀ ≫ e = gradeZeroPairs K.proj
    rw [d.adjoint_comp, R.sa, Category.assoc, ← Category.assoc (R.proj x₀) (R.proj x₀), R.idem, hproj]

end SymPlGH.Decision.Spaces.Pair
