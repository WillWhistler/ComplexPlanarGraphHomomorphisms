module

public import SymPlGH.Evaluation.Odd.Detectors.Alpha.Family

/-!
# The maps of words natural for a family of detectors (Lemma 15.16 and Sections 15 and 44)

Lemma 15.16 (an actual map carrying a transparent anchor to a transparent anchor with a left
inverse is natural for every detector; the anchors of the products and units), Section 15 (every
structural map lifts naturally), Section 44 (the natural arrows are closed under composition,
products, adjoints and linear combinations).

For a family of detectors on a realized alphabet, a map `g` of the readings of two words is **natural** when the
arrow `g` of the words satisfies the naturality equation for every detector of the family
(`DetectorFamily.WordNat`). Natural maps

* are closed under composites, adjoints, tensors, sums and multiples, and contain the identities
  (`WordNat.comp`, `WordNat.adjoint`, `WordNat.tensor`, `WordNat.add`, `WordNat.smul`, `WordNat.id`);
* contain every map with an actual realization carrying the product state to a nonzero multiple of the product state
  (`wordNat_of_state_smul`, Lemma 15.16 with the anchor of Lemma 15.16 and the left inverse `c⁻¹ ρ`);

so a point built from units, products, projections fixing the units, and their adjoints is natural, and so is its
pull-back along a natural inclusion (`WordNat.pull_point`), and the conjugate of a natural endomorphism by a natural
inclusion (`WordNat.conj`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors.Alpha

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Decision.Spaces.Pair

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C} {act : ActualClass d}

namespace DetectorFamily

variable {D : ChainData d act} {L : Type} {A : Realized D L} (F : DetectorFamily A)

/-- **A map of the readings of two words natural for every detector of the family** (Section 44). -/
def WordNat {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V) : Prop :=
  ∀ y : F.Ξ, (aWordDetector (w := FreeMonoidalCategory.of (F.letter y)) (F.letters y)).Natural
    (InducedCategory.homMk g : (show AWords A.obj from U) ⟶ V)

variable {F}

namespace WordNat

/-- Identities of realized words are natural for the detector family. -/
theorem id (U : FreeMonoidalCategory L) : F.WordNat (𝟙 (aread A.obj U)) :=
  fun _ => DetectorPassage.natural_id _

/-- Maps of words natural for the detector family are closed under composition. -/
theorem comp {U V W : FreeMonoidalCategory L} {f : aread A.obj U ⟶ aread A.obj V}
    {g : aread A.obj V ⟶ aread A.obj W} (hf : F.WordNat f) (hg : F.WordNat g) : F.WordNat (f ≫ g) :=
  fun y => DetectorPassage.natural_comp (hf y) (hg y)

/-- Maps of words natural for the detector family are closed under adjoints. -/
theorem adjoint {U V : FreeMonoidalCategory L} {f : aread A.obj U ⟶ aread A.obj V} (hf : F.WordNat f) :
    F.WordNat (d.adjoint f) :=
  fun y => DetectorPassage.natural_adjoint (hf y)

/-- Maps of words natural for the detector family are closed under tensor products. -/
theorem tensor {U V U' V' : FreeMonoidalCategory L} {f : aread A.obj U ⟶ aread A.obj V}
    {g : aread A.obj U' ⟶ aread A.obj V'} (hf : F.WordNat f) (hg : F.WordNat g) :
    F.WordNat (U := .tensor U U') (V := .tensor V V') (f ⊗ₘ g) :=
  fun y => DetectorPassage.natural_tensorHom (hf y) (hg y)

/-- Maps of words natural for the detector family are closed under addition. -/
theorem add {U V : FreeMonoidalCategory L} {f g : aread A.obj U ⟶ aread A.obj V} (hf : F.WordNat f)
    (hg : F.WordNat g) : F.WordNat (f + g) :=
  fun y => DetectorPassage.natural_add (hf y) (hg y)

/-- Maps of words natural for the detector family are closed under scalar multiplication. -/
theorem smul {U V : FreeMonoidalCategory L} {f : aread A.obj U ⟶ aread A.obj V} (hf : F.WordNat f) (c : ℂ) :
    F.WordNat (c • f) :=
  fun y => DetectorPassage.natural_smul c (hf y)

/-- **The pull-back of a natural point along a natural inclusion is natural.** -/
theorem pull_point {U V : FreeMonoidalCategory L} {q : 𝟙_ C ⟶ aread A.obj V} {i : aread A.obj U ⟶ aread A.obj V}
    (hq : F.WordNat (U := .unit) q) (hi : F.WordNat i) : F.WordNat (U := .unit) (q ≫ d.adjoint i) :=
  comp hq (adjoint hi)

/-- **The conjugate of a natural endomorphism by a natural inclusion is natural.** -/
theorem conj {U V : FreeMonoidalCategory L} {s : aread A.obj V ⟶ aread A.obj V} {i : aread A.obj U ⟶ aread A.obj V}
    (hs : F.WordNat s) (hi : F.WordNat i) : F.WordNat (i ≫ s ≫ d.adjoint i) :=
  comp hi (comp hs (adjoint hi))

end WordNat

/-- **The anchor rule of Lemma 15.16, with the unit anchor**, in the form of `WordNat`. -/
theorem wordNat_of_state {U V : FreeMonoidalCategory L} (g : aread A.obj U ⟶ aread A.obj V)
    (hg : A.rstate U ≫ g = A.rstate V) (actual : A.realize g ∈ act.actual) : F.WordNat g :=
  fun y => F.wordNatural_of_state g hg actual y

end DetectorFamily

end SymPlGH.Evaluation.Odd.Detectors.Alpha
