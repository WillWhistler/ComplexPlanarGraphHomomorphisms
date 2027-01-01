module

public import SymPlGH.Evaluation.Symmetric.RangeCurl
public import SymPlGH.Evaluation.Symmetric.CodePaletteInputs

/-!
# The dagger curl of the first opening

See Section 17. In the first
opening `K.Opened₁` the curl of an old range, with the transported cup and the adjoint cap of the
coend dagger, is the old curl (`openedCurl_source`). The sector images are transparent: their
double crossing with every range is the identity, since the passages are the braiding both ways
(`sector_monodromy`). If moreover their curls are trivial (`SectorCurl`), balance of the curl of
the ranges gives `θ(IA ⊗ X) = IA ◁ θ(X)` (`sector_curl_tensor`), and the curl of the first opening
is natural (`openedCurl_natural`): on `of A s x` both sides are `of A` of the two sides of
`s θ_Y = (IA ◁ θ_X) s`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Symmetric.CodeOpeningData

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.CompactOpening SymPlGH.ComplexDagger

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁} {Kin : Structural.CodeOpeningInput Φ.passage}
  (K : CodeOpeningData Φ Kin)

attribute [local instance] openedMonoidal monoidal_opened_preadditive monoidal_opened_linear openedBraided openedRightRigid

local notation "IC" => centralImage K.J
local notation "inc" => inclusion (centralImage K.J) K.fib

/-- The dagger curl of a range. -/
abbrev rangeCurl (X : Φ.Ranges) : X ⟶ X :=
  rightTensorCurl (η_ X Xᘁ) (Φ.rangeDagger.adjoint (η_ X Xᘁ)) (β_ X X).hom

/-- **The curl of every sector image is the identity.** -/
def SectorCurl : Prop := ∀ A : K.S, rangeCurl ((IC).obj A) = 𝟙 _

/-- **The sector images are transparent.** -/
theorem sector_monodromy (A : K.S) (X : Φ.Ranges) :
    (β_ ((IC).obj A) X).hom ≫ (β_ X ((IC).obj A)).hom = 𝟙 _ := by
  rw [← K.passage_forward, ← K.passage_reverse, Iso.hom_inv_id]

/-- **Behind a sector image of trivial curl, the curl is the curl of the second factor.** -/
theorem sector_curl_tensor (sectorCurl : K.SectorCurl) (A : K.S) (X : Φ.Ranges) :
    rangeCurl ((IC).obj A ⊗ X) = (IC).obj A ◁ rangeCurl X := by
  rw [rangeCurl, Φ.range_curl_balanced, K.sector_monodromy, Category.id_comp]
  change rangeCurl ((IC).obj A) ⊗ₘ rangeCurl X = _
  rw [sectorCurl A, id_tensorHom]

set_option maxHeartbeats 1400000 in
/-- **The curl of an old range in the first opening is the old curl.** -/
theorem openedCurl_source (X : Φ.Ranges) :
    rightTensorCurl (η_ ((inc).obj X) ((inc).obj X)ᘁ)
      (K.openedDagger.adjoint (η_ ((inc).obj X) ((inc).obj X)ᘁ))
      (β_ ((inc).obj X) ((inc).obj X)).hom = (inc).map (rangeCurl X) := by
  let _ := inclusionMonoidal K.J K.fib
  let cup := η_ X (Xᘁ)
  let u : 𝟙_ K.Opened₁ ⟶ (inc).obj X ⊗ ((inc).obj X)ᘁ := (inc).map cup
  let v : (inc).obj X ⊗ ((inc).obj X)ᘁ ⟶ 𝟙_ K.Opened₁ := (inc).map (Φ.rangeDagger.adjoint cup)
  have mapped := map_rightTensorCurl (inc) cup (Φ.rangeDagger.adjoint cup) (β_ X X).hom
  change _ = rightTensorCurl (𝟙 _ ≫ u ≫ 𝟙 _) (𝟙 _ ≫ v ≫ 𝟙 _)
    (𝟙 _ ≫ (β_ ((inc).obj X) ((inc).obj X)).hom ≫ 𝟙 _) at mapped
  have cupRead : η_ ((inc).obj X) (((inc).obj X)ᘁ) = u := by
    change 𝟙 _ ≫ u ≫ 𝟙 _ = u
    rw [Category.id_comp, Category.comp_id]
  have capRead : K.openedDagger.adjoint u = v := K.daggerFibre.daggerOpened_source cup
  rw [mapped, cupRead, capRead]
  simp only [Category.id_comp, Category.comp_id]

set_option maxHeartbeats 1100000 in
/-- **The curl of the first opening is natural on old objects** when the sector curls are
trivial. -/
theorem openedCurl_natural (sectorCurl : K.SectorCurl) {X Y : Φ.Ranges}
    (f : (inc).obj X ⟶ (inc).obj Y) :
    f ≫ (inc).map (rangeCurl Y) = (inc).map (rangeCurl X) ≫ f := by
  induction f using hom_induction with
  | zero => simp only [Limits.zero_comp, Limits.comp_zero]
  | add f g hf hg =>
    change comp (f + g) (source (rangeCurl Y)) = comp (source (rangeCurl X)) (f + g)
    rw [map_add, LinearMap.add_apply]
    exact (congrArg₂ (· + ·) hf hg).trans ((comp (source (rangeCurl X))).map_add f g).symm
  | pure A s x =>
    change comp (of A s x) (source (rangeCurl Y)) = comp (source (rangeCurl X)) (of A s x)
    erw [comp_of_source, comp_source_of]
    have e : s ≫ rangeCurl Y = (IC).obj A ◁ rangeCurl X ≫ s :=
      (Φ.range_curl_natural (X := (IC).obj A ⊗ X) (Y := Y) s).trans
        (congrArg (fun t => t ≫ s) (K.sector_curl_tensor sectorCurl A X))
    exact congrArg (fun t => of A t x) e

end SymPlGH.Evaluation.Symmetric.CodeOpeningData
