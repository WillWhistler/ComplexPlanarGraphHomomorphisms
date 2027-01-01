module

public import SymPlGH.Evaluation.Odd.Chains.ShoreWords

/-!
# Maps supported on ranges of actual projections (Section 15)

Section 15.

Let `act₀` be an actual class on the words in base letters. An object `X` given as a range (`RangeLetterData`: an
isometry `j` into the reading of a base word with actual range projection) carries its maps to the base words by
transport: `f : X → Y` is *range-actual* for ranges `rX`, `rY` when `j_X^* f j_Y` is actual (`RangeActual`). The
ranges are closed under tensor products (`rangeTensor`), contain the unit (`rangeUnit`) and the base words themselves
(`rangeBase`), and the range-actual maps are closed under composition, tensor products, adjoints and the coherence
maps; the isometries of the ranges are range-actual. The maps of words in range letters whose transport is actual are
the supported actual maps (`mem_rangeLetterAct_of_transport`), and the range of a range-actual projection is a range
letter (`rangeLetter_ofRangeActual`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Decision.Spaces

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {L₀ : Type} {read₀ : L₀ → C}
  (act₀ : ActualClass (ReadWords.dagger read₀ d))

/-- The map of base words underlying a map of their readings. -/
abbrev baseHom {b b' : Word L₀} (f : Words.real read₀ b ⟶ Words.real read₀ b') :
    @Quiver.Hom (ReadWords.Words read₀) _ b b' :=
  InducedCategory.homMk f

/-- **A base word as a range**: the identity of its reading. -/
def rangeBase (b : Word L₀) : ReadWords.RangeLetterData act₀ (Words.real read₀ b) where
  base := b
  j := 𝟙 _
  iso := by rw [d.adjoint_id, Category.id_comp]
  proj := by
    convert act₀.id_mem b using 1
    ext
    change d.adjoint (𝟙 _) ≫ 𝟙 _ = 𝟙 _
    rw [d.adjoint_id, Category.id_comp]

/-- **The unit as a range**: the empty word. -/
abbrev rangeUnit : ReadWords.RangeLetterData act₀ (𝟙_ C) := rangeBase act₀ .empty

/-- **The tensor product of two ranges.** -/
def rangeTensor {X Y : C} (rX : ReadWords.RangeLetterData act₀ X) (rY : ReadWords.RangeLetterData act₀ Y) :
    ReadWords.RangeLetterData act₀ (X ⊗ Y) where
  base := .tensor rX.base rY.base
  j := rX.j ⊗ₘ rY.j
  iso := by
    rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, rX.iso, rY.iso, id_tensorHom_id]
  proj := by
    have e : baseHom (b := Word.tensor rX.base rY.base) (b' := Word.tensor rX.base rY.base)
        (d.adjoint (rX.j ⊗ₘ rY.j) ≫ (rX.j ⊗ₘ rY.j)) =
        (baseHom (d.adjoint rX.j ≫ rX.j) ▷ (show ReadWords.Words read₀ from rY.base)) ≫
          ((show ReadWords.Words read₀ from rX.base) ◁ baseHom (d.adjoint rY.j ≫ rY.j)) := by
      ext
      change d.adjoint (rX.j ⊗ₘ rY.j) ≫ (rX.j ⊗ₘ rY.j) = _
      rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, tensorHom_def]
      rfl
    change baseHom (b := Word.tensor rX.base rY.base) (b' := Word.tensor rX.base rY.base)
      (d.adjoint (rX.j ⊗ₘ rY.j) ≫ (rX.j ⊗ₘ rY.j)) ∈ act₀.actual
    rw [e]
    exact act₀.comp_mem (act₀.whiskerRight_mem _ rX.proj) (act₀.whiskerLeft_mem _ rY.proj)

/-- A map of base words equal to an actual one is actual. -/
theorem baseHom_mem_of_eq {b b' : Word L₀} {f g : Words.real read₀ b ⟶ Words.real read₀ b'} (e : f = g)
    (h : baseHom g ∈ act₀.actual) : baseHom f ∈ act₀.actual :=
  e ▸ h

/-- **A range-actual map** (Section 15): its transport `j_X^* f j_Y` to the base words is actual. -/
def RangeActual {X Y : C} (rX : ReadWords.RangeLetterData act₀ X) (rY : ReadWords.RangeLetterData act₀ Y)
    (f : X ⟶ Y) : Prop :=
  baseHom (d.adjoint rX.j ≫ f ≫ rY.j) ∈ act₀.actual

variable {act₀}

section Closure

variable {X Y Z X' Y' W : C} {rX : ReadWords.RangeLetterData act₀ X} {rY : ReadWords.RangeLetterData act₀ Y}
  {rZ : ReadWords.RangeLetterData act₀ Z} {rX' : ReadWords.RangeLetterData act₀ X'}
  {rY' : ReadWords.RangeLetterData act₀ Y'}

/-- Range actual maps compose. -/
theorem RangeActual.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : RangeActual act₀ rX rY f) (hg : RangeActual act₀ rY rZ g) :
    RangeActual act₀ rX rZ (f ≫ g) := by
  have e : baseHom (d.adjoint rX.j ≫ (f ≫ g) ≫ rZ.j) =
      baseHom (d.adjoint rX.j ≫ f ≫ rY.j) ≫ baseHom (d.adjoint rY.j ≫ g ≫ rZ.j) := by
    ext
    change d.adjoint rX.j ≫ (f ≫ g) ≫ rZ.j = (d.adjoint rX.j ≫ f ≫ rY.j) ≫ d.adjoint rY.j ≫ g ≫ rZ.j
    simp only [Category.assoc]
    rw [reassoc_of% rY.iso]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem hf hg

/-- The identity is range actual. -/
theorem RangeActual.id (rX : ReadWords.RangeLetterData act₀ X) : RangeActual act₀ rX rX (𝟙 X) := by
  unfold RangeActual
  rw [Category.id_comp]
  exact rX.proj

/-- Range actual maps are closed under tensor products. -/
theorem RangeActual.tensor {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : RangeActual act₀ rX rY f)
    (hg : RangeActual act₀ rX' rY' g) :
    RangeActual act₀ (rangeTensor act₀ rX rX') (rangeTensor act₀ rY rY') (f ⊗ₘ g) := by
  have e : baseHom (d.adjoint (rangeTensor act₀ rX rX').j ≫ (f ⊗ₘ g) ≫ (rangeTensor act₀ rY rY').j) =
      (baseHom (d.adjoint rX.j ≫ f ≫ rY.j) ▷ (show ReadWords.Words read₀ from rX'.base)) ≫
        ((show ReadWords.Words read₀ from rY.base) ◁ baseHom (d.adjoint rX'.j ≫ g ≫ rY'.j)) := by
    ext
    change d.adjoint (rX.j ⊗ₘ rX'.j) ≫ (f ⊗ₘ g) ≫ (rY.j ⊗ₘ rY'.j) = _
    rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, tensorHom_def]
    rfl
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem (act₀.whiskerRight_mem _ hf) (act₀.whiskerLeft_mem _ hg)

/-- Range actual maps are closed under left whiskering. -/
theorem RangeActual.whiskerLeft (rW : ReadWords.RangeLetterData act₀ W) {f : X ⟶ Y}
    (hf : RangeActual act₀ rX rY f) :
    RangeActual act₀ (rangeTensor act₀ rW rX) (rangeTensor act₀ rW rY) (W ◁ f) := by
  have h := (RangeActual.id rW).tensor hf
  rwa [id_tensorHom] at h

/-- Range actual maps are closed under right whiskering. -/
theorem RangeActual.whiskerRight {f : X ⟶ Y} (hf : RangeActual act₀ rX rY f)
    (rW : ReadWords.RangeLetterData act₀ W) :
    RangeActual act₀ (rangeTensor act₀ rX rW) (rangeTensor act₀ rY rW) (f ▷ W) := by
  have h := hf.tensor (RangeActual.id rW)
  rwa [tensorHom_id] at h

/-- Range actual maps are closed under adjoints. -/
theorem RangeActual.adjoint {f : X ⟶ Y} (hf : RangeActual act₀ rX rY f) :
    RangeActual act₀ rY rX (d.adjoint f) := by
  have e : baseHom (d.adjoint rY.j ≫ d.adjoint f ≫ rX.j) =
      (ReadWords.dagger read₀ d).adjoint (baseHom (d.adjoint rX.j ≫ f ≫ rY.j)) := by
    ext
    change d.adjoint rY.j ≫ d.adjoint f ≫ rX.j = d.adjoint (d.adjoint rX.j ≫ f ≫ rY.j)
    rw [d.adjoint_comp, d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  unfold RangeActual
  rw [e]
  exact act₀.adjoint_mem hf

/-- The associator is range actual. -/
theorem RangeActual.assoc_hom (r₁ : ReadWords.RangeLetterData act₀ X) (r₂ : ReadWords.RangeLetterData act₀ Y)
    (r₃ : ReadWords.RangeLetterData act₀ Z) :
    RangeActual act₀ (rangeTensor act₀ (rangeTensor act₀ r₁ r₂) r₃) (rangeTensor act₀ r₁ (rangeTensor act₀ r₂ r₃))
      (α_ X Y Z).hom := by
  have h := RangeActual.tensor (RangeActual.id r₁) ((RangeActual.id r₂).tensor (RangeActual.id r₃))
  have e : baseHom (d.adjoint (rangeTensor act₀ (rangeTensor act₀ r₁ r₂) r₃).j ≫ (α_ X Y Z).hom ≫
      (rangeTensor act₀ r₁ (rangeTensor act₀ r₂ r₃)).j) =
      (α_ (show ReadWords.Words read₀ from r₁.base) r₂.base r₃.base).hom ≫
        baseHom (d.adjoint (rangeTensor act₀ r₁ (rangeTensor act₀ r₂ r₃)).j ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ≫
          (rangeTensor act₀ r₁ (rangeTensor act₀ r₂ r₃)).j) := by
    ext
    change d.adjoint ((r₁.j ⊗ₘ r₂.j) ⊗ₘ r₃.j) ≫ (α_ X Y Z).hom ≫ (r₁.j ⊗ₘ (r₂.j ⊗ₘ r₃.j)) =
      (α_ _ _ _).hom ≫ d.adjoint (r₁.j ⊗ₘ (r₂.j ⊗ₘ r₃.j)) ≫ (𝟙 X ⊗ₘ (𝟙 Y ⊗ₘ 𝟙 Z)) ≫ (r₁.j ⊗ₘ (r₂.j ⊗ₘ r₃.j))
    simp only [ReadWords.adjoint_tensorHom', id_tensorHom_id, Category.id_comp]
    rw [associator_naturality_assoc]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem (act₀.associator_mem _ _ _) h

/-- The inverse associator is range actual. -/
theorem RangeActual.assoc_inv (r₁ : ReadWords.RangeLetterData act₀ X) (r₂ : ReadWords.RangeLetterData act₀ Y)
    (r₃ : ReadWords.RangeLetterData act₀ Z) :
    RangeActual act₀ (rangeTensor act₀ r₁ (rangeTensor act₀ r₂ r₃)) (rangeTensor act₀ (rangeTensor act₀ r₁ r₂) r₃)
      (α_ X Y Z).inv := by
  have h := (RangeActual.assoc_hom r₁ r₂ r₃).adjoint
  rwa [d.adjoint_associator] at h

/-- The left unitor is range actual. -/
theorem RangeActual.leftUnitor_hom (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ (rangeTensor act₀ (rangeUnit act₀) r) r (λ_ X).hom := by
  have e : baseHom (d.adjoint (rangeTensor act₀ (rangeUnit act₀) r).j ≫ (λ_ X).hom ≫ r.j) =
      (λ_ (show ReadWords.Words read₀ from r.base)).hom ≫ baseHom (d.adjoint r.j ≫ r.j) := by
    ext
    change d.adjoint (𝟙 _ ⊗ₘ r.j) ≫ (λ_ X).hom ≫ r.j = (λ_ _).hom ≫ d.adjoint r.j ≫ r.j
    rw [ReadWords.adjoint_tensorHom', d.adjoint_id, id_tensorHom, leftUnitor_naturality_assoc]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem (act₀.leftUnitor_mem _) r.proj

/-- The inverse left unitor is range actual. -/
theorem RangeActual.leftUnitor_inv (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ r (rangeTensor act₀ (rangeUnit act₀) r) (λ_ X).inv := by
  have h := (RangeActual.leftUnitor_hom r).adjoint
  rwa [d.adjoint_leftUnitor] at h

/-- The right unitor is range actual. -/
theorem RangeActual.rightUnitor_hom (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ (rangeTensor act₀ r (rangeUnit act₀)) r (ρ_ X).hom := by
  have e : baseHom (d.adjoint (rangeTensor act₀ r (rangeUnit act₀)).j ≫ (ρ_ X).hom ≫ r.j) =
      (ρ_ (show ReadWords.Words read₀ from r.base)).hom ≫ baseHom (d.adjoint r.j ≫ r.j) := by
    ext
    change d.adjoint (r.j ⊗ₘ 𝟙 _) ≫ (ρ_ X).hom ≫ r.j = (ρ_ _).hom ≫ d.adjoint r.j ≫ r.j
    rw [ReadWords.adjoint_tensorHom', d.adjoint_id, tensorHom_id, rightUnitor_naturality_assoc]
  unfold RangeActual
  rw [e]
  exact act₀.comp_mem (act₀.rightUnitor_mem _) r.proj

/-- The inverse right unitor is range actual. -/
theorem RangeActual.rightUnitor_inv (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ r (rangeTensor act₀ r (rangeUnit act₀)) (ρ_ X).inv := by
  have h := (RangeActual.rightUnitor_hom r).adjoint
  rwa [d.adjoint_rightUnitor] at h

/-- **The isometry of a range is range-actual** into its base word. -/
theorem RangeActual.j (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ r (rangeBase act₀ r.base) r.j := by
  unfold RangeActual
  change baseHom (d.adjoint r.j ≫ r.j ≫ 𝟙 _) ∈ act₀.actual
  rw [Category.comp_id]
  exact r.proj

/-- The adjoint inclusion of a range is range actual. -/
theorem RangeActual.adjoint_j (r : ReadWords.RangeLetterData act₀ X) :
    RangeActual act₀ (rangeBase act₀ r.base) r (d.adjoint r.j) := by
  have h := (RangeActual.j r).adjoint
  exact h

/-- **An actual map of base words is range-actual** for the base words. -/
theorem RangeActual.ofBase {b b' : Word L₀} {f : Words.real read₀ b ⟶ Words.real read₀ b'}
    (hf : baseHom f ∈ act₀.actual) : RangeActual act₀ (rangeBase act₀ b) (rangeBase act₀ b') f := by
  unfold RangeActual
  change baseHom (d.adjoint (𝟙 _) ≫ f ≫ 𝟙 _) ∈ act₀.actual
  rw [d.adjoint_id, Category.id_comp, Category.comp_id]
  exact hf

/-- **An actual map from a tensor of base words** is range-actual for the tensor of their ranges. -/
theorem RangeActual.ofBase_tensor {b₁ b₂ b' : Word L₀}
    {f : Words.real read₀ b₁ ⊗ Words.real read₀ b₂ ⟶ Words.real read₀ b'}
    (hf : baseHom (b := .tensor b₁ b₂) (b' := b') f ∈ act₀.actual) :
    RangeActual act₀ (rangeTensor act₀ (rangeBase act₀ b₁) (rangeBase act₀ b₂)) (rangeBase act₀ b') f := by
  unfold RangeActual
  change baseHom (b := .tensor b₁ b₂) (b' := b') (d.adjoint (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ 𝟙 _) ∈ act₀.actual
  rw [id_tensorHom_id, d.adjoint_id, Category.id_comp, Category.comp_id]
  exact hf

/-- **An actual map into a tensor of base words** is range-actual for the tensor of their ranges. -/
theorem RangeActual.toBase_tensor {b b₁' b₂' : Word L₀}
    {f : Words.real read₀ b ⟶ Words.real read₀ b₁' ⊗ Words.real read₀ b₂'}
    (hf : baseHom (b := b) (b' := .tensor b₁' b₂') f ∈ act₀.actual) :
    RangeActual act₀ (rangeBase act₀ b) (rangeTensor act₀ (rangeBase act₀ b₁') (rangeBase act₀ b₂')) f := by
  unfold RangeActual
  change baseHom (b := b) (b' := .tensor b₁' b₂') (d.adjoint (𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ∈ act₀.actual
  rw [id_tensorHom_id, d.adjoint_id, Category.id_comp, Category.comp_id]
  exact hf

/-- **An actual map between tensors of base words** is range-actual for the tensors of their ranges. -/
theorem RangeActual.ofBase_tensor₂ {b₁ b₂ b₁' b₂' : Word L₀}
    {f : Words.real read₀ b₁ ⊗ Words.real read₀ b₂ ⟶ Words.real read₀ b₁' ⊗ Words.real read₀ b₂'}
    (hf : baseHom (b := .tensor b₁ b₂) (b' := .tensor b₁' b₂') f ∈ act₀.actual) :
    RangeActual act₀ (rangeTensor act₀ (rangeBase act₀ b₁) (rangeBase act₀ b₂))
      (rangeTensor act₀ (rangeBase act₀ b₁') (rangeBase act₀ b₂')) f := by
  unfold RangeActual
  change baseHom (b := .tensor b₁ b₂) (b' := .tensor b₁' b₂') (d.adjoint (𝟙 _ ⊗ₘ 𝟙 _) ≫ f ≫ (𝟙 _ ⊗ₘ 𝟙 _)) ∈
    act₀.actual
  rw [id_tensorHom_id, id_tensorHom_id, d.adjoint_id, Category.id_comp, Category.comp_id]
  exact hf

/-- **Range-actuality passes to scalar multiples** for which the base class is closed. -/
theorem RangeActual.smul {f : X ⟶ Y} (hf : RangeActual act₀ rX rY f) {c : ℂ}
    (hc : ∀ {b b' : Word L₀} {g : @Quiver.Hom (ReadWords.Words read₀) _ b b'}, g ∈ act₀.actual → c • g ∈ act₀.actual) :
    RangeActual act₀ rX rY (c • f) := by
  have e : baseHom (d.adjoint rX.j ≫ (c • f) ≫ rY.j) = c • baseHom (d.adjoint rX.j ≫ f ≫ rY.j) := by
    ext
    change d.adjoint rX.j ≫ (c • f) ≫ rY.j = c • (d.adjoint rX.j ≫ f ≫ rY.j)
    rw [Linear.smul_comp, Linear.comp_smul]
  unfold RangeActual
  rw [e]
  exact hc hf

/-- **A range-actual map between ranges with equal isometries** is range-actual for the other ranges. -/
theorem RangeActual.congr {f f' : X ⟶ Y} (hf : RangeActual act₀ rX rY f) (e : f = f') :
    RangeActual act₀ rX rY f' := e ▸ hf

end Closure

/-- Close a goal `RangeActual rX rY f` for a composite of whiskerings, adjoints and coherence isomorphisms of maps
whose range-actuality is in the context. -/
macro "range_close" : tactic =>
  `(tactic| repeat (first
    | assumption
    | exact RangeActual.id _
    | exact RangeActual.assoc_hom _ _ _
    | exact RangeActual.assoc_inv _ _ _
    | exact RangeActual.leftUnitor_hom _
    | exact RangeActual.leftUnitor_inv _
    | exact RangeActual.rightUnitor_hom _
    | exact RangeActual.rightUnitor_inv _
    | apply RangeActual.comp
    | apply RangeActual.whiskerLeft
    | apply RangeActual.whiskerRight
    | apply RangeActual.adjoint))

section Letters

variable {Lx : Type} {B : Lx → C} {β : Lx → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}
  {hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _}
  {hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (ReadWords.Words read₀) _ (β a) (β a)) ∈
    act₀.actual}

/-- **A map of words in range letters is a supported actual map when its transport is actual** (Section 15). -/
theorem mem_rangeLetterAct_of_transport {u v : Word Lx} (f : @Quiver.Hom (ReadWords.Words B) _ u v)
    (h : baseHom (d.adjoint (ReadWords.liftJ B β j u) ≫ f.hom ≫ ReadWords.liftJ B β j v) ∈ act₀.actual) :
    f ∈ (ReadWords.rangeLetterAct act₀ B β j hj hp).actual := by
  refine ⟨_, h, ?_⟩
  change f.hom = ReadWords.liftJ B β j u ≫ (d.adjoint (ReadWords.liftJ B β j u) ≫ f.hom ≫
    ReadWords.liftJ B β j v) ≫ d.adjoint (ReadWords.liftJ B β j v)
  simp only [Category.assoc]
  rw [ReadWords.liftJ_iso hj v, Category.comp_id, ← Category.assoc, ReadWords.liftJ_iso hj u, Category.id_comp]

end Letters

/-- **The range of a range-actual projection is a range letter** (Section 15): an isometry
`ι : X → Y` into a range whose
range projection `ι^* ι` is range-actual. -/
def rangeLetter_ofRangeActual {X Y : C} (rY : ReadWords.RangeLetterData act₀ Y) (ι : X ⟶ Y)
    (iso : ι ≫ d.adjoint ι = 𝟙 X) (h : RangeActual act₀ rY rY (d.adjoint ι ≫ ι)) :
    ReadWords.RangeLetterData act₀ X where
  base := rY.base
  j := ι ≫ rY.j
  iso := by
    rw [d.adjoint_comp, Category.assoc, reassoc_of% rY.iso, iso]
  proj := by
    have e : d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j = d.adjoint rY.j ≫ (d.adjoint ι ≫ ι) ≫ rY.j := by
      rw [d.adjoint_comp]
      simp only [Category.assoc]
    change baseHom (d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j) ∈ act₀.actual
    rw [e]
    exact h

/-- **The isometry of the range of a range-actual projection is range-actual.** -/
theorem RangeActual.rangeι {X Y : C} (rY : ReadWords.RangeLetterData act₀ Y) (ι : X ⟶ Y)
    (iso : ι ≫ d.adjoint ι = 𝟙 X) (h : RangeActual act₀ rY rY (d.adjoint ι ≫ ι)) :
    RangeActual act₀ (rangeLetter_ofRangeActual rY ι iso h) rY ι := by
  unfold RangeActual
  change baseHom (d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j) ∈ act₀.actual
  have e : d.adjoint (ι ≫ rY.j) ≫ ι ≫ rY.j = d.adjoint rY.j ≫ (d.adjoint ι ≫ ι) ≫ rY.j := by
    rw [d.adjoint_comp]
    simp only [Category.assoc]
  rw [e]
  exact h

end SymPlGH.Evaluation.Odd.Record
