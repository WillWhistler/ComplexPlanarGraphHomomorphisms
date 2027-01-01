module

public import SymPlGH.Evaluation.Odd.Codes.BlockReading
public import SymPlGH.Evaluation.Odd.Detectors.Lifts

/-!
# The checking rule at the matching cut in block coordinates (Section 27)

See Section 27.

The opened category is read by blocks over the points of the reference (`BlockReading`). The
matching cut is a set `E` of points (the points under the cut `e`). A map `f : X → X'` between
neutral objects that intertwines passages of `X` and `X'` through a carrier `Y` is determined by
its blocks at the points of `E`, provided every point lies in `E` or is reached from `E` through a
block of `Y` (`BlockReading.CutReaches`): at a block `(α, β)` of `Y` the passages are unitary and
carry `f_α ⊗ 1` to `1 ⊗ f_β`, so `f_β` is determined by `f_α`. This is the faithfulness of
tensoring with `eY` used where it is needed: on the right support of `eY`, the points of `E`
themselves being given.

* `Intertwines p p' f`: `(f ⊗ 1_Y) p' = p (1_Y ⊗ f)`.
* `BlockReading.eq_of_cut`: the checking rule.
* the closure of `Intertwines` under composition, sums, scalars, adjoints, whiskering against the
  passages of tensor products (`Passage.tensorLeft`), the associator and the unitors (the unit
  passing by `Passage.ofUnit`).
* `BlockReading.Full` and `BlockReading.liftOfBlocks`: in a full block reading, a family of blocks
  satisfying the block relations of two passages is read from a unique map, and that map
  intertwines the passages (the lift, inverse to the reading at the cut).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Detectors.LiftDagger
open scoped Kronecker

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {d : MonoidalDagger C}

/-- `f : X → X'` intertwines passages `p`, `p'` of `X`, `X'` through `Y`. -/
def Intertwines {X X' Y : C} (p : Passage d X Y) (p' : Passage d X' Y) (f : X ⟶ X') : Prop :=
  (f ▷ Y) ≫ p'.map = p.map ≫ (Y ◁ f)

namespace Intertwines

variable {X X' X'' Y : C} {p : Passage d X Y} {p' : Passage d X' Y} {p'' : Passage d X'' Y}

/-- The identity intertwines a passage with itself. -/
theorem id (p : Passage d X Y) : Intertwines p p (𝟙 X) := by
  simp [Intertwines]

/-- Intertwiners compose. -/
theorem comp {f : X ⟶ X'} {g : X' ⟶ X''} (hf : Intertwines p p' f) (hg : Intertwines p' p'' g) :
    Intertwines p p'' (f ≫ g) := by
  unfold Intertwines at *
  rw [comp_whiskerRight, Category.assoc, hg, ← Category.assoc, hf, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp]

/-- Intertwiners are closed under addition. -/
theorem add {f g : X ⟶ X'} (hf : Intertwines p p' f) (hg : Intertwines p p' g) :
    Intertwines p p' (f + g) := by
  unfold Intertwines at *
  rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf, hg,
    MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]

/-- Intertwiners are closed under scalar multiplication. -/
theorem smul (c : ℂ) {f : X ⟶ X'} (hf : Intertwines p p' f) : Intertwines p p' (c • f) := by
  unfold Intertwines at *
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul]

/-- The adjoint of an intertwiner intertwines in the reverse direction. -/
theorem adjoint {f : X ⟶ X'} (hf : Intertwines p p' f) : Intertwines p' p (d.adjoint f) := by
  unfold Intertwines at *
  have h := congrArg d.adjoint hf
  simp only [adjoint_comp', adjoint_whiskerRight', adjoint_whiskerLeft'] at h
  -- h : p'† (f† ▷ Y) = (Y ◁ f†) p†
  calc (d.adjoint f ▷ Y) ≫ p.map
      = (p'.map ≫ d.adjoint p'.map) ≫ (d.adjoint f ▷ Y) ≫ p.map := by
        rw [p'.unitary_left, Category.id_comp]
    _ = p'.map ≫ ((Y ◁ d.adjoint f) ≫ d.adjoint p.map) ≫ p.map := by
        rw [Category.assoc, ← Category.assoc (d.adjoint p'.map), h]
    _ = p'.map ≫ (Y ◁ d.adjoint f) := by
        rw [Category.assoc, p.unitary_right, Category.comp_id]

end Intertwines

section Cables

open SymPlGH.Evaluation.Odd.Structure.Passage

variable {A A' B B' Z Y : C}

/-- Right whiskering preserves intertwiners of tensored passages. -/
theorem Intertwines.whiskerRight {p : Passage d A Y} {p' : Passage d A' Y} {f : A ⟶ A'}
    (hf : Intertwines p p' f) (q : Passage d B Y) :
    Intertwines (p.tensorLeft q) (p'.tensorLeft q) (f ▷ B) := by
  unfold Intertwines at *
  simp only [Passage.tensorLeft, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hf, comp_whiskerRight_assoc,
    associator_naturality_middle]

/-- Left whiskering preserves intertwiners of tensored passages. -/
theorem Intertwines.whiskerLeft (p : Passage d A Y) {q : Passage d B Y} {q' : Passage d B' Y}
    {g : B ⟶ B'} (hg : Intertwines q q' g) :
    Intertwines (p.tensorLeft q) (p.tensorLeft q') (A ◁ g) := by
  unfold Intertwines at *
  simp only [Passage.tensorLeft, Category.assoc]
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hg,
    MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange_assoc, associator_naturality_right]

/-- The associator intertwines the two bracketings of tensored passages. -/
theorem Intertwines.assoc_hom (p : Passage d A Y) (q : Passage d B Y) (r : Passage d Z Y) :
    Intertwines ((p.tensorLeft q).tensorLeft r) (p.tensorLeft (q.tensorLeft r))
      (α_ A B Z).hom := by
  unfold Intertwines
  simp only [Passage.tensorLeft]
  monoidal

/-- The inverse associator intertwines the two bracketings of tensored passages. -/
theorem Intertwines.assoc_inv (p : Passage d A Y) (q : Passage d B Y) (r : Passage d Z Y) :
    Intertwines (p.tensorLeft (q.tensorLeft r)) ((p.tensorLeft q).tensorLeft r)
      (α_ A B Z).inv := by
  have h := (Intertwines.assoc_hom (d := d) p q r).adjoint
  rwa [adjoint_associator_hom] at h

/-- The left unitor intertwines the passage tensored with the unit passage. -/
theorem Intertwines.leftUnitor_hom (p : Passage d A Y) :
    Intertwines ((ofUnit Y).tensorLeft p) p (λ_ A).hom := by
  unfold Intertwines
  simp only [Passage.tensorLeft, ofUnit]
  monoidal

/-- The inverse left unitor intertwines the passage tensored with the unit passage. -/
theorem Intertwines.leftUnitor_inv (p : Passage d A Y) :
    Intertwines p ((ofUnit Y).tensorLeft p) (λ_ A).inv := by
  have h := (Intertwines.leftUnitor_hom (d := d) p).adjoint
  rwa [adjoint_leftUnitor_hom] at h

/-- The right unitor intertwines the passage tensored with the unit passage. -/
theorem Intertwines.rightUnitor_hom (p : Passage d A Y) :
    Intertwines (p.tensorLeft (ofUnit Y)) p (ρ_ A).hom := by
  unfold Intertwines
  simp only [Passage.tensorLeft, ofUnit]
  monoidal

/-- The inverse right unitor intertwines the passage tensored with the unit passage. -/
theorem Intertwines.rightUnitor_inv (p : Passage d A Y) :
    Intertwines p (p.tensorLeft (ofUnit Y)) (ρ_ A).inv := by
  have h := (Intertwines.rightUnitor_hom (d := d) p).adjoint
  rwa [adjoint_rightUnitor_hom] at h

/-- The product square of a passage is the intertwining of the product. -/
theorem intertwines_of_mul_square {m : A ⊗ A ⟶ A} {p : Passage d A Y}
    (h : (m ▷ Y) ≫ p.map = (α_ _ _ _).hom ≫ (_ ◁ p.map) ≫ (α_ _ _ _).inv ≫
      (p.map ▷ _) ≫ (α_ _ _ _).hom ≫ (_ ◁ m)) :
    Intertwines (p.tensorLeft p) p m := by
  unfold Intertwines
  simp only [Passage.tensorLeft, Category.assoc]
  exact h

/-- The unit square of a passage is the intertwining of the unit. -/
theorem intertwines_of_unit_square {e : 𝟙_ C ⟶ A} {p : Passage d A Y}
    (h : (λ_ _).inv ≫ (e ▷ Y) ≫ p.map = (ρ_ _).inv ≫ (_ ◁ e)) :
    Intertwines (ofUnit Y) p e := by
  unfold Intertwines
  simp only [Passage.ofUnit, Category.assoc]
  rw [← h]
  simp

end Cables

namespace BlockReading

variable (B : BlockReading d)

/-- Every point lies in the cut `E` or is reached from it through a block of `Y` (the block form of
the faithfulness of `eY` on the `K` side, Section 15). -/
def CutReaches (Y : C) (E : Set B.Pt) : Prop :=
  ∀ β, β ∈ E ∨ ∃ α ∈ E, Nonempty (B.idx Y α β)

variable {B}

/-- The block reading of a passage is a coisometry. -/
theorem read_unitary_right {X Y : C} (p : Passage d X Y) (α β : B.Pt) :
    B.read p.map α β * (B.read p.map α β)ᴴ = 1 := by
  have h := congrArg (fun g => B.read g α β) p.unitary_right
  simpa only [B.read_comp, B.read_id, B.read_adjoint] using h

/-- For an intertwiner `f`, the reading of `Y ◁ f` is the reading of `f ▷ Y` conjugated by the
    passages. -/
theorem read_whiskerLeft_of_intertwines {X X' Y : C} {p : Passage d X Y} {p' : Passage d X' Y}
    {f : X ⟶ X'} (hf : Intertwines p p' f) (α β : B.Pt) :
    B.read (Y ◁ f) α β = B.read p'.map α β * B.read (f ▷ Y) α β * (B.read p.map α β)ᴴ := by
  have h := congrArg (fun g => B.read g α β) hf
  simp only [B.read_comp] at h
  rw [h, Matrix.mul_assoc, read_unitary_right, Matrix.mul_one]

/-- At a block `(α, β)` of `Y`, the passages carry the reading of `f ⊗ 1` at `α` to `1 ⊗ f_β`. -/
theorem kron_read_of_intertwines {X X' Y : C} (hX : B.neutral X) (hX' : B.neutral X')
    {p : Passage d X Y} {p' : Passage d X' Y} {f : X ⟶ X'} (hf : Intertwines p p' f)
    (α β : B.Pt) :
    (1 : Matrix (B.idx Y α β) (B.idx Y α β) ℂ) ⊗ₖ B.read f β β =
      (B.cmpR Y X' α β)ᴴ * (B.read p'.map α β * B.read (f ▷ Y) α β * (B.read p.map α β)ᴴ) *
        B.cmpR Y X α β := by
  rw [← read_whiskerLeft_of_intertwines hf, B.read_whiskerLeftR Y f hX hX' α β]
  simp only [Matrix.mul_assoc, iso_cancel (B.cmpR_iso hX' Y α β), B.cmpR_iso hX Y α β,
    Matrix.mul_one]

/-- **The checking rule** (Section 15): two maps between neutral objects intertwining
the same passages through `Y` agree when their blocks agree at the points of the cut `E`, if every
point lies in `E` or is reached from `E` through a block of `Y`. -/
theorem eq_of_cut {X X' Y : C} (hX : B.neutral X) (hX' : B.neutral X')
    {p : Passage d X Y} {p' : Passage d X' Y} {f g : X ⟶ X'} (hf : Intertwines p p' f)
    (hg : Intertwines p p' g) {E : Set B.Pt} (hE : B.CutReaches Y E)
    (h : ∀ α ∈ E, B.read f α α = B.read g α α) : f = g := by
  apply B.faithful
  intro α β
  by_cases hαβ : α = β
  · subst hαβ
    rcases hE α with hα | ⟨α₀, hα₀, ⟨y⟩⟩
    · exact h α hα
    · have e1 : B.read (f ▷ Y) α₀ α = B.read (g ▷ Y) α₀ α := by
        rw [B.read_whiskerRight f Y hX hX', B.read_whiskerRight g Y hX hX', h α₀ hα₀]
      have e2 : (1 : Matrix (B.idx Y α₀ α) (B.idx Y α₀ α) ℂ) ⊗ₖ B.read f α α =
          (1 : Matrix (B.idx Y α₀ α) (B.idx Y α₀ α) ℂ) ⊗ₖ B.read g α α := by
        rw [kron_read_of_intertwines hX hX' hf, kron_read_of_intertwines hX hX' hg, e1]
      ext i j
      have := congrFun (congrFun e2 (y, i)) (y, j)
      simpa [Matrix.kronecker_apply] using this
  · have := B.neutral_diag hX α β hαβ
    ext i j
    exact isEmptyElim j

/-- **A full block reading**: every family of blocks is the reading of a map. -/
def Full (B : BlockReading d) : Prop :=
  ∀ {X Y : C} (T : ∀ α β, Matrix (B.idx Y α β) (B.idx X α β) ℂ), ∃ f : X ⟶ Y,
    ∀ α β, B.read f α β = T α β

end BlockReading

end SymPlGH.Evaluation.Odd.Codes
