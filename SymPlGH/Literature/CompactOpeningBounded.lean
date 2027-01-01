module

public import SymPlGH.Literature.CompactOpeningDaggerStructure
public import SymPlGH.Literature.CompactOpeningSectorStates
public import SymPlGH.Literature.CompactOpeningSquareBounds

/-!
# Square bounds for all algebraic arrows of the compact opening

A pure arrow is a source map after a whiskered sector state.
The adjoint of that state is its evaluation costate, whose product
is the fibre scalar. The square-bound calculus handles finite sums.
-/

@[expose] public section

namespace SymPlGH.CompactOpening

open CategoryTheory MonoidalCategory ComplexDagger

universe uS vS uC vC

variable {S : Type uS} [Category.{vS} S] [MonoidalCategory S] [BraidedCategory S] [Preadditive S] [Linear ℂ S]
  [RightRigidCategory S]
variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C]
variable {dS : MonoidalDagger S} {d : MonoidalDagger C} {F : S ⥤ ModuleCat.{0} ℂ}
  [F.Braided]

/-- The opened adjoint of the sector state of `x` is the sector costate of the evaluation of `A` at
    the conjugate of `x`. -/
theorem openedAdjoint_sectorState {I : S ⥤ C} [I.Monoidal] (K : DaggerFibre dS d I F) (A : S) (x : F.obj A) :
    openedAdjoint d K.vectors K.preserves (sectorState (I := I) A x) =
      sectorCostate (ε_ A (Aᘁ)) (K.vectors.conjugate A x) := by
  rw [sectorState, openedAdjoint_of, sectorCostate, d.adjoint_rightUnitor]
  congr 1
  change capCoefficient (ε_ A (Aᘁ)) (ρ_ (I.obj A)).inv = transportedCap (ε_ A (Aᘁ))
  simp only [capCoefficient]
  monoidal

variable {J : S ⥤ Center C} [J.Braided]
variable (K : DaggerFibre dS d (centralImage J) F)
  (passageUnitary : ∀ (A : S) (W : C), d.adjoint (centralPassage J A W).hom = (centralPassage J A W).inv)

local notation "IC" => centralImage J

noncomputable local instance : MonoidalCategory (Opened (IC) F) := monoidalOpened J F
local instance : MonoidalPreadditive (Opened (IC) F) := monoidal_opened_preadditive J F
local instance : MonoidalLinear ℂ (Opened (IC) F) := monoidal_opened_linear J F

local notation "DO" => daggerMonoidalOpened K passageUnitary

variable {X Y : C}

private theorem source_mem_squares {a : X ⟶ X} (h : a ∈ d.toComplexDagger.squares X) :
    source a ∈ K.daggerOpened.squares (show Opened (IC) F from X) := by
  induction h using AddSubmonoid.closure_induction with
  | mem a h =>
    obtain ⟨⟨Y, f⟩, rfl⟩ := h
    have sq := K.daggerOpened.square_mem (source f)
    change comp (source f) (K.daggerOpened.adjoint (source f)) ∈ _ at sq
    rw [K.daggerOpened_source, source_comp] at sq
    exact sq
  | zero =>
    change (inclusion (IC) F).map (0 : X ⟶ X) ∈ _
    rw [Functor.map_zero]
    exact (K.daggerOpened.squares _).zero_mem
  | add a b _ _ ha hb =>
    rw [source_add]
    exact (K.daggerOpened.squares _).add_mem ha hb

private theorem squareBound_source {f : X ⟶ Y} {r : ℝ} (h : d.toComplexDagger.SquareBound f r) :
    K.daggerOpened.SquareBound (source f) r := by
  refine ⟨h.1, ?_⟩
  change (r : ℂ) • source (𝟙 X) - comp (source f) (K.daggerOpened.adjoint (source f)) ∈ _
  rw [K.daggerOpened_source, source_comp, ← source_smul]
  change (inclusion (IC) F).map ((r : ℂ) • 𝟙 X) - (inclusion (IC) F).map (f ≫ d.adjoint f) ∈ _
  rw [← (inclusion (IC) F).map_sub]
  exact source_mem_squares K h.2

private theorem squareBound_state (A : S) (x : F.obj A) {r : ℝ} (hr : 0 ≤ r)
    (fibre : fibreCap (ε_ A (Aᘁ)) (K.vectors.conjugate A x) x = (r : ℂ)) :
    K.daggerOpened.SquareBound (sectorState A x) r := by
  refine K.daggerOpened.squareBound_of_scalar_square _ hr ?_
  change comp (sectorState A x) (openedAdjoint d K.vectors K.preserves (sectorState A x)) =
    (r : ℂ) • source (𝟙 (𝟙_ C))
  rw [openedAdjoint_sectorState K, sectorState_comp_costate, fibre, source_smul]

include passageUnitary in
/-- Source square bounds and the positive fibre scalar give algebraic
bounds for all arrows of the opened category, before completion. -/
theorem exists_openedSquareBound
    (sourceBounds : ∀ {X Y : C} (f : X ⟶ Y), ∃ r : ℝ, d.toComplexDagger.SquareBound f r)
    (fibrePositive : ∀ (A : S) (x : F.obj A), ∃ r : ℝ, 0 ≤ r ∧
      fibreCap (ε_ A (Aᘁ)) (K.vectors.conjugate A x) x = (r : ℂ))
    (f : Hom (IC) F X Y) : ∃ r : ℝ, (DO).toComplexDagger.SquareBound f r := by
  change ∃ r : ℝ, K.daggerOpened.SquareBound f r
  induction f using hom_induction with
  | zero => exact ⟨0, K.daggerOpened.squareBound_zero⟩
  | add f g hf hg =>
    obtain ⟨r, hr⟩ := hf
    obtain ⟨s, hs⟩ := hg
    exact ⟨_, K.daggerOpened.squareBound_add hr hs⟩
  | pure A s x =>
    obtain ⟨r, hr⟩ := sourceBounds (λ_ X).inv
    obtain ⟨t, ht⟩ := sourceBounds s
    obtain ⟨q, hq, eq⟩ := fibrePositive A x
    have state := squareBound_state K A x hq eq
    have whisker := squareBound_whiskerRight (DO) (show Opened (IC) F from X) state
    have product := K.daggerOpened.squareBound_comp
      (K.daggerOpened.squareBound_comp (squareBound_source K hr) whisker) (squareBound_source K ht)
    change K.daggerOpened.SquareBound (comp (comp (source (λ_ X).inv) (rightWhisker X (sectorState A x))) (source s))
      ((r * q) * t) at product
    rw [of_factor_through_state] at product
    exact ⟨_, product⟩

end SymPlGH.CompactOpening
