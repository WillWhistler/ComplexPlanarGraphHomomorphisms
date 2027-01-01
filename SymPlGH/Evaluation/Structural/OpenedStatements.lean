module

public import SymPlGH.Evaluation.Symmetric.CodeComponent
public import SymPlGH.Evaluation.Symmetric.CodeData
public import SymPlGH.Core.StrongSiteFusionGroup

/-!
# The opened grades: statements

See Theorem 17.5 and Lemmas 17.15 and 17.16.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Symmetric

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Tensor.Opening SymPlGH.Evaluation.Frames

variable {F₁ : Alphabet Unit} {Φ : TypedFamily F₁}

namespace CodeOpeningData

variable {Kin : Structural.CodeOpeningInput Φ.passage} (K : CodeOpeningData Φ Kin)

/-- The monoidal structure on `K.Opened₁`. -/
local instance osInst1 : MonoidalCategory K.Opened₁ := K.openedMonoidal
/-- The tensor product on `K.Opened₁` is additive in each variable. -/
local instance osInst2 : MonoidalPreadditive K.Opened₁ := monoidal_opened_preadditive K.J K.fib
/-- The tensor product on `K.Opened₁` is `ℂ`-linear in each variable. -/
local instance osInst3 : MonoidalLinear ℂ K.Opened₁ := monoidal_opened_linear K.J K.fib
/-- The braiding on `K.Opened₁`. -/
local instance osInst4 : BraidedCategory K.Opened₁ := K.openedBraided

variable (χ : K.ComponentDatum)

attribute [local instance] component_congruence component_whisker_stable componentPreadditive
  componentLinear componentMonoidal componentBraided component_monoidal_preadditive
  component_monoidal_linear to_component_additive to_component_linear toComponentMonoidal

/-- The strand on the component. -/
abbrev strandC : K.Component χ := (toComponent χ).obj K.openedStrand

/-- The opened projector `P̂_a` on the component. -/
abbrev projC (d : ℕ) (a : K.Point) : K.strandC χ ⟶ K.strandC χ :=
  (toComponent χ).map (K.openedProjector d a)

variable (copy_mem : copyMatrix (Fin (F₁.dim ())) ∈
    F₁.homSpan (.letter ()) (.tensor (.letter ()) (.letter ())))

/-- COPY of the strand on the component. -/
abbrev copyC : K.strandC χ ⟶ K.strandC χ ⊗ K.strandC χ := K.inComponent χ (strandCopy Φ copy_mem)

/-- **The inputs of strong fusion on the component** (for Lemma 17.16): the opened
projectors resolve the strand, COPY is coassociative, the exposed row identity
`μ(P̂_a ⊗ 1)μ* = I/s` in the comultiplicative form, and the fusion table `t(a, b, c)` vanishes off
`c = f(a, b)`, with the vacuum label as right unit. -/
structure OpenedFusionInputs (d : ℕ) (out : K.Point → K.Point → K.Point) (vac : K.Point) : Prop where
  projections : ∀ a b, K.projC χ d a ≫ K.projC χ d b = if a = b then K.projC χ d a else 0
  nonzero : ∀ a, K.projC χ d a ≠ 0
  resolution : ∑ a, K.projC χ d a = 𝟙 _
  coassoc : K.copyC χ copy_mem ≫ K.copyC χ copy_mem ▷ K.strandC χ ≫ (α_ _ _ _).hom =
    K.copyC χ copy_mem ≫ K.strandC χ ◁ K.copyC χ copy_mem
  row : ∀ a, (∑ b, (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) ≫
      (K.componentDagger χ).adjoint (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b))) =
    ((Fintype.card K.Point : ℂ))⁻¹ • 𝟙 _
  off : ∀ a b c, c ≠ out a b → K.projC χ d c ≫ (K.copyC χ copy_mem ≫ (K.projC χ d a ⊗ₘ K.projC χ d b)) = 0
  rightUnit : ∀ a, out a vac = a

/-- **Strong fusion on the component** (Lemma 17.15), by the strong-fusion theorem. -/
theorem openedFusionGroup (d : ℕ) (out : K.Point → K.Point → K.Point) (vac : K.Point)
    (h : K.OpenedFusionInputs χ copy_mem d out vac) :
    ∃ G : Group K.Point, RealizesStrongSiteFusion (K.componentDagger χ) (K.copyC χ copy_mem)
      (K.projC χ d) ((Fintype.card K.Point : ℂ))⁻¹ vac G ∧
      letI : Group K.Point := G
      ∀ a b, a * b = out a b := by
  have hs : ((Fintype.card K.Point : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Fintype.card_pos_iff.mpr ⟨vac⟩).ne')
  exact exists_strongSiteFusionGroup_of_component (K.componentDagger χ) (K.copyC χ copy_mem)
    (K.projC χ d) _ vac out hs h.projections h.nonzero h.resolution h.coassoc h.row h.off h.rightUnit

/-- **The abelian law** (Lemma 17.15, last step): the fusion table is symmetric. -/
def OpenedAbelian (out : K.Point → K.Point → K.Point) : Prop := ∀ a b, out a b = out b a

/-- **The closures** `tr P̂_a = d` (Lemma 17.15). -/
def OpenedClosure (d : ℕ) : Prop :=
  ∀ a, K.inComponent χ (strandCup Φ) ≫ (K.projC χ d a ▷ K.strandC χ) ≫
      (K.componentDagger χ).adjoint (K.inComponent χ (strandCup Φ)) = (d : ℂ) • 𝟙 _

/-- **The vacuum label fixes the unit** (Theorem 13.16): `P̂_0 η = η`. -/
def OpenedVacuum (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) (d : ℕ) (vac : K.Point) : Prop :=
  K.inComponent χ (strandUnit Φ unit_mem) ≫ K.projC χ d vac = K.inComponent χ (strandUnit Φ unit_mem)

/-- **The double crossing of two strands** is a scalar on `V_a V_b` (Lemma 17.16). -/
def OpenedMonodromy (d : ℕ) (z : K.Point → K.Point → ℂ) : Prop :=
  ∀ a b, (K.projC χ d a ⊗ₘ K.projC χ d b) ≫ (β_ _ _).hom ≫ (β_ _ _).hom =
    z a b • (K.projC χ d a ⊗ₘ K.projC χ d b)

/-- The code projection `P_K` as a map of ranges on the pair `V V`. -/
def codeProjRange : Φ.strandRange ⊗ Φ.strandRange ⟶ Φ.strandRange ⊗ Φ.strandRange :=
  ObjectProperty.homMk
    ⟨Obj.ofMem (X := ⟨Structural.pair⟩) (Y := ⟨Structural.pair⟩) Kin.code Kin.code_mem, by
      change (𝟙 _ ⊗ₘ 𝟙 _) ≫ _ ≫ (𝟙 _ ⊗ₘ 𝟙 _) = _
      simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
      exact Category.comp_id (X := (⟨Structural.pair⟩ : Obj F₁)) _⟩

variable [Group K.Point]

/-- The total grade projector of the pair, `W_a(V V) = Σ_b P̂_b ⊗ P̂_(b⁻¹ a)`. -/
def pairGrade (d : ℕ) (a : K.Point) : K.strandC χ ⊗ K.strandC χ ⟶ K.strandC χ ⊗ K.strandC χ :=
  ∑ b, K.projC χ d b ⊗ₘ K.projC χ d (b⁻¹ * a)

/-- **The grading by positions: COPY preserves the total grade**: `P̂_a Δ = Δ W_a(V V)`. -/
def NaturalCopy (d : ℕ) : Prop :=
  ∀ a, K.projC χ d a ≫ K.copyC χ copy_mem = K.copyC χ copy_mem ≫ K.pairGrade χ d a

/-- **The grading by positions: the unit preserves the total grade**: `η P̂_a = [a = 1] η`. -/
def NaturalUnit (unit_mem : (fun (_ : Fin (F₁.dim ())) (_ : Unit) => (1 : ℂ)) ∈
    F₁.homSpan .empty (.letter ())) (d : ℕ) : Prop :=
  ∀ a, K.inComponent χ (strandUnit Φ unit_mem) ≫ K.projC χ d a =
    if a = 1 then K.inComponent χ (strandUnit Φ unit_mem) else 0

end CodeOpeningData

end SymPlGH.Evaluation.Symmetric
