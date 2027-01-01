module

public import SymPlGH.Decision.Spaces.Graded.GInputs
public import SymPlGH.Decision.Spaces.Graded.TransportPres

/-!
# Graded checks over a family of generators with the same members

See Section 44. Graded checks and input letters over a family of generators are graded checks and input
letters over any family with the same members (`GradedChecks.mono`, `GradedInputs.mono`): the same factors, strings,
input letters, their objects and scalars by definition; the same grading letters with their cups, the wraps presented
by the same words, weights and maps; the same objects `B_r` and scalars `κ_r`, and the same rules and embeddings up to
the identifications of the strands (`GLetS.ofGens_*`, `GradedChecks.ofGens_*`, `GradedInputs.ofGens_*`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Graded

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces SymPlGH.Tensor.Symmetry
open PObj

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {κ Λ : Type} {R : κ → C} {D : Λ → C}
  {G₁ G₂ : ∀ X Y : Word (Λ ⊕ κ), Set (real (gl R D) X ⟶ real (gl R D) Y)}

/-- Two families of generators containing each other are equal. -/
theorem gens_eq_of_subset (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) (hG' : ∀ X Y, G₂ X Y ⊆ G₁ X Y) : G₁ = G₂ :=
  funext fun X => funext fun Y => (hG X Y).antisymm (hG' X Y)

/-- Equal generator families are contained in each other. -/
theorem gens_subset_of_eq (h : G₁ = G₂) : ∀ X Y, G₁ X Y ⊆ G₂ X Y := by
  subst h; exact fun _ _ => subset_rfl

/-! ### Grading letters -/

/-- **A grading letter over an equal family of generators**: the same grading, cups and snakes, the wraps presented
with the same data. -/
@[reducible] def GLetS.ofGens (h : G₁ = G₂) (a : GLetS (d := d) G₁) : GLetS (d := d) G₂ where
  g := a.g
  W := ⟨a.W.unit.mono (gens_subset_of_eq h), fun l => (a.W.letter l).mono (gens_subset_of_eq h)⟩
  hW := ⟨a.hW.rhoU.mono (gens_subset_of_eq h), a.hW.ellU.mono (gens_subset_of_eq h),
    fun l => (a.hW.rhoL l).mono (gens_subset_of_eq h), fun l => (a.hW.ellL l).mono (gens_subset_of_eq h)⟩
  hG := by subst h; exact a.hG
  cupR := a.cupR
  snake := a.snake
  cupR_mem := a.cupR_mem.mono (gens_subset_of_eq h)
  snake2 := a.snake2

/-! ### Rules and checks -/

/-- The rules over an equal family of generators. -/
def GRules.ofGens (h : G₁ = G₂) {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G₁} (Rs : GRules ltr) :
    GRules (fun a => (ltr a).ofGens h) := by
  subst h; exact Rs

section RulesOfGens

variable (h : G₁ = G₂) {Φ : Factors} {ltr : GLetter Φ.n → GLetS (d := d) G₁} (Rs : GRules ltr) (r : Rule Φ.n)
  (hr : r.Legal Φ)
/-- Changing to an equal generator family enlarges the rule objects. -/
theorem GRules.ofGens_B : (Rs.ofGens h).B r hr = (Rs.B r hr).mono (gens_subset_of_eq h) := by
  subst h; rfl


end RulesOfGens

/-- **The graded checks over an equal family of generators**, with the same factors. -/
@[reducible] def GradedChecks.ofGens (h : G₁ = G₂) (gc : GradedChecks (d := d) G₁) : GradedChecks (d := d) G₂ where
  Φ := gc.Φ
  ltr a := (gc.ltr a).ofGens h
  Rs := gc.Rs.ofGens h
  nchecks := by subst h; exact gc.nchecks
  overlap := by subst h; exact gc.overlap

/-- **Graded checks over a family of generators are graded checks over any family with the same members.** -/
def GradedChecks.mono (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) (hG' : ∀ X Y, G₂ X Y ⊆ G₁ X Y)
    (gc : GradedChecks (d := d) G₁) : GradedChecks (d := d) G₂ :=
  gc.ofGens (gens_eq_of_subset hG hG')

/-! ### Input letters -/

/-- **The input letters over an equal family of generators**: the same letters, objects, strings and scalars, the
presented objects with the same data and the same embeddings (`GradedInputs.ofGens_e`). -/
@[reducible] def GradedInputs.ofGens (h : G₁ = G₂) {gc : GradedChecks (d := d) G₁} (inp : GradedInputs G₁ gc) :
    GradedInputs G₂ (gc.ofGens h) where
  ι := inp.ι
  Z := inp.Z
  A z := (inp.A z).mono (gens_subset_of_eq h)
  v := inp.v
  v_valid := inp.v_valid
  e z := by subst h; exact inp.e z
  c := inp.c
  c_pos := inp.c_pos
  e_iso z := by subst h; exact inp.e_iso z
  proj z := by subst h; exact inp.proj z

/-- **Input letters over a family of generators are input letters over any family with the same members.** -/
def GradedInputs.mono (hG : ∀ X Y, G₁ X Y ⊆ G₂ X Y) (hG' : ∀ X Y, G₂ X Y ⊆ G₁ X Y) {gc : GradedChecks (d := d) G₁}
    (inp : GradedInputs G₁ gc) : GradedInputs G₂ (gc.mono hG hG') :=
  inp.ofGens (gens_eq_of_subset hG hG')

end SymPlGH.Decision.Spaces.Graded
