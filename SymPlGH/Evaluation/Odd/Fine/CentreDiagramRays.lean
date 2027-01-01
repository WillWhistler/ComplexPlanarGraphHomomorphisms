module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastCut
public import SymPlGH.Evaluation.Odd.Structure.VacuumCentreFibre
public import SymPlGH.Evaluation.Symmetric.SeparabilityCarriage
public import SymPlGH.Evaluation.Odd.Structure.NativeSpan

/-!
# The powers of the diagram of Lemma 15.17 from an actual reading (Lemma 15.17)

Lemma 15.17, Lemma 17.24 (any number of
occurrences gives one actual tensor followed by a fixed linear reading).

In an ambient monoidal dagger category with an actual class:

* `centreW d m η c`: the diagram `Z m^* (Z ⊗ Z) m Z` of a product `m`, a unit `η` and a self-passage `c`, with `Z` the
  separability projection `sepMorW d m η c`;
* `sepMorW_mem`, `centreW_mem`: they are actual when `m`, `η` and `c` are;
* `centreW_smul_smul`: for multiples `a m`, `b η` the diagram is a multiple of the diagram of `m`, `η`;
* `finitePowerRays_centreDiagram_of_reading`: **the reading in a super fibre of the diagram `G` of a Frobenius
  algebra has finite power rays** when an injective multiplicative reading of its endomorphisms carries `G` to a
  multiple of an actual `centreW`, at whole finite type (`ActualFiniteRays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Frames
open SymPlGH.Evaluation.Symmetric (sepMorW UnitarySuperFibre)

universe u v u' v'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The diagram of Lemma 15.17 of a product, a unit and a self-passage** (Lemma 15.17):
`Z m^* (Z ⊗ Z) m Z` with `Z` the
separability projection. -/
def centreW (d : MonoidalDagger C) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) : X ⟶ X :=
  sepMorW d m η c ≫ d.adjoint m ≫ (sepMorW d m η c ⊗ₘ sepMorW d m η c) ≫ m ≫ sepMorW d m η c

variable (act : ActualClass d)

/-- **The separability projection of actual maps is actual.** -/
theorem sepMorW_mem {X : C} {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X} {c : X ⊗ X ⟶ X ⊗ X} (hm : m ∈ act.actual)
    (hη : η ∈ act.actual) (hc : c ∈ act.actual) : sepMorW d m η c ∈ act.actual := by
  unfold sepMorW
  exact act.comp_mem (ActualClass.leftUnitor_inv_mem (act := act) X)
    (act.comp_mem (act.whiskerRight_mem X (act.comp_mem hη (act.adjoint_mem hm)))
      (act.comp_mem (act.associator_mem X X X) (act.comp_mem (act.whiskerLeft_mem X (act.comp_mem hc hm)) hm)))

/-- **The diagram of Lemma 15.17 of actual maps is actual.** -/
theorem centreW_mem {X : C} {m : X ⊗ X ⟶ X} {η : 𝟙_ C ⟶ X} {c : X ⊗ X ⟶ X ⊗ X} (hm : m ∈ act.actual)
    (hη : η ∈ act.actual) (hc : c ∈ act.actual) : centreW d m η c ∈ act.actual := by
  have hZ := sepMorW_mem act hm hη hc
  unfold centreW
  exact act.comp_mem hZ (act.comp_mem (act.adjoint_mem hm)
    (act.comp_mem (Detectors.Alpha.actual_tensorHom act hZ hZ) (act.comp_mem hm hZ)))

omit act in
/-- **The diagram of Lemma 15.17 of multiples of a product and a unit** is a multiple of the diagram. -/
theorem centreW_smul_smul (a b : ℂ) {X : C} (m : X ⊗ X ⟶ X) (η : 𝟙_ C ⟶ X) (c : X ⊗ X ⟶ X ⊗ X) :
    centreW d (a • m) (b • η) c =
      ((b * (starRingEnd ℂ) a * a * a) ^ 4 * (starRingEnd ℂ) a * a) • centreW d m η c := by
  have hadj : d.adjoint (a • m) = (starRingEnd ℂ) a • d.adjoint m := LinearMap.map_smulₛₗ _ _ _
  unfold centreW
  rw [sepMorW_smul_smul, hadj]
  simp only [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  first | refine congrArg (fun t => t • _) ?_ | congr 1
  ring

variable {S : Type u'} [Category.{v'} S] [MonoidalCategory S] [SymmetricCategory S] [Preadditive S] [Linear ℂ S]
  [MonoidalPreadditive S] [MonoidalLinear ℂ S] {e : MonoidalDagger S}

end SymPlGH.Evaluation.Odd.Fine
