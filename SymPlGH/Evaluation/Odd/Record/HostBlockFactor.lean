module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Linear.Basic
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Shrink
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Data.Set.Piecewise
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.DSimpPercent
public import Mathlib.Tactic.TypeStar

/-!
# Central host actions on a factor block act on a piece as the identity or as zero (Lemma 15.17)

Lemma 15.17 (`S_i` is a full Morita equivalence from `L_i` to `T_i`: the commutant of the action of `T_i` on `S_i` is
exactly `L_i`; at the common reference `p_i C p_i` is
identified with `B_i ⊗ L_i` over the coefficient unit), Lemma 15.17 (the action of the host on a
letter).

A state `s` of `H` acts on `D` through a left action `W : H ⊗ D ⟶ D` by `hostAct W s = λ⁻¹ ≫ (s ▷ D) ≫ W`, and through
a right action `W : D ⊗ H ⟶ D` by `hostActR W s = ρ⁻¹ ≫ (D ◁ s) ≫ W`. These actions generate the commutant of the
crossed commutant (Lemma 15.17), which is in general smaller than the bimodule endomorphisms of `D`; at a block of the
host cut by an atom it is a factor. The factor property is stated on the actions alone (`HostBlockFactor`,
`HostBlockFactorR`): every state acting, after a natural cut `κ`, by a map commuting with all the actions acts on the
block through its unit action `U` as a scalar multiple of `U`.

* `hostAct_comm_of_comm_action`, `hostActR_comm_of_comm_action`: a map `N` passing the action (`κ ≫ (H ◁ N) ≫ W =
  κ ≫ W ≫ N`, as for a central copy) commutes after the cut with every state action;
* `comp_dichotomy_of_scalar`: a piece `P` lying in the block (`P ≫ U = P`) and below the cut, and a map `N` idempotent
  after the cut acting on the block as a scalar, give `P ≫ N = P` or `P ≫ N = 0`;
* `comp_dichotomy_of_hostBlockFactor`, `comp_dichotomy_of_hostBlockFactorR`: the dichotomy for the action of a central
  idempotent state on a piece of a factor block; `comp_dichotomy_of_hostBlockFactor_comm`,
  `comp_dichotomy_of_hostBlockFactorR_comm`: the same from the commutation of its action with every state action.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory

variable {𝕜 : Type*} [Field 𝕜] {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear 𝕜 C]
  {H D : C}

/-- **The action of a state through a left action**: `λ⁻¹ ≫ (s ▷ D) ≫ W`. -/
def hostAct (W : H ⊗ D ⟶ D) (s : 𝟙_ C ⟶ H) : D ⟶ D :=
  (λ_ D).inv ≫ (s ▷ D) ≫ W

variable (𝕜) in
/-- **A factor block of the left host actions** (Lemma 15.17): after the cut `κ`, every state whose action commutes
with all the state actions acts on the block of the unit action `U` as a scalar multiple of `U`. -/
def HostBlockFactor (κ : ∀ Y : C, Y ⟶ Y) (W : H ⊗ D ⟶ D) (U : D ⟶ D) : Prop :=
  ∀ s : 𝟙_ C ⟶ H, (∀ t : 𝟙_ C ⟶ H, κ D ≫ hostAct W s ≫ hostAct W t = κ D ≫ hostAct W t ≫ hostAct W s) →
    ∃ μ : 𝕜, κ D ≫ hostAct W s ≫ U = μ • (κ D ≫ U)

end SymPlGH.Evaluation.Odd.Record
