module

public import SymPlGH.Decision.Compile.Bal.OddCol.BridgePlace
public import SymPlGH.Decision.Loops.Cut.OddW
public import SymPlGH.Decision.Bounded.PairDims

/-!
# The bridges of the odd column supply

Section 44 (there are at most `k` simple units, joined by the nonzero corners of `W, W^∨`; the connected parts
are the components of `C`, one unit `o` is chosen in each part, and the bridges are cut paths `D_i` from `o`
to `i` with their duals `D'_i` and the normalized cups), at the inputs of the odd column supply: the letters
`W` of the natural category of the detectors with a splitting of its unit into simple units (`oddUs`); a
chosen unit in each component of the graph of nonzero cut letters and cut chains (`oddOrg`); the bridges of
all simple units (`oddUB`), realized by the realization of the ranges of the natural category
(`oddBridges`). A realized bridge has at most `max 1 p ^ m · k` coordinates, `m` the number of
simple units, `p` the bound on the realized letters and chains and `k` the size of the reference
(`card_bDb_le`, Section 44).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Tensor.Symmetry
open SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Branch SymPlGH.Decision.Run SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal.OddPal

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  (rows : ∀ X : C, d.toComplexDagger.RowState X) (fin : ∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y))
  {Od : OddDetectorData d} {hL hR : ℕ} (W : OddW Od hL hR)

/-- **A splitting of the unit of the natural category into simple units** (Section 44). -/
def oddUs : UnitSplit (naturalDagger Od.Xs) :=
  Classical.choose (exists_unitSplit (naturalRowState Od.Xs rows) (natural_finiteDimensional Od.Xs fin))

/-- **The chosen unit of the component of a simple unit** (Section 44): one unit `o` in each part. -/
def oddOrg (a : Fin (oddUs (Od := Od) rows fin).m) : Fin (oddUs (Od := Od) rows fin).m :=
  Quot.out ((fullGraph W.toLetterData (oddUs rows fin)).connectedComponentMk a)

/-- Each unit lies in the same connected component as its chosen unit. -/
theorem oddOrg_mk (a : Fin (oddUs (Od := Od) rows fin).m) :
    (fullGraph W.toLetterData (oddUs rows fin)).connectedComponentMk (oddOrg rows fin W a) =
      (fullGraph W.toLetterData (oddUs rows fin)).connectedComponentMk a :=
  Quot.out_eq _

/-- Every unit of the odd column is joined to its origin. -/
theorem oddOrg_reach (a : Fin (oddUs (Od := Od) rows fin).m) :
    (fullGraph W.toLetterData (oddUs rows fin)).Reachable a (oddOrg rows fin W a) :=
  (SimpleGraph.ConnectedComponent.eq.1 (oddOrg_mk rows fin W a)).symm

/-- The origin of every unit of the odd column is its own origin. -/
theorem oddOrg_fix (a : Fin (oddUs (Od := Od) rows fin).m) :
    oddOrg rows fin W (oddOrg rows fin W a) = oddOrg rows fin W a :=
  congrArg Quot.out (oddOrg_mk rows fin W a)

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-! ### Sizes -/

section Sizes

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

variable {d' : MonoidalDagger C} {hL' hR' : ℕ} (L : LetterData d' hL' hR') (Us : UnitSplit d') (a₀ : Fin Us.m)

end Sizes

/-! ### Sizes at the inputs of the odd column supply -/

section InputSizes

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G)

end InputSizes

end SymPlGH.Decision.Compile.Bal.OddCol
