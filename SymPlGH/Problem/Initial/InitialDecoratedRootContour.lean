module

public import SymPlGH.Problem.DecoratedRootSplice
public import SymPlGH.Source.Map.MapOrbitPortListCyclicRow
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import SymPlGH.Complexity.Structured.FramedListFirstIndex
public import SymPlGH.Complexity.Structured.FramedListAttachRetained
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Problem.TwoSorted.TwoSortedConnectedBranchMachine

/-!
# Retain geometric flags at every original root

The root word starts at the site decoder. Its remaining slots
read the original forward star. The black projection recovers
the physical roster while keeping the two-colour cut addresses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Source SymPlGH.Source.MapCode SymPlGH.Source.Permutation
open SymPlGH.Complexity.Structured SymPlGH.TwoSorted

abbrev N_initialDecoratedRootContour := natBitEncoding
abbrev L_initialDecoratedRootContour := listBitEncoding N_initialDecoratedRootContour
abbrev W_initialDecoratedRootContour := listBitEncoding physicalRootPortBits
abbrev Bits_initialDecoratedRootContour := listBitEncoding boolBitEncoding
abbrev InitialDecoratedRootContour.Tagged := prodBitEncoding N_initialDecoratedRootContour L_initialDecoratedRootContour
open InitialDecoratedRootContour
abbrev InitialDecoratedRootContour.Read := prodBitEncoding Tagged (prodBitEncoding N_initialDecoratedRootContour Bits_initialDecoratedRootContour)

def decorateRoot : Program ((ℕ × List ℕ) × (ℕ × List Bool)) (List DecoratedRootSlot) Read W_initialDecoratedRootContour := by
  let tagged := projectFirst Tagged (prodBitEncoding N_initialDecoratedRootContour Bits_initialDecoratedRootContour)
  let controls := projectSecond Tagged (prodBitEncoding N_initialDecoratedRootContour Bits_initialDecoratedRootContour)
  let row := (reverseFramedList N_initialDecoratedRootContour).comp ((projectSecond N_initialDecoratedRootContour L_initialDecoratedRootContour).comp tagged)
  let index := (projectFirst N_initialDecoratedRootContour L_initialDecoratedRootContour).comp tagged
  let left := (projectFirst N_initialDecoratedRootContour Bits_initialDecoratedRootContour).comp controls
  let colour := (projectSecond N_initialDecoratedRootContour Bits_initialDecoratedRootContour).comp controls
  let shade := selectFramedListGetD boolBitEncoding false
  let shades := (mapFramedList shade).comp ((attachRetainedToFramedList N_initialDecoratedRootContour Bits_initialDecoratedRootContour).comp (row.fanout colour))
  let whiteLead := (firstIndexFramedList boolBitEncoding).comp ((constant Read boolBitEncoding true).fanout shades)
  let rightStart := add.comp (whiteLead.fanout (constant Read N_initialDecoratedRootContour 1))
  let start := (selectByBool N_initialDecoratedRootContour).comp ((lessThan.comp (index.fanout left)).fanout
    ((constant Read N_initialDecoratedRootContour 1).fanout rightStart))
  let split := (splitAtFramedList N_initialDecoratedRootContour).comp (start.fanout row)
  let based := (appendFramedList N_initialDecoratedRootContour).comp
    (((projectSecond L_initialDecoratedRootContour L_initialDecoratedRootContour).comp split).fanout ((projectFirst L_initialDecoratedRootContour L_initialDecoratedRootContour).comp split))
  let decoder := (singletonFramedList physicalRootPortBits).comp ((constant Read boolBitEncoding true).fanout index)
  let flag := (constant N_initialDecoratedRootContour boolBitEncoding false).fanout (Program.identity N_initialDecoratedRootContour)
  exact (appendFramedList physicalRootPortBits).comp (decoder.fanout ((mapFramedList flag).comp based))

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)

abbrev Input_initialDecoratedRootContour := FieldedNonzeroConnectedInput R
abbrev InitialDecoratedRootContour.source (x : Input_initialDecoratedRootContour R) := x.val.val.val.val.graph

def InitialDecoratedRootContour.graphProgram : Program (Input_initialDecoratedRootContour R) PlaneInput (fieldedNonzeroConnectedInputBits R) publicInputBits :=
  (fieldedGraphProgram P).comp
    ((projectFirst (fieldedInputBits P) N_initialDecoratedRootContour).comp
      ((Program.eraseSubtype (prodBitEncoding (fieldedInputBits P) N_initialDecoratedRootContour) (HasCheckerboardSeed P)).comp
        ((Program.eraseSubtype (seededCheckerboardInputBits P) (HasEvenCheckerboardLaw R)).comp
          (fieldedNonzeroConnectedSeedProgram R))))

/-- Emit the original positioned sites and their old two-colour
rotation rows in the original public numbering. -/
def fieldedInitialDecoratedRootContourProgram :
    Program (Input_initialDecoratedRootContour R) (List (List DecoratedRootSlot)) (fieldedNonzeroConnectedInputBits R) (listBitEncoding W_initialDecoratedRootContour) := by
  let ordinary := Program.ofPolytime publicInputBits SymPlGH.GHStatement.publicInputBits.toFinEncoding
    PlaneInput.toOrdinaryInput PlaneInput.toOrdinaryBitized_polytime
  let plain := ordinary.comp (graphProgram R)
  let site := publicSiteDartRowsProgram.comp plain
  let left := unaryToBinary.comp (GraphCode.leftCountProgram.comp
      (PlaneInput.publicToNumericProgram.comp (graphProgram R)))
  let colour := (projectSecond L_initialDecoratedRootContour Bits_initialDecoratedRootContour).comp
    (numberedExteriorSiteDataProgram.comp (publicExteriorMapTablesProgram.comp plain))
  let tagged := (enumerateFramedList L_initialDecoratedRootContour).comp site
  exact (mapFramedList decorateRoot).comp ((attachRetainedToFramedList Tagged (prodBitEncoding N_initialDecoratedRootContour Bits_initialDecoratedRootContour)).comp
    (tagged.fanout (left.fanout colour)))

/-- The decorated root contour of a site. -/
def initialDecoratedRootContour (x : Input_initialDecoratedRootContour R) (v : PublicExteriorSite (source R x)) : List DecoratedRootSlot :=
  (true,(finSumFinEquiv v).val) :: (initialMountedRootDarts R x v).map (fun d => (false,d.val))

private theorem idxOf_true_map_eq_findIdx {A : Type} (row : List A) (shade : A → Bool) :
    (row.map shade).idxOf true = row.findIdx shade := by
  rw [List.idxOf,List.findIdx_map]
  exact congrArg (fun test => row.findIdx test) (by
    funext d
    change (shade d == true) = shade d
    cases shade d <;> rfl)

attribute [local irreducible] publicBoundaryDiscMap publicSiteDartRow

end SymPlGH.Record
