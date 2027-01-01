module

public import SymPlGH.Problem.Native.NativeHostCornerMoves
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance
public import SymPlGH.Core.Checkerboard.CheckerboardSourceCubeProduct
public import SymPlGH.Statement.ScalarLedgerPrograms
public import SymPlGH.Complexity.Structured.NaturalDivision

/-!
# Write the degree-two scale correction in exact coordinates

The retained-leg count multiplies each free exponent. The torsion
part uses a fixed table after reducing that same count modulo the
order of the finite group of phases.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open SymPlGH.CopyPartition Matrix
open scoped Classical Matrix

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k
local notation "P" => finiteTypeBitEncoding T
local notation "W" => integerVectorEncoding k
local notation "N" => natBitEncoding

/-- The old correction, the actual passage scale, and the number
of times the old word traverses a retained COPY leg. -/
abbrev DegreeTwoLedgerInput (G : Type) [CommGroup G] (k : ℕ) :=
  (ScalarLedger G k × ScalarLedger G k) × ℕ

/-- The bit encoding of `DegreeTwoLedgerInput G k`. -/
abbrev degreeTwoLedgerInputBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (DegreeTwoLedgerInput G k) :=
  prodBitEncoding (prodBitEncoding (scalarLedgerBits G k) (scalarLedgerBits G k)) N

local notation "I" => degreeTwoLedgerInputBits G k
local notation "In" => DegreeTwoLedgerInput G k

def phaseKeys : List ((T × T) × ℕ) :=
  (Finset.univ : Finset (T × T)).toList.flatMap fun used =>
    (List.range (Fintype.card T)).map fun steps => (used,steps)

def correctPhase (key : (T × T) × ℕ) : T := key.1.1 / key.1.2 ^ key.2

/-- Apply the scale correction without expanding any field power. -/
def degreeTwoLedgerCorrectionProgram : Program In E I L := by
  let old := projectFirst L L |>.comp (projectFirst (prodBitEncoding L L) N)
  let step := projectSecond L L |>.comp (projectFirst (prodBitEncoding L L) N)
  let count := projectSecond (prodBitEncoding L L) N
  let cardinal := constant I N (Fintype.card T)
  let remainder := (projectSecond N N).comp (naturalDivMod.comp (count.fanout cardinal))
  let phaseKey := ((projectFirst P W).comp old).fanout ((projectFirst P W).comp step)
  let phase := (fixedFiniteValueTableProgram (prodBitEncoding (prodBitEncoding P P) N) P
    (phaseKeys (G := G)) correctPhase 1).comp (phaseKey.fanout remainder)
  let oldRow := (projectSecond P W).comp old
  let stepRow := (projectSecond P W).comp step
  let exponent := naturalToInteger.comp count
  let row := vectorFixedIntegerPrograms I k fun i =>
    let written := (integerVectorGet k i).comp oldRow
    let added := (integerVectorGet k i).comp stepRow
    let times := integerMultiplication.comp (exponent.fanout added)
    integerSubtraction.comp (written.fanout times)
  exact phase.fanout row

/-- The scale correction of a degree-two move is `coefficient / scale ^ visits`. -/
@[simp] theorem degreeTwoLedgerCorrectionProgram_run (coefficient scale : E) (visits : ℕ) :
    degreeTwoLedgerCorrectionProgram.run ((coefficient,scale),visits) = coefficient / scale^visits := by
  apply Prod.ext
  · change (fixedFiniteValueTableProgram (prodBitEncoding (prodBitEncoding P P) N) P
      (phaseKeys (G := G)) correctPhase 1).run _ = _
    simp only [Program.fanout_run,Program.comp_run,projectSecond_run,constant_run,naturalDivMod_run]
    change (fixedFiniteValueTableProgram (prodBitEncoding (prodBitEncoding P P) N) P
      (phaseKeys (G := G)) correctPhase 1).run ((coefficient.1,scale.1),visits % Fintype.card T) = _
    have member : ((coefficient.1,scale.1),visits % Fintype.card T) ∈ phaseKeys (G := G) := by
      apply List.mem_flatMap.mpr
      exact ⟨(coefficient.1,scale.1),by simp,List.mem_map.mpr
        ⟨visits % Fintype.card T,List.mem_range.mpr (Nat.mod_lt _ Fintype.card_pos),rfl⟩⟩
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ member,correctPhase,pow_mod_card]
    rfl
  · apply Multiplicative.toAdd.injective
    funext i
    rw [← zpow_natCast scale visits]
    rfl

end SymPlGH.TwoSorted
