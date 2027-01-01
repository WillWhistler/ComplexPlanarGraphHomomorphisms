module

public import SymPlGH.Core.ScalarLedgerCoordinates
public import SymPlGH.Encoding.FiniteType
public import SymPlGH.Complexity.Structured.FixedIntegerDivision
public import SymPlGH.Complexity.Structured.FixedIntegerVectorCircuit
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable

/-!
# Costed arithmetic on integer ledgers with finite phases

Multiplication and division operate on the signed exponents.
An endomorphism uses its images of the torsion phases and of the
fixed free generators. Powers of a phase use a fixed modulus.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k

/-- The bit encoding of scalar ledgers: a torsion phase and an integer exponent vector. -/
abbrev scalarLedgerBits (G : Type) [CommGroup G] [Fintype (CommGroup.torsion G)] (k : ℕ) :
    BitEncoding (ScalarLedger G k) :=
  prodBitEncoding (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)

local notation "P" => finiteTypeBitEncoding T
local notation "W" => integerVectorEncoding k
local notation "L" => scalarLedgerBits G k

def combineLedgerProgram (phase : T × T → T)
    (coeff : Program (ℤ × ℤ) ℤ (prodBitEncoding intBitEncoding intBitEncoding) intBitEncoding) :
    Program (E × E) E (prodBitEncoding L L) L := by
  let left := projectFirst L L
  let right := projectSecond L L
  let phases := ((projectFirst P W).comp left).fanout ((projectFirst P W).comp right)
  let phaseOut := (ofFiniteDomain (prodBitEncoding P P) P phase).comp phases
  let first := (projectSecond P W).comp left
  let second := (projectSecond P W).comp right
  let exponents := vectorFixedIntegerPrograms (prodBitEncoding L L) k fun i =>
    coeff.comp (((integerVectorGet k i).comp first).fanout ((integerVectorGet k i).comp second))
  exact phaseOut.fanout exponents

/-- Multiply compressed values without expanding any field power. -/
def multiplyLedgerProgram : Program (E × E) E (prodBitEncoding L L) L :=
  combineLedgerProgram (fun ab => ab.1 * ab.2) integerAddition

/-- The multiplication program computes the product of two ledgers. -/
@[simp] theorem multiplyLedgerProgram_run (a b : E) :
    multiplyLedgerProgram.run (a,b) = a * b := rfl

/-- Form the quotient without expanding either field value. -/
def divideLedgerProgram : Program (E × E) E (prodBitEncoding L L) L :=
  combineLedgerProgram (fun ab => ab.1 / ab.2) integerSubtraction

/-- The program divides two ledger entries. -/
@[simp] theorem divideLedgerProgram_run (a b : E) :
    divideLedgerProgram.run (a,b) = a / b := rfl

def fixedPhasePowerProgram (a : T) : Program ℤ T intBitEncoding P := by
  let period := orderOf a
  have live : (period : ℤ) ≠ 0 := by
    exact_mod_cast (isOfFinOrder_of_finite a).orderOf_pos.ne'
  let rem := (projectSecond intBitEncoding intBitEncoding).comp (fixedIntegerDivModProgram period live)
  let table := fixedFiniteValueTableProgram intBitEncoding P
    ((List.range period).map Int.ofNat) (fun z => a^z) 1
  exact table.comp rem

@[simp] theorem fixedPhasePowerProgram_run (a : T) (z : ℤ) :
    (fixedPhasePowerProgram a).run z = a^z := by
  let period := orderOf a
  have positive : 0 < period := (isOfFinOrder_of_finite a).orderOf_pos
  have live : (period : ℤ) ≠ 0 := by exact_mod_cast positive.ne'
  have residue := Int.emod_nonneg z live
  have below := Int.emod_lt_of_pos z (by exact_mod_cast positive : (0 : ℤ) < period)
  have listed : z % (period : ℤ) ∈ (List.range period).map Int.ofNat := by
    refine List.mem_map.mpr ⟨(z % (period : ℤ)).toNat, List.mem_range.mpr ?_, Int.toNat_of_nonneg residue⟩
    have read := Int.toNat_of_nonneg residue
    apply Int.ofNat_lt.mp
    rwa [read]
  rw [fixedPhasePowerProgram, Program.comp_run, Program.comp_run, fixedIntegerDivModProgram_run,
    projectSecond_run, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ listed]
  exact zpow_mod_orderOf a z

def fixedLedgerPowerProgram (a : E) : Program ℤ E intBitEncoding L :=
  (fixedPhasePowerProgram a.1).fanout (vectorFixedIntegerPrograms intBitEncoding k fun i =>
    integerMultiplication.comp ((Program.identity intBitEncoding).fanout
      (constant intBitEncoding intBitEncoding (a.2.toAdd i))))

@[simp] theorem fixedLedgerPowerProgram_run (a : E) (z : ℤ) :
    (fixedLedgerPowerProgram a).run z = a ^ z := by
  apply Prod.ext
  · exact fixedPhasePowerProgram_run a.1 z
  · rfl

/-- Raise a fixed ledger to a binary natural exponent. The phase
is periodic and the free exponents are multiplied by that numeral. -/
def fixedLedgerNaturalPowerProgram (a : E) : Program ℕ E natBitEncoding L :=
  (fixedLedgerPowerProgram a).comp naturalToInteger

/-- The power program for a fixed ledger computes its `n`-th power. -/
@[simp] theorem fixedLedgerNaturalPowerProgram_run (a : E) (n : ℕ) :
    (fixedLedgerNaturalPowerProgram a).run n = a ^ n := by
  rw [fixedLedgerNaturalPowerProgram,Program.comp_run,naturalToInteger_run,fixedLedgerPowerProgram_run,zpow_natCast]

/-- The positively oriented unit vector of one free generator. -/
def ledgerUnitGenerator (i : Fin k) : E := (1, Multiplicative.ofAdd (Pi.single i 1))

omit [Fintype ↥T] in
/-- A ledger is its torsion phase times the ordered generator powers. -/
theorem ledgerGenerator_product (u : E) :
    (u.1,1) * (∏ i, (ledgerUnitGenerator i : E) ^ u.2.toAdd i) = u := by
  apply Prod.ext
  · change u.1 * (MonoidHom.fst T (Multiplicative (Fin k → ℤ)))
      (∏ i, (ledgerUnitGenerator i : E) ^ u.2.toAdd i) = u.1
    simp [ledgerUnitGenerator]
  · change (MonoidHom.snd T (Multiplicative (Fin k → ℤ)))
      ((u.1,1) * ∏ i, (ledgerUnitGenerator i : E) ^ u.2.toAdd i) = u.2
    simp only [map_mul, map_prod, map_zpow]
    change 1 * (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ u.2.toAdd i) = u.2
    rw [one_mul]
    change (∏ i, (Multiplicative.ofAdd (Pi.single i (1 : ℤ))) ^ u.2.toAdd i).toAdd = u.2.toAdd
    rw [toAdd_prod]
    funext j
    simp [toAdd_zpow, Pi.single_apply, mul_ite]

/-- Multiply the ledgers of a fixed roster of programs at one input. -/
def fixedLedgerProduct {α : Type} (bits : BitEncoding α) :
    List (Program α E bits L) → Program α E bits L
  | [] => constant bits L 1
  | p :: ps => multiplyLedgerProgram.comp (p.fanout (fixedLedgerProduct bits ps))

/-- The product of a fixed list of ledger programs computes the product of their outputs. -/
@[simp] theorem fixedLedgerProduct_run {α : Type} (bits : BitEncoding α)
    (ps : List (Program α E bits L)) (a : α) :
    (fixedLedgerProduct bits ps).run a = (ps.map fun p => p.run a).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [fixedLedgerProduct, ih]

/-- Compile an endomorphism from its values at each torsion phase and
each free generator. The values used here are fixed with the palette. -/
def ledgerHomProgram (f : E →* E) : Program E E L L := by
  let readPhase : Program E T L P := projectFirst P W
  let phase := (ofFiniteDomain P L (fun t => f (t,1))).comp readPhase
  let row : Program E (Fin k → ℤ) L W := projectSecond P W
  let powers := fixedLedgerProduct L (List.ofFn fun i =>
    (fixedLedgerPowerProgram (f (ledgerUnitGenerator i))).comp ((integerVectorGet k i).comp row))
  exact multiplyLedgerProgram.comp (phase.fanout powers)

/-- The homomorphism program applies the given monoid homomorphism to a ledger. -/
@[simp] theorem ledgerHomProgram_run (f : E →* E) (u : E) :
    (ledgerHomProgram f).run u = f u := by
  let row : Program E (Fin k → ℤ) L W := projectSecond P W
  let piece (i : Fin k) : Program E E L L :=
    (fixedLedgerPowerProgram (f (ledgerUnitGenerator i))).comp ((integerVectorGet k i).comp row)
  change f (u.1,1) * (fixedLedgerProduct L (List.ofFn piece)).run u = f u
  rw [fixedLedgerProduct_run, List.map_ofFn, List.prod_ofFn]
  have read (i : Fin k) : (piece i).run u = f ((ledgerUnitGenerator i) ^ u.2.toAdd i) :=
    (fixedLedgerPowerProgram_run _ _).trans (map_zpow _ _ _).symm
  calc
    _ = f (u.1,1) * f (∏ i, (ledgerUnitGenerator i : E) ^ u.2.toAdd i) := by
      rw [map_prod]
      exact congrArg (f (u.1,1) * ·) (Finset.prod_congr rfl fun i _ => read i)
    _ = _ := by rw [← map_mul, ledgerGenerator_product]

end
end SymPlGH.UnitEquation
