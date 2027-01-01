module

public import SymPlGH.Statement.ScalarLedgerPrograms

/-!
# Costed homomorphisms between two scalar ledgers

A homomorphism between the ledgers of two groups is compiled from its values at the torsion phases and
at the fixed free generators, as `ledgerHomProgram` does for an endomorphism: the image of a ledger is
the image of its phase times the product of the powers of the images of the generators. Powers of a
fixed ledger reduce the phase modulo its order and multiply the free exponents by the integer.

The two auxiliary programs `ledgerPhasePowerProgram` and `ledgerPowerProgram` are those of
SymPlGH/Statement/ScalarLedgerPrograms.lean (same repository, private there), stated for any group.
-/

@[expose] public section

namespace SymPlGH.UnitEquation

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped Classical

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ}
  {G' : Type} [CommGroup G'] [Fintype (CommGroup.torsion G')] {k' : ℕ}

/-- A fixed phase raised to an integer: the integer reduced modulo the order of the phase. -/
def ledgerPhasePowerProgram (a : CommGroup.torsion G') :
    Program ℤ (CommGroup.torsion G') intBitEncoding (finiteTypeBitEncoding (CommGroup.torsion G')) := by
  let period := orderOf a
  have live : (period : ℤ) ≠ 0 := by
    exact_mod_cast (isOfFinOrder_of_finite a).orderOf_pos.ne'
  let rem := (projectSecond intBitEncoding intBitEncoding).comp (fixedIntegerDivModProgram period live)
  let table := fixedFiniteValueTableProgram intBitEncoding (finiteTypeBitEncoding (CommGroup.torsion G'))
    ((List.range period).map Int.ofNat) (fun z => a ^ z) 1
  exact table.comp rem

/-- Running `ledgerPhasePowerProgram` on `z` returns `a ^ z`. -/
@[simp] theorem ledgerPhasePowerProgram_run (a : CommGroup.torsion G') (z : ℤ) :
    (ledgerPhasePowerProgram a).run z = a ^ z := by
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
  rw [ledgerPhasePowerProgram, Program.comp_run, Program.comp_run, fixedIntegerDivModProgram_run,
    projectSecond_run, fixedFiniteValueTableProgram_mem _ _ _ _ _ _ listed]
  exact zpow_mod_orderOf a z

/-- A fixed ledger raised to an integer. -/
def ledgerPowerProgram (a : ScalarLedger G' k') :
    Program ℤ (ScalarLedger G' k') intBitEncoding (scalarLedgerBits G' k') :=
  (ledgerPhasePowerProgram a.1).fanout (vectorFixedIntegerPrograms intBitEncoding k' fun i =>
    integerMultiplication.comp ((Program.identity intBitEncoding).fanout
      (constant intBitEncoding intBitEncoding (a.2.toAdd i))))

/-- Running `ledgerPowerProgram` on `z` returns `a ^ z`. -/
@[simp] theorem ledgerPowerProgram_run (a : ScalarLedger G' k') (z : ℤ) :
    (ledgerPowerProgram a).run z = a ^ z := by
  apply Prod.ext
  · exact ledgerPhasePowerProgram_run a.1 z
  · rfl

/-- **A homomorphism between two ledgers as a program**, from its values at the phases and at the free
generators. -/
def ledgerMapProgram (f : ScalarLedger G k →* ScalarLedger G' k') :
    Program (ScalarLedger G k) (ScalarLedger G' k') (scalarLedgerBits G k) (scalarLedgerBits G' k') := by
  let readPhase : Program (ScalarLedger G k) (CommGroup.torsion G) (scalarLedgerBits G k)
      (finiteTypeBitEncoding (CommGroup.torsion G)) :=
    projectFirst (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)
  let phase := (ofFiniteDomain (finiteTypeBitEncoding (CommGroup.torsion G)) (scalarLedgerBits G' k')
    (fun t => f (t, 1))).comp readPhase
  let row : Program (ScalarLedger G k) (Fin k → ℤ) (scalarLedgerBits G k) (integerVectorEncoding k) :=
    projectSecond (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)
  let powers := fixedLedgerProduct (scalarLedgerBits G k) (List.ofFn fun i =>
    (ledgerPowerProgram (f (ledgerUnitGenerator i))).comp ((integerVectorGet k i).comp row))
  exact multiplyLedgerProgram.comp (phase.fanout powers)

/-- Running `ledgerMapProgram` on `u` returns `f u`. -/
@[simp] theorem ledgerMapProgram_run (f : ScalarLedger G k →* ScalarLedger G' k') (u : ScalarLedger G k) :
    (ledgerMapProgram f).run u = f u := by
  let row : Program (ScalarLedger G k) (Fin k → ℤ) (scalarLedgerBits G k) (integerVectorEncoding k) :=
    projectSecond (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)
  let piece (i : Fin k) : Program (ScalarLedger G k) (ScalarLedger G' k') (scalarLedgerBits G k)
      (scalarLedgerBits G' k') :=
    (ledgerPowerProgram (f (ledgerUnitGenerator i))).comp ((integerVectorGet k i).comp row)
  change f (u.1, 1) * (fixedLedgerProduct (scalarLedgerBits G k) (List.ofFn piece)).run u = f u
  rw [fixedLedgerProduct_run, List.map_ofFn, List.prod_ofFn]
  have read (i : Fin k) : (piece i).run u = f ((ledgerUnitGenerator i) ^ u.2.toAdd i) :=
    (ledgerPowerProgram_run _ _).trans (map_zpow _ _ _).symm
  calc
    _ = f (u.1, 1) * f (∏ i, (ledgerUnitGenerator i : ScalarLedger G k) ^ u.2.toAdd i) := by
      rw [map_prod]
      exact congrArg (f (u.1, 1) * ·) (Finset.prod_congr rfl fun i _ => read i)
    _ = _ := by rw [← map_mul, ledgerGenerator_product]

end

end SymPlGH.UnitEquation
