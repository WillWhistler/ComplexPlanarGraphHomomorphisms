module

public import SymPlGH.Problem.ProbeCoordinateProgram
public import SymPlGH.Core.Finite.FinitePowerTableCalibration
public import SymPlGH.Problem.CaiChen.CaiChenEntryOracleRecurrence

/-!
# Exact normalization of a ledger entry oracle

The reference assignment is in the record support. Use only
the phase of the quotient when finite pointwise power rays
force its free exponents to vanish.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Statement UnitEquation Complexity Complexity.Structured Problem.CaiChen
open scoped Classical

noncomputable section

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {d k : ℕ}
variable (P : Presentation d)

local notation "T" => CommGroup.torsion G
local notation "E" => ScalarLedger G k
local notation "L" => scalarLedgerBits G k

def normalizedLedgerEntryProgram (evaluate : E →* P.Kˣ) :
    Program (Option E × E) P.K (prodBitEncoding (optionBitEncoding L) L) P.bitEncoding := by
  let word := optionBitEncoding L
  let input := prodBitEncoding word L
  let phase := finiteTypeBitEncoding T
  let readPhase := (ofFiniteDomain phase P.bitEncoding
    (fun t : T => (evaluate (t,1) : P.K))).comp (projectFirst phase (integerVectorEncoding k))
  let entry := projectFirst word L
  let base := projectSecond word L
  let ratio := divideLedgerProgram.comp (((optionGetD L 1).comp entry).fanout base)
  exact (selectByBool P.bitEncoding).comp (((optionIsSome L).comp entry).fanout
    ((readPhase.comp ratio).fanout (constant input P.bitEncoding 0)))

private theorem normalizedLedgerEntryProgram_exact (evaluate : E →* P.Kˣ)
    (faithful : Function.Injective evaluate) (entry : Option E) (base : E)
    (torsion : ∀ u, entry = some u →
      IsOfFinOrder ((evaluate u : P.K) / (evaluate base : P.K))) :
    (normalizedLedgerEntryProgram P evaluate).run (entry, base) =
      probeCoordinateValue evaluate entry / (evaluate base : P.K) := by
  cases entry with
  | none => simp [normalizedLedgerEntryProgram, probeCoordinateValue]
  | some u =>
    let read := (Units.coeHom P.K).comp evaluate
    have inj : Function.Injective read := Units.val_injective.comp faithful
    have order : IsOfFinOrder (u/base) :=
      inj.isOfFinOrder_iff.mp (by rw [map_div]; exact torsion u rfl)
    have free : (u/base).2 = 1 := (isOfFinOrder_iff_eq_one _).mp
      ((MonoidHom.snd T (Multiplicative (Fin k → ℤ))).isOfFinOrder order)
    change read ((u/base).1,1) = read u / read base
    rw [← free, ← map_div]

/-- Read normalized coefficients from the same record and one
reference ledger. The source context and ordered assignment agree
with the Cai–Chen entry-query encoding. -/
def normalizedNativeRecordLedgerProgram {Context : Type} {c : ℕ} (bits : BitEncoding Context)
    (evaluate : E →* P.Kˣ) (base : Program Context E bits L)
    (entry : Program (RecordEntryQuery Context c) (Option E)
      (recordEntryQueryBits bits) (optionBitEncoding L)) :
    Program (RecordEntryQuery Context c) P.K (recordEntryQueryBits bits) P.bitEncoding :=
  (normalizedLedgerEntryProgram P evaluate).comp
    (entry.fanout (base.comp (projectFirst bits (listBitEncoding (finBitEncoding c)))))

/-- A finite frame of positive pointwise powers supplies the torsion
condition on every nonzero entry. A zero record can use any unit
denominator. The program reads only the phase coordinates. -/
theorem normalizedNativeRecordLedgerProgram_exact_of_live_base {Context : Type} {c : ℕ}
    (bits : BitEncoding Context) (evaluate : E →* P.Kˣ) (faithful : Function.Injective evaluate)
    (base : Program Context E bits L) (entry : Program (RecordEntryQuery Context c) (Option E)
      (recordEntryQueryBits bits) (optionBitEncoding L))
    (value : Context → List (Fin c) → P.K) (reference : Context → List (Fin c))
    (baseRead : ∀ x a, value x a ≠ 0 → (evaluate (base.run x) : P.K) = value x (reference x))
    (entryRead : ∀ x a, probeCoordinateValue evaluate (entry.run (x,a)) = value x a)
    (finite : ∀ x, (projectiveRay P.K '' Set.range
      (fun n : ℕ => fun a => value x a ^ (n+1))).Finite) (x : Context) (a : List (Fin c)) :
    (normalizedNativeRecordLedgerProgram P bits evaluate base entry).run (x,a) =
      value x a / (evaluate (base.run x) : P.K) := by
  have phase (u : E) (live : entry.run (x,a) = some u) :
      IsOfFinOrder ((evaluate u : P.K) / (evaluate (base.run x) : P.K)) := by
    have atEntry := entryRead x a
    rw [live] at atEntry
    change (evaluate u : P.K) = value x a at atEntry
    have nonzero : value x a ≠ 0 := atEntry ▸ Units.ne_zero _
    have referenceRead := baseRead x a nonzero
    rw [atEntry, referenceRead]
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine finite_power_tables_nonzero_entry_ratio_has_finite_order _ (finite x) (value x) id
      1 Nat.one_pos _ (fun n => ⟨n,rfl⟩) (fun n a => by rw [mul_one]; rfl) ?_ ?_
    · exact nonzero
    · rw [← referenceRead]
      exact Units.ne_zero _
  simp only [normalizedNativeRecordLedgerProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, normalizedLedgerEntryProgram_exact P evaluate faithful _ _ phase, entryRead]

/-- The entry reader has a fixed finite output table. Zero is present
for absent assignments and each other output comes from a torsion phase. -/
theorem normalizedNativeRecordLedgerProgram_mem_phaseTable {Context : Type} {c : ℕ}
    (bits : BitEncoding Context) (evaluate : E →* P.Kˣ)
    (base : Program Context E bits L) (entry : Program (RecordEntryQuery Context c) (Option E)
      (recordEntryQueryBits bits) (optionBitEncoding L)) (x : Context) (a : List (Fin c)) :
    (normalizedNativeRecordLedgerProgram P bits evaluate base entry).run (x,a) ∈
      insert (0 : P.K) (Finset.univ.image (fun t : T => (evaluate (t,1) : P.K))) := by
  change (normalizedLedgerEntryProgram P evaluate).run (entry.run (x,a), base.run x) ∈ _
  cases read : entry.run (x,a) with
  | none =>
    change (0 : P.K) ∈ _
    exact Finset.mem_insert_self _ _
  | some u =>
    change (evaluate ((u / base.run x).1,1) : P.K) ∈ _
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)

end
end SymPlGH.TwoSorted
