module

public import SymPlGH.Problem.CaiChen.CaiChenRecordDescentAdvance
public import SymPlGH.Problem.CaiChen.CaiChenEntryRayRepresentativeHeight
public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarCapGrowth

/-!
# Source-relative size of the next record split

The field coefficients in the computed ray table are normalized
values of the active marginal. The coordinate-height bound is
charged to the original input before any older packets are read.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured PlanarCounting.Statement

variable {Context : Type} {d : ℕ}
variable (F : ExactFieldPresentation) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (entry : Program (RecordEntryQuery Context d) F.K
  (recordEntryQueryBits contextBits) F.toValueCodecPresentation.bitEncoding)
variable (arity : Context → ℕ)
variable (malTsev : IsMalTsev operation)
variable (structureData : RecordMarginalStructure F contextBits operation entry arity)
variable (defaultContext : Context)

local notation "P" => F.toMatrixValuePresentation d
local notation "Host" => CertifiedRecordHistory F contextBits fallback operation entry
local notation "HostBits" => certifiedRecordHistoryBits F contextBits fallback operation entry
local notation "Writer" => certifiedRecordHistoryRowProgram F contextBits fallback operation entry
local notation "ready" => fun source : Host => recordHistoryPrefixArity F (Subtype.val source)
local notation "current" => fun source : Host => recordHistoryMarginal F contextBits entry (Subtype.val source)
local notation "Entries" => listBitEncoding (splitLocalClassEntryEncoding P)
local notation "printClasses" => recordDescendClassEntriesProgram F contextBits fallback operation entry arity
  malTsev structureData defaultContext

/-- A uniform height bound on exact marginal entries of the source,
in the fixed field coordinates. -/
def RecordMarginalBitHeight (constant exponent : ℕ) : Prop :=
  ∀ (source : Context) (suffix : ℕ) (pre : List (Fin d)), pre.length + suffix = arity source →
    (P).bitEncoding.size (suffixMarginal (fun a => entry.run (source, a)) suffix pre) ≤
      constant * (contextBits.size source + 1) ^ exponent

private theorem normalize_height_compose (coefficient degree heightC heightE normC normE : ℕ)
    (first : coefficient ≤ normC * (heightC * (degree + 1) ^ heightE + 1) ^ normE) :
    coefficient ≤ normC * (heightC + 1) ^ normE * (degree + 1) ^ (heightE * normE) := by
  have positive : 1 ≤ (degree + 1) ^ heightE := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  have bound : heightC * (degree + 1) ^ heightE + 1 ≤ (heightC + 1) * (degree + 1) ^ heightE := by
    rw [Nat.add_mul, one_mul]
    omega
  exact first.trans ((Nat.mul_le_mul_left normC (Nat.pow_le_pow_left bound normE)).trans_eq
    (by rw [mul_pow, ← pow_mul, mul_assoc]))

include malTsev structureData defaultContext in
/-- The class entries of a descent state have bounded fields. -/
theorem recordDescendClassEntries_field_bound {heightC heightE : ℕ}
    (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE) :
    ∃ constant exponent : ℕ, ∀ (state : RecordDescentState F contextBits fallback operation entry arity),
      0 < state.val.2.1.length →
      ∀ item ∈ (printClasses).run state, ∀ value ∈ item.2.1,
        (P).bitEncoding.size value ≤ constant * (contextBits.size state.val.1.1.1 + 1) ^ exponent := by
  obtain ⟨normC, normE, normBound⟩ := normalizedFieldRowPacketProgram_vector_size_bound P fallback
  let encodedZero := (P).bitEncoding.size 0
  let fieldC := normC * (heightC + 1) ^ normE
  refine ⟨fieldC + encodedZero, heightE * normE, ?_⟩
  intro state active item member value collected
  let source := state.val.1
  let baseSize := contextBits.size source.1.1
  let encodedTable := (recordDescendTableProgram F contextBits fallback operation entry arity
    malTsev structureData).run state
  obtain ⟨_, _, slots⟩ := recordDescendClassEntriesProgram_correct F contextBits fallback operation entry
    arity malTsev structureData defaultContext state active
  have slot := slots item member
  change item.2.1 = encodedTable.val.2.getD item.1.val (List.replicate d 0) at slot
  rw [slot] at collected
  have one : 1 ≤ (baseSize + 1) ^ (heightE * normE) :=
    Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  by_cases inTable : item.1.val < encodedTable.val.2.length
  · rw [List.getD_eq_getElem _ _ inTable] at collected
    let vector := encodedTable.val.2[item.1.val]
    have memberTable : vector ∈ encodedTable.val.2 := List.getElem_mem inTable
    let sourceHost : Host := ⟨source, state.property.history⟩
    have programTable :
        encodedTable.val.2 = (entryRayTableProgram P HostBits fallback operation Writer).run
          (sourceHost, state.val.2) := rfl
    rw [programTable] at memberTable
    have sourceValid := recordDescendRayInput_valid F contextBits fallback operation entry arity structureData state
    obtain ⟨tuple, pivot, _, printed⟩ := entryRayTableProgram_mem_normalized P HostBits
      fallback operation Writer (recordHistoryMarginal F contextBits entry source)
      (sourceHost, state.val.2) malTsev sourceValid.1 sourceValid.2.1 sourceValid.2.2 vector memberTable
    have positive : 0 < source.1.2.length := by
      have livePrefix : 0 < recordHistoryPrefixArity F source := by
        change 0 < recordHistoryPrefixArity F state.val.1
        exact state.property.markerCount ▸ active
      unfold recordHistoryPrefixArity at livePrefix
      omega
    have count := recordHistoryPrefixArity_count F contextBits fallback operation entry source
      state.property.history positive
    have aligned (c : Fin d) : (List.ofFn tuple ++ [c]).length + source.2.length = arity source.1.1 := by
      rw [List.length_append, List.length_ofFn, List.length_singleton, count]
      exact state.property.arity
    have entryHeight (c : Fin d) :
        (P).bitEncoding.size (nonplanarRowVector (recordHistoryMarginal F contextBits entry source) tuple c) ≤
          heightC * (baseSize + 1) ^ heightE := by
      change (P).bitEncoding.size (recordHistoryMarginal F contextBits entry source (Fin.snoc tuple c)) ≤ _
      rw [recordHistoryMarginal, ite_eq_right (by omega), entryMarginalFunction_snoc]
      exact height source.1.1 source.2.length (List.ofFn tuple ++ [c]) (aligned c)
    have size := normBound (heightC * (baseSize + 1) ^ heightE)
      (nonplanarRowVector (recordHistoryMarginal F contextBits entry source) tuple) pivot vector entryHeight printed
    have coord := elementSize_le_listBitEncodingSize (P).bitEncoding collected
    exact (normalize_height_compose _ baseSize heightC heightE normC normE (coord.trans size)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt inTable)] at collected
    have zero : value = 0 := (List.mem_replicate.mp collected).2
    subst value
    exact (Nat.le_add_left _ _).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (fieldC + encodedZero) one)

include malTsev structureData defaultContext in
/-- Each newly stored class family has one polynomial size bound
in the original context's word and the number of its site markers. -/
theorem recordDescendClassEntries_size_le {heightC heightE : ℕ}
    (height : RecordMarginalBitHeight F contextBits entry arity heightC heightE) :
    ∃ constant exponent : ℕ,
      ∀ (state : RecordDescentState F contextBits fallback operation entry arity),
        0 < state.val.2.1.length →
        ∀ size : ℕ, contextBits.size state.val.1.1.1 ≤ size → state.val.1.1.2.length ≤ size →
          (Entries).size ((printClasses).run state) ≤ constant * (size + 1) ^ exponent := by
  obtain ⟨fieldC, fieldE, fieldBound⟩ := recordDescendClassEntries_field_bound F contextBits fallback
    operation entry arity malTsev structureData defaultContext height
  let coordinateCap (n : ℕ) := fieldC * (n + 1) ^ fieldE
  have coordinatePoly : PolynomiallyBoundedBy coordinateCap (fun n : ℕ => n) :=
    ⟨fieldC, fieldE, fun _ => le_rfl⟩
  obtain ⟨constant, exponent, familyBound⟩ := physicalClassEntryFamilyBitBudget_poly d coordinatePoly
  refine ⟨constant, exponent, ?_⟩
  intro state active size baseBound arityBound
  let classes := (printClasses).run state
  let t := state.val.2.1.length
  obtain ⟨familyLength, frameCounts⟩ :=
    recordDescendClassEntriesProgram_shape F contextBits fallback operation entry arity
      malTsev structureData defaultContext state
  obtain ⟨packet, correct, _⟩ := recordDescendClassEntriesProgram_correct F contextBits fallback operation entry
    arity malTsev structureData defaultContext state active
  have typed (item : SplitLocalClassEntry P) (member : item ∈ classes) :
      item.2.1.length = d ∧ (∀ value ∈ item.2.1, (P).bitEncoding.size value ≤ coordinateCap size) ∧
        item.2.2.1.length = t ∧ (∀ row ∈ item.2.2.2, row.length = t) ∧
        item.2.2.2.length ≤ t * d + t * d * d := by
    obtain ⟨vector, markers, rowLengths, _, _⟩ := correct.1 item member
    refine ⟨by rw [vector, List.length_ofFn], ?_, ?_, ?_, frameCounts item member⟩
    · intro value present
      exact (fieldBound state active item member value present).trans (by unfold coordinateCap; gcongr)
    · exact markers.trans state.property.markerCount.symm
    · intro row mem
      exact (rowLengths row mem).trans state.property.markerCount.symm
  have fit := physicalClassEntryFamily_size_le P t (coordinateCap size) classes familyLength typed
  have smaller : t ≤ size := by
    have exact := state.property.markerCount
    unfold recordHistoryPrefixArity at exact
    change t = _ at exact
    omega
  have mono :
      physicalClassEntryFamilyBitBudget d t (coordinateCap size) ≤
        physicalClassEntryFamilyBitBudget d size (coordinateCap size) := by
    unfold physicalClassEntryFamilyBitBudget physicalClassEntryBitBudget
    dsimp only
    gcongr
  exact fit.trans (mono.trans (familyBound size))

end SymPlGH.Problem.CaiChen
