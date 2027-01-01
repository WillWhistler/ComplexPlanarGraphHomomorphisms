module

public import SymPlGH.Problem.CaiChen.CaiChenEntryMarginalTypes
public import SymPlGH.Problem.CaiChen.CaiChenPrefixExtensionProgram
public import SymPlGH.Problem.Nonplanar.NonplanarCSPNormalizedRowPacket
public import SymPlGH.Complexity.Structured.OptionMap

/-!
# Sampling the nonzero row ray below a prefix

A prefix probe extends it using a supplied support frame and reads
the resulting row using the entry program. Normalization at the
first nonzero coordinate gives a key for exact ray comparison in
the fixed number field.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity.Structured

/-- The same nonzero ray has the same first pivot and normalized
key. Equality of keys reflects equality of rays. -/
theorem normalizedFieldRowPacketProgram_eq_iff_ray_eq
    {d : ℕ} (P : Presentation d) (fallback : Fin d)
    (first second : Fin d → P.K) (firstLive : first ≠ 0) (secondLive : second ≠ 0) :
    (normalizedFieldRowPacketProgram P fallback).run (List.ofFn first) =
      (normalizedFieldRowPacketProgram P fallback).run (List.ofFn second) ↔
      projectiveRay P.K first = projectiveRay P.K second := by
  obtain ⟨p, firstPacket, hp, _, _⟩ := normalizedFieldRowPacketProgram_nonzero P fallback first firstLive
  obtain ⟨q, secondPacket, hq, _, _⟩ := normalizedFieldRowPacketProgram_nonzero P fallback second secondLive
  constructor
  · intro same
    rw [firstPacket, secondPacket, Option.some.injEq] at same
    have scaled : (first p)⁻¹ • first = (second q)⁻¹ • second := by
      apply List.ofFn_injective
      exact congrArg Prod.snd same
    rw [← projectiveRay_smul_nonzero P.K (first p)⁻¹ (inv_ne_zero hp) first,
      ← projectiveRay_smul_nonzero P.K (second q)⁻¹ (inv_ne_zero hq) second, scaled]
  · intro same
    obtain ⟨scalar, scaled⟩ := (projectiveRay_eq_iff P.K first second).mp same
    have coordinates (c : Fin d) : second c = (scalar : P.K) * first c :=
      (congrFun scaled c).symm
    have nonzero : (scalar : P.K) ≠ 0 := Units.ne_zero _
    have flags (c : Fin d) :
        (fieldValueNonzeroProgram P).run (first c) =
          (fieldValueNonzeroProgram P).run (second c) := by
      apply Bool.eq_iff_iff.mpr
      simp only [fieldValueNonzeroProgram_eq_true_iff, coordinates, mul_ne_zero_iff]
      exact ⟨fun live => ⟨nonzero, live⟩, fun live => live.2⟩
    have index :
        (fieldRowFirstNonzeroProgram P).run (List.ofFn first) =
          (fieldRowFirstNonzeroProgram P).run (List.ofFn second) := by
      simp only [fieldRowFirstNonzeroProgram_run, List.map_ofFn, Function.comp_def, flags]
    rw [normalizedFieldRowPacketProgram_run, normalizedFieldRowPacketProgram_run,
      ite_eq_left ((fieldRowFirstNonzeroProgram_lt_iff_ne_zero P first).mpr firstLive),
      ite_eq_left ((fieldRowFirstNonzeroProgram_lt_iff_ne_zero P second).mpr secondLive),
      ← index]
    refine congrArg some (Prod.ext rfl ?_)
    simp only [List.map_ofFn, Function.comp_def]
    apply congrArg List.ofFn
    funext c
    have bound : (fieldRowFirstNonzeroProgram P).run (List.ofFn first) < d :=
      (fieldRowFirstNonzeroProgram_lt_iff_ne_zero P first).mpr firstLive
    let pivot : Fin d := ⟨_, bound⟩
    have coordinate (vector : Fin d → P.K) :
        (List.ofFn vector)[pivot.val]?.getD 0 = vector pivot := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using pivot.isLt)]
      simp only [List.getElem_ofFn, Option.getD_some]
    change ((List.ofFn first)[pivot.val]?.getD 0)⁻¹ * first c =
      ((List.ofFn second)[pivot.val]?.getD 0)⁻¹ * second c
    rw [coordinate first, coordinate second, coordinates pivot, coordinates c]
    have pivotNonzero : first pivot ≠ 0 := fieldRowFirstNonzeroProgram_pivot_nonzero P first bound
    field_simp

/-- The source of a prefix probe is the retained entry context and its
physical common-prefix frame. -/
abbrev EntryRaySource (Context : Type) (d : ℕ) :=
  Context × (List Unit × List (List (Fin d)))

/-- The bit encoding of `EntryRaySource Context d`. -/
abbrev entryRaySourceBits {Context : Type} (contextBits : BitEncoding Context) (d : ℕ) :
    BitEncoding (EntryRaySource Context d) :=
  prodBitEncoding contextBits (physicalTypeSearchSourceEncoding d)

/-- A ray key: a colour and a list of field values. -/
abbrev EntryRayKey {d : ℕ} (P : Presentation d) := Fin d × List P.K

/-- The bit encoding of `EntryRayKey P`. -/
abbrev entryRayKeyBits {d : ℕ} (P : Presentation d) : BitEncoding (EntryRayKey P) :=
  prodBitEncoding (finBitEncoding d) (listBitEncoding P.bitEncoding)

section Probe

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))

local notation "Word" => listBitEncoding (finBitEncoding d)
local notation "Frame" => physicalTypeSearchSourceEncoding d
local notation "Source" => entryRaySourceBits contextBits d
local notation "Input" => prodBitEncoding Source Word
local notation "Key" => entryRayKeyBits P

/-- Print the normalized row key of one extension of the requested
prefix, or no key when the prefix has no extension. -/
def entryRayProbeProgram :
    Program (EntryRaySource Context d × List (Fin d)) (Option (EntryRayKey P))
      Input (optionBitEncoding Key) := by
  let src := projectFirst Source Word
  let context := (projectFirst contextBits Frame).comp src
  let frame := (projectSecond contextBits Frame).comp src
  let pre := projectSecond Source Word
  let witness := (prefixExtensionProgram d fallback operation).comp (frame.fanout pre)
  let assigned := (optionGetD Word []).comp witness
  let normalized := (normalizedFieldRowPacketProgram P fallback).comp
    (writer.comp (context.fanout assigned))
  let missing := constant Input (optionBitEncoding Key) none
  exact (selectByBool (optionBitEncoding Key)).comp
    (((optionIsSome Word).comp witness).fanout (normalized.fanout missing))

/-- The probe program probes the extensions of a prefix. -/
@[simp] theorem entryRayProbeProgram_run (source : EntryRaySource Context d)
    (pre : List (Fin d)) :
    (entryRayProbeProgram P contextBits fallback operation writer).run (source, pre) =
      ((prefixExtensionProgram d fallback operation).run (source.2, pre)).bind
        (fun full => (normalizedFieldRowPacketProgram P fallback).run (writer.run (source.1, full))) := by
  simp only [entryRayProbeProgram, Program.comp_run, Program.fanout_run,
    projectFirst_run, projectSecond_run, optionGetD_run, optionIsSome_run, constant_run]
  cases (prefixExtensionProgram d fallback operation).run (source.2, pre) <;> simp

variable {t : ℕ} (f : (Fin (t + 1) → Fin d) → P.K)
variable (malTsev : IsMalTsev operation) (source : EntryRaySource Context d)
variable (arity : source.2.1.length = t)
variable (rowArity : ∀ row ∈ source.2.2, row.length = t)
variable (preserves : PreservesRelation operation (fun pre => nonplanarRowVector f pre ≠ 0))
variable (frame : MalTsevFrame (fun pre => nonplanarRowVector f pre ≠ 0)
  (fun pre => List.ofFn pre ∈ source.2.2))
variable (exactRow : ∀ pre, nonplanarRowVector f pre ≠ 0 →
  writer.run (source.1, List.ofFn pre) = List.ofFn (nonplanarRowVector f pre))

include malTsev arity rowArity preserves frame exactRow in
/-- A successful probe certifies an actual row key below its
prefix. An absent result certifies that the prefix attains no rays. -/
theorem entryRayProbeProgram_exact (pre : List (Fin d)) (preArity : pre.length ≤ t) :
    match (entryRayProbeProgram P contextBits fallback operation writer).run (source, pre) with
    | none => prefixStructuralClasses (fun tuple => nonplanarRowVector f tuple ≠ 0)
        (fun tuple => projectiveRay P.K (nonplanarRowVector f tuple)) pre = ∅
    | some key => ∃ tuple : Fin t → Fin d, nonplanarRowVector f tuple ≠ 0 ∧
        (List.ofFn tuple).take pre.length = pre ∧
        (normalizedFieldRowPacketProgram P fallback).run
          (List.ofFn (nonplanarRowVector f tuple)) = some key := by
  rw [entryRayProbeProgram_run]
  cases witnessed : (prefixExtensionProgram d fallback operation).run (source.2, pre) with
  | none =>
      simp only [Option.bind_none]
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ray member
      obtain ⟨tuple, supported, prefixEq, _⟩ := member
      obtain ⟨row, hrow⟩ := prefixExtensionProgram_complete fallback operation malTsev
        (fun tuple => nonplanarRowVector f tuple ≠ 0) preserves source.2.1 arity
        source.2.2 rowArity frame pre tuple supported prefixEq
      rw [witnessed] at hrow
      contradiction
  | some row =>
      let padding := pre ++ List.replicate (t - pre.length) fallback
      have paddedLength : padding.length = t := by
        simp [padding, Nat.add_sub_of_le preArity]
      let target := malTsevRowTuple fallback t padding
      have htarget : (List.ofFn target).take pre.length = pre := by
        rw [malTsevRowTuple_ofFn fallback padding paddedLength]
        simp [padding]
      obtain ⟨witnessArity, supported, prefixEq⟩ := prefixExtensionProgram_sound
        fallback operation malTsev (fun tuple => nonplanarRowVector f tuple ≠ 0) preserves
        source.2.1 arity source.2.2 rowArity frame pre target htarget row witnessed
      let tuple := malTsevRowTuple fallback t row
      have printed : List.ofFn tuple = row := malTsevRowTuple_ofFn fallback row witnessArity
      have exact := exactRow tuple supported
      rw [printed] at exact
      simp only [Option.bind_some, exact]
      obtain ⟨pivot, packet, _, _, _⟩ :=
        normalizedFieldRowPacketProgram_nonzero P fallback (nonplanarRowVector f tuple) supported
      rw [packet]
      exact ⟨tuple, supported, by simpa only [printed] using prefixEq, packet⟩

end Probe

end SymPlGH.Problem.CaiChen
