module

public import SymPlGH.Problem.CaiChen.CaiChenEntryRayFrontierFold
public import SymPlGH.Problem.CaiChen.CaiChenSuppliedRayClassLabelOracle

/-!
# A complete row table from a support witness and entry queries

At full prefix length, each retained prefix has just one full
extension. Its normalized row is an exact representative of its
ray. The same final probe handles an absent nullary row.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Problem.CaiChen

open SymPlGH.Core SymPlGH.Statement SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Complexity.TM2ThreadedListFold

variable {Context : Type} {d : ℕ} (P : Presentation d) (contextBits : BitEncoding Context)
variable (fallback : Fin d) (operation : Fin d → Fin d → Fin d → Fin d)
variable (writer : Program (Context × List (Fin d)) (List P.K)
  (prodBitEncoding contextBits (listBitEncoding (finBitEncoding d))) (listBitEncoding P.bitEncoding))

local notation "W" => listBitEncoding (finBitEncoding d)
local notation "Front" => listBitEncoding W
local notation "Source" => entryRaySourceBits contextBits d
local notation "State" => prodBitEncoding Source Front
local notation "Key" => entryRayKeyBits P
local notation "Row" => listBitEncoding P.bitEncoding

/-- Print the normalized representatives discovered from the actual
support witness and the paid row writer. -/
def entryRayTableProgram :
    Program (EntryRaySource Context d) (List (List P.K)) Source (listBitEncoding Row) := by
  let markerBits := listBitEncoding unitBitEncoding
  let identity := Program.identity Source
  let initial := identity.fanout (constant Source Front [[]])
  let markers := (projectFirst markerBits Front).comp
    (projectSecond contextBits (physicalTypeSearchSourceEncoding d))
  let completed := (entryRayFrontierProgram P contextBits fallback operation writer).comp
    (initial.fanout markers)
  let samples := (entryRaySampledPrefixesProgram P contextBits fallback operation writer).comp completed
  exact (mapFramedList ((projectSecond (finBitEncoding d) Row).comp (projectFirst Key W))).comp samples

/-- The entry ray table program computes the ray table. -/
theorem entryRayTableProgram_run (source : EntryRaySource Context d) :
    (entryRayTableProgram P contextBits fallback operation writer).run source =
      ((entryRaySampledPrefixesProgram P contextBits fallback operation writer).run
        ((entryRayFrontierProgram P contextBits fallback operation writer).run
          ((source, [[]]), source.2.1))).map (fun item => item.1.2) := by
  simp only [entryRayTableProgram, Program.comp_run, Program.fanout_run, mapFramedList_run,
    Program.identity_run, constant_run, projectFirst_run, projectSecond_run]
  rfl

private def rowVector (data : List P.K) : Fin d → P.K :=
  fun c => data[c.val]?.getD 0

private theorem ofFn_rowVector (data : List P.K) (length : data.length = d) :
    List.ofFn (rowVector P data) = data := by
  have exact : rowVector P data = Encoding.Table.entry data length := by
    funext c
    unfold rowVector
    rw [List.getElem?_eq_getElem (by simpa only [length] using c.isLt)]
    rfl
  rw [exact, Encoding.Table.ofFn_entry]

section Exact

variable {t : ℕ} (f : (Fin (t + 1) → Fin d) → P.K) (source : EntryRaySource Context d)
variable (malTsev : IsMalTsev operation)
variable (valid : IsEntryRaySourceAt P contextBits operation writer f source)
variable (capacity : (nonplanarNonzeroRowRaySet P f).card ≤ d)
variable (rayPreserves : PreservesRelation operation (NonplanarNonzeroRowRayRelation P f))

include malTsev valid capacity rayPreserves in
/-- The table covers every nonzero row ray and its length is at
most the domain size. -/
theorem entryRayTableProgram_complete :
    IsCompleteRayClassTable P (fun _ : Context => t)
      (fun _ tuple => nonplanarRowVector f tuple ≠ 0)
      (fun _ tuple => nonplanarRowVector f tuple)
      (source.1, (entryRayTableProgram P contextBits fallback operation writer).run source) := by
  let after := (entryRayFrontierProgram P contextBits fallback operation writer).run
    ((source, [[]]), source.2.1)
  obtain ⟨same, lengths, width, covering⟩ := entryRayFrontierProgram_exact P contextBits
    fallback operation writer f source malTsev valid capacity rayPreserves
  let samples := (entryRaySampledPrefixesProgram P contextBits fallback operation writer).run
    (source, after.2)
  have ready : (entryRayTableProgram P contextBits fallback operation writer).run source =
      samples.map (fun item => item.1.2) := by
    rw [entryRayTableProgram_run]
    change ((entryRaySampledPrefixesProgram P contextBits fallback operation writer).run after).map _ = _
    have unchanged : after = (source, after.2) := Prod.ext same rfl
    rw [unchanged]
  have sample_exact (item : EntryRayKey P × List (Fin d)) (member : item ∈ samples) :
      ∃ tuple, nonplanarRowVector f tuple ≠ 0 ∧ List.ofFn tuple = item.2 ∧
        (normalizedFieldRowPacketProgram P fallback).run
          (List.ofFn (nonplanarRowVector f tuple)) = some item.1 := by
    obtain ⟨present, key⟩ := (entryRaySampledPrefixesProgram_mem_iff P contextBits
      fallback operation writer source after.2 item.1 item.2).mp member
    have length := lengths item.2 present
    have exact := entryRayProbe_exact_of_sourceAt P contextBits fallback operation writer
      f source malTsev valid item.2 length.le
    rw [key] at exact
    obtain ⟨tuple, live, preEq, packet⟩ := exact
    rw [List.take_of_length_le (by simp [length])] at preEq
    exact ⟨tuple, live, preEq, packet⟩
  have normalized (item : EntryRayKey P × List (Fin d)) (member : item ∈ samples) :
      ∃ tuple, nonplanarRowVector f tuple ≠ 0 ∧ List.ofFn tuple = item.2 ∧
        item.1.2.length = d ∧ rowVector P item.1.2 ≠ 0 ∧
        projectiveRay P.K (rowVector P item.1.2) = projectiveRay P.K (nonplanarRowVector f tuple) := by
    obtain ⟨tuple, live, printed, packet⟩ := sample_exact item member
    obtain ⟨pivot, normalized, pivotLive, _, _⟩ :=
      normalizedFieldRowPacketProgram_nonzero P fallback (nonplanarRowVector f tuple) live
    have data := congrArg Prod.snd (Option.some.inj (packet.symm.trans normalized))
    change item.1.2 = List.ofFn (fun c => (nonplanarRowVector f tuple pivot)⁻¹ *
      nonplanarRowVector f tuple c) at data
    have length : item.1.2.length = d := by rw [data, List.length_ofFn]
    have vector : rowVector P item.1.2 =
        (nonplanarRowVector f tuple pivot)⁻¹ • nonplanarRowVector f tuple := by
      apply List.ofFn_injective
      exact (ofFn_rowVector P item.1.2 length).trans data
    have rayEq : projectiveRay P.K (rowVector P item.1.2) =
        projectiveRay P.K (nonplanarRowVector f tuple) := by
      rw [vector, projectiveRay_smul_nonzero P.K _ (inv_ne_zero pivotLive)]
    have liveVector : rowVector P item.1.2 ≠ 0 := by
      intro zero
      apply live
      exact (projectiveRay_eq_bot_iff P.K _).mp (rayEq.symm.trans ((projectiveRay_eq_bot_iff P.K _).mpr zero))
    exact ⟨tuple, live, printed, length, liveVector, rayEq⟩
  let representatives := samples.map fun item => rowVector P item.1.2
  refine ⟨representatives, ?_, ?_, ?_⟩
  · rw [ready, List.map_map]
    apply List.map_congr_left
    intro item member
    obtain ⟨_, _, _, length, _, _⟩ := normalized item member
    exact (ofFn_rowVector P item.1.2 length).symm
  · simp only [representatives, List.length_map]
    exact (entryRaySampledPrefixesProgram_length_le P contextBits fallback operation writer source after.2).trans width
  · intro tuple live
    let ray := projectiveRay P.K (nonplanarRowVector f tuple)
    have atRoot : ray ∈ frontierRowRays P f [[]] := ⟨[], by simp, tuple, live, by simp, rfl⟩
    obtain ⟨pre, present, other, otherLive, printed, sameRay⟩ :=
      (show ray ∈ frontierRowRays P f after.2 by rw [covering]; exact atRoot)
    have preLength := lengths pre present
    have exact := entryRayProbe_exact_of_sourceAt P contextBits fallback operation writer
      f source malTsev valid pre preLength.le
    cases h : (entryRayProbeProgram P contextBits fallback operation writer).run (source, pre) with
    | none =>
        rw [h] at exact
        have existsRay :
            ray ∈ prefixStructuralClasses (fun u => nonplanarRowVector f u ≠ 0)
              (fun u => projectiveRay P.K (nonplanarRowVector f u)) pre :=
          ⟨other, otherLive, printed, sameRay⟩
        rw [exact] at existsRay
        exact False.elim existsRay
    | some key =>
        have inSamples : (key, pre) ∈ samples :=
          (entryRaySampledPrefixesProgram_mem_iff P contextBits fallback operation writer
            source after.2 key pre).mpr ⟨present, h⟩
        obtain ⟨selected, _, printedSelected, _, liveVector, rayEq⟩ := normalized (key, pre) inSamples
        rw [List.take_of_length_le (by simp [preLength])] at printed
        have identical : selected = other := List.ofFn_injective (printedSelected.trans printed.symm)
        refine ⟨rowVector P key.2, List.mem_map.mpr ⟨(key, pre), inSamples, rfl⟩, live, liveVector, ?_⟩
        change ray = projectiveRay P.K (rowVector P key.2)
        rw [rayEq, identical]
        exact sameRay.symm

end Exact

end SymPlGH.Problem.CaiChen
