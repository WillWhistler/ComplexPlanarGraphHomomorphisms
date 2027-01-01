module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.StepProgram
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Skeleton
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListRepeat
public import SymPlGH.Complexity.Structured.Constant

/-!
# Step 1 of (Theorem 15.22)

Theorem 15.22 (full one-site marginals) and Lemma 12.7.

The program (`reductionProgram`) computes the corner word of a pair by the alternating updates — from
the corners of the units, `(length of the word) · (bound of the dimensions)` passes over the blocks of
both states, which is at least the starting sum of dimensions (`cwFProg`) — relabels the blocks to the
compressed spinors at their corners (`rawProg`) and calls the overlap program of the reduced data.
`step1Reduction` proves `Step1Reduction`: the reduced data are the corner sites of all actual
projections over one extension field, the corner collection with zero admitted, and the compressed
spinors with full marginals (`fullSpinors`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Programs

variable (C : ActualCollection L S conj) (spinors : SpinorList L S) (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types)

/-- The encoding of block lists. -/
abbrev blBits (m : ℕ) : BitEncoding (List (Block m)) := listBitEncoding (Doubling.blockBits m)

/-- The word of a pair. -/
def wordProg : Program (RawProductPair S spinors.size) (List (Fin S.types))
    (rawProductPairBits S spinors.size) (listBitEncoding (finBitEncoding S.types)) :=
  projectFirst (listBitEncoding (finBitEncoding S.types))
    (prodBitEncoding (blBits spinors.size) (blBits spinors.size))

/-- The first block list of a pair. -/
def aProg : Program (RawProductPair S spinors.size) (List (Block spinors.size))
    (rawProductPairBits S spinors.size) (blBits spinors.size) :=
  (projectFirst (blBits spinors.size) (blBits spinors.size)).comp
    (projectSecond (listBitEncoding (finBitEncoding S.types))
      (prodBitEncoding (blBits spinors.size) (blBits spinors.size)))

/-- The second block list of a pair. -/
def bProg : Program (RawProductPair S spinors.size) (List (Block spinors.size))
    (rawProductPairBits S spinors.size) (blBits spinors.size) :=
  (projectSecond (blBits spinors.size) (blBits spinors.size)).comp
    (projectSecond (listBitEncoding (finBitEncoding S.types))
      (prodBitEncoding (blBits spinors.size) (blBits spinors.size)))

/-- The starting corner word: the corners of the units. -/
def cw0Prog : Program (RawProductPair S spinors.size) (List (Fin (Kc C).S'.types))
    (rawProductPairBits S spinors.size) (cwBits C) :=
  (mapFramedList (ofFiniteDomain (finBitEncoding S.types) (finBitEncoding (Kc C).S'.types) (uCorner C))).comp
    (wordProg spinors)

/-- The blocks of the passes: both block lists, repeated `(length of the word) · spinBound` times. -/
def entriesProg : Program (RawProductPair S spinors.size) (List (Block spinors.size))
    (rawProductPairBits S spinors.size) (blBits spinors.size) :=
  let R := rawProductPairBits S spinors.size
  let ab : Program _ _ R (blBits spinors.size) :=
    (appendFramedList (Doubling.blockBits spinors.size)).comp ((aProg spinors).fanout (bProg spinors))
  let units : Program _ (List Unit) R (listBitEncoding unitBitEncoding) :=
    (mapFramedList (ofFiniteDomain (finBitEncoding S.types) unitBitEncoding (fun _ => ()))).comp (wordProg spinors)
  let markers : Program _ (List Unit) R (listBitEncoding unitBitEncoding) :=
    (repeatFramedListByMarkers unitBitEncoding).comp
      (units.fanout (constant R (listBitEncoding unitBitEncoding) (List.replicate (spinBound S) ())))
  (repeatFramedListByMarkers (Doubling.blockBits spinors.size)).comp (ab.fanout markers)

/-- The entries program lists the blocks repeated for every update step. -/
theorem entriesProg_run (raw : RawProductPair S spinors.size) :
    (entriesProg spinors).run raw =
      (List.replicate (raw.1.length * spinBound S) (raw.2.1 ++ raw.2.2)).flatten := by
  simp [entriesProg, aProg, bProg, wordProg, Program.comp_run]
  rw [Nat.mul_comm]
  change (List.replicate ((raw.1.map fun _ => ()).length * spinBound S) (raw.2.1 ++ raw.2.2)).flatten = _
  rw [List.length_map]

/-- **The corner word after the passes.** -/
def cwFProg : Program (RawProductPair S spinors.size) (List (Fin (Kc C).S'.types))
    (rawProductPairBits S spinors.size) (cwBits C) :=
  (foldProg C spinors hsp c0).comp ((cw0Prog C spinors).fanout (entriesProg spinors))

/-- The corner word program computes the final corner word. -/
theorem cwFProg_run (raw : RawProductPair S spinors.size) (valid : OverlapValid (spinors.map (Kc C).ι) raw) :
    (cwFProg C spinors hsp c0).run raw = runCW C spinors hsp c0 raw := by
  change (foldProg C spinors hsp c0).run ((cw0Prog C spinors).run raw, (entriesProg spinors).run raw) = _
  rw [entriesProg_run, foldProg_run]
  · rfl
  · intro β hβ
    obtain ⟨l, hl, hβ'⟩ := List.mem_flatten.mp hβ
    rw [List.eq_of_mem_replicate hl] at hβ'
    exact (fit_props β (fit_of_mem valid hβ').1).1

/-- The compressed spinor of a block with its corners. -/
def keyProg : Program (Fin spinors.size × List (Fin (Kc C).S'.types)) (Fin (chis C spinors).size)
    (prodBitEncoding (finBitEncoding spinors.size) (cwBits C)) (finBitEncoding (chis C spinors).size) :=
  if h : 0 < (chis C spinors).size then
    fixedFiniteValueTableProgram _ _ (tableKeys C spinors)
      (fun p => if hl : p.2.length = (spinors.sites p.1).length then keyFn C spinors p.1 p.2 hl else ⟨0, h⟩)
      ⟨0, h⟩
  else
    (ofFiniteDomain (finBitEncoding spinors.size) (finBitEncoding (chis C spinors).size)
      (fun k => absurd (Fin.pos (Compress.cEnum (S' := (Kc C).S') (spinors.map (Kc C).ι) ⟨k, fun _ => c0⟩)) h)).comp
      (projectFirst (finBitEncoding spinors.size) (cwBits C))

/-- The key program computes the key of a block. -/
theorem keyProg_run (k : Fin spinors.size) (ζs : List (Fin (Kc C).S'.types))
    (hl : ζs.length = (spinors.sites k).length) :
    (keyProg C spinors c0).run (k, ζs) = keyFn C spinors k ζs hl := by
  unfold keyProg
  split_ifs with h
  · rw [fixedFiniteValueTableProgram_mem]
    · simp only [hl, ↓reduceDIte]
    · unfold tableKeys
      rw [List.mem_map]
      refine ⟨⟨k, fun j => ζs[j.val]'(by rw [hl]; exact j.2)⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
      simp only [Prod.mk.injEq, true_and]
      apply List.ext_getElem
      · simp [hl]
      · intro i h1 h2
        simp
  · exact absurd (Fin.pos (Compress.cEnum (S' := (Kc C).S') (spinors.map (Kc C).ι) ⟨k, fun _ => c0⟩)) h

/-- A block relabelled to its compressed spinor at the corners of a corner word. -/
def blkProg : Program (Block spinors.size × List (Fin (Kc C).S'.types)) (Block (chis C spinors).size)
    (prodBitEncoding (Doubling.blockBits spinors.size) (cwBits C)) (Doubling.blockBits (chis C spinors).size) :=
  let B := Doubling.blockBits spinors.size
  let βOf := projectFirst B (cwBits C)
  let kOf := (projectFirst (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp βOf
  let psOf := (projectSecond (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp βOf
  let ζs := (gatherFramedList (finBitEncoding (Kc C).S'.types) c0).comp ((projectSecond B (cwBits C)).fanout psOf)
  ((keyProg C spinors c0).comp (kOf.fanout ζs)).fanout psOf

/-- The blocks of a list relabelled at the corners of a corner word. -/
def blocksProg : Program (List (Block spinors.size) × List (Fin (Kc C).S'.types)) (List (Block (chis C spinors).size))
    (prodBitEncoding (blBits spinors.size) (cwBits C)) (blBits (chis C spinors).size) :=
  (mapFramedList (blkProg C spinors c0)).comp
    (attachRetainedToFramedList (Doubling.blockBits spinors.size) (cwBits C))

/-- **The compressed pair** at the corner word reached by the passes. -/
def rawProg : Program (RawProductPair S spinors.size) (RawProductPair (Kc C).S' (chis C spinors).size)
    (rawProductPairBits S spinors.size) (rawProductPairBits (Kc C).S' (chis C spinors).size) :=
  let cwF := cwFProg C spinors hsp c0
  cwF.fanout (((blocksProg C spinors c0).comp ((aProg spinors).fanout cwF)).fanout
    ((blocksProg C spinors c0).comp ((bProg spinors).fanout cwF)))

/-- The blocks program compresses the blocks at the final corner word. -/
theorem blocks_run (raw : RawProductPair S spinors.size) (valid : OverlapValid (spinors.map (Kc C).ι) raw)
    (bl : List (Block spinors.size)) (hbl : ∀ β ∈ bl, β ∈ raw.2.1 ++ raw.2.2) :
    (blocksProg C spinors c0).run (bl, runCW C spinors hsp c0 raw) =
      bl.map (Compress.cBlock (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι)
        (czOf C c0 (runCW C spinors hsp c0 raw))) := by
  change (bl.map fun β => (β, runCW C spinors hsp c0 raw)).map (blkProg C spinors c0).run = _
  rw [List.map_map]
  refine List.map_congr_left fun β hβ => ?_
  have hf := fit_of_mem valid (hbl β hβ)
  change ((keyProg C spinors c0).run (β.1, readC c0 (runCW C spinors hsp c0 raw) β.2), β.2) = _
  rw [keyProg_run C spinors c0 _ _ (readC_length c0 β hf.1)]
  refine Prod.ext ?_ rfl
  exact (cBlock_eq c0 β (readC_length c0 β hf.1)).symm

/-- The raw program computes the compressed product pair. -/
theorem rawProg_run (raw : RawProductPair S spinors.size) (valid : OverlapValid (spinors.map (Kc C).ι) raw) :
    (rawProg C spinors hsp c0).run raw =
      Compress.compressedRaw (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι)
        (czOf C c0 (runCW C spinors hsp c0 raw)) raw := by
  have hcw := cwFProg_run C spinors hsp c0 raw valid
  change ((cwFProg C spinors hsp c0).run raw,
    ((blocksProg C spinors c0).run (raw.2.1, (cwFProg C spinors hsp c0).run raw),
      (blocksProg C spinors c0).run (raw.2.2, (cwFProg C spinors hsp c0).run raw))) = _
  rw [hcw, blocks_run C spinors hsp c0 raw valid _ (fun β h => List.mem_append_left _ h),
    blocks_run C spinors hsp c0 raw valid _ (fun β h => List.mem_append_right _ h)]
  unfold Compress.compressedRaw
  congr 1
  have hinv := (run_spec hsp c0 valid).1
  apply List.ext_getElem
  · simp [hinv.1]
  · intro i h1 h2
    simp only [List.getElem_ofFn, czOf]
    rw [List.getElem?_eq_getElem h1, Option.getD_some]

/-- The compressed input of the reduced data. -/
def inputProg : Program (OverlapInstance (spinors.map (Kc C).ι)) (OverlapInstance (fullSpinors C spinors))
    (overlapInstanceBits (spinors.map (Kc C).ι)) (overlapInstanceBits (fullSpinors C spinors)) :=
  ((rawProg C spinors hsp c0).restrictInput (predicate := OverlapValid (spinors.map (Kc C).ι))).certifyOutput
    (predicate := OverlapValid (fullSpinors C spinors)) fun inst => by
      change OverlapValid (Compress.compressedSpinors (Kc C).data (Kc C).conjE (spinors.map (Kc C).ι))
        ((rawProg C spinors hsp c0).run inst.val)
      rw [rawProg_run C spinors hsp c0 inst.val inst.2]
      exact Compress.compressedRaw_valid _ _ inst.2

/-- **The overlap program of the given data from that of the reduced data**, over the corner field. -/
def reductionProgram (P' : OverlapProgram (fullSpinors C spinors) (Kc C).conjE) :
    OverlapProgram (spinors.map (Kc C).ι) (Kc C).conjE where
  program := P'.program.comp (inputProg C spinors hsp c0)
  correct inst := by
    change P'.program.run ((inputProg C spinors hsp c0).run inst) = _
    rw [P'.correct]
    change overlapValue (fullSpinors C spinors) (Kc C).conjE ((rawProg C spinors hsp c0).run inst.val) = _
    rw [rawProg_run C spinors hsp c0 inst.val inst.2]
    exact overlap_fullSpinors hsp c0 inst.2

end Programs

/-- **Step 1 of Theorem 15.22** (for Theorem 15.22): every
datum reduces to a datum with full one-site marginals over the corner sites of its actual projections,
with a program transfer. -/
theorem step1Reduction : Step1Reduction := by
  intro L S conj C spinors hsp
  by_cases hS : S.types = 0
  · refine ⟨L, S, conj, C, spinors, hsp, fun k j => ?_, id⟩
    exact absurd ((spinors.sites k)[j]).2 (by omega)
  · let c0 : Fin (Kc C).S'.types := uCorner C ⟨0, by omega⟩
    exact ⟨(Kc C).E, (Kc C).S', (Kc C).conjE, Cc C, fullSpinors C spinors,
      fullSpinors_actual C spinors hsp, fullSpinors_full C spinors,
      fun ⟨P'⟩ => ⟨overlapProgramOfMap spinors conj (Kc C).ι (Kc C).conjE (Kc C).hι
        (reductionProgram C spinors hsp c0 P')⟩⟩

end Step1

end SymPlGH.Evaluation.Odd.Overlap
