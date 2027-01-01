module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolvedProgram
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledRawProgram
public import SymPlGH.Complexity.Structured.FramedListZipDefault
public import SymPlGH.Complexity.Structured.FramedListGather
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Statement.FieldListProductProgram

/-!
# The compressed pair as a program

Theorem 15.22.

`compressedRawProgram` computes, from an overlap input and a list of labels, the compressed pair over
the corners chosen by the labels (`Compress.compressedRaw` along `Resolved.cornerAt`): the corner word
by a map of the word zipped with the labels, and each block relabelled by a lookup in a fixed table
of the compressed spinors. `entryProgram` composes it with an overlap program at the next level and
computes the complete entries of the records (the hypothesis on complete entries of Theorem 12.10, in direct form).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Resolved

open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)

/-- The corner of a position of a given type with a given label. -/
def cornerOf (p : Fin S.types × Fin (labelCount m)) : Fin K.S'.types :=
  if h : 0 < m p.1 then K.corner p.1 (pointOf m p.2 p.1 h) else c0

/-- The default label. -/
def label0 (m : Fin S.types → ℕ) : Fin (labelCount m) := ⟨0, labelCount_pos m⟩

/-- The labels read from a list. -/
def labelsOf (word : List (Fin S.types)) (zs : List (Fin (labelCount m))) :
    Fin word.length → Fin (labelCount m) :=
  fun i => zs[i.val]?.getD (label0 m)

/-- The corner word. -/
def cornerWordProgram :
    Program (List (Fin S.types) × List (Fin (labelCount m))) (List (Fin K.S'.types))
      (prodBitEncoding (listBitEncoding (finBitEncoding S.types)) (listBitEncoding (finBitEncoding _)))
      (listBitEncoding (finBitEncoding K.S'.types)) :=
  (mapFramedList (ofFiniteDomain (prodBitEncoding (finBitEncoding S.types) (finBitEncoding _))
      (finBitEncoding K.S'.types) (cornerOf K c0))).comp
    (zipFramedListsWithDefault (finBitEncoding S.types) (finBitEncoding _) (label0 m))

/-- The corner word program outputs the corner at each position of the word. -/
theorem cornerWordProgram_run (word : List (Fin S.types)) (zs : List (Fin (labelCount m))) :
    (cornerWordProgram K c0).run (word, zs) =
      List.ofFn fun i : Fin word.length => cornerAt K word c0 (labelsOf word zs) i := by
  change (word.mapIdx fun index first => (first, zs[index]?.getD (label0 m))).map (cornerOf K c0) = _
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_mapIdx, List.getElem_ofFn]
    have hi : i < word.length := by simpa using h1
    simp only [cornerOf, cornerAt, hi, ↓reduceDIte, labelsOf]

/-- The number of compressed spinors. -/
abbrev compSize : ℕ := (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).size

/-- The compressed spinor of a block with a list of corners. -/
def blockKey (p : Fin spinors.size × List (Fin K.S'.types)) : Fin (compSize K spinors) :=
  if h : p.2.length = (spinors.sites p.1).length then
    Compress.cEnum (spinors.map K.ι) ⟨p.1, fun j => p.2[j.val]'(lt_of_lt_of_eq j.2 h.symm)⟩
  else Compress.cEnum (spinors.map K.ι) ⟨p.1, fun _ => c0⟩

/-- The fixed table of blocks with their corner lists. -/
def blockKeys : List (Fin spinors.size × List (Fin K.S'.types)) :=
  (Finset.univ : Finset (Compress.CIndex (S' := K.S') (spinors.map K.ι))).toList.map
    fun p => (p.1, List.ofFn p.2)

/-- The lookup of a compressed spinor. -/
def blockKeyProgram :
    Program (Fin spinors.size × List (Fin K.S'.types)) (Fin (compSize K spinors))
      (prodBitEncoding (finBitEncoding spinors.size) (listBitEncoding (finBitEncoding K.S'.types)))
      (finBitEncoding (compSize K spinors)) :=
  if h : 0 < spinors.size then
    fixedFiniteValueTableProgram _ _ (blockKeys K spinors) (blockKey K spinors c0)
      (blockKey K spinors c0 (⟨0, h⟩, []))
  else
    (ofFiniteDomain (finBitEncoding spinors.size) (finBitEncoding (compSize K spinors))
      (fun k => absurd k.2 (by omega))).comp
      (projectFirst (finBitEncoding spinors.size) (listBitEncoding (finBitEncoding K.S'.types)))

/-- On inputs of matching length, the block key program outputs the block key. -/
theorem blockKeyProgram_run (k : Fin spinors.size) (ζs : List (Fin K.S'.types))
    (h : ζs.length = (spinors.sites k).length) :
    (blockKeyProgram K spinors c0).run (k, ζs) = blockKey K spinors c0 (k, ζs) := by
  unfold blockKeyProgram
  split_ifs with hs
  · apply fixedFiniteValueTableProgram_mem
    unfold blockKeys
    rw [List.mem_map]
    refine ⟨⟨k, fun j => ζs[j.val]'(lt_of_lt_of_eq j.2 h.symm)⟩, Finset.mem_toList.mpr (Finset.mem_univ _), ?_⟩
    simp only [Prod.mk.injEq, true_and]
    apply List.ext_getElem
    · simp [h]
    · intro i h1 h2
      simp
  · exact absurd k.2 (by omega)

/-- A block with the corner word, relabelled to its compressed spinor. -/
def blockProgram :
    Program (Block spinors.size × List (Fin K.S'.types)) (Block (compSize K spinors))
      (prodBitEncoding (Doubling.blockBits spinors.size) (listBitEncoding (finBitEncoding K.S'.types)))
      (Doubling.blockBits (compSize K spinors)) :=
  let B := Doubling.blockBits spinors.size
  let W := listBitEncoding (finBitEncoding K.S'.types)
  let blockOf := projectFirst B W
  let kOf := (projectFirst (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp blockOf
  let posOf := (projectSecond (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).comp blockOf
  let corners := (gatherFramedList (finBitEncoding K.S'.types) c0).comp ((projectSecond B W).fanout posOf)
  ((blockKeyProgram K spinors c0).comp (kOf.fanout corners)).fanout posOf

/-- The block program outputs the block key at the corner sites of the block. -/
theorem blockProgram_run (β : Block spinors.size) (cw : List (Fin K.S'.types))
    (h : β.2.length = (spinors.sites β.1).length) :
    (blockProgram K spinors c0).run (β, cw) =
      (blockKey K spinors c0 (β.1, β.2.map fun p => cw[p]?.getD c0), β.2) := by
  change ((blockKeyProgram K spinors c0).run (β.1, β.2.map fun p => cw[p]?.getD c0), β.2) = _
  rw [blockKeyProgram_run K spinors c0 β.1 _ (by simpa using h)]

/-- The blocks of a list with the corner word, relabelled. -/
def blocksProgram :
    Program (List (Block spinors.size) × List (Fin K.S'.types)) (List (Block (compSize K spinors)))
      (prodBitEncoding (listBitEncoding (Doubling.blockBits spinors.size))
        (listBitEncoding (finBitEncoding K.S'.types)))
      (listBitEncoding (Doubling.blockBits (compSize K spinors))) :=
  (mapFramedList (blockProgram K spinors c0)).comp
    (attachRetainedToFramedList (Doubling.blockBits spinors.size) (listBitEncoding (finBitEncoding K.S'.types)))

/-- The blocks program runs the block program on each block. -/
theorem blocksProgram_run (bl : List (Block spinors.size)) (cw : List (Fin K.S'.types)) :
    (blocksProgram K spinors c0).run (bl, cw) = bl.map fun β => (blockProgram K spinors c0).run (β, cw) := by
  change (bl.map fun β => (β, cw)).map (blockProgram K spinors c0).run = _
  rw [List.map_map]
  rfl

/-- **The compressed pair** from an overlap pair and a list of labels. -/
def rawProgram :
    Program (RawProductPair S spinors.size × List (Fin (labelCount m))) (RawProductPair K.S' (compSize K spinors))
      (prodBitEncoding (rawProductPairBits S spinors.size) (listBitEncoding (finBitEncoding (labelCount m))))
      (rawProductPairBits K.S' (compSize K spinors)) :=
  let R := rawProductPairBits S spinors.size
  let Z := listBitEncoding (finBitEncoding (labelCount m))
  let BL := listBitEncoding (Doubling.blockBits spinors.size)
  let rawOf := projectFirst R Z
  let zsOf := projectSecond R Z
  let wordOf := (projectFirst (listBitEncoding (finBitEncoding S.types)) (prodBitEncoding BL BL)).comp rawOf
  let blsOf := (projectSecond (listBitEncoding (finBitEncoding S.types)) (prodBitEncoding BL BL)).comp rawOf
  let aOf := (projectFirst BL BL).comp blsOf
  let bOf := (projectSecond BL BL).comp blsOf
  let cw := (cornerWordProgram K c0).comp (wordOf.fanout zsOf)
  cw.fanout (((blocksProgram K spinors c0).comp (aOf.fanout cw)).fanout
    ((blocksProgram K spinors c0).comp (bOf.fanout cw)))

/-- Reading position `p` of the corner list gives the corner at `p`. -/
theorem getD_ofFn_cornerAt (word : List (Fin S.types)) (z : Fin word.length → Fin (labelCount m)) (p : ℕ)
    (hp : p < word.length) :
    (List.ofFn fun i : Fin word.length => cornerAt K word c0 z i)[p]?.getD c0 = cornerAt K word c0 z p := by
  simp [hp]

/-- On fitting blocks, the blocks program at the computed corner word gives the compressed blocks. -/
theorem blocks_eq (raw : RawProductPair S spinors.size) (zs : List (Fin (labelCount m)))
    (bl : List (Block spinors.size)) (fit : BlocksFit spinors raw.1 bl) :
    (blocksProgram K spinors c0).run (bl, (cornerWordProgram K c0).run (raw.1, zs)) =
      bl.map (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K raw.1 c0 (labelsOf raw.1 zs))) := by
  rw [blocksProgram_run, cornerWordProgram_run]
  refine List.map_congr_left fun β hβ => ?_
  have hfit := fit.2 β hβ
  have hlen : β.2.length = (spinors.sites β.1).length := by simpa using congrArg List.length hfit
  have hlt : ∀ q ∈ β.2, q < raw.1.length := by
    intro q hq
    by_contra hq'
    have h0 : raw.1[q]? = none := List.getElem?_eq_none_iff.mpr (not_lt.mp hq')
    have hm : (none : Option (Fin S.types)) ∈ β.2.map (fun p => raw.1[p]?) :=
      List.mem_map.mpr ⟨q, hq, h0⟩
    rw [hfit] at hm
    simp at hm
  rw [blockProgram_run K spinors c0 β _ hlen]
  unfold Compress.cBlock blockKey
  have hd : (β.2.map fun p => (List.ofFn fun i : Fin raw.1.length =>
      cornerAt K raw.1 c0 (labelsOf raw.1 zs) i)[p]?.getD c0).length = (spinors.sites β.1).length := by
    simpa using hlen
  simp only [hd, ↓reduceDIte]
  congr 2
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext j
  simp only
  have hj : j.val < β.2.length := by rw [hlen]; exact j.2
  rw [List.getElem_map, getD_ofFn_cornerAt K c0 _ _ _ (hlt _ (List.getElem_mem hj)),
    List.getD_eq_getElem _ _ hj]

/-- The raw program outputs the compressed raw instance for the computed corners. -/
theorem rawProgram_run (x : OverlapInstance (spinors.map K.ι)) (zs : List (Fin (labelCount m))) :
    (rawProgram K spinors c0).run (x.val, zs) =
      Compress.compressedRaw K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 (labelsOf x.val.1 zs))
        x.val := by
  change ((cornerWordProgram K c0).run (x.val.1, zs),
    ((blocksProgram K spinors c0).run (x.val.2.1, (cornerWordProgram K c0).run (x.val.1, zs)),
      (blocksProgram K spinors c0).run (x.val.2.2, (cornerWordProgram K c0).run (x.val.1, zs)))) = _
  rw [blocks_eq K spinors c0 x.val zs _ x.2.1.1, blocks_eq K spinors c0 x.val zs _ x.2.2.1,
    cornerWordProgram_run]
  rfl

/-- The compressed overlap input from an overlap input and labels. -/
def compressedInputProgram :
    Program (SymPlGH.Problem.CaiChen.RecordEntryQuery (OverlapInstance (spinors.map K.ι)) (labelCount m))
      (OverlapInstance (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)))
      (SymPlGH.Problem.CaiChen.recordEntryQueryBits (overlapInstanceBits (spinors.map K.ι)))
      (overlapInstanceBits (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι))) :=
  ((rawProgram K spinors c0).restrictFirstInput (predicate := OverlapValid (spinors.map K.ι))).certifyOutput
    (predicate := OverlapValid (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)))
    (fun input => by
      change OverlapValid _ ((rawProgram K spinors c0).run (input.1.val, input.2))
      rw [rawProgram_run]
      exact Compress.compressedRaw_valid _ _ input.1.2)

/-- Reading the labels of a word from the list of a label function returns the function. -/
theorem labelsOf_ofFn (word : List (Fin S.types)) (z : Fin word.length → Fin (labelCount m)) :
    labelsOf word (List.ofFn z) = z := by
  funext i
  simp [labelsOf]

/-- **The complete entries of the records** from an overlap program at the next level. -/
def entryProgram (P' : OverlapProgram (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE) :
    Program (SymPlGH.Problem.CaiChen.RecordEntryQuery (OverlapInstance (spinors.map K.ι)) (labelCount m)) K.E.K
      (SymPlGH.Problem.CaiChen.recordEntryQueryBits (overlapInstanceBits (spinors.map K.ι)))
      K.E.toValueCodecPresentation.bitEncoding :=
  P'.program.comp (compressedInputProgram K spinors c0)

/-- The entry program outputs the record of the compressed pair at the labels `z`. -/
theorem entryProgram_run (P' : OverlapProgram (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)) K.conjE)
    (x : OverlapInstance (spinors.map K.ι)) (z : Fin x.val.1.length → Fin (labelCount m)) :
    (entryProgram K spinors c0 P').run (x, List.ofFn z) = record K spinors c0 x z := by
  unfold entryProgram
  change P'.program.run ((compressedInputProgram K spinors c0).run (x, List.ofFn z)) = _
  rw [P'.correct]
  change overlapValue _ _ ((rawProgram K spinors c0).run (x.val, List.ofFn z)) = _
  rw [rawProgram_run, labelsOf_ofFn]
  rfl

/-- The factor of one position. -/
def positionFactor (t : Fin S.types) : K.E.K :=
  if 0 < m t then ((labelCount m / m t : ℕ) : K.E.K)⁻¹ else 0

/-- **The factor of the records** as a program. -/
def factorProgram :
    Program (OverlapInstance (spinors.map K.ι)) K.E.K (overlapInstanceBits (spinors.map K.ι))
      K.E.toValueCodecPresentation.bitEncoding :=
  let BL := listBitEncoding (Doubling.blockBits spinors.size)
  ((K.E.toValueCodecPresentation.fieldListProduct.comp
    (mapFramedList (ofFiniteDomain (finBitEncoding S.types) K.E.toValueCodecPresentation.bitEncoding
      (positionFactor K)))).comp
    (projectFirst (listBitEncoding (finBitEncoding S.types)) (prodBitEncoding BL BL))).restrictInput

/-- The factor program outputs the scale of the word. -/
theorem factorProgram_run (x : OverlapInstance (spinors.map K.ι)) :
    (factorProgram K spinors).run x = scale K x.val.1 := by
  classical
  have : CharZero K.E.K := algebraRat.charZero K.E.K
  change (x.val.1.map (positionFactor K)).prod = _
  unfold scale multiplicity
  rw [← Fin.prod_univ_fun_getElem]
  split_ifs with hall
  · rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := hall i
    unfold positionFactor
    split_ifs with h
    · rfl
    · exact absurd hi h
  · obtain ⟨i, hi⟩ := not_forall.mp hall
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold positionFactor
    split_ifs with h
    · exact absurd h hi
    · rfl

end Resolved

end SymPlGH.Evaluation.Odd.Overlap
