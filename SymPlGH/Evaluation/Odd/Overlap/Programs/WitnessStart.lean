module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.TestSteps
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedRawProgram
public import SymPlGH.Algorithm.BlockProductFrameProgram
public import SymPlGH.Complexity.Structured.FramedListEnumerate
public import SymPlGH.Complexity.Structured.FramedListAppend
public import SymPlGH.Complexity.Structured.FramedListEqual

/-!
# The start of the support witness and the bra-block tests

Theorem 15.22 (at `j=0` the support is the conjunction of bounded nonzero-block
relations, so Section 12 builds its witness using variable identifications), Lemmas 12.7 and 12.8.

Whether a block survives its corners (`Tests.BlockLive`) depends only on its compressed spinor
(`liveIdx`), that is on its spinor and the labels on its positions. On a block that fits the word,
the site types at its positions are the sites of its spinor, so the surviving label tuples are a
fixed finite table of the spinor (`liveTuples`). Hence:

* `startProgram`: the frame of the ket blocks that survive their corners, a product over the ket
  blocks (`startProgram_for`, through `BlockFrame.blockFrameProgram_for`);
* `stepListProgram`: the steps `(x, i)` for `i < #bra + n`;
* `braLiveProgram`, `braSameProgram`: the flags of the bra-block filter and of equal labels on a
  bra block, read at the step `i`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace WitnessProg

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured Resolved Tests
open SymPlGH.Algorithm.BlockFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}
  (K : ResCorners.Corners C m r) (spinors : SpinorList L S) (c0 : Fin K.S'.types)

/-- `labelCount m` is nonzero. -/
instance labelCount_neZero : NeZero (labelCount m) := ⟨(labelCount_pos m).ne'⟩

/-! ### Live blocks -/

/-- A compressed spinor is not zero. -/
def liveIdx (k : Fin (compSize K spinors)) : Bool := by
  classical
  exact decide (∃ ℓ', (Compress.compressedSpinors K.data K.conjE (spinors.map K.ι)).coeff k ℓ' ≠ 0)

/-- A block is live at a label tuple exactly when its compressed block index is live. -/
theorem blockLive_iff (x : OverlapInstance (spinors.map K.ι)) (β : Block spinors.size)
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    BlockLive K spinors c0 x β z ↔
      liveIdx K spinors (Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β).1 :=
  by simp [BlockLive, liveIdx]

/-- **The surviving label tuples of a spinor**: the tuples of labels on its sites whose corners
give a nonzero compressed spinor. -/
def liveTuples (k : Fin spinors.size) : List (List (Fin (labelCount m))) := by
  classical
  exact ((Finset.univ : Finset (Fin (spinors.sites k).length → Fin (labelCount m))).toList.filter
    fun t => liveIdx K spinors (Compress.cEnum (spinors.map K.ι)
      ⟨k, fun j => cornerOf K c0 ((spinors.sites k)[j], t j)⟩)).map List.ofFn

/-- The facts of a block that fits the word. -/
theorem fit_facts {word : List (Fin S.types)} {β : Block spinors.size}
    (hfit : β.2.map (fun p => word[p]?) = (spinors.sites β.1).map some) :
    ∃ hlen : β.2.length = (spinors.sites β.1).length,
      ∀ (j : ℕ) (hj : j < β.2.length), ∃ hp : β.2[j] < word.length,
        word[β.2[j]] = (spinors.sites β.1)[j]'(lt_of_lt_of_eq hj hlen) := by
  have hlen : β.2.length = (spinors.sites β.1).length := by
    simpa using congrArg List.length hfit
  refine ⟨hlen, fun j hj => ?_⟩
  have h := congrArg (fun l => l[j]?) hfit
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (lt_of_lt_of_eq hj hlen), Option.map_some] at h
  have h' : word[β.2[j]]? = some (spinors.sites β.1)[j] := Option.some.inj h
  have hp : β.2[j] < word.length := by
    by_contra hp
    rw [List.getElem?_eq_none (by omega)] at h'
    simp at h'
  refine ⟨hp, ?_⟩
  rw [List.getElem?_eq_getElem hp] at h'
  exact Option.some.inj h'

/-- The corner at a position is the corner of its type and label. -/
theorem cornerAt_eq_cornerOf (word : List (Fin S.types)) (z : Fin word.length → Fin (labelCount m))
    (p : ℕ) (hp : p < word.length) (t : Fin S.types) (ht : word[p] = t) :
    cornerAt K word c0 z p = cornerOf K c0 (t, z ⟨p, hp⟩) := by
  subst ht
  simp [cornerAt, cornerOf, hp]

/-- **A fitting block survives its corners exactly when its labels are a surviving tuple.** -/
theorem restrict_mem_liveTuples_iff (x : OverlapInstance (spinors.map K.ι)) (β : Block spinors.size)
    (hfit : β.2.map (fun p => x.val.1[p]?) = (spinors.sites β.1).map some)
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    restrict (List.ofFn z) β.2 ∈ liveTuples K spinors c0 β.1 ↔ BlockLive K spinors c0 x β z := by
  classical
  obtain ⟨hlen, hpos⟩ := fit_facts spinors hfit
  let t0 : Fin (spinors.sites β.1).length → Fin (labelCount m) := fun j =>
    z ⟨β.2[j.val]'(lt_of_lt_of_eq j.2 hlen.symm), (hpos j.val (lt_of_lt_of_eq j.2 hlen.symm)).1⟩
  have hrestrict : restrict (List.ofFn z) β.2 = List.ofFn t0 := by
    apply List.ext_getElem (by simp [restrict, hlen])
    intro j h1 h2
    simp only [restrict, List.getElem_map, List.getElem_ofFn, t0]
    exact getD_ofFn z ⟨_, (hpos j (by simpa [restrict] using h1)).1⟩
  have hkey : Compress.cBlock K.data K.conjE (spinors.map K.ι) (cornerAt K x.val.1 c0 z) β =
      (Compress.cEnum (spinors.map K.ι) ⟨β.1, fun j => cornerOf K c0 ((spinors.sites β.1)[j], t0 j)⟩, β.2) := by
    unfold Compress.cBlock
    congr 2
    refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
    have hj : j.val < β.2.length := lt_of_lt_of_eq j.2 hlen.symm
    obtain ⟨hp, ht⟩ := hpos j.val hj
    simp only [List.getD_eq_getElem _ _ hj]
    exact cornerAt_eq_cornerOf K c0 _ z _ hp _ ht
  rw [blockLive_iff, hkey, hrestrict]
  unfold liveTuples
  simp only [List.mem_map, List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, he⟩
    rw [List.ofFn_inj.mp he] at ht
    exact ht
  · intro h
    exact ⟨t0, h, rfl⟩

/-! ### The start -/

/-- The ket blocks with their surviving label tuples. -/
def ketBlocks (raw : RawProductPair S spinors.size) : List (List ℕ × List (List (Fin (labelCount m)))) :=
  raw.2.1.map fun β => (β.2, liveTuples K spinors c0 β.1)

/-- The ket blocks are live exactly when the block relation holds. -/
theorem ketLive_iff (x : OverlapInstance (spinors.map K.ι)) (z : Fin x.val.1.length → Fin (labelCount m)) :
    KetLive K spinors c0 x z ↔ BlockRel (ketBlocks K spinors c0 x.val) z := by
  unfold KetLive BlockRel ketBlocks
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun β hβ => ?_
  exact (restrict_mem_liveTuples_iff K spinors c0 x β (x.2.1.1.2 β hβ) z).symm

/-- The ket blocks partition the positions of the word. -/
theorem partition_ketBlocks (x : OverlapInstance (spinors.map K.ι)) :
    Partition (ketBlocks K spinors c0 x.val) x.val.1.length where
  nodup := by
    unfold ketBlocks
    rw [List.flatMap_map]
    exact x.2.1.1.1
  lt := by
    intro b hb p hp
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hb
    exact ((x.2.1.2 p).mp (List.mem_flatMap.mpr ⟨β, hβ, hp⟩))
  cover := by
    intro p hp
    obtain ⟨β, hβ, hpβ⟩ := List.mem_flatMap.mp ((x.2.1.2 p).mpr hp)
    exact ⟨_, List.mem_map.mpr ⟨β, hβ, rfl⟩, hpβ⟩
  length := by
    intro b hb loc hloc
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hlen, -⟩ := fit_facts spinors (x.2.1.1.2 β hβ)
    unfold liveTuples at hloc
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hloc
    simpa using hlen.symm

abbrev WitnessStart.BB (n : ℕ) := Doubling.blockBits n
open WitnessStart
abbrev RowB_witnessStart (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev FrameBlockB (d : ℕ) := prodBitEncoding (listBitEncoding natBitEncoding) (listBitEncoding (RowB_witnessStart d))
abbrev BL_witnessStart (n : ℕ) := listBitEncoding (BB n)
abbrev WordB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)

/-- The word of a raw pair. -/
def wordOf (n : ℕ) : Program (RawProductPair S n) (List (Fin S.types)) (rawProductPairBits S n) (WordB S) :=
  projectFirst (WordB S) (prodBitEncoding (BL_witnessStart n) (BL_witnessStart n))

/-- The ket blocks of a raw pair. -/
def ketOf (n : ℕ) : Program (RawProductPair S n) (List (Block n)) (rawProductPairBits S n) (BL_witnessStart n) :=
  (projectFirst (BL_witnessStart n) (BL_witnessStart n)).comp (projectSecond (WordB S) (prodBitEncoding (BL_witnessStart n) (BL_witnessStart n)))

/-- The bra blocks of a raw pair. -/
def braOf (n : ℕ) : Program (RawProductPair S n) (List (Block n)) (rawProductPairBits S n) (BL_witnessStart n) :=
  (projectSecond (BL_witnessStart n) (BL_witnessStart n)).comp (projectSecond (WordB S) (prodBitEncoding (BL_witnessStart n) (BL_witnessStart n)))

/-- One ket block with its surviving tuples. -/
def ketBlockProgram :
    Program (Block spinors.size) (List ℕ × List (List (Fin (labelCount m)))) (BB spinors.size)
      (FrameBlockB (labelCount m)) :=
  (projectSecond (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)).fanout
    ((ofFiniteDomain (finBitEncoding spinors.size) (listBitEncoding (RowB_witnessStart (labelCount m)))
      (liveTuples K spinors c0)).comp
      (projectFirst (finBitEncoding spinors.size) (listBitEncoding natBitEncoding)))

/-- **The start of the witness**: the frame of the product over the ket blocks. -/
def startProgram :
    Program (OverlapInstance (spinors.map K.ι)) (SymPlGH.Record.RecordFrameCode (labelCount m))
      (overlapInstanceBits (spinors.map K.ι)) (SymPlGH.Record.recordFrameCodeBits (labelCount m)) :=
  let markers := (mapFramedList (constant (finBitEncoding S.types) unitBitEncoding ())).comp
    (wordOf spinors.size)
  let blocks := (mapFramedList (ketBlockProgram K spinors c0)).comp (ketOf spinors.size)
  (blockFrameProgram.comp (markers.fanout blocks)).restrictInput

/-- The start program runs the block frame program on the ket blocks. -/
theorem startProgram_run (x : OverlapInstance (spinors.map K.ι)) :
    (startProgram K spinors c0).run x =
      blockFrameProgram.run (x.val.1.map fun _ => (), ketBlocks K spinors c0 x.val) := by
  rfl

/-- A record frame code for a relation is one for any relation equivalent to it after reindexing. -/
theorem recordFrameFor_congr {d n n' : ℕ} (h : n = n') {R : (Fin n → Fin d) → Prop}
    {R' : (Fin n' → Fin d) → Prop} (hR : ∀ z : Fin n' → Fin d, R (fun i => z (Fin.cast h i)) ↔ R' z)
    {code : SymPlGH.Record.RecordFrameCode d} (hc : SymPlGH.Record.RecordFrameFor R code) :
    SymPlGH.Record.RecordFrameFor R' code := by
  subst h
  have : R = R' := funext fun z => propext (hR z)
  subst this
  exact hc

/-- **The start prints a frame of the surviving ket blocks.** -/
theorem startProgram_for (x : OverlapInstance (spinors.map K.ι)) :
    SymPlGH.Record.RecordFrameFor (KetLive K spinors c0 x) ((startProgram K spinors c0).run x) := by
  rw [startProgram_run]
  have hlen : (x.val.1.map fun _ => ()).length = x.val.1.length := List.length_map _
  have hpart := partition_ketBlocks K spinors c0 x
  rw [← hlen] at hpart
  refine recordFrameFor_congr hlen ?_ (blockFrameProgram_for _ _ hpart)
  intro z
  rw [ketLive_iff]
  unfold BlockRel
  have hz : List.ofFn (fun i => z (Fin.cast hlen i)) = List.ofFn z := by
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp
  rw [hz]

/-! ### The steps -/

/-- The indices `0, …, #l - 1` of a list of markers. -/
def rangeOf : Program (List Unit) (List ℕ) (listBitEncoding unitBitEncoding) (listBitEncoding natBitEncoding) :=
  (mapFramedList (projectFirst natBitEncoding unitBitEncoding)).comp (enumerateFramedList unitBitEncoding)

/-- The range program outputs the range of the length. -/
theorem rangeOf_run (l : List Unit) : rangeOf.run l = List.range l.length := by
  simp [rangeOf, List.mapIdx_eq_ofFn, List.ofFn_eq_map, Function.comp_def, List.map_coe_finRange_eq_range]

/-- One marker per bra block and per position. -/
def stepMarks :
    Program (RawProductPair S spinors.size) (List Unit) (rawProductPairBits S spinors.size)
      (listBitEncoding unitBitEncoding) :=
  (appendFramedList unitBitEncoding).comp
    (((mapFramedList (constant (BB spinors.size) unitBitEncoding ())).comp (braOf spinors.size)).fanout
      ((mapFramedList (constant (finBitEncoding S.types) unitBitEncoding ())).comp (wordOf spinors.size)))

/-- The step marks list one mark per bra block and per letter. -/
theorem stepMarks_run (raw : RawProductPair S spinors.size) :
    (stepMarks spinors).run raw = (raw.2.2.map fun _ => ()) ++ raw.1.map fun _ => () := rfl

/-- **The steps of the witness**: `(x, i)` for `i < #bra + n`. -/
def stepListProgram :
    Program (OverlapInstance (spinors.map K.ι)) (List (OverlapInstance (spinors.map K.ι) × ℕ))
      (overlapInstanceBits (spinors.map K.ι))
      (listBitEncoding (prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding)) :=
  let I := overlapInstanceBits (spinors.map K.ι)
  let raw := Program.eraseSubtype (rawProductPairBits S spinors.size) (OverlapValid (spinors.map K.ι))
  let idx := rangeOf.comp ((stepMarks spinors).comp raw)
  (mapFramedList (swapProduct natBitEncoding I)).comp
    ((attachRetainedToFramedList natBitEncoding I).comp (idx.fanout (Program.identity I)))

/-- The step list program lists the steps with the instance. -/
theorem stepListProgram_run' (x : OverlapInstance (spinors.map K.ι)) :
    (stepListProgram K spinors).run x =
      ((rangeOf.run ((stepMarks spinors).run x.val)).map fun i => (i, x)).map
        (swapProduct natBitEncoding (overlapInstanceBits (spinors.map K.ι))).run := rfl

/-- The step list program lists the steps of the instance. -/
theorem stepListProgram_run (x : OverlapInstance (spinors.map K.ι)) :
    (stepListProgram K spinors).run x =
      (List.range (x.val.2.2.length + x.val.1.length)).map fun i => (x, i) := by
  rw [stepListProgram_run', rangeOf_run, stepMarks_run, List.map_map]
  simp [swapProduct_run, Function.comp_def]

/-! ### The bra-block tests -/

abbrev WitnessStart.ZB (d : ℕ) := listBitEncoding (finBitEncoding d)
abbrev WitnessStart.EB (spinors : SpinorList L S) (K : ResCorners.Corners C m r) :=
  prodBitEncoding (overlapInstanceBits (spinors.map K.ι)) natBitEncoding

/-- The live flag of one block with the corner word. -/
def blockLiveProgram :
    Program (Block spinors.size × List (Fin K.S'.types)) Bool
      (prodBitEncoding (BB spinors.size) (listBitEncoding (finBitEncoding K.S'.types))) boolBitEncoding :=
  (ofFiniteDomain (finBitEncoding (compSize K spinors)) boolBitEncoding (liveIdx K spinors)).comp
    ((projectFirst (finBitEncoding (compSize K spinors)) (listBitEncoding natBitEncoding)).comp
      (blockProgram K spinors c0))

/-- The raw pair and the labels of a step input. -/
def rawZs :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m)))
      (RawProductPair S spinors.size × List (Fin (labelCount m)))
      (prodBitEncoding (EB spinors K) (ZB (labelCount m)))
      (prodBitEncoding (rawProductPairBits S spinors.size) (ZB (labelCount m))) :=
  ((Program.eraseSubtype (rawProductPairBits S spinors.size) (OverlapValid (spinors.map K.ι))).comp
    ((projectFirst (overlapInstanceBits (spinors.map K.ι)) natBitEncoding).comp
      (projectFirst (EB spinors K) (ZB (labelCount m))))).fanout
    (projectSecond (EB spinors K) (ZB (labelCount m)))

/-- The step index of a step input. -/
def stepOf {α : Type} (enc : BitEncoding α) :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × α) ℕ (prodBitEncoding (EB spinors K) enc)
      natBitEncoding :=
  (projectSecond (overlapInstanceBits (spinors.map K.ι)) natBitEncoding).comp
    (projectFirst (EB spinors K) enc)

/-- The live flags of the bra blocks. -/
def braFlags :
    Program (RawProductPair S spinors.size × List (Fin (labelCount m))) (List Bool)
      (prodBitEncoding (rawProductPairBits S spinors.size) (ZB (labelCount m))) (listBitEncoding boolBitEncoding) :=
  let R := rawProductPairBits S spinors.size
  let Z := ZB (labelCount m)
  let raw := projectFirst R Z
  let cw := (cornerWordProgram K c0).comp (((wordOf spinors.size).comp raw).fanout (projectSecond R Z))
  (mapFramedList (blockLiveProgram K spinors c0)).comp
    ((attachRetainedToFramedList (BB spinors.size) (listBitEncoding (finBitEncoding K.S'.types))).comp
      (((braOf spinors.size).comp raw).fanout cw))

/-- The bra flags record which bra blocks are live. -/
theorem braFlags_run (raw : RawProductPair S spinors.size) (zs : List (Fin (labelCount m))) :
    (braFlags K spinors c0).run (raw, zs) =
      raw.2.2.map fun β => (blockLiveProgram K spinors c0).run (β, (cornerWordProgram K c0).run (raw.1, zs)) := by
  simp only [braFlags, braOf, wordOf, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, List.map_map, Function.comp_def]
  rfl

/-- **The bra-block filter** at the step `i` (`false` beyond the bra blocks). -/
def braLiveProgram :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × List (Fin (labelCount m))) Bool
      (prodBitEncoding (EB spinors K) (ZB (labelCount m))) boolBitEncoding :=
  (selectFramedListGetD boolBitEncoding false).comp
    ((stepOf K spinors (ZB (labelCount m))).fanout ((braFlags K spinors c0).comp (rawZs K spinors)))

/-- The bra live program reads the bra flag at `i`. -/
theorem braLiveProgram_run' (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (zs : List (Fin (labelCount m))) :
    (braLiveProgram K spinors c0).run ((x, i), zs) = ((braFlags K spinors c0).run (x.val, zs))[i]?.getD false :=
  rfl

/-- The block live program decides block liveness. -/
theorem blockLiveProgram_run (x : OverlapInstance (spinors.map K.ι)) (β : Block spinors.size)
    (hβ : β ∈ x.val.2.2) (z : Fin x.val.1.length → Fin (labelCount m)) :
    (blockLiveProgram K spinors c0).run (β, (cornerWordProgram K c0).run (x.val.1, List.ofFn z)) =
      true ↔ BlockLive K spinors c0 x β z := by
  have h := blocks_eq K spinors c0 x.val (List.ofFn z) [β]
    ⟨by simpa [positions] using (List.nodup_flatMap.mp x.2.2.1.1).1 β hβ,
      fun β' hβ' => by rw [List.mem_singleton.mp hβ']; exact x.2.2.1.2 β hβ⟩
  rw [blocksProgram_run, List.map_singleton, List.map_singleton, List.singleton_inj] at h
  rw [blockLiveProgram, Program.comp_run, Program.comp_run, h, labelsOf_ofFn, blockLive_iff]
  simp [ofFiniteDomain]

/-- The bra-live program accepts exactly the labels at which bra block `i` is live. -/
theorem braLiveProgram_run (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (hi : i < x.val.2.2.length)
    (z : Fin x.val.1.length → Fin (labelCount m)) :
    (braLiveProgram K spinors c0).run ((x, i), List.ofFn z) = true ↔
      BlockLive K spinors c0 x x.val.2.2[i] z := by
  rw [braLiveProgram_run', braFlags_run, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some]
  exact blockLiveProgram_run K spinors c0 x _ (List.getElem_mem hi) z

/-- The equality flags of the labels on the bra blocks. -/
def braSameFlags :
    Program (RawProductPair S spinors.size × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
      (List Bool)
      (prodBitEncoding (rawProductPairBits S spinors.size) (prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))))
      (listBitEncoding boolBitEncoding) :=
  let R := rawProductPairBits S spinors.size
  let Z := ZB (labelCount m)
  let ZZ := prodBitEncoding Z Z
  let P := listBitEncoding natBitEncoding
  let entry : Program (List ℕ × (List (Fin (labelCount m)) × List (Fin (labelCount m)))) Bool
      (prodBitEncoding P ZZ) boolBitEncoding :=
    let pos := projectFirst P ZZ
    let a := (gatherFramedList (finBitEncoding (labelCount m)) (label0 m)).comp
      (((projectFirst Z Z).comp (projectSecond P ZZ)).fanout pos)
    let b := (gatherFramedList (finBitEncoding (labelCount m)) (label0 m)).comp
      (((projectSecond Z Z).comp (projectSecond P ZZ)).fanout pos)
    (equalFramedLists (finBitEncoding (labelCount m))).comp (a.fanout b)
  let positionsOf := (mapFramedList (projectSecond (finBitEncoding spinors.size) P)).comp
    ((braOf spinors.size).comp (projectFirst R ZZ))
  (mapFramedList entry).comp
    ((attachRetainedToFramedList P ZZ).comp (positionsOf.fanout (projectSecond R ZZ)))

/-- The bra sameness flags record which bra blocks read equal labels. -/
theorem braSameFlags_run (raw : RawProductPair S spinors.size)
    (zz : List (Fin (labelCount m)) × List (Fin (labelCount m))) :
    (braSameFlags spinors).run (raw, zz) = raw.2.2.map fun β =>
      (β.2.map fun q => zz.1[q]?.getD (label0 m)) == (β.2.map fun q => zz.2[q]?.getD (label0 m)) := by
  simp only [braSameFlags, braOf, Program.comp_run, Program.fanout_run, mapFramedList_run,
    attachRetainedToFramedList_run, projectFirst_run, projectSecond_run, gatherFramedList_run,
    equalFramedLists_run, List.map_map, Function.comp_def]
  rfl

/-- **Equal labels on the bra block** of the step `i`. -/
def braSameProgram :
    Program ((OverlapInstance (spinors.map K.ι) × ℕ) × (List (Fin (labelCount m)) × List (Fin (labelCount m))))
      Bool (prodBitEncoding (EB spinors K) (prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))))
      boolBitEncoding :=
  let ZZ := prodBitEncoding (ZB (labelCount m)) (ZB (labelCount m))
  let raw := (Program.eraseSubtype (rawProductPairBits S spinors.size) (OverlapValid (spinors.map K.ι))).comp
    ((projectFirst (overlapInstanceBits (spinors.map K.ι)) natBitEncoding).comp
      (projectFirst (EB spinors K) ZZ))
  (selectFramedListGetD boolBitEncoding false).comp
    ((stepOf K spinors ZZ).fanout ((braSameFlags spinors).comp (raw.fanout (projectSecond (EB spinors K) ZZ))))

/-- The bra-same program accepts exactly the label pairs agreeing on bra block `i`. -/
theorem braSameProgram_run (x : OverlapInstance (spinors.map K.ι)) (i : ℕ) (hi : i < x.val.2.2.length)
    (a b : Fin x.val.1.length → Fin (labelCount m)) :
    (braSameProgram K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) = true ↔
      ∀ p ∈ x.val.2.2[i].2, ∀ hp : p < x.val.1.length, a ⟨p, hp⟩ = b ⟨p, hp⟩ := by
  have e : (braSameProgram K spinors).run ((x, i), (List.ofFn a, List.ofFn b)) =
      ((braSameFlags spinors).run (x.val, (List.ofFn a, List.ofFn b)))[i]?.getD false := rfl
  rw [e, braSameFlags_run, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.getD_some, beq_iff_eq]
  have hlt : ∀ p ∈ x.val.2.2[i].2, p < x.val.1.length := fun p hp =>
    (x.2.2.2 p).mp (List.mem_flatMap.mpr ⟨_, List.getElem_mem hi, hp⟩)
  constructor
  · intro h p hp hp'
    have := congrArg (fun l => l[(x.val.2.2[i].2).idxOf p]?) h
    simp only [List.getElem?_map, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hp),
      List.getElem_idxOf, Option.map_some, List.getElem?_ofFn, Option.some.injEq] at this
    simpa [List.getElem?_ofFn, hp'] using this
  · intro h
    refine List.map_congr_left fun p hp => ?_
    simp [hlt p hp, h p hp (hlt p hp)]

end WitnessProg

end SymPlGH.Evaluation.Odd.Overlap
