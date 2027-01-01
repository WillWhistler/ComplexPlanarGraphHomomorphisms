module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementOverlap
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledRawProgram
public import SymPlGH.Complexity.Structured.FramedListSelect
public import SymPlGH.Complexity.Structured.FixedProgramList
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Statement.FieldListProductProgram

/-!
# Transport of overlap programs along a refinement

Theorem 15.22 (all factor identifications are chosen once per site, the same
identification being used on both sides, and block scalar updates multiply only polynomially many of these
constants).

The refined pair `refineRaw` is a valid overlap input (`refineRaw_valid`) and is computed by list
programs (`refineRawProgram`): the factor word by a fixed table per letter, the refined blocks of a
block by the fixed table of the law and lookups in the list `expand w ps` of factor positions,
computed by natural arithmetic. The overlap is the product of the scalars of the law (fixed tables, a
field product) times the refined overlap (`overlapValue_refineRaw`). Hence `refinement_transport`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open Koszul
open SymPlGH SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {S S' : SiteAlphabet}

/-- Expanding position lists preserves permutations. -/
theorem expand_perm (w : ℕ) {ps qs : List ℕ} (h : ps.Perm qs) : (expand w ps).Perm (expand w qs) :=
  h.flatMap_right _

section Law

variable {L L' : ExactFieldPresentation} {spinors : SpinorList L S} {ι : L.K →+* L'.K}
  {R : Refinement S S' L'.K} {spinors' : SpinorList L' S'}
  (law : RefinementLaw spinors ι R spinors')

/-- The positions of the refined blocks are a permutation of the range of the factor word. -/
theorem perm_positions_refineBlocks {u : List (Fin S.types)} (A : List (Block spinors.size))
    (cover : BlocksCover spinors u A) :
    (positions (refineBlocks law A)).Perm (List.range (R.width * u.length)) := by
  rw [positions_refineBlocks]
  have hfit : ∀ β ∈ A, β.2.map (fun p => u[p]?) = (spinors.sites β.1).map some :=
    fun β hβ => cover.1.2 β hβ
  have h1 : (A.flatMap fun β => (positions (law.blocks β.1)).map fun l =>
      (expand R.width β.2).getD l 0).Perm (expand R.width (positions A)) := by
    have : ∀ B : List (Block spinors.size), (∀ β ∈ B, β ∈ A) →
        (B.flatMap fun β => (positions (law.blocks β.1)).map fun l =>
          (expand R.width β.2).getD l 0).Perm (expand R.width (positions B)) := by
      intro B hB
      induction B with
      | nil => simp [expand, positions]
      | cons β B ih =>
        simp only [List.flatMap_cons, positions] at ih ⊢
        rw [expand_append]
        exact (perm_map_expand R.width β.2 _ (perm_positions_law law β (hfit β (hB β (by simp))))).append
          (ih fun γ hγ => hB γ (List.mem_cons_of_mem _ hγ))
    exact this A fun β hβ => hβ
  have hpos : (positions A).Perm (List.range u.length) := by
    rw [List.perm_ext_iff_of_nodup cover.1.1 List.nodup_range]
    intro p; rw [cover.2 p, List.mem_range]
  refine h1.trans ((expand_perm R.width hpos).trans ?_)
  rw [List.range_eq_range', ← range_mul_eq_expand]

/-- **The refined pair is a valid overlap input.** -/
theorem refineRaw_valid (raw : RawProductPair S spinors.size) (hv : OverlapValid spinors raw) :
    OverlapValid spinors' (refineRaw law raw) := by
  have one : ∀ A : List (Block spinors.size), BlocksCover spinors raw.1 A →
      BlocksCover spinors' (R.factorWord raw.1) (refineBlocks law A) := by
    intro A cover
    have hperm := perm_positions_refineBlocks law A cover
    refine ⟨⟨hperm.nodup_iff.mpr List.nodup_range, ?_⟩, ?_⟩
    · intro β'' hβ''
      obtain ⟨β, hβ, hβ''⟩ := List.mem_flatMap.mp hβ''
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.mp hβ''
      have hfit := cover.1.2 β hβ
      have hfit' := (law.cover β.1).1.2 β' hβ'
      rw [← hfit', List.map_map]
      apply List.map_congr_left
      intro l hl
      have hlt : l < (R.factorWord (spinors.sites β.1)).length :=
        ((law.cover β.1).2 l).mp (List.mem_flatMap.mpr ⟨β', hβ', hl⟩)
      obtain ⟨h, he⟩ := local_type (R := R) β hfit hlt
      simp only [Function.comp_apply]
      rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hlt, he]
    · intro p
      rw [hperm.mem_iff, List.mem_range, R.length_factorWord]
  exact ⟨one _ hv.1, one _ hv.2⟩

end Law

section Programs

open Doubling (blockBits)

abbrev RefinementProgram.NB := natBitEncoding
open RefinementProgram
abbrev RefinementProgram.NL := listBitEncoding natBitEncoding

/-- `p ↦ p w + f`. -/
def affineProgram (w f : ℕ) : Program ℕ ℕ NB NB :=
  add.comp ((multiplication.comp ((Program.identity NB).fanout (constant NB NB w))).fanout
    (constant NB NB f))

/-- The affine program computes `p · w + f`. -/
theorem affineProgram_run (w f p : ℕ) : (affineProgram w f).run p = p * w + f := rfl

/-- `p ↦ [p w, …, p w + w - 1]`. -/
def groupProgram (w : ℕ) : Program ℕ (List ℕ) NB NL :=
  listFixedPrograms NB NB ((List.range w).map (affineProgram w))

/-- The group program lists the factor positions of a letter. -/
theorem groupProgram_run (w p : ℕ) :
    (groupProgram w).run p = (List.range w).map fun f => p * w + f := by
  simp [groupProgram, List.map_map, Function.comp_def, affineProgram_run]

/-- The factor positions of a list of positions. -/
def expandProgram (w : ℕ) : Program (List ℕ) (List ℕ) NL NL :=
  (flattenFramedList NB).comp (mapFramedList (groupProgram w))

/-- The expansion program expands the positions. -/
theorem expandProgram_run (w : ℕ) (ps : List ℕ) : (expandProgram w).run ps = expand w ps := by
  have h : (groupProgram w).run = fun p => (List.range w).map fun f => p * w + f :=
    funext (groupProgram_run w)
  simp [expandProgram, expand, h, List.flatMap]

/-- `(ls, E) ↦ ls.map (E.getD · 0)`. -/
def lookupAllProgram : Program (List ℕ × List ℕ) (List ℕ) (prodBitEncoding NL NL) NL :=
  (mapFramedList (selectFramedListGetD NB 0)).comp (attachRetainedToFramedList NB NL)

/-- The lookup program reads every listed position. -/
theorem lookupAllProgram_run (ls E : List ℕ) :
    lookupAllProgram.run (ls, E) = ls.map fun l => E.getD l 0 := by
  simp [lookupAllProgram, selectFramedListGetD_run, List.getD_eq_getElem?_getD]

/-- A block of the law read through the factor positions of a block. -/
def refineOneProgram (m' : ℕ) : Program (Block m' × List ℕ) (Block m')
    (prodBitEncoding (blockBits m') NL) (blockBits m') :=
  ((projectFirst (finBitEncoding m') NL).comp (projectFirst (blockBits m') NL)).fanout
    (lookupAllProgram.comp
      (((projectSecond (finBitEncoding m') NL).comp (projectFirst (blockBits m') NL)).fanout
        (projectSecond (blockBits m') NL)))

/-- The program refining one block replaces its positions by their images. -/
theorem refineOneProgram_run (m' : ℕ) (β' : Block m') (E : List ℕ) :
    (refineOneProgram m').run (β', E) = (β'.1, β'.2.map fun l => E.getD l 0) := by
  change (β'.1, lookupAllProgram.run (β'.2, E)) = _
  rw [lookupAllProgram_run]

variable {L L' : ExactFieldPresentation} {spinors : SpinorList L S} {ι : L.K →+* L'.K}
  {R : Refinement S S' L'.K} {spinors' : SpinorList L' S'}
  (law : RefinementLaw spinors ι R spinors')

/-- The refined blocks of a block. -/
def refineBlockProgram :
    Program (Block spinors.size) (List (Block spinors'.size)) (blockBits spinors.size)
      (listBitEncoding (blockBits spinors'.size)) :=
  (mapFramedList (refineOneProgram spinors'.size)).comp
    ((attachRetainedToFramedList (blockBits spinors'.size) NL).comp
      (((ofFiniteDomain (finBitEncoding spinors.size) (listBitEncoding (blockBits spinors'.size))
          law.blocks).comp (projectFirst (finBitEncoding spinors.size) NL)).fanout
        ((expandProgram R.width).comp (projectSecond (finBitEncoding spinors.size) NL))))

/-- The refine block program computes the refined block. -/
theorem refineBlockProgram_run (β : Block spinors.size) :
    (refineBlockProgram law).run β = refineBlock law β := by
  change ((law.blocks β.1).map fun β' => (β', (expandProgram R.width).run β.2)).map
    (refineOneProgram spinors'.size).run = _
  simp [refineOneProgram_run, expandProgram_run, refineBlock, List.map_map, Function.comp_def]

/-- The refined block list. -/
def refineBlocksProgram :
    Program (List (Block spinors.size)) (List (Block spinors'.size))
      (listBitEncoding (blockBits spinors.size)) (listBitEncoding (blockBits spinors'.size)) :=
  (flattenFramedList (blockBits spinors'.size)).comp (mapFramedList (refineBlockProgram law))

/-- The refine blocks program computes the refined blocks. -/
theorem refineBlocksProgram_run (bl : List (Block spinors.size)) :
    (refineBlocksProgram law).run bl = refineBlocks law bl := by
  have h : (refineBlockProgram law).run = refineBlock law := funext (refineBlockProgram_run law)
  simp [refineBlocksProgram, h, refineBlocks, List.flatMap]

/-- The factor word. -/
def factorWordProgram (R : Refinement S S' L'.K) :
    Program (List (Fin S.types)) (List (Fin S'.types)) (listBitEncoding (finBitEncoding S.types))
      (listBitEncoding (finBitEncoding S'.types)) :=
  (flattenFramedList (finBitEncoding S'.types)).comp
    (mapFramedList (ofFiniteDomain (finBitEncoding S.types) (listBitEncoding (finBitEncoding S'.types))
      R.factors))

/-- The factor word program computes the factor word. -/
theorem factorWordProgram_run (u : List (Fin S.types)) :
    (factorWordProgram R).run u = R.factorWord u := by
  have h : (ofFiniteDomain (finBitEncoding S.types) (listBitEncoding (finBitEncoding S'.types))
      R.factors).run = R.factors := rfl
  simp [factorWordProgram, Refinement.factorWord, h, List.flatMap]

/-- **The refined pair as a program.** -/
def refineRawProgram :
    Program (RawProductPair S spinors.size) (RawProductPair S' spinors'.size)
      (rawProductPairBits S spinors.size) (rawProductPairBits S' spinors'.size) :=
  let W := listBitEncoding (finBitEncoding S.types)
  let KB := listBitEncoding (blockBits spinors.size)
  let P := prodBitEncoding KB KB
  ((factorWordProgram R).comp (projectFirst W P)).fanout
    (((refineBlocksProgram law).comp ((projectFirst KB KB).comp (projectSecond W P))).fanout
      ((refineBlocksProgram law).comp ((projectSecond KB KB).comp (projectSecond W P))))

/-- The refine program computes the refined product pair. -/
theorem refineRawProgram_run (raw : RawProductPair S spinors.size) :
    (refineRawProgram law).run raw = refineRaw law raw := by
  obtain ⟨u, A, B⟩ := raw
  change ((factorWordProgram R).run u, ((refineBlocksProgram law).run A,
    (refineBlocksProgram law).run B)) = _
  rw [factorWordProgram_run, refineBlocksProgram_run, refineBlocksProgram_run]
  rfl

/-- The product of a fixed table of field values over the spinor indices of a block list. -/
def scalarProductProgram (f : Fin spinors.size → L'.K) :
    Program (List (Block spinors.size)) L'.K (listBitEncoding (blockBits spinors.size))
      L'.toValueCodecPresentation.bitEncoding :=
  L'.toValueCodecPresentation.fieldListProduct.comp
    (mapFramedList ((ofFiniteDomain (finBitEncoding spinors.size)
      L'.toValueCodecPresentation.bitEncoding f).comp
        (projectFirst (finBitEncoding spinors.size) NL)))

/-- The scalar product program multiplies the block scalars. -/
theorem scalarProductProgram_run (f : Fin spinors.size → L'.K) (bl : List (Block spinors.size)) :
    (scalarProductProgram (spinors := spinors) f).run bl = (bl.map fun β => f β.1).prod := by
  change ((bl.map fun β => f β.1)).prod = _
  rfl

/-- **The overlap program of the original list from that of the refined list.** -/
def transportProgram {conj' : L'.K →+* L'.K} (hiso : R.Isometry conj') (hev : R.Even)
    (P' : OverlapProgram spinors' conj') : OverlapProgram (spinors.map ι) conj' where
  program :=
    let W := listBitEncoding (finBitEncoding S.types)
    let KB := listBitEncoding (blockBits spinors.size)
    let PB := prodBitEncoding KB KB
    let E := L'.toValueCodecPresentation.bitEncoding
    let translate : Program (OverlapInstance (spinors.map ι)) (OverlapInstance spinors')
        (overlapInstanceBits (spinors.map ι)) (overlapInstanceBits spinors') :=
      ((refineRawProgram law).restrictInput (predicate := OverlapValid (spinors.map ι))).certifyOutput
        (predicate := OverlapValid spinors')
        (fun inst => (refineRawProgram_run law inst.val).symm ▸
          refineRaw_valid law inst.val inst.property)
    let scalA : Program (OverlapInstance (spinors.map ι)) L'.K
        (overlapInstanceBits (spinors.map ι)) E :=
      ((scalarProductProgram (spinors := spinors) law.scalar).comp
        ((projectFirst KB KB).comp (projectSecond W PB))).restrictInput
    let scalB : Program (OverlapInstance (spinors.map ι)) L'.K
        (overlapInstanceBits (spinors.map ι)) E :=
      ((scalarProductProgram (spinors := spinors) fun k => conj' (law.scalar k)).comp
        ((projectSecond KB KB).comp (projectSecond W PB))).restrictInput
    L'.toValueCodecPresentation.multiplicationProgram.comp
      ((L'.toValueCodecPresentation.multiplicationProgram.comp (scalA.fanout scalB)).fanout
        (P'.program.comp translate))
  correct inst := by
    obtain ⟨⟨u, A, B⟩, hv⟩ := inst
    have h := overlapValue_refineRaw law hiso hev (u, A, B) hv
    change (A.map fun β => law.scalar β.1).prod * (B.map fun β => conj' (law.scalar β.1)).prod *
      P'.program.run ⟨(refineRawProgram law).run (u, A, B), _⟩ = _
    rw [P'.correct]
    change _ * _ * overlapValue spinors' conj' ((refineRawProgram law).run (u, A, B)) = _
    rw [refineRawProgram_run, h, map_list_prod, List.map_map]
    rfl

/-- **Transport along a refinement** (`RefinementTransport`). -/
theorem refinement_transport : RefinementTransport := by
  intro L L' S S' spinors ι conj' R spinors' hiso hev law _ P'
  exact ⟨transportProgram law hiso hev P'⟩

end Programs

end SymPlGH.Evaluation.Odd.Overlap
