module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.PairWordProgram
public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.EvaluationStatements

/-!
# The evaluation of products of pair spinors

See Lemma 10.8 and Theorem 15.22.

On an input whose blocks are pair blocks, the program computes the partner tables, the walks from
the least points of the alternating cycles (`cyclesProgram`, equal to `pairCycles` by
`cyclesPos_eq`), the signs of the two block lists relabelled in cycle order (`keyLettersProgram`,
`inversionSignProgram`), and the product over the cycles of the traces of their letter words in a
fixed table of padded matrices (`cycleProductProgram`). By `overlap_pairs` and
`overlapValue_cycleRaw_eq_trace` this is the overlap (`pairRawProgram_correct`). Hence
`pairEvaluation : PairEvaluation`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open Doubling (blockBits)
open Koszul

abbrev UnresolvedPairEvaluation.NB := natBitEncoding
open UnresolvedPairEvaluation
private abbrev NL := listBitEncoding natBitEncoding

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The overlap of the empty product pair is one. -/
theorem overlapValue_nil (spinors : SpinorList L S) (conj : L.K →+* L.K) :
    overlapValue spinors conj ([], [], []) = 1 := by
  rw [overlapValue_eq_sum_lists]
  simp [productValueL, positions, kz, signOf, Factor.validLists, blockMarginal.validLists]

section Program

variable (spinors : SpinorList L S) (conj : L.K →+* L.K) (par : Fin spinors.size → ZMod 2) (n : ℕ)
  (β₀ : Block spinors.size) (d : Fin (spinors.size + spinors.size)) (t₀ : Fin S.types)

abbrev UnresolvedPairEvaluation.WB (S : SiteAlphabet) := listBitEncoding (finBitEncoding S.types)
abbrev BL_pairEvaluation (m : ℕ) := listBitEncoding (blockBits m)

/-- **The overlap program of pair blocks** on raw inputs. -/
def pairRawProgram : Program (RawProductPair S spinors.size) L.K (rawProductPairBits S spinors.size)
    L.toValueCodecPresentation.bitEncoding :=
  let m := spinors.size
  let P := prodBitEncoding (BL_pairEvaluation m) (BL_pairEvaluation m)
  let mul := L.toValueCodecPresentation.multiplicationProgram
  let u := projectFirst (WB S) P
  let A := (projectFirst (BL_pairEvaluation m) (BL_pairEvaluation m)).comp (projectSecond (WB S) P)
  let B := (projectSecond (BL_pairEvaluation m) (BL_pairEvaluation m)).comp (projectSecond (WB S) P)
  let R := (mapFramedList (projectFirst NB (finBitEncoding S.types))).comp
    ((enumerateFramedList (finBitEncoding S.types)).comp u)
  let pA := (partnerTableProgram β₀).comp (A.fanout R)
  let pB := (partnerTableProgram β₀).comp (B.fanout R)
  let cs := cyclesProgram.comp ((pA.fanout pB).fanout R)
  let order := (flattenFramedList NB).comp cs
  let signA := (inversionSignProgram L).comp ((keyLettersProgram 1 par).comp (A.fanout order))
  let signB := (inversionSignProgram L).comp ((keyLettersProgram 0 par).comp (B.fanout order))
  let prod := (cycleProductProgram spinors conj n β₀ d par t₀).comp
    (cs.fanout (((u.fanout (A.fanout B))).fanout order))
  mul.comp ((mul.comp (signA.fanout signB)).fanout prod)

/-- Projecting the enumerated word to positions gives the range of its length. -/
theorem range_of_enumerate (u : List (Fin S.types)) :
    (mapFramedList (projectFirst NB (finBitEncoding S.types))).run
      ((enumerateFramedList (finBitEncoding S.types)).run u) = List.range u.length := by
  rw [mapFramedList_run, enumerateFramedList_run]
  have := map_fst_enumPos u
  unfold enumPos at this
  rw [← this]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The pair program computes the canonical cycle evaluation of the pair overlap. -/
theorem pairRawProgram_run (u : List (Fin S.types)) (A B : List (Block spinors.size)) :
    (pairRawProgram spinors conj par n β₀ d t₀).run (u, A, B) =
      let cs := cyclesPos (partnerTable A u.length) (partnerTable B u.length) u.length
      (inversionSignProgram L).run ((keyLettersProgram 1 par).run (A, cs.flatten)) *
        (inversionSignProgram L).run ((keyLettersProgram 0 par).run (B, cs.flatten)) *
        (cs.map fun c => Matrix.trace
          (((cycleWord A B cs.flatten d par u t₀ c).map (pairLetterTable spinors conj n)).prod)).prod := by
  simp only [pairRawProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    range_of_enumerate, partnerTableProgram_run, cyclesProgram_run, flattenFramedList_run,
    cycleProductProgram_run]
  rfl

end Program

section Correct

variable {spinors : SpinorList L S} (conj : L.K →+* L.K) {par : Fin spinors.size → ZMod 2}
  (hpar : ParityTable spinors par) (n : ℕ) (hn : ∀ t, S.spin t ≤ n)
  (β₀ : Block spinors.size) (d : Fin (spinors.size + spinors.size)) (t₀ : Fin S.types)

/-- Blocks of two-site spinors have two positions. -/
theorem two_of_pairBlocks {u : List (Fin S.types)} {X : List (Block spinors.size)}
    (fit : BlocksFit spinors u X) (h : ∀ β ∈ X, (spinors.sites β.1).length = 2) :
    ∀ β ∈ X, β.2.length = 2 := by
  intro β hβ
  have := congrArg List.length (fit.2 β hβ)
  simp only [List.length_map] at this
  rw [this, h β hβ]

include hpar hn in
/-- **The program computes the overlap of pair blocks.** -/
theorem pairRawProgram_correct (raw : RawProductPair S spinors.size) (hv : OverlapValid spinors raw)
    (hpb : PairBlocks spinors raw) :
    (pairRawProgram spinors conj par n β₀ d t₀).run raw = overlapValue spinors conj raw := by
  obtain ⟨u, A, B⟩ := raw
  have twoA := two_of_pairBlocks hv.1.1 fun β hβ => hpb β (List.mem_append_left _ hβ)
  have twoB := two_of_pairBlocks hv.2.1 fun β hβ => hpb β (List.mem_append_right _ hβ)
  have hcs := walks_cycleLists hv.1.1.1 twoA hv.1.2 hv.2.1.1 twoB hv.2.2
  have hcp := cyclesPos_eq hv.1.1.1 twoA hv.1.2 hv.2.1.1 twoB hv.2.2
  obtain ⟨heq, hvalid⟩ := overlap_pairs spinors conj hpar hv twoA twoB hcs d
  rw [pairRawProgram_run]
  simp only
  rw [hcp, heq, Doubling.signOf_add]
  set cs := pairCycles hv.1.1.1 twoA hv.1.2 hv.2.1.1 twoB hv.2.2
  have hord : cs.flatten.Perm (List.range u.length) := hcs.perm
  have ndX : ∀ (X : List (Block spinors.size)) (r : ℕ), BlocksCover spinors u X →
      (positions (relabelFlip X cs.flatten r)).Nodup := fun X r cov =>
    (cover_relabel (reversedSpinors spinors) hord (cover_flip spinors cov _)).1.1
  rw [keyLettersProgram_run 1 par A _ twoA (ndX A 1 hv.1), keyLettersProgram_run 0 par B _ twoB (ndX B 0 hv.2),
    inversionSignProgram_kz, inversionSignProgram_kz]
  congr 2
  apply List.map_congr_left
  intro c hc
  have hlt : ∀ p ∈ c, p < u.length := fun p hp =>
    List.mem_range.mp (hord.subset (List.mem_flatten.mpr ⟨c, hc, hp⟩))
  exact (overlapValue_cycleRaw_eq_trace spinors conj hpar cs.flatten d t₀ (hcs.even c hc).1
    (hcs.even c hc).2 hlt (hvalid c hc) n hn).symm

end Correct

/-- A valid pair overlap with no spinors or no types is empty. -/
theorem raw_eq_nil_of_trivial {spinors : SpinorList L S} {raw : RawProductPair S spinors.size}
    (hv : OverlapValid spinors raw) (hpb : PairBlocks spinors raw)
    (h : ¬ (0 < spinors.size ∧ 0 < S.types)) : raw = ([], [], []) := by
  obtain ⟨u, A, B⟩ := raw
  have hAB : A = [] ∧ B = [] := by
    have one : ∀ X : List (Block spinors.size), (∀ β ∈ X, (spinors.sites β.1).length = 2) → X = [] := by
      intro X hX
      rcases X with _ | ⟨β, X⟩
      · rfl
      · exfalso
        have h2 := hX β (by simp)
        rcases hs : spinors.sites β.1 with _ | ⟨t, ts⟩
        · rw [hs] at h2; simp at h2
        · have := t.isLt; have := β.1.isLt; omega
    exact ⟨one A fun β hβ => hpb β (List.mem_append_left _ hβ),
      one B fun β hβ => hpb β (List.mem_append_right _ hβ)⟩
  obtain ⟨rfl, rfl⟩ := hAB
  have hu : u.length = 0 := by
    by_contra hne
    have := (hv.1.2 0).mpr (Nat.pos_of_ne_zero hne)
    simp [positions] at this
  rw [List.eq_nil_of_length_eq_zero hu]

/-- **The overlap program of pair blocks** (Lemma 10.8). -/
def pairProgramOn (spinors : SpinorList L S) (conj : L.K →+* L.K) (par : Fin spinors.size → ZMod 2)
    (hpar : ParityTable spinors par) : OverlapProgramOn spinors conj (PairBlocks spinors) :=
  if h : 0 < spinors.size ∧ 0 < S.types then
    { program := (pairRawProgram spinors conj par (Finset.univ.sup S.spin) (⟨0, h.1⟩, [])
          ⟨0, by omega⟩ ⟨0, h.2⟩).restrictInput
      correct := fun inst => pairRawProgram_correct conj hpar _
        (fun t => Finset.le_sup (Finset.mem_univ t)) _ _ _ inst.val inst.property.1 inst.property.2 }
  else
    { program := constant _ _ 1
      correct := fun inst => by
        rw [raw_eq_nil_of_trivial inst.property.1 inst.property.2 h, overlapValue_nil]
        rfl }

/-- **The evaluation of products of pair spinors** (Lemma 10.8). -/
theorem pairEvaluation : PairEvaluation := by
  intro L S conj spinors par hpar
  exact ⟨pairProgramOn spinors conj par hpar⟩

end SymPlGH.Evaluation.Odd.Overlap
