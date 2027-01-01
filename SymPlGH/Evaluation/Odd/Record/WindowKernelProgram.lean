module

public import SymPlGH.Evaluation.Odd.Record.KernelTestProgram
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowFibre
public import SymPlGH.Evaluation.Odd.Record.Cap.CapSameFibre
public import SymPlGH.Evaluation.Odd.Record.BlockIndexRecipe
public import SymPlGH.Evaluation.Odd.Record.Cap.CapKeepTests
public import SymPlGH.Complexity.Structured.CappedThreadFold

/-!
# The pairing of two window densities as a program

Theorem 15.22 and Lemmas 15.23 and 15.24 (the kernel test of two partial overlaps as one
overlap), Lemma 15.23.

Before the `j`-th cap of an expression, take two labellings and two atoms `a`, `a'` reaching a common atom `k` along the
words before the window, with the same pieces on the window. The pairing `Σ_{s,s'} conj(ω(s,s')) ω'(s,s')` of the
reduced densities on the window of the two product pairs (those of `a` and `a'`, transported to `k`) vanishes exactly
when the kernel of the two fibre states on the window does (`fibreKernelC_ne_zero_iff`). One program decides that
kernel by the overlap of Theorem 15.22 (`exists_kernelTestProgram`). So one program on the step, the token word and the
codes of the two labellings decides the pairing (`exists_qpProgram`), given programs printing the two pairs and the
window.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Evaluation.Odd.Overlap KernelLists
open PlanarCounting.Statement (ExactFieldPresentation)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "BB" => boolBitEncoding
local notation "TKL" => listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))

/-! ### The transport of the block numbers of a pair -/

section Transport

variable {S : SiteAlphabet} {m : ℕ}

/-- **A pair with its block numbers transported** (Section 15): the same word and positions, every
block number `b` replaced by `τ b`. -/
def transportRaw (τ : Fin m → Fin m) (raw : RawProductPair S m) : RawProductPair S m :=
  (raw.1, (raw.2.1.map (Prod.map τ id), raw.2.2.map (Prod.map τ id)))

/-- The positions of a block list do not see the block numbers. -/
theorem positions_map_prodMap (τ : Fin m → Fin m) :
    ∀ bl : List (Block m), positions (bl.map (Prod.map τ id)) = positions bl
  | [] => rfl
  | b :: bl => by
    have ih := positions_map_prodMap τ bl
    unfold positions at ih ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih]
    rfl

variable {L' : ExactFieldPresentation}

/-- **A block list fitting a word still fits it with its block numbers transported**, when the transport keeps the
sites of the blocks. -/
theorem blocksFit_map (sp : SpinorList L' S) (τ : Fin sp.size → Fin sp.size) (hτ : ∀ b, sp.sites (τ b) = sp.sites b)
    {word : List (Fin S.types)} {bl : List (Block sp.size)} (h : BlocksFit sp word bl) :
    BlocksFit sp word (bl.map (Prod.map τ id)) := by
  refine ⟨by rw [positions_map_prodMap]; exact h.1, fun β hβ => ?_⟩
  obtain ⟨β₀, hβ₀, rfl⟩ := List.mem_map.mp hβ
  simp only [Prod.map_fst, Prod.map_snd, id]
  rw [hτ]
  exact h.2 β₀ hβ₀

/-- **A block list covering a word still covers it with its block numbers transported.** -/
theorem blocksCover_map (sp : SpinorList L' S) (τ : Fin sp.size → Fin sp.size)
    (hτ : ∀ b, sp.sites (τ b) = sp.sites b) {word : List (Fin S.types)} {bl : List (Block sp.size)}
    (h : BlocksCover sp word bl) : BlocksCover sp word (bl.map (Prod.map τ id)) :=
  ⟨blocksFit_map sp τ hτ h.1, fun p => by rw [positions_map_prodMap]; exact h.2 p⟩

/-- **The hypotheses of the kernel test hold for the transported pairs** (Lemma 15.17): the words and the positions are
the same, and the transports keep the sites of the blocks. -/
theorem kernelHyp_transportRaw {sp : SpinorList L' S} (τ τ' : Fin sp.size → Fin sp.size)
    (hτ : ∀ b, sp.sites (τ b) = sp.sites b) (hτ' : ∀ b, sp.sites (τ' b) = sp.sites b)
    {raw raw' : RawProductPair S sp.size} {Y : List ℕ} (h : KernelHyp sp raw raw' Y) :
    KernelHyp sp (transportRaw τ raw) (transportRaw τ' raw') Y where
  len := h.len
  coverT := blocksCover_map sp τ hτ h.coverT
  coverT' := blocksCover_map sp τ' hτ' h.coverT'
  fitC := blocksFit_map sp τ hτ h.fitC
  fitC' := blocksFit_map sp τ' hτ' h.fitC'
  cov' := fun p => by
    show p ∈ positions (raw'.2.2.map (Prod.map τ' id)) ↔ p ∈ positions (raw.2.2.map (Prod.map τ id))
    rw [positions_map_prodMap, positions_map_prodMap]
    exact h.cov' p
  winLt := h.winLt
  winCov := fun p hp => by
    show p ∉ positions (raw.2.2.map (Prod.map τ id))
    rw [positions_map_prodMap]
    exact h.winCov p hp
  winEq := h.winEq
  contig := fun x hx hxc => by
    have hxc' : x ∉ positions raw.2.2 := by
      have e : positions (raw.2.2.map (Prod.map τ id)) = positions raw.2.2 := positions_map_prodMap τ raw.2.2
      exact e ▸ hxc
    exact h.contig x hx hxc'

end Transport

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The pair of a labelling at an atom, transported along a word, as a program -/

/-- **The block numbers along a word, as a program**: from a block and a word of pieces, the block reached by the
one-piece steps `step`, a fold capped by the largest code of a block. -/
def transportFoldProgram (reset : Fin V.blockCount) (step : Fin V.pieces → Fin V.blockCount → Fin V.blockCount) :
    Program (Fin V.blockCount × List (Fin V.pieces)) (Fin V.blockCount)
      (prodBitEncoding (finBitEncoding V.blockCount) (listBitEncoding (finBitEncoding V.pieces)))
      (finBitEncoding V.blockCount) :=
  let FB := finBitEncoding V.blockCount
  let LP := listBitEncoding (finBitEncoding V.pieces)
  (projectSecond unaryNatBitEncoding FB).comp
    ((cappedThreadFold FB (finBitEncoding V.pieces)
      (ofFiniteDomain (prodBitEncoding FB (finBitEncoding V.pieces)) FB fun x => step x.2 x.1) reset).comp
      (((constant (prodBitEncoding FB LP) unaryNatBitEncoding (Finset.univ.sup fun b => FB.size b)).fanout
        (projectFirst FB LP)).fanout (projectSecond FB LP)))

/-- Running the transport fold program folds the transport step. -/
theorem transportFoldProgram_run (reset : Fin V.blockCount)
    (step : Fin V.pieces → Fin V.blockCount → Fin V.blockCount) (b : Fin V.blockCount) (Lw : List (Fin V.pieces)) :
    (V.transportFoldProgram reset step).run (b, Lw) = Lw.foldl (fun b c => step c b) b := by
  have hrun := cappedThreadFold_run_of_prefixBound (finBitEncoding V.blockCount) (finBitEncoding V.pieces)
    (ofFiniteDomain (prodBitEncoding (finBitEncoding V.blockCount) (finBitEncoding V.pieces))
      (finBitEncoding V.blockCount) fun x => step x.2 x.1) reset b
    (Finset.univ.sup fun b => (finBitEncoding V.blockCount).size b) Lw
    fun _ _ _ => Finset.le_sup (f := fun b => (finBitEncoding V.blockCount).size b) (Finset.mem_univ _)
  change ((cappedThreadFold (finBitEncoding V.blockCount) (finBitEncoding V.pieces)
    (ofFiniteDomain (prodBitEncoding (finBitEncoding V.blockCount) (finBitEncoding V.pieces))
      (finBitEncoding V.blockCount) fun x => step x.2 x.1) reset).run
        (((Finset.univ.sup fun b => (finBitEncoding V.blockCount).size b), b), Lw)).2 = _
  rw [hrun]
  rfl

/-- **A pair transported along a word, as a program**: the block numbers of the two block lists moved by the fold
of the one-piece steps along the word. -/
def transportRawProgram (reset : Fin V.blockCount) (step : Fin V.pieces → Fin V.blockCount → Fin V.blockCount) :
    Program (RawProductPair V.pieceAlphabet V.blockCount × List (Fin V.pieces))
      (RawProductPair V.pieceAlphabet V.blockCount)
      (prodBitEncoding (rawProductPairBits V.pieceAlphabet V.blockCount) (listBitEncoding (finBitEncoding V.pieces)))
      (rawProductPairBits V.pieceAlphabet V.blockCount) :=
  let FB := finBitEncoding V.blockCount
  let LP := listBitEncoding (finBitEncoding V.pieces)
  let BkB := prodBitEncoding FB NL
  let BlB := listBitEncoding BkB
  let WB := listBitEncoding (finBitEncoding V.pieceAlphabet.types)
  let RB := prodBitEncoding WB (prodBitEncoding BlB BlB)
  let raw := projectFirst RB LP
  let word := (projectFirst WB (prodBitEncoding BlB BlB)).comp raw
  let tree := (projectFirst BlB BlB).comp ((projectSecond WB (prodBitEncoding BlB BlB)).comp raw)
  let caps := (projectSecond BlB BlB).comp ((projectSecond WB (prodBitEncoding BlB BlB)).comp raw)
  let Lw := projectSecond RB LP
  let blockStep : Program ((Fin V.blockCount × List ℕ) × List (Fin V.pieces)) (Fin V.blockCount × List ℕ)
      (prodBitEncoding BkB LP) BkB :=
    ((V.transportFoldProgram reset step).comp (((projectFirst FB NL).comp (projectFirst BkB LP)).fanout
      (projectSecond BkB LP))).fanout ((projectSecond FB NL).comp (projectFirst BkB LP))
  word.fanout (((mapFramedList blockStep).comp ((attachRetainedToFramedList BkB LP).comp (tree.fanout Lw))).fanout
    ((mapFramedList blockStep).comp ((attachRetainedToFramedList BkB LP).comp (caps.fanout Lw))))

/-- Running the raw transport program folds the transport step over the raw input. -/
theorem transportRawProgram_run (reset : Fin V.blockCount)
    (step : Fin V.pieces → Fin V.blockCount → Fin V.blockCount) (raw : RawProductPair V.pieceAlphabet V.blockCount)
    (Lw : List (Fin V.pieces)) :
    (V.transportRawProgram reset step).run (raw, Lw) =
      transportRaw (fun b => Lw.foldl (fun b c => step c b) b) raw := by
  simp only [transportRawProgram, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
    attachRetainedToFramedList_run, mapFramedList_run, List.map_map, transportRaw]
  refine congrArg _ (Prod.ext ?_ ?_) <;>
    refine List.map_congr_left fun β _ => ?_ <;>
    simp only [Function.comp_apply, Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run,
      V.transportFoldProgram_run] <;>
    rfl

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (transportRawProgram_run)

/-! ### The hypotheses of the kernel test at the pairs before a cap, and the window as a program -/

end VerificationData

end SymPlGH.Evaluation.Odd.Record
