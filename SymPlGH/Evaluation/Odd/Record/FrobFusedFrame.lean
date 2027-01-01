module

public import SymPlGH.Evaluation.Odd.Record.FrobFusedTies
public import SymPlGH.Evaluation.Odd.Record.LegsX.MemberFused
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotMulField
public import SymPlGH.Evaluation.Odd.Record.Member.MemberAssembly
public import SymPlGH.Evaluation.Odd.Record.FrobRootPieces
public import SymPlGH.Evaluation.Odd.Record.Fused.FusedExtended
public import SymPlGH.Evaluation.Odd.Record.WordIdxNonempty
public import SymPlGH.Evaluation.Odd.Record.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The frame parts and the scalar at the root of the fused datum at the Frobenius frame

Lemma 15.19 and Section 13 (the frame parts), Lemma 15.17
(the scalar at the root), Theorem 15.22 and Lemma 15.17.

The passage of a code through a word of charged letters is a member at the chart of the code and the pin chart of the
word, by successive passages through the letters (`CodeRanges.chargedWordPass_mem`), so the passage through a fused
letter is a member at the chart of the fused letter (`CodeRanges.frobLetterPass_mem`).

At charged data on the resolved frame of a resolution of the regular frame of a family placed by ranges, the member
frame of the fused datum (`CodeRanges.fusedFramePlacement`) places the codes at their range charts and the fused
letters on the typed words of their pairs. There the passages of the codes, of the lines and of the frame through the
words of fused letters are members (`fused_wordPass_mem`, `fused_objPassAt`, `fused_passF`), and the coupons are zero
or members when they are read on the flat words by palette maps (`fused_coupon`). With the readers of the fused
letters actual (`FusedReadersActual`) and the root a minimal nonzero available projection for the actual elements of
the family placed by ranges, the frame parts of Lemma 15.19 hold at the fused datum (`CodeRanges.fused_frameParts`,
by `mergedFrameParts_of_placement` with the ties of the fused datum, `frobStateMembers` and the counits, products and
crossings of the lines), and so does the scalar assertion at the root (`CodeRanges.fused_rootScalarAt`, from the
realized pieces of the record terms `frobRootPieces`). The fused datum has a slot (`fused_slotWidth_pos`).

At a placement of the new codes of Theorem 13.16 and Lemma 13.19 realized in opened words, the
readers of the fused letters by the action
`J` of the comparison codes at the places of the frame are read on the lines carrying the coordinates of the codes
(`jReadImg`, `FrameResolution.copyReadImg`) and are actual when the adjoint of the action is actual
(`FrobNewCodes.Placement.jReadersActual`, from `JActualAdj`), so with their right linearity
(`OpenedCompReaders.PairRight`) the fused record of
`exists_fusedRecord_readers` has the frame parts, the scalar assertion at the root, the standard bends and the split
centre at its fused inputs (`FrobNewCodes.Placement.exists_fusedFrame`), and so does the record over a given
resolution of the frame rooted below a given nonzero available projection
(`FrobNewCodes.Placement.exists_fusedFrame_le`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

namespace FrobCodeFamily.Coords.FrameResolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k)

/-- **The merges at a COPY sort are the points** in the merged frame with the uncut slot states (`MergedFrame.ReadAt`;
the merges of the two merged frames of the resolution agree). -/
def copyPointsReadAtFull (s : σ) (hs : (F.code s).IsCopy) :
    R.toMergedFrameFull.ReadAt s (R.copyPoints s hs) where
  line x := ⟨s, x⟩
  line_sort _ := rfl
  join i x := (R.copyPointsReadAt s hs).join i x

/-- **The merges at a sort are the images of the coordinates of its code** (`MergedFrame.ReadImg`): the coordinate `h`
is carried by the line `(s, h)` of the merged frame, whose merge into the place of the slot `i` is the right
multiplication by the image of `h` at the slot. No commutativity of the code is used. -/
def copyReadImg (s : σ) : R.toMergedFrameFull.ReadImg s (R.copyImage s) where
  line h := ⟨s, h⟩
  line_sort _ := rfl
  join i h := (R.rightMulM_copyImage_eq_mergeRight s i h).symm

/-- **The merges at the one leg of the readers of the slots of a sort** are the images of the coordinates of its code
(`copyReadImg` at the leg). -/
def copyReadImgOf (s : σ)
    (t : Fin (Record.ReaderSystem.ofSort (fun s => Fintype.card (Cd.X s)) s).w.length) :
    R.toMergedFrameFull.ReadImg ((Record.ReaderSystem.ofSort (fun s => Fintype.card (Cd.X s)) s).w.get t)
      (fun i => R.copyImage s (Fin.cast (congrArg (fun s => Fintype.card (Cd.X s))
        (Record.ReaderSystem.ofSort_get (fun s => Fintype.card (Cd.X s)) s t)) i)) :=
  match t with | ⟨0, _⟩ => R.copyReadImg s

end FrobCodeFamily.Coords.FrameResolution

end SymPlGH.Evaluation.Odd.Codes

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.CopyPartition
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes
  SymPlGH.Decision.Spaces Word SymPlGH.Even.Record PhysicalFrame
open SymPlGH.Record.Direct (emptyChart isometry_submatrix)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp Notation.cw Notation.cwi

section ChargedWords

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} (V W : ℕ → F.Carrier (Fin q))

variable (period) in
/-- **The carrier of a word of charged letters** (Lemma 13.19): the tensor of the carriers of its letters. -/
def frobChargedWordCarrier :
    ∀ w : List (Fin (Charged.dLetters period)), F.Carrier (WordIdx (fun _ : Fin (Charged.dLetters period) => q) w)
  | [] => FrobCodeFamily.Carrier.unitC F
  | a :: w => (chargedSel period V W (Charged.chargeOf period a)).tensor (frobChargedWordCarrier w)

/-- The passage of a code through the carrier of a word of charged letters is the passage through the word
(`listCable`) of its passages through the letters. -/
theorem frobChargedWordCarrier_pass (t : τ) : ∀ w : List (Fin (Charged.dLetters period)),
    (frobChargedWordCarrier period V W w).pass t =
      listCable (fun a => (chargedSel period V W (Charged.chargeOf period a)).pass t) w
  | [] => rfl
  | _ :: w => congrArg (successiveCarrierPassage _) (frobChargedWordCarrier_pass t w)

end ChargedWords

namespace ResolvedChargedData

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {Lt : ResolvedLetters R.toSlotFrame (2 * period) (fun _ => q)}
  {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame Lt letterSort lrd) (E : X.ExtendedReaders)

/-- **The fused datum has a slot**: the opened readers of a fused letter at the slots of its sort sum to the identity
of the opened pair word, which is not zero. -/
theorem fused_slotWidth_pos (positive : 0 < q) : 0 < (X.fusedDatum E).slotWidth := by
  obtain ⟨y⟩ := wordIdx_nonempty_of_pos (dim := X.base.letterDim) (fun _ => positive) (X.pairOf 0)
  have hi : Nonempty (Fin (E.rs 0).n) := by
    by_contra hne
    have : IsEmpty (Fin (E.rs 0).n) := not_nonempty_iff.mp hne
    have h := E.sum 0
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h
    have h1 := congrFun (congrFun h (⟨0, R.pos⟩, y)) (⟨0, R.pos⟩, y)
    simp only [Matrix.zero_apply, Matrix.one_apply_eq] at h1
    exact zero_ne_one h1
  obtain ⟨i⟩ := hi
  exact Fin.pos ((X.fusedDatum E).globalSlot ⟨E.srt 0, (E.rs 0).principal i⟩)

end ResolvedChargedData

namespace CodeRanges

section Words

variable {τ : Type} [Fintype τ] [DecidableEq τ] {F : FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))

include full in
/-- **The passage of a code through a word of letters of charge `±1` is a member** at the chart of the code and the
pin chart of the word (Lemma 13.19: successive passages through the letters; the empty word is passed literally, the
identity of the code), from the members of the passages through the letters (`chargedPass_mem`, `listCable_mem`). -/
theorem chargedWordPass_mem (Cp : FramedCyclicPresentation D period) (positive : 0 < q) (t : τ) :
    ∀ w : List (Fin (Charged.dLetters period)), (∀ b ∈ w, Charged.IsKeptD period b) →
      (frobChargedWordCarrier period V W w).pass t ∈
      (Lp).currentCodeMapBank (Fin.append (shores (Cr.amb t)) (shores (cw w)))
        (Fin.append (shores (cw w)) (shores (Cr.amb t))) (Fin.append (currents (Cr.amb t)) (currents (cw w)))
        (Fin.append (currents (cw w)) (currents (Cr.amb t)))
        (orderedProductChart (Cr.codeChart t) (chargedWordChart D period w))
        (orderedProductChart (chargedWordChart D period w) (Cr.codeChart t)) := fun w hw => by
  rw [frobChargedWordCarrier_pass]
  exact listCable_mem Cp positive (rangeChart_iso (Cr.ambIso t) (Cr.embIso t)) (Cr.codeChart_wire full t) _ w
    fun a ha => Cr.chargedPass_mem full Cp positive a (hw a ha) t

end Words

section FusedFrame

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {V W : ℕ → F.Carrier (Fin q)}
  (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (Cd : F.Coords) {k : ℕ} (R : Cd.FrameResolution k) {letterSort : Fin (2 * period) → σ}
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X (letterSort a))) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort lrd)
  (E : X.ExtendedReaders) (Cp : FramedCyclicPresentation D period) (positive : 0 < q)

include full Cp positive in
/-- **The passage of a code through a fused letter is a member** at the chart of the code and the chart of the fused
letter: the passage through its pair (`chargedWordPass_mem`), read on the coordinates of the fused letter. -/
theorem frobLetterPass_mem (j : Fin 2) (t : σ) :
    (X.frobLetterCarrier R E j).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores (cw (X.pairOf j))))
      (Fin.append (shores (cw (X.pairOf j))) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t)) (currents (cw (X.pairOf j))))
      (Fin.append (currents (cw (X.pairOf j))) (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t) (X.fusedChart E j))
      (orderedProductChart (X.fusedChart E j) (Cr.codeChart t)) := by
  have r := (Lp).currentCodeMapBank_recastCuts
    (Cr.chargedWordPass_mem full Cp positive t (chargedPair period j) (X.pairOf_kept j))
    rfl rfl rfl rfl rfl rfl ((Equiv.refl _).prodCongr (X.fusedCoord E j)) ((X.fusedCoord E j).prodCongr (Equiv.refl _))
    (A' := orderedProductChart (Cr.codeChart t) (X.fusedChart E j))
    (B' := orderedProductChart (X.fusedChart E j) (Cr.codeChart t)) (by ext z ⟨x, y⟩; rfl) (by ext z ⟨y, x⟩; rfl)
  exact r

/-- **The member frame at the fused datum** (Lemma 17.24 and Theorem 14.1): the codes at their range
charts, the fused letters
on the typed words of their pairs at the pin charts read on the coordinates of the fused letters, and the full frame at
the chart of the ambient word of the frame word. -/
abbrev fusedFramePlacement : LinePlacement (X.fusedDatum E) (Sigma.fst : F.LineP → σ) Cd.frameCode.H (Rp := Lp) :=
  Cr.framePlacement (X.fusedDatum E) full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
    (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
    (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
    (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))

set_option hygiene false in
local notation "FFP" => Cr.fusedFramePlacement full ew Cd R X E Cp positive

set_option hygiene false in
local notation "slotF" => mergedSlotPlace (X.fusedDatum E) R.toMergedFrameFull

set_option hygiene false in
local notation "typedF" => mergedSlotPlace_typed (X.fusedDatum E) R.toMergedFrameFull

set_option hygiene false in
local notation "injF" => mergedSlotPlace_injective (X.fusedDatum E) R.toMergedFrameFull

set_option hygiene false in
local notation "FMMz" => mergedMemberFrame (X.fusedDatum E) R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem

set_option maxHeartbeats 400000 in
/-- **The passage of a code through a word of fused letters is a member** at the member frame of the fused datum
(Lemma 13.19: successive passages through the letters). -/
theorem fused_wordPass_mem (w : List (Fin (X.fusedDatum E).letters)) (t : σ) :
    (X.frobWordCarrier R E w).pass t ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (Cr.amb t)) (shores ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w))))
      (Fin.append (shores ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w))) (shores (Cr.amb t)))
      (Fin.append (currents (Cr.amb t))
        (currents ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w))))
      (Fin.append (currents ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w)))
        (currents (Cr.amb t)))
      (orderedProductChart (Cr.codeChart t)
        ((FFP).lettersWordChart R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w))
      (orderedProductChart ((FFP).lettersWordChart R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w)
        (Cr.codeChart t)) :=
  (FFP).lettersWordPass R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem
    (fun a s => (X.frobLetterCarrier R E a).pass s) (fun a s => Cr.frobLetterPass_mem full Cd R X E Cp positive a s)
    (fun w s => (X.frobWordCarrier R E w).pass s) (fun _ => rfl) (fun _ _ _ => rfl) w t

/-- The passage of the lines of a sort through the carrier of a word, on the line coordinates, is the passage of the
code of the sort. -/
theorem fused_objPassAt (w : List (Fin (X.fusedDatum E).letters)) (s : σ) :
    (FFP).objPassAt (R.carrierPassageFull (X.frobWordCarrier R E w)).linePass s =
      (X.frobWordCarrier R E w).pass s := by
  ext ⟨y', g'⟩ ⟨g, y⟩
  exact (X.frobWordCarrier R E w).linePassage_mk s y' g' g y

set_option maxHeartbeats 900000 in
/-- **The passages of the frame through the words of fused letters are members** at the member frame of the fused
datum (the field `passF`): the cable of the carrier of the word over the frame word (`cable_mem`). -/
theorem fused_passF (w : List (Fin (X.fusedDatum E).letters)) :
    (R.carrierPassageFull (X.frobWordCarrier R E w)).framePass ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (FFP).frameWord)
        (shores ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w))))
      (Fin.append (shores ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w)))
        (shores (FFP).frameWord))
      (Fin.append (currents (FFP).frameWord)
        (currents ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w))))
      (Fin.append (currents ((FFP).placement.realization.realize ((FMMz).toPhysical.lettersWord w)))
        (currents (FFP).frameWord))
      (orderedProductChart (FFP).frameChart
        ((FFP).lettersWordChart R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w))
      (orderedProductChart ((FFP).lettersWordChart R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w)
        (FFP).frameChart) := by
  have h := Cr.cable_mem full ew ((FFP).lettersWordChart_iso R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w)
    ((FFP).lettersWordChart_wire R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem w) (X.frobWordCarrier R E w)
    (fun t => Cr.fused_wordPass_mem full ew Cd R X E Cp positive w t) Cd.frameWord
  exact h

/-- **The coupons of the fused datum are zero or members** at the member frame of the fused datum (the field
`hcoupon`), when they are zero or read on the flat words by palette maps (Theorem 15.22). -/
theorem fused_coupon (hcoup : X.CouponsFlat E) (kk : Fin (X.fusedDatum E).signature.coupons) :
    (FFP).ZeroMem ((FMMz).toPhysical.physWord (.word ((X.fusedDatum E).signature.input kk)) ())
      ((FMMz).toPhysical.physWord (.word ((X.fusedDatum E).signature.output kk)) ())
      (((FMMz).toPhysical.opening (.word ((X.fusedDatum E).signature.output kk)) ())ᴴ *
        (FMMz).toPhysical.withSpectators (s := .word ((X.fusedDatum E).signature.input kk))
          (t := .word ((X.fusedDatum E).signature.output kk)) (P := 0)
          (σ := Attach.sorts (FMMz).toPhysical (s := .word ((X.fusedDatum E).signature.input kk)) ())
          (σ' := Attach.sorts (FMMz).toPhysical (s := .word ((X.fusedDatum E).signature.output kk)) ())
          (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
          (fun _ => ((X.fusedDatum E).signatureMat kk).map X.L.complexEmbedding) *
        (FMMz).toPhysical.opening (.word ((X.fusedDatum E).signature.input kk)) ()) := by
  rcases hcoup kk with h0 | ⟨M, hPM, hM⟩
  · exact Or.inl (mergedCoupon_zero (X.fusedDatum E) R.toMergedFrameFull slotF typedF injF (FFP).ZeroMem kk h0)
  · exact Or.inr (LegsX.mergedBankMem_of_flat D (X.fusedDatum E) X.pairOf (X.fusedCoord E) R.toMergedFrameFull
      slotF typedF injF (FFP).ZeroMem (FFP).placement (fun _ => rfl) (fun _ => HEq.rfl) Cp positive kk hPM hM)

variable (rd : ∀ j t, R.toMergedFrameFull.ReadImg ((E.rs j).w.get t) (E.img j t))

/-- **The readers of the fused letters are actual** at the codes placed by ranges (Lemma 15.17: the reader and its
adjoint are realisable): at each leg of the reader system of a fused letter, the coaction of its reader on the lines of
the merged frame of the sort of the leg is a member from the chart of the fused letter to the chart of the code of
that sort and the chart of the fused letter. -/
def FusedReadersActual : Prop :=
  ∀ (a : Fin 2) (t : Fin (E.rs a).w.length),
    (fun (cy : (F.code ((E.rs a).w.get t)).H × Fin ((X.fusedDatum E).letterDim a)) y =>
      X.fusedLineReaders R E rd a (⟨(E.rs a).w.get t, cy.1⟩ : F.LineP) cy.2 y) ∈ (Lp).currentCodeMapBank
    (shores (cw (X.pairOf a))) (Fin.append (shores (Cr.amb ((E.rs a).w.get t))) (shores (cw (X.pairOf a))))
    (currents (cw (X.pairOf a))) (Fin.append (currents (Cr.amb ((E.rs a).w.get t))) (currents (cw (X.pairOf a))))
    (X.fusedChart E a) (orderedProductChart (Cr.codeChart ((E.rs a).w.get t)) (X.fusedChart E a))

include full ew Cp positive in
/-- **The frame parts of Lemma 15.19 at the fused datum** (Section 13), at the member frame of the fused datum and
the merged frame of the resolution with its slot images in the full frame (`mergedFrameParts_of_placement`): the ties
of the fused datum with the root `h`, the passages of the merged frame through the carriers of the words, the members
of the closure (`frobStateMembers`: the passages through the words of fused letters, the coactions of the readers, the
coupons zero or read on the flat words), the root state a member up to a nonzero factor (the root is available), the
counits, products and crossings of the lines, and the finite type of the local palette. -/
theorem fused_frameParts (laws : (X.fusedDatum E).Laws) (adj : (Lp).AdjointClosed) (finite : Cp.HasFiniteRawType)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData) (Cr.rangeFrameAct Cd R) X.h)
    (hδ : Cr.FusedReadersActual Cd R X E rd) (hcoup : X.CouponsFlat E) :
    ∃ (q' : ℕ) (CL : RecordCodeLegs (X.fusedDatum E) laws q') (_ : 0 < q') (PF : PhysicalFrame (X.fusedDatum E) q'),
      PhysicalClosure PF laws CL ∧ TopWiring PF ∧
        ∀ (s t : Shape (X.fusedDatum E).letters) (a : PF.Attach s) (b : PF.Attach t),
          (projectiveRay ℂ '' Set.range
            (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite := by
  obtain ⟨w₀, hw₀, hh₀⟩ := hav.1.2.2.resolve_left hav.2.1
  have ties : MergedTies (X.fusedDatum E) R.toMergedFrameFull slotF (X.fusedLineReaders R E rd) (R.ιᴴ *ᵥ w₀) :=
    hh₀ ▸ X.fusedMergedTies R E rd
  exact mergedFrameParts_of_placement (X.fusedDatum E) laws R.toMergedFrameFull (FFP) slotF typedF injF
    (X.fusedLineReaders R E rd) (fun w => R.carrierPassageFull (X.frobWordCarrier R E w)) w₀ ties
    (X.frob_wordPassage_tie R E laws) (fun w => (R.carrierPassageFull_unitary (X.frobWordCarrier R E w)).cableUnitary)
    (X.fusedMergedActionTie R E) (mergedSlotPlace_onto (X.fusedDatum E) R.toMergedFrameFull)
    (X.fused_slotWidth_pos R E positive) (fun c a b h => F.lineMul_eq_zero c a b fun h' => h h'.1.symm)
    ((FFP).bankMem_slotStateCol hw₀)
    (Cr.frobStateMembers (X.fusedDatum E) laws full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
      (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
      R slotF typedF injF (X.fusedLineReaders R E rd) (fun w => R.carrierPassageFull (X.frobWordCarrier R E w)) adj
      (fun w s => (congrArg (· ∈ _) (Cr.fused_objPassAt full ew Cd R X E Cp positive w s)).mpr
        (Cr.fused_wordPass_mem full ew Cd R X E Cp positive w s))
      (Cr.fused_passF full ew Cd R X E Cp positive) hδ
      (Cr.fused_coupon full ew Cd R X E Cp positive hcoup))
    (Cr.lineCounit_frob_mem (X.fusedDatum E) full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
      (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
      R adj)
    (Cr.mulAcross_frob_mem (X.fusedDatum E) full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
      (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
      R)
    (Cr.crossAcross_frob_mem (X.fusedDatum E) full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
      (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
      (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
      R)
    (fun U U' => typedPaletteFiniteType Cp finite U U')

include full ew Cp positive in
/-- **The scalar assertion at the root of the fused datum** (Section 15), at the member frame of the fused datum:
the actual elements are those of the codes placed by ranges (`rangeFrameAct`), closed under the products of the frame
and nonzero multiples with finitely many rays; the values at the unit of the squares of record terms with root
insertions are actual (`frobRootTerm_frameAct` from the realized pieces `frobRootPieces`); and the root is a minimal
nonzero available projection for them. -/
theorem fused_rootScalarAt (laws : (X.fusedDatum E).Laws) (adj : (Lp).AdjointClosed) (finite : Cp.HasFiniteRawType)
    (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData) (Cr.rangeFrameAct Cd R) X.h)
    (hδ : Cr.FusedReadersActual Cd R X E rd) (hcoup : X.CouponsFlat E) : (X.fusedDatum E).RootScalarAt laws := by
  obtain ⟨w₀, hw₀, hh₀⟩ := hav.1.2.2.resolve_left hav.2.1
  have ties : MergedTies (X.fusedDatum E) R.toMergedFrameFull slotF (X.fusedLineReaders R E rd) (R.ιᴴ *ᵥ w₀) :=
    hh₀ ▸ X.fusedMergedTies R E rd
  obtain ⟨c, hc, hstate⟩ := hw₀
  have pieces := Cr.frobRootPieces (X.fusedDatum E) laws full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
    (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
    (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
    (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
    R slotF typedF injF (X.fusedLineReaders R E rd) (fun w => R.carrierPassageFull (X.frobWordCarrier R E w)) adj
    ties (X.fusedMergedActionTie R E) (X.frob_wordPassage_tie R E laws)
    (Cr.fused_passF full ew Cd R X E Cp positive) hδ
      (Cr.fused_coupon full ew Cd R X E Cp positive hcoup)
  have actual : ∀ {w : List (Fin (X.fusedDatum E).letters)}
      (W : Matrix ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim w)
        ((X.fusedDatum E).Reg × WordIdx (X.fusedDatum E).letterDim []) X.L.K),
      (X.fusedDatum E).RootTermR laws W →
        (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i)) = 0 ∨
          Cr.rangeFrameAct Cd R (fun i => X.L.complexEmbedding ((X.fusedDatum E).gramValue W i)) := by
    intro w W hW
    rcases Cr.frobRootTerm_frameAct (X.fusedDatum E) laws full ew Cd (fun j => cw (X.pairOf j)) (X.fusedChart E)
        (LegsX.groupChart_iso D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
        (LegsX.groupChart_typed D (X.fusedDatum E) X.pairOf (X.fusedCoord E))
        (fun j => one_mem_bank_pinChart (thetaData Cp positive) _ ((X.fusedCoord E j).trans (cwi (X.pairOf j)).symm))
        R slotF (X.fusedLineReaders R E rd) adj pieces w₀ hc hstate ties W hW with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (((FFP).frameAct_iff_stateAct R.ι _).1 h1)
  intro w
  exact X.fusedDatum_rootScalarAt E laws (Cr.rangeFrameAct Cd R) (Cr.rangeFrameAct_prod Cd R ew)
    (Cr.rangeFrameAct_smul Cd R) (Cr.rangeFrameAct_finite Cd R finite) hav actual

end FusedFrame

end CodeRanges

variable {pair : OddSupportPair (Lp)} {S : ChargedSupportInputs D period pair}

/-- **The merges at the coordinates of the comparison codes `J`** in the merged frame with the uncut slot states: the
coordinate `h` of the code of a fused letter is carried by the line `(srtJ j, h)`. -/
abbrev jReadImg {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ}
    (R' : Cd.FrameResolution k') (j : Fin 2) :=
  R'.copyReadImgOf ((ResolvedChargedData.srtJ (L := L)) j)

/-- The new code of the comparison code of a fused letter, as a sort of the new codes. -/
abbrev compJ {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (j : Fin 2) : (openedNewCodes Dt L).τ :=
  RNatSort.comp j

namespace FrobNewCodes.Placement

variable {Dt : RNatSort → OpenedCode S} {L : CrossLaws Dt} (Np : (openedNewCodes Dt L).Placement)

section Readers

variable {Cd : (openedNewCodes Dt L).family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {lrd : (a : Fin (2 * period)) → Fin (Fintype.card (Cd.X ((openedNewCodes Dt L).letterSort a))) →
    Matrix (Fin k' × Fin q) (Fin k' × Fin q) ℂ}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
    (openedNewCodes Dt L).letterSort lrd) (J : OpenedCompReaders Dt L R')
  (hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
    X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range)
  (hright : X.ActionReadersRight (ResolvedChargedData.srtJ (L := L)) (Λ := ResolvedChargedData.ΛJ (L := L)) X.imgJ
      (X.actJ J))

/-- **The reader of a fused letter on the line of a coordinate of `J`** is the adjoint slice of the action at the
coordinate, read on the coordinates of the fused letter. -/
theorem fusedLineReaders_jsrt (j : Fin 2) (y : ((openedNewCodes Dt L).family.code ((ResolvedChargedData.srtJ
    (L := L)) j)).H) :
    X.fusedLineReaders R' (X.extendedReadersOfOpened J hmem hright) (jReadImg R') j
        (⟨(ResolvedChargedData.srtJ (L := L)) j, y⟩ : (openedNewCodes Dt L).family.LineP) =
      ((placeSlice (J.ρ j) y)ᴴ).submatrix (X.fusedCoord (X.extendedReadersOfOpened J hmem hright) j)
        (X.fusedCoord (X.extendedReadersOfOpened J hmem hright) j) := by
  unfold ResolvedChargedData.fusedLineReaders MergedFrame.wordLineReaders
  refine (Finset.sum_eq_single ⟨0, Nat.zero_lt_one⟩
    (fun t _ ht => absurd (Fin.ext (Nat.lt_one_iff.mp t.2)) ht) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  unfold MergedFrame.readLineReaders
  refine (Finset.sum_eq_single y (fun x _ hx => ?_) (fun h => absurd (Finset.mem_univ _) h)).trans ?_
  · exact ite_eq_right_of_eq_false _ _ (eq_false fun e => hx (eq_of_heq (Sigma.mk.inj e).2).symm)
  · exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ Y.palette.leftOrder} {hr : (Lp).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

/-- **The adjoint of the action of `J` is actual** (Lemma 15.17: the reader and its adjoint are realisable): the
coaction of the adjoint slices of the action of the comparison code on the pair word is a member from the pin chart of
the pair to the chart of the placed code and the pin chart of the pair. -/
def JActualAdj {Cd₀ : (openedNewCodes Dt L).family.Coords} {k₀ : ℕ} {R₀ : Cd₀.FrameResolution k₀}
    (J : OpenedCompReaders Dt L R₀) : Prop :=
  ∀ j, (fun (cy : ((openedNewCodes Dt L).G.code (compJ (L := L) j)).H ×
      WordIdx (fun _ : Fin (Charged.dLetters period) => q) (chargedPair period j)) y =>
        (placeSlice (J.ρ j) cy.1)ᴴ cy.2 y) ∈ (Lp).currentCodeMapBank (shores (cw (chargedPair period j)))
    (Fin.append (shores (Np.amb (compJ (L := L) j))) (shores (cw (chargedPair period j))))
    (currents (cw (chargedPair period j)))
    (Fin.append (currents (Np.amb (compJ (L := L) j))) (currents (cw (chargedPair period j))))
    (pairPinChart D period j)
    (orderedProductChart (Np.ambChart (compJ (L := L) j) * Np.emb (compJ (L := L) j)) (pairPinChart D period j))

/-- **The readers of the fused letters are actual** (Lemma 15.17: the reader and its adjoint are realisable): the
coaction of the adjoint slices of the action of `J` on the pair word is a member at the chart of the placed code of `J`
(`hactAdj`), read on the coordinates of the fused letter. -/
theorem jReadersActual (hactAdj : Np.JActualAdj J) :
    (Np.familyRanges xfer roots C conj keep).FusedReadersActual Cd R' X (X.extendedReadersOfOpened J hmem hright)
      (jReadImg R') := by
  intro a t
  rcases t with ⟨_ | n, ht⟩
  swap
  · exact absurd (show n + 1 < 1 from ht) (by omega)
  have r := (Lp).currentCodeMapBank_recastCuts (hactAdj a) rfl rfl rfl rfl rfl rfl
    (X.fusedCoord (X.extendedReadersOfOpened J hmem hright) a)
    ((Equiv.refl _).prodCongr (X.fusedCoord (X.extendedReadersOfOpened J hmem hright) a))
    (A' := X.fusedChart (X.extendedReadersOfOpened J hmem hright) a)
    (B' := orderedProductChart (Np.ambChart (compJ (L := L) a) * Np.emb (compJ (L := L) a))
      (X.fusedChart (X.extendedReadersOfOpened J hmem hright) a))
    (by ext z y; rfl) (by ext z ⟨c, y⟩; rfl)
  refine (congrArg (· ∈ _) ?_).mp r
  ext ⟨c, y'⟩ y
  exact (congrFun (congrFun (fusedLineReaders_jsrt R' X J hmem hright a c) y') y).symm

end Readers

section RootedLe

variable {Y : SupportFinePalette (core D.presentation) pair.rightSupport pair.leftSupport}
  {hl : (Lp).leftOrder ∣ Y.palette.leftOrder} {hr : (Lp).rightOrder ∣ Y.palette.rightOrder}
  (xfer : FineToLocal D period Y hl hr)
  (sqrts : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (C : FramedCyclicPresentation D period) (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))

set_option maxHeartbeats 3200000 in
/-- **The frame parts of Lemma 15.19, the scalar assertion at the root and the standard bends at the fused inputs
over a given resolution of the regular frame of the extended family, rooted below a given available projection**
(Theorem 15.1, Lemma 15.17 and Section 13): the data of `exists_fusedFrame` at the fine bank `xfer`, the
coordinates `Cd` and the resolution `R'` with algebraic coordinates, the root a minimal nonzero available projection
below a nonzero available projection `e₀` of the frame with algebraic entries, for the actual elements of the family
placed by ranges; the record field contains the entries of `e₀` and a given finite set `Z` of algebraic numbers,
and the extended readers are the readers of the action `J` (`ResolvedChargedData.extendedReadersOfOpened`). -/
theorem exists_fusedFrame_le_extra (finite : C.HasFiniteRawType) (O : OuterOpening S.outer)
    (hO : ∀ x i, IsAlgebraic ℚ (O.res.ι x i)) (Cd : (openedNewCodes Dt L).family.Coords) {k' : ℕ}
    (R' : Cd.FrameResolution k') (J : OpenedCompReaders Dt L R') (hright : J.PairRight) (hactAdj : Np.JActualAdj J)
    (hι : ∀ t i, IsAlgebraic ℚ (R'.ι t i)) {e₀ : Fin k' → ℂ}
    (hEv : frameAvailable R'.toSlotFrame.mul ((Np.familyRanges xfer sqrts C conj keep).rangeFrameAct Cd R') e₀)
    (hE0 : e₀ ≠ 0) (hEa : ∀ i, IsAlgebraic ℚ (e₀ i)) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, IsAlgebraic ℚ z) :
    ∃ (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters (openedNewCodes Dt L).charged)
        (openedNewCodes Dt L).letterSort
        (pointReaders R'.toSlotFrame ((openedNewCodes Dt L).points R') ((openedNewCodes Dt L).readers R')))
      (E' : X.ExtendedReaders),
      (∀ t i, R'.ι t i ∈ X.L.complexEmbedding.range) ∧ (∀ x i, O.res.ι x i ∈ X.L.complexEmbedding.range) ∧
      X.SupportRecord pair ∧ X.L.complexEmbedding X.root = 1 ∧ E'.srt = (ResolvedChargedData.srtJ (L := L)) ∧
      (∃ (q' : ℕ) (CL : RecordCodeLegs (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum
          (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws q') (_ : 0 < q')
        (PF : PhysicalFrame (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum q'),
        PhysicalClosure PF (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws CL ∧ TopWiring PF ∧
          ∀ (s t : Shape (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.letters) (a : PF.Attach s)
            (b : PF.Attach t),
            (projectiveRay ℂ '' Set.range
              (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite) ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.RootScalarAt
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.StandardBends ∧
      (∀ a, (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.IsAtomIdem a →
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.MinimalCentral a) ∧
      (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).datum.CentralIdemsFromField
        (X.fusedInputsSys E'.srt E'.rs E'.readerL E'.readerLaws).laws ∧
      (∀ n ≤ q, ∃ root : X.L.K, X.L.complexEmbedding root = balancedCopyScale n) ∧
      X.complexData.prod X.h e₀ = X.h ∧ (∀ i, e₀ i ∈ X.L.complexEmbedding.range) ∧
      (∀ z ∈ Z, z ∈ X.L.complexEmbedding.range) ∧
      ComplexRecordData.MinimalAvailableProj (C := X.complexData)
        ((Np.familyRanges xfer sqrts C conj keep).rangeFrameAct Cd R') X.h ∧
      ∃ hmem : ∀ j (i : Fin (X.base.slots ((ResolvedChargedData.srtJ (L := L)) j))) p q,
          X.openedReaderJ J j i p q ∈ X.L.complexEmbedding.range,
        E' = X.extendedReadersOfOpened J hmem (hright X) := by
  have positive : 0 < q := by
    obtain ⟨i, -⟩ := Y.sLive
    exact Fin.pos i
  obtain ⟨X, hR', hO', hseed, hroot1, hfields, hblock, hinv, hav, hsplit, hidems, hmem, hroots, hle, hEL, hZm⟩ :=
    Np.exists_fusedRecord_readers_le_extra xfer sqrts C conj keep finite O hO Cd R' J hι hEv hE0 hEa Z hZ
  have hX : X.SupportRecord pair := ⟨hseed, hfields, hblock, hinv⟩
  have hcoup := X.couponsFlat_of_supportRecord (X.extendedReadersOfOpened J hmem (hright X)) hX C
  have hδ := Np.jReadersActual R' X J hmem (hright X) xfer sqrts C conj keep hactAdj
  refine ⟨X, X.extendedReadersOfOpened J hmem (hright X), hR', hO', hX, hroot1, rfl, ?_, ?_,
    X.fusedInputsSys_standardBends _ _ _ _, hsplit, ?_,
    hroots, hle, hEL, hZm, hav, hmem, rfl⟩
  · exact (Np.familyRanges xfer sqrts C conj keep).fused_frameParts (Np.familyRanges_full xfer sqrts C conj keep)
      (local_emptyWire xfer S.charts sqrts C conj keep) Cd R' X (X.extendedReadersOfOpened J hmem (hright X)) C positive
      (jReadImg R') _
      (fun h => local_adjoint C conj keep h) finite hav hδ hcoup
  · exact (Np.familyRanges xfer sqrts C conj keep).fused_rootScalarAt (Np.familyRanges_full xfer sqrts C conj keep)
      (local_emptyWire xfer S.charts sqrts C conj keep) Cd R' X (X.extendedReadersOfOpened J hmem (hright X)) C positive
      (jReadImg R') _
      (fun h => local_adjoint C conj keep h) finite hav hδ hcoup
  · exact fun a h => hidems a h

end RootedLe

end FrobNewCodes.Placement

end SymPlGH.Evaluation.Odd.Record
