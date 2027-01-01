module

public import SymPlGH.Evaluation.Odd.Record.MergedRootPieces
public import SymPlGH.Evaluation.Odd.Record.FrobFrameMembers
public import SymPlGH.Evaluation.Odd.Record.Notation

/-!
# The realized pieces of the record terms at the member frame of a Frobenius code family placed by ranges

Theorem 13.16 and Lemma 13.19 (slot products, units, adjoints and permutations on the full frame are realisable),
Lemma 13.19 (the merges `β_j = m(I ⊗ γ_j)`), Lemmas 13.25, 13.27 and 13.28, Lemma 15.17, Theorem 15.1.

At the member frame of a family placed by ranges (`CodeRanges.framePlacement`) and the merged frame of a resolution
with its slot images in the full frame (`FrameResolution.toMergedFrameFull`), the slot exchanges of the full frame are
members (`CodeRanges.exchMat_mem`: permutations of the frame word), so with the slotwise product (`fullMul_mem`) and
the right merges of the lines into the places of their sorts (`rightMerge_mem`), the merged-frame producer gives the
realized pieces of the record terms (`CodeRanges.frobRootPieces`), from the ties of the datum with the frame, its slot
action, passages of the merged frame through the words tied to the passages of the datum, and the passages of the full
frame through the words of letters, the coactions of the readers and the coupons as in `CodeRanges.frobStateMembers`.
With a root state that is a member up to a nonzero factor and the frame unit (`fullUnit_mem`), the values at the unit
of the squares of record terms with root insertions are zero or actual (`CodeRanges.frobRootTerm_frameAct`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Evaluation.Odd
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Codes SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Frames
  PhysicalFrame
open SymPlGH.Record.Direct (emptyChart)
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period]

open scoped Notation.Lp

namespace CodeRanges

/-- **The slot exchanges of the full frame are members** (Theorem 13.16 and Lemma 13.19: the slot
permutations on the full frame are
actual): the matrix of a slot exchange is the permutation of the letters of the frame word. -/
theorem exchMat_mem {τ : Type} [Fintype τ] [DecidableEq τ] {F : Codes.FrobCodeFamily τ} {V W : ℕ → F.Carrier (Fin q)}
    (Cr : CodeRanges D period F V W) (ew : EmptyWire D period) (C : F.Coords) (g : C.SlotPerm) :
    C.exchMat g ∈ (Lp).currentCodeMapBank (shores (Cr.wordAmb C.frameWord)) (shores (Cr.wordAmb C.frameWord))
      (currents (Cr.wordAmb C.frameWord)) (currents (Cr.wordAmb C.frameWord)) (Cr.wordChart C.frameWord)
      (Cr.wordChart C.frameWord) :=
  WordMem.mem_wordChart Cr
    (Cr.diagMem_permDiag ew C.frameWord C.frameWord (C.slotPlaces g).symm (C.frameWord_get_slotPlaces_symm g))

variable {L : ExactFieldPresentation} (E : RecordDatum L) (laws : E.Laws) {F : Codes.FrobCodeFamily E.sorts}
  {V W : ℕ → F.Carrier (Fin q)} (Cr : CodeRanges D period F V W)
  (full : ∀ t, Cr.emb t * (Cr.emb t)ᴴ ∈ (Lp).currentCodeMapBank (shores (Cr.amb t)) (shores (Cr.amb t))
    (currents (Cr.amb t)) (currents (Cr.amb t)) (Cr.ambChart t) (Cr.ambChart t))
  (ew : EmptyWire D period) (C : F.Coords)
  (letterWord : Fin E.letters → Word (Letter (Lp)))
  (letterChart : ∀ a, Matrix (Fin (len (letterWord a)) → Fin q ⊕ Fin q) (Fin (E.letterDim a)) ℂ)
  (letterIso : ∀ a, (letterChart a)ᴴ * letterChart a = 1)
  (letterTyped : ∀ a z, ¬ (∀ j, shoreSide (z j) = shores (letterWord a) j) → ∀ x, letterChart a z x = 0)
  (letterWire : ∀ a, (1 : Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ) ∈ (Lp).currentCodeMapBank
    (shores (letterWord a)) (shores (letterWord a)) (currents (letterWord a)) (currents (letterWord a))
    (letterChart a) (letterChart a))
  (R : C.FrameResolution E.rdim) (slotOf : Fin E.slotWidth → C.PlaceQ)
  (typed : ∀ s v, v ∈ slotLegs E s → R.toMergedFrameFull.sortQ (slotOf v) = s) (hslot : Function.Injective slotOf)
  (ρ : ∀ a : Fin E.letters, F.LineP → Matrix (Fin (E.letterDim a)) (Fin (E.letterDim a)) ℂ)
  (Wp : ∀ w : List (Fin E.letters), R.toMergedFrameFull.Passage (WordIdx E.letterDim w))

open scoped Notation.FP Notation.MMFz

include full in
/-- **The right merges of the lines into the places of their sorts are members** at the member frame of a family
placed by ranges (Lemma 13.19, `β_x = m(I ⊗ γ_x)` in the full frame). -/
theorem frob_rightMerge_mem (s : E.sorts) (j : C.PlaceQ) (hj : R.toMergedFrameFull.sortQ j = s) :
    (FP).rightMergeOf (fun c => R.toMergedFrameFull.frameRight c j) s ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (FP).frameWord) (shores ((FP).lineWord s))) (shores (FP).frameWord)
      (Fin.append (currents (FP).frameWord) (currents ((FP).lineWord s))) (currents (FP).frameWord)
      (orderedProductChart (FP).frameChart ((FP).lineChart s)) (FP).frameChart := by
  obtain ⟨s', x⟩ := j
  change s' = s at hj
  subst hj
  have h := Cr.rightMerge_mem full ew C s' x
  rw [← rightMergeOf_frob E C R s' x] at h
  exact h

include laws full typed in
/-- **The realized pieces of the record terms at the member frame of a family placed by ranges** (Section 13): the
frame product, the slot exchanges and the right merges are members (`fullMul_mem`, `exchMat_mem`,
`frob_rightMerge_mem`); the passages of the full frame through the words of letters, the coactions of the readers
and the coupons are those of `frobStateMembers`. -/
theorem frobRootPieces (adj : (Lp).AdjointClosed) {rC : Fin E.rdim → ℂ}
    (ties : MergedTies E R.toMergedFrameFull slotOf ρ rC) (hact : MergedActionTie E R.toMergedFrameFull slotOf)
    (hpass : ∀ (w : List (Fin E.letters)) y'' r r' y,
      L.complexEmbedding ((wordPassage (E.refPassage laws) w).c (y'', r) (r', y)) = (Wp w).pass (y'', r) (r', y))
    (passF : ∀ w, (Wp w).framePass ∈ (Lp).currentCodeMapBank
      (Fin.append (shores (FP).frameWord)
        (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (shores ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (shores (FP).frameWord))
      (Fin.append (currents (FP).frameWord)
        (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w))))
      (Fin.append (currents ((FP).placement.realization.realize ((MMFz).toPhysical.lettersWord w)))
        (currents (FP).frameWord))
      (orderedProductChart (FP).frameChart
        ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w))
      (orderedProductChart ((FP).lettersWordChart R.toMergedFrameFull slotOf typed hslot (FP).ZeroMem w)
        (FP).frameChart))
    (hδ : ∀ (a : Fin E.letters) (t : Fin (E.readerSys a).w.length),
      (fun (cy : (FP).LineX ((E.readerSys a).w.get t) × Fin (E.letterDim a)) y =>
        ρ a ((FP).linePt cy.1) cy.2 y) ∈
      (Lp).currentCodeMapBank (shores ((FP).letterWord a))
        (Fin.append (shores ((FP).lineWord ((E.readerSys a).w.get t))) (shores ((FP).letterWord a)))
        (currents ((FP).letterWord a))
        (Fin.append (currents ((FP).lineWord ((E.readerSys a).w.get t))) (currents ((FP).letterWord a)))
        ((FP).letterChart a) (orderedProductChart ((FP).lineChart ((E.readerSys a).w.get t)) ((FP).letterChart a)))
    (hcoupon : ∀ k : Fin E.signature.coupons,
      (FP).ZeroMem ((MMFz).toPhysical.physWord (.word (E.signature.input k)) ())
        ((MMFz).toPhysical.physWord (.word (E.signature.output k)) ())
        (((MMFz).toPhysical.opening (.word (E.signature.output k)) ())ᴴ *
          (MMFz).toPhysical.withSpectators (s := .word (E.signature.input k)) (t := .word (E.signature.output k))
            (P := 0) (σ := Attach.sorts (MMFz).toPhysical (s := .word (E.signature.input k)) ())
            (σ' := Attach.sorts (MMFz).toPhysical (s := .word (E.signature.output k)) ())
            (finCongr ((rfl : (0 : ℕ) = 0).trans (Nat.zero_add _).symm))
            (fun _ => (E.signatureMat k).map L.complexEmbedding) *
          (MMFz).toPhysical.opening (.word (E.signature.input k)) ())) :
    (FP).RootPieces R.ι laws :=
  mergedRootPieces_of_placement E laws R.toMergedFrameFull (FP) slotOf typed hslot ρ Wp adj ties hact hpass
    (Cr.fullMul_mem ew C) (fun _ => Cr.exchMat_mem ew C _) passF
    (fun s j hj => Cr.frob_rightMerge_mem E full ew C letterWord letterChart letterIso letterTyped letterWire R s j hj)
    hδ hcoupon

include laws in
/-- **The values at the unit of the squares of record terms with root insertions are actual** at the member frame of
a family placed by ranges (Section 15): from the realized pieces, a root state `w₀` that is a member up to a
nonzero factor, the ties with the root `ιᴴ w₀`, the slotwise product and the unit of the full frame. -/
theorem frobRootTerm_frameAct (adj : (Lp).AdjointClosed) (h : (FP).RootPieces R.ι laws)
    (w₀ : C.frameCode.H → ℂ) {c : ℂ} (hc : c ≠ 0)
    (state : c • (Matrix.of fun t (_ : Unit) => w₀ t : Matrix C.frameCode.H Unit ℂ) ∈ (Lp).currentCodeMapBank
      (shores (.empty : Word (Letter (Lp)))) (shores (FP).frameWord) (currents (.empty : Word (Letter (Lp))))
      (currents (FP).frameWord) (emptyChart q) (FP).frameChart)
    (ties : MergedTies E R.toMergedFrameFull slotOf ρ (R.ιᴴ *ᵥ w₀))
    {w : List (Fin E.letters)} (Wm : Matrix (E.Reg × WordIdx E.letterDim w) (E.Reg × WordIdx E.letterDim []) L.K)
    (hW : E.RootTermR laws Wm) :
    (fun i => L.complexEmbedding (E.gramValue Wm i)) = 0 ∨
      lineFrameAct (FP).placement R.ι (fun i => L.complexEmbedding (E.gramValue Wm i)) :=
  (FP).mergedRootTerm_frameAct (MF := R.toMergedFrameFull) laws adj h ties
    ((FP).mergedRealized_leftMul (MF := R.toMergedFrameFull) (Cr.fullMul_mem ew C) w₀ hc state)
    (Cr.fullUnit_mem ew C) Wm hW

end CodeRanges

end SymPlGH.Evaluation.Odd.Record
