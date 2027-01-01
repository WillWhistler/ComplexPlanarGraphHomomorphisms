module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapClassInputs
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Paper.Section15KernelAllCuts

/-!
# The tests of Lemma 15.23 with the kernel at all pairs of cuts

The data of the cap tests at `R⁺ = R.adjoinWire W` with classes of cuts covering **every** cut
below the root `h` (`RNatCapAllCutInputs`): the whole lifts, the root a scalar of them, the letter
caps, and finitely many class parts at pairwise orthogonal class corners, each with its own shared
data and readings, such that every atom below `h` lies below one class corner. No corner is
singled out: the cut at which the tests are read is `h` itself.

These are data of the cap tests at the class corners whose corner atom is the unit
(`RNatCapAllCutInputs.toClassFrameInputs`); there the cut `h · 1` is `h`, so the comparison of the
window traces at the cut with those at the root is the identity, and the kernel test is the
disjunction over the triples of cuts of every class, over all the cuts below `h`, as in
`SupportTest.exists_kpProgram_of_classStates_allCuts`. Hence:

* `RNatCapAllCutInputs.nonempty_kernelInputs`: the kernel test at the root at all pairs of cuts;
* `RNatCapAllCutInputs.capTestPhysPrograms`: the programs of the cap tests on the record legs;
* `rnatCapTests_of_allCutFrames`: the cap tests at every record frame from the data at all cuts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.SupportTest

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open Bend (IsFlatTreeState readAll)

section Inputs

variable {p : ℕ} {P : Presentation p p} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}

/-- **The data of the cap tests at `R⁺` with classes covering every cut below the root**: the
whole lifts, the root a scalar of them, the letter caps `Q`, and finitely many class parts at
pairwise orthogonal class corners such that every atom below the root `h` lies below one of them. -/
structure RNatCapAllCutInputs (I : OddRecordInputs D period) (W : I.datum.WireLetters) (hWl : W.Laws) :
    Type 1 where
  Wh : (I.datum.adjoinWire W).WholeLifts (adjoinWire_laws I.laws hWl)
  hW : Wh.Laws
  hroot : Wh.Scalar I.datum.root
  Q : Fin (I.datum.adjoinWire W).signature.coupons → Prop
  hPQ : ∀ k, I.datum.IsLetterCap k → Q (wembCoupon W k)
  κ : Type
  [finκ : Fintype κ]
  part : κ → RNatCapClassPart I W hWl Wh hW Q
  orth : ∀ K K', K ≠ K' → I.datum.prod (part K).c (part K').c = 0
  cover : ∀ e : Wh.Atom, I.datum.prod e.1 I.datum.root = e.1 → ∃ K, I.datum.prod e.1 (part K).c = e.1

attribute [instance] RNatCapAllCutInputs.finκ

namespace RNatCapAllCutInputs

variable {I : OddRecordInputs D period} {W : I.datum.WireLetters} {hWl : W.Laws} (A : RNatCapAllCutInputs I W hWl)

/-- The cut by the unit is the root. -/
theorem rootCut_unit : rootCut I I.datum.unit = I.datum.root := I.datum.prod_unit_right' I.laws _

/-- **The data at all cuts are data at the class corners with the unit as corner atom**: the cut
`h · 1` is `h`, so every atom below `h` is covered, and the window traces at the cut are those at
the root. -/
def toClassFrameInputs : RNatCapClassFrameInputs I W hWl where
  Wh := A.Wh
  hW := A.hW
  c₀ := I.datum.unit
  hc₀S := WholeLifts.scalar_unit A.Wh A.hW
  hc₀c := I.datum.prod_unit_right' I.laws _
  heS := by
    show A.Wh.Scalar (rootCut I I.datum.unit)
    rw [rootCut_unit]
    exact A.hroot
  hζ := by
    rw [rootCut_unit]
    exact I.laws.reading_root
  hwin := fun t c' _ ℓ ℓ' n _ _ => by
    rw [rootCut_unit]
    rfl
  Q := A.Q
  hPQ := A.hPQ
  κ := A.κ
  part := A.part
  below := fun K => I.datum.prod_unit_right' I.laws _
  orth := A.orth
  cover := fun e he => A.cover e (by rw [← rootCut_unit]; exact he)

include A in
/-- **The kernel test at the root at all pairs of cuts** (Lemma 15.23, the second test): the
disjunction over the triples of cuts of every class, the classes covering every cut below `h`. -/
theorem nonempty_kernelInputs (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') (hr : ∀ a, (I.datum.adjoinWire W).readerCount a ≤ I.d) :
    Nonempty (RootKernelWembInputs I) :=
  A.toClassFrameInputs.nonempty_kernelInputs hs hb hp hr

include A in
/-- **The programs of the cap tests on the record legs from the data at all cuts.** -/
theorem capTestPhysPrograms (C : ReadRecordCompilationProgram (period := period) I.ι I.datum I.root) {q : ℕ}
    (CL : RecordCodeLegs I.datum I.laws q)
    (hcaps : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse (I.datum.NaturalCoupon I.laws) c)
    (hQ : ∀ x, ∃ (w : List (Fin I.datum.letters)) (t : Expr I.datum.signature [] w)
      (c : Expr I.datum.signature w []),
      C.expr x = Expr.comp (Bend.readAll t) c ∧ I.datum.CapsUse I.datum.IsLetterCap c)
    (hRS : I.datum.RootScalarAt I.laws) (hs : I.datum.Snake) (hb : I.datum.StandardBends)
    (hp : (I.datum.adjoinWire W).PivotalBends') : CapTestPhysPrograms I C CL :=
  A.toClassFrameInputs.capTestPhysPrograms C CL hcaps hQ hRS hs hb hp

end RNatCapAllCutInputs

end Inputs

/-- **The data of the cap tests at `R⁺` with classes covering every cut below the root at every
record frame**: as `RNatCapClassFramesAt`, with no corner atom. -/
def RNatCapAllCutFramesAt : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
    (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
      ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
        [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
        (N : FrobNewCodes S) (Np : N.Placement), RNatCodes cell Np →
        ∀ {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
          (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
            (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
          (E : X.ExtendedReaders) {q' : ℕ}
          (CL : RecordCodeLegs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum
            (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).laws q')
          (PF : PhysicalFrame (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws).datum q'),
          RNatFrameFacts cell Np R' (cell.cellFrameSlot N Cd false cell.lastSlotL)
              (cell.cellFrameSlot N Cd true cell.lastSlotR) X E CL PF →
            ∃ sh : Bool, Nonempty (RNatCapAllCutInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)
              (X.fusedBendWireSys E.srt E.rs E.readerL sh) (X.fusedBendWire_lawsSys E.srt E.rs E.readerL sh))

/-- **The data at all cuts give the data at the class corners at every record frame.** -/
theorem rnatCapClassFramesAt_of_allCutFrames (h : RNatCapAllCutFramesAt) : RNatCapClassFramesAt := by
  intro q P Rp D s C hs finite roots pair _ _ S cell N Np hN Cd k' R' X E q' CL PF hF
  obtain ⟨sh, ⟨A⟩⟩ := h C hs finite roots pair S cell N Np hN R' X E CL PF hF
  exact ⟨sh, ⟨A.toClassFrameInputs⟩⟩

/-- **The cap tests at every record frame from the data at all cuts**: the prefix test at the root
is the disjunction over the cuts below `h` of the tests of their classes, and the kernel test is
the disjunction over the triples of cuts of every class, at all pairs of cuts below `h`. -/
theorem rnatCapTests_of_allCutFrames (h : RNatCapAllCutFramesAt) : RNatCapTests :=
  rnatCapTests_of_classFrames (rnatCapClassFramesAt_of_allCutFrames h)

end SymPlGH.Paper.SupportTest
