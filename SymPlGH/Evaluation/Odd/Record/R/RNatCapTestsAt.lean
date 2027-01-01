module

public import SymPlGH.Evaluation.Odd.Record.R.RNatCapTestInputsRoute

/-!
# The cap tests at every record frame from the data at `R⁺`

See Lemma 15.23. At entry period at least four, at every support pair, cell, placement of the
codes of the verification component and record frame rooted below the cell's position, the data of the cap tests at
`R⁺` at the fused datum on the wire of a shore (`RNatCapFrameInputsAt`) give the programs of the cap tests of the
compilation (`rnatCapTests_of_frameInputs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **The data of the cap tests at `R⁺` at every record frame** (Lemma 15.23): at entry period at least four, at every
support pair, cell, placement of the codes of the verification component at the cell and record frame rooted below the
cell's position, the data of the cap tests at `R⁺` at the fused datum, with the wire of Lemma 15.17 on a shore. -/
def RNatCapFrameInputsAt : Prop :=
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
            ∃ sh : Bool, Nonempty (RNatCapFrameInputs (X.fusedInputsSys E.srt E.rs E.readerL E.readerLaws)
              (X.fusedBendWireSys E.srt E.rs E.readerL sh) (X.fusedBendWire_lawsSys E.srt E.rs E.readerL sh))

/-- **The cap tests at every record frame from the data at `R⁺`** (Lemma 15.23;
`rnatCapTestInputs_of`, `rnatCapTests_of_inputs`). -/
theorem rnatCapTests_of_frameInputs (h : RNatCapFrameInputsAt) : RNatCapTests :=
  rnatCapTests_of_inputs (rnatCapTestInputs_of h)

end SymPlGH.Evaluation.Odd.Record
