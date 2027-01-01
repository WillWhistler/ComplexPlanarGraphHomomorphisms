module

public import SymPlGH.Evaluation.Odd.Record.OuterAlgebraic
public import SymPlGH.Evaluation.Odd.Record.ChargedSeeds
public import SymPlGH.Evaluation.Odd.Record.ChargedMirror

/-!
# The odd record inputs on the charged datum at a support pair

Theorem 15.1, Lemmas 15.17 and 15.23 and Corollary 15.10 and Theorem 15.11.

At a support pair of a two-sided cyclic datum with finite raw type and conjugation roots, the data of the odd record
on the charged letters (`ChargedSupportInputs`) exist with no further hypothesis
(`nonempty_chargedSupportInputs`):

* the double Hadamard charts of the pair (Section 15), the conjugation and the square roots of the datum;
* the outer code family of the two class self-passages, its carriers at every grade and its readers at the copied
  points (Theorem 15.11), each charged letter read by the code of its shore;
* the seeds of the pair (`supportSeed`, Lemma 15.17) and the root `1` of the edge maps;
* the record field, the laws and the expansion table (`ChargedInputData`).

They give the inputs of Theorem 15.1 (`ChargedSupportInputs.inputs`), the planar reflection of their datum
(`ChargedSupportInputs.mirror`, Lemma 15.23) and the coupon memberships of the expansion table in the code-map bank of
the local palette at the pin charts (`ChargedSupportInputs.coupon_mem_bank`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd
open SymPlGH.Evaluation.Odd.Typed SymPlGH.Evaluation.Odd.Record.ChargedFrame
open PlanarCounting.Statement (ExactFieldPresentation)

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} (D : FramedProductData P R₀) (period : ℕ)
  [NeZero period]

/-- The shore of a charged letter: the sort of the code reading it. -/
def chargedShore (a : Fin (2 * period)) : Bool := (Charged.letterEquiv period a).1

set_option genInjectivity false in
/-- **The data of the odd record on the charged letters at a support pair** (for Lemma 15.17): the
charts, the outer code
family with its carriers and readers, and the record data with the seeds of the pair and the root `1`. -/
structure ChargedSupportInputs (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) where
  charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport
  hL : SelfPassageLaws (outerVL charts)
  hR : SelfPassageLaws (outerVR charts)
  V : ℕ → (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Carrier (Fin q)
  W : ℕ → (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Carrier (Fin q)
  n : ℕ
  sort : Fin (n + 2) → Bool
  k : ℕ
  Rs : (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).SlotResolution sort k
  rd : ∀ a, (outerCodeFamily (outerVL charts) (outerVR charts) hL hR).Reader (chargedCarrier period V W a)
    (chargedShore period a)
  /-- The right carriers: `O_R` passes `V m` by `P_R^m`, `O_L` by `Q_R^((N−1)m)` (Section 15). -/
  passV : ∀ m, (V m).pass true = carrierPowerPassage (outerPR charts) m ∧
    (V m).pass false = carrierPowerPassage (outerQR charts) ((period - 1) * m)
  /-- The left carriers: `O_R` passes `W m` by `P_L^m`, `O_L` by `Q_L^((N−1)m)` (Section 15). -/
  passW : ∀ m, (W m).pass true = carrierPowerPassage (outerPL charts) m ∧
    (W m).pass false = carrierPowerPassage (outerQL charts) ((period - 1) * m)
  /-- Every letter is read at the copied point of the code of its shore (for Lemma 15.17). -/
  reader : ∀ a j, (rd a).proj j =
    passageBlock ((chargedCarrier period V W a).pass (chargedShore period a))
      (outerCopiedPoint charts (chargedShore period a)) j
  X : ChargedInputData D period Rs V W (chargedShore period) rd
  seed_eq : X.seed = supportSeed D period pair
  fields_eq : X.fields = recordFields D X.ι
  block_eq : X.block = recordBlock D
  invRoot_eq : X.invRoot = (1 : ℂ)⁻¹

/-- **The data of the odd record on the charged letters exist at every support pair** of a cyclic datum with finite
raw type and conjugation roots. -/
theorem nonempty_chargedSupportInputs (C : FramedCyclicPresentation D period)
    (finite : C.HasFiniteRawType) (roots : D.ConjugationRoots)
    (pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)) :
    Nonempty (ChargedSupportInputs D period pair) := by
  obtain ⟨charts⟩ := pair.exists_doubleHadamardCharts_of_cyclic C finite
  obtain ⟨⟨conj, keep⟩, sqrts⟩ := roots.lower
  obtain ⟨hL, hR, V, W, n, sort, k, Rs, rd, hV, hW, hrd, X, hseed, -, hfields, hblock, hinv⟩ :=
    pair.exists_outerChargedInputData_of_cyclic C finite charts conj keep sqrts (chargedShore period) 1 one_ne_zero
      isAlgebraic_one (supportSeed D period pair) (supportSeed_norm D period pair)
      (supportSeed_algebraic D period pair)
  exact ⟨⟨charts, hL, hR, V, W, n, sort, k, Rs, rd, hV, hW, hrd, X, hseed, hfields, hblock, hinv⟩⟩

variable {D period} {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  (S : ChargedSupportInputs D period pair)

/-- **The inputs of Theorem 15.1 on the charged datum.** -/
abbrev ChargedSupportInputs.inputs : OddRecordInputs D period := S.X.toInputs

/-- **The planar reflection of the charged datum read in the record field** (for Lemma 15.17). -/
def ChargedSupportInputs.mirror : S.X.base.Mirror :=
  (chargedMirror period (recordPresentation D S.X.ι) (recordPalette D period S.X.ι) S.Rs S.V S.W S.X.fields
    S.X.block S.X.invRoot S.X.seed (chargedShore period) S.rd S.X.h S.X.e).lift S.X.L S.X.f S.X.conj S.X.hf
    S.X.hconj

end SymPlGH.Evaluation.Odd.Record
