module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellRealizeAt
public import SymPlGH.Evaluation.Odd.Record.R.RNatPhysRealize
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodOfHom
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realizations at the cell natural for the passages through the extra words are bimodule maps (Section 15)

See Section 15.

* `RecordDatum.obimod_recordWordRealizeAtL`: the realization over `L` on the opened words of a map natural for the
  passages of the target reference realizing the passages of the two words is an opened bimodule map.
* `RNatCell.CellNatural`: the naturality of the realized transport of a map over the alphabet of the cell for the
  compressed passages of the regular frame through the carriers of the extra words of its source and target;
  `RNatCell.obimod_realNat`: under it the realization is an opened bimodule map (the passages of the extra words being
  those carriers, `wordPassAt_wireWord`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {Rr : RecordDatum L} (laws : Rr.Laws)
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ}
  {R : F.SlotResolution sort k} {m' : Matrix (Fin Rr.rdim) (Fin Rr.rdim × Fin Rr.rdim) ℂ}
  {η' : Matrix (Fin Rr.rdim) Unit ℂ} (C : RefChain R m' η')
  {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] {u v : List (Fin Rr.letters)}
  (hm : ∀ i a b, L.complexEmbedding (Rr.mul i (a, b)) = m' i (a, b)) (hη : ∀ i, η' i () = Rr.unitVecC i)
  (hK : MatOverL L C.K) (hu : MatOverL L R.unitCol)

include hη in
/-- **The realization over `L` of a map natural for the passages of the two words is an opened bimodule map.** -/
theorem obimod_recordWordRealizeAtL (eu : WordIdx Rr.letterDim u ≃ Y) (ev : WordIdx Rr.letterDim v ≃ Z)
    {cY : Matrix (Y × Fin Rr.rdim) (Fin Rr.rdim × Y) ℂ} {cZ : Matrix (Z × Fin Rr.rdim) (Fin Rr.rdim × Z) ℂ}
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : MatOverL L f) (h : C.Natural cY cZ f)
    (hcY : WordPassAt laws cY u eu) (hcZ : WordPassAt laws cZ v ev) :
    Rr.OBimod laws (recordWordRealizeAtL laws C hm eu ev hK hu hf) :=
  obimod_of_hom laws _ (leftLinear_leftExtend laws _) (recordWordRealizeAt laws C hm hη eu ev h hcY hcZ)
    (atUnit_recordWordRealizeAtL laws C hm eu ev hK hu hf).symm

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.cw

/-- The compressed passage of the regular frame through the carrier of the extra word of a list of letters of the
cell, on the coordinates of its base word. -/
abbrev cellWirePass (l : List Bool) :=
  R'.carrierPass ((X.adjoinWireWordCarrier R' E false (l.map (cw))).ofEquiv (wireEquiv Y N R' X E l).symm)

/-- **The naturality of the realized transport for the passages through the extra words** (for Lemma 15.17): the
realization along the chain of the old reference of the transport of a map over the alphabet of the cell commutes with
the opened right actions of the regular frame through the carriers of the extra words of its source and target. -/
def CellNatural {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) : Prop :=
  (Cfc).Natural (cellWirePass Y N R' X E ((AlphY).rword U)) (cellWirePass Y N R' X E ((AlphY).rword W)) ((CTY) g)

/-- **A realization natural for the passages through the extra words is an opened bimodule map.** -/
theorem obimod_realNat {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hN : CellNatural Y N R' X E g) : (Rn).OBimod (RLaws) (realNat Y N R' X E hK hO g hg) :=
  RecordDatum.obimod_recordWordRealizeAtL (RLaws) (Cfc) (realize_hm N R' X E)
    (fun i => (realize_hη N R' X E i).symm) hK (oldUnitCol_overL Y N R' X hO) _ _
    (realNat_overL Y N R' X hO hg) hN (wordPassAt_wireWord Y N R' X E (RLaws) _)
    (wordPassAt_wireWord Y N R' X E (RLaws) _)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
