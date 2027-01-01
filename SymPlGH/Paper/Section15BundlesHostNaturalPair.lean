module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalRegroup
public import SymPlGH.Evaluation.Odd.Record.Cell.CellNaturalHostRel
public import SymPlGH.Evaluation.Odd.Record.OldPassPairOpened
public import SymPlGH.Evaluation.Odd.Record.TransportDecompress
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The naturality of the realized transport for new codes passing the old letters as carriers (Lemmas 15.16, 15.17)

For a family of new codes of Lemma 13.19 whose codes pass the old word as carriers of the old codes (the successive
inverse passages of a carrier `P_t` of each new code `t`; for the bundles, the bundle `X̲` passed by the coarse label
wires, Lemma 15.57), the realized transport of an actual map over the alphabet of the cell is natural for the passages
of the extra words (`CellNatural`) as soon as, for every new code, the reading of the map at the pair of the last two
slots commutes with the passage of the code through the last two old letters and then the carrier of the extra word
(`cellNatural_of_pairCarriers`): the transport is the decompression of a member opened by the slots before the last
two, whose range the passages of the old word keep.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **A word carrier passes a code by the successive passages through its letters**, when every letter passes the
code by the given passage. -/
theorem codeWordCarrier_pass_wordPassOf {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ}
    (s : σ) (Q : ∀ y : σ, Matrix ((F.code y).H × (F.code s).H) ((F.code s).H × (F.code y).H) ℂ) :
    ∀ v : List σ, (∀ y ∈ v, (F.codeLetterCarrier y).pass s = Q y) →
      (F.codeWordCarrier v).pass s = FrobCodeFamily.wordPassOf Q v
  | [], _ => rfl
  | y :: v, h => by
    show successiveCarrierPassage ((F.codeLetterCarrier y).pass s) ((F.codeWordCarrier v).pass s) = _
    rw [h y List.mem_cons_self,
      codeWordCarrier_pass_wordPassOf s Q v fun z hz => h z (List.mem_cons_of_mem y hz)]
    rfl

/-- **A new code passing the old letters as a carrier passes the old word by the successive inverse passages of the
carrier**: if the passages of the old codes through the new code `t` are those of a carrier `P_t` of the old codes. -/
theorem FrobNewCodes.oldWord_pass_of_mix {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P}
    {D : FramedProductData P R₀} {period : ℕ} [NeZero period]
    {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)} {S : ChargedSupportInputs D period pair}
    (N : FrobNewCodes S) (Pc : ∀ t, S.outer.Carrier (N.G.code t).H)
    (hmix : ∀ o t, N.mixed.mix o t = (Pc t).pass o) (t : N.τ) {n : ℕ} (sort : Fin n → Bool) :
    (N.family.codeWordCarrier (CopyFrame.oldWord N.τ sort)).pass (Sum.inr t) =
      FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t)) (CopyFrame.oldWord N.τ sort) :=
  codeWordCarrier_pass_wordPassOf _ _ _ fun y hy => by
    obtain ⟨o, rfl⟩ := FrameChain.mem_oldWord sort hy
    show (N.mixed.mix o t)ᴴ = ((Pc t).pass o)ᴴ
    rw [hmix]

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

open scoped _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Rn
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RLaws
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.Cfc _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.YB
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.RngY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.ExtCY_2
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.WAY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.LObjY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.AlphY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.EActY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CTY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CBaseY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.cw _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.PcY
  _root_.SymPlGH.Evaluation.Odd.Record.RNatCell.Notation.CRY

/-- **The realized transport is natural for the passages of the extra words, for new codes passing the old letters as
carriers** (Lemmas 15.16 and 15.17): if every new code `t` passes the old word by the successive inverse passages of a
carrier `P_t` of the old codes, and the reading of an actual map at the pair of the last two slots commutes with the
blocks of the passage of `t` through the last two old letters and then the carrier of the extra word, the realized
transport of the map is natural. -/
theorem cellNatural_of_pairCarriers {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (Pc : ∀ t, S.outer.Carrier (N.G.code t).H)
    (hold : ∀ t, (N.family.codeWordCarrier (CopyFrame.oldWord N.τ Y.O.sort)).pass (Sum.inr t) =
      FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t)) (CopyFrame.oldWord N.τ Y.O.sort))
    (hpair : ∀ t a c, passageBlock (successiveCarrierPassage
        (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
          (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
        ((cellExtraCarrier Y N R' X E ((AlphY).rword W)).pass (Sum.inr t))) a c *
          oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) =
        oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) *
          passageBlock (successiveCarrierPassage
            (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
              (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
            ((cellExtraCarrier Y N R' X E ((AlphY).rword U)).pass (Sum.inr t))) a c) :
    CellNatural Y N R' X E g := by
  refine cellNatural_of_newLetterPass Y N R' X E hg fun s hs a c => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  obtain ⟨Mb, -, hreg, hpo, -, hCT⟩ := exists_cellTransport_whole Y hg
  have hf := decompress_cmp S.outer N.G N.mixed Y.O Mb hreg
  rw [hCT]
  erw [hf]
  rw [FrobCodeFamily.Carrier.tensor_pass, FrobCodeFamily.Carrier.tensor_pass, hold, oldWordMat_mul]
  exact mul_comm_of_factors _ (oldWordMat_range_block _ _ _ _ Y.O.res _ a c)
    (pairOpened_oldWordPass S.outer N.G N.mixed _ Y.O.sort hpo _ _ (hpair _) a c)

/-- **The realized transport is natural for the passages of the extra words, for new codes whose passages of the old
codes are those of carriers** (Lemmas 15.16 and 15.17): `cellNatural_of_pairCarriers` with the old word passed by the
successive inverse passages of the carriers. -/
theorem cellNatural_of_mixCarriers {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W}
    (hg : g.hom ∈ (EActY).actual) (Pc : ∀ t, S.outer.Carrier (N.G.code t).H)
    (hmix : ∀ o t, N.mixed.mix o t = (Pc t).pass o)
    (hpair : ∀ t a c, passageBlock (successiveCarrierPassage
        (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
          (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
        ((cellExtraCarrier Y N R' X E ((AlphY).rword W)).pass (Sum.inr t))) a c *
          oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) =
        oldWordMat S.outer N.G N.mixed (Fine.lastTwo Y.O.sort) ((CRY) g) *
          passageBlock (successiveCarrierPassage
            (FrobCodeFamily.wordPassOf (FrameChain.oldPassOf S.outer N.G N.mixed (Pc t))
              (CopyFrame.oldWord N.τ (Fine.lastTwo Y.O.sort)))
            ((cellExtraCarrier Y N R' X E ((AlphY).rword U)).pass (Sum.inr t))) a c) :
    CellNatural Y N R' X E g :=
  cellNatural_of_pairCarriers Y N R' X E hg Pc (fun t => N.oldWord_pass_of_mix Pc hmix t Y.O.sort) hpair

end RNatCell

end SymPlGH.Evaluation.Odd.Record
