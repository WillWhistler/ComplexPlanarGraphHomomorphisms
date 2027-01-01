module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostSelf
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.WordPassRelates
public import SymPlGH.Evaluation.Odd.Record.Cell.CellLastNative
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The induced self-crossing of the uncut host is its self-passage (Lemma 15.16)

Lemma 15.16.

For a passage of the host through every word (through the empty word the unitors, through a tensor product the cable
of the passages through the factors) whose passages through the letters of the wire are the cut passages, the cable of
the cut passages through a tree of letters is the passage through its word (`treeHostCab_eq_of_pass`); if the passage
is natural in the passed word for the inclusion of the host into the word of its realization list, the induced
self-crossing is the passage of the host through itself (`hostSelfCab_eq_of_pass`). The passage of the twisted host
of the cell is the cable of its two strands, each passing a word through the realized passages of its letters; the
realization intertwines these with the cabled passages through the realization word, so the passage is natural for
the inclusion (`hostDetector_passed_natural`), and the induced self-crossing of the uncut host is its self-passage
(`hostSelfCab_host`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker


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
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY Notation.EWY Notation.cw
  Notation.crWord Notation.BBY Notation.PcY Notation.TPk

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)


/-- **The cable of the cut passages through a tree of letters is a passage of the host through every word** when
the projection is the identity: a family of crossings of the host with the words, through the empty word the unitors,
through a tensor product the cable of the crossings through the factors, and through the letters the cut passages. -/
theorem treeHostCab_eq_of_pass (he : e = 𝟙 U) (p : ∀ T : Detectors.Alpha.AWords (LObjY), U ⊗ T ⟶ T ⊗ U)
    (hunit : p (𝟙_ _) = (ρ_ U).hom ≫ (λ_ U).inv)
    (htensor : ∀ T T', p (T ⊗ T') = (α_ _ _ _).inv ≫ (p T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ p T') ≫ (α_ _ _ _).inv)
    (hlet : ∀ b, letterHostPass Y Pp b = p ((onePairRead Y).evalTree (.letter b)).obj) :
    ∀ x : WireTree, treeHostCab Y Pp x = p ((onePairRead Y).evalTree x).obj
  | .unit => by
    subst he
    exact (congrArg ((ρ_ U).hom ≫ ·) (Category.id_comp _)).trans hunit.symm
  | .letter b => hlet b
  | .tensor x y =>
    ((treeHostCab_tensor Y Pp x y).trans (congrArg₂ (fun A B =>
      (α_ U ((onePairRead Y).evalTree x).obj ((onePairRead Y).evalTree y).obj).inv ≫
        (A ▷ ((onePairRead Y).evalTree y).obj) ≫
        (α_ ((onePairRead Y).evalTree x).obj U ((onePairRead Y).evalTree y).obj).hom ≫
        (((onePairRead Y).evalTree x).obj ◁ B) ≫
        (α_ ((onePairRead Y).evalTree x).obj ((onePairRead Y).evalTree y).obj U).inv)
      (treeHostCab_eq_of_pass he p hunit htensor hlet x) (treeHostCab_eq_of_pass he p hunit htensor hlet y))).trans
      (htensor _ _).symm

/-- **The induced self-crossing of the host is its passage through itself** (Section 15): for a passage of the host
through every word as in `treeHostCab_eq_of_pass`, natural in the passed word for the inclusion of the host into the
word of its realization list, the induced self-crossing is the passage of the host through itself. -/
theorem hostSelfCab_eq_of_pass (he : e = 𝟙 U) (p : ∀ T : Detectors.Alpha.AWords (LObjY), U ⊗ T ⟶ T ⊗ U)
    (hunit : p (𝟙_ _) = (ρ_ U).hom ≫ (λ_ U).inv)
    (htensor : ∀ T T', p (T ⊗ T') = (α_ _ _ _).inv ≫ (p T ▷ T') ≫ (α_ _ _ _).hom ≫ (T ◁ p T') ≫ (α_ _ _ _).inv)
    (hlet : ∀ b, letterHostPass Y Pp b = p ((onePairRead Y).evalTree (.letter b)).obj)
    (hnat : (U ◁ hostIncl Y U) ≫ p (wireListWord Y ((AlphY).rword U)) = p U ≫ (hostIncl Y U ▷ U)) :
    hostSelfCab Y Pp = p U :=
  hostSelfCab_eq Y Pp ((congrArg ((U ◁ hostIncl Y U) ≫ ·)
    (treeHostCab_eq_of_pass Y Pp he p hunit htensor hlet _)).trans hnat)

open scoped Notation.BraidedNY

set_option hygiene false in
local notation "HostNY" => cellLastHostN Y.M Y.xfer Y.O (corner_one Y.O.res) (one_mem_refAlg' Y.O.res)
  (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR) (cpass_whole Y.O.res Y.M.L1)
  (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL) (cpass_whole Y.O.res Y.M.R1)
  (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep Y.roots Y.d Y.lastSlotL
  Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw Y.vacLaw Y.symm

/-- **The passage of the twisted host of the cell through words is natural in the passed word for the inclusion of
the host into the word of its realization list** (Section 15): each strand passes the word through the realized
passages of its letters, intertwined by the realization with the cabled passage through the realization word. -/
theorem hostDetector_passed_natural :
    ((HostNY).obj ◁ hostIncl Y (HostNY).obj) ≫
        (BraidedNY).hostDetector.pass (wireListWord Y ((AlphY).rword (HostNY).obj)) =
      (BraidedNY).hostDetector.pass (HostNY).obj ≫ (hostIncl Y (HostNY).obj ▷ (HostNY).obj) := by
  have hW : wireListWord Y ((AlphY).rword (HostNY).obj) = wire (LObjY) ((AlphY).rword (HostNY).obj) :=
    wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) _
  have hw' := rincl_eq_of_wire Y _ _ hW
  have h : (AlphY).rword (HostNY).obj = (AlphY).rword (wireListWord Y ((AlphY).rword (HostNY).obj)) :=
    (rword_wireListWord Y _).symm
  have hX : ∀ p, (((BraidedNY).X p).obj ◁ hostIncl Y (HostNY).obj) ≫
      ((BraidedNY).X p).pass (wireListWord Y ((AlphY).rword (HostNY).obj)) =
      ((BraidedNY).X p).pass (HostNY).obj ≫ (hostIncl Y (HostNY).obj ▷ ((BraidedNY).X p).obj) := by
    intro p
    exact Detectors.Alpha.aWordDetector_passed_natural (AlphY) _ _ _ h hw' _
  exact SymPlGH.Decision.Spaces.Pair.DetectorPassage.cablePass_passed_natural ((BraidedNY).X true)
    ((BraidedNY).X false) (hostIncl Y (HostNY).obj) (hX true) (hX false)

/-- **The induced self-crossing of the uncut host is its self-passage** (Lemma 15.16): when the cut
passages of the host through the letters of the wire are the passages of the twisted host through them and the
projection is the identity, the cable of the cut passages through the word of the realization list, carried along
the inclusion of the host, is the self-passage of the host. -/
theorem hostSelfCab_host {e₁ : (HostNY).obj ⟶ (HostNY).obj} {mu₁ : (HostNY).obj ⊗ (HostNY).obj ⟶ (HostNY).obj}
    {u₁ : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ (HostNY).obj}
    {Pi₁ : Detectors.Alpha.aread (AlphY).obj (HostNY).obj ⟶ Detectors.Alpha.aread (AlphY).obj (HostNY).obj}
    (P : LetterPasses (AlphY) (HostNY).obj e₁.hom Pi₁ mu₁.hom u₁.hom) (he : e₁ = 𝟙 _)
    (hlet : ∀ b, letterHostPass Y P b = (BraidedNY).hostDetector.pass ((onePairRead Y).evalTree (.letter b)).obj) :
    hostSelfCab Y P = (HostNY).self.map :=
  hostSelfCab_eq_of_pass Y P he (BraidedNY).hostDetector.pass (BraidedNY).hostDetector.unit
    (BraidedNY).hostDetector.tensor hlet (hostDetector_passed_natural Y)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
