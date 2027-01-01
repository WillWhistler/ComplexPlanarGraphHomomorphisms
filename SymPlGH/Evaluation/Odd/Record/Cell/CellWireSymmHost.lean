module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostInvWire
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortHostCable
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairGrade
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCode
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostLetterPassesWhole
public import SymPlGH.Evaluation.Odd.Record.Cell.CellTwoPairRealized
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The two-pair identity of a host on the word of its realization list from a two-pair symmetry (Lemma 15.17)

Lemmas 15.16 and 15.17.

A two-pair symmetry of a projection and a crossing of the reading at the pair whose maps of words are the carried
projection and the carried crossing of a host is the two-pair identity of the host on the word of its realization list
(`wireSymm_of_twoPairSymm_hom`): the compressed full transports of these actual maps are their transports. For the
host the carried projection and crossing are maps of the reading at the pair (`hostWireProj`, `hostWireCross`), so a
two-pair symmetry of these gives the identity at every slot twist (`host_wireSymm_all`); the symmetry follows from the
double crossing of the carried crossing with its slot conjugates on the ranges (`HostLiftCore`, `host_twoPairSymm`).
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

open scoped Notation.cU Notation.TcY_aaY Notation.AWY Notation.RY Notation.W0_2

/-- Transfer of a statement along equations of its three arguments. -/
theorem eq_transfer₃ {α β γ : Sort*} {P : α → β → γ → Prop} {a a' : α} {b b' : β} {c c' : γ} (ha : a = a')
    (hb : b = b') (hc : c = c') (h : P a b c) : P a' b' c' := by
  subst ha hb hc
  exact h

/-- **A two-pair symmetry of maps of the reading at the pair carrying the projection and the crossing of a host is the
two-pair identity of the host on the word of its realization list** (Lemma 15.17). -/
theorem wireSymm_of_twoPairSymm_hom {Pw : (RY).wire ((AlphY).rword U) ⟶ (RY).wire ((AlphY).rword U)}
    {xw : (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U) ⟶
      (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U)}
    (hP : Pw.hom = wireProj Y (e := e)) (hx : xw.hom = wireCross Y Pp) (hPa : (RY).act Pw) (hxa : (RY).act xw)
    (h : TwoPairSymm Y Pw xw) (g₀ : SlotPerm (S.outer.slotCount Y.O.sort)) :
    ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
        kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
        (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
          (CTY) (wireCross Y Pp) *
          ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
      (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))) := by
  have hR : (Pw ▷ (RY).wire ((AlphY).rword U)).hom = wireProj Y (e := e) ▷ (W0) :=
    InducedCategory.hom_ext ((Y.rwhiskerRight_hom _ _).trans (congrArg (· ▷ _) (congrArg InducedCategory.Hom.hom hP)))
  have hL : ((RY).wire ((AlphY).rword U) ◁ Pw).hom = (W0) ◁ wireProj Y (e := e) :=
    InducedCategory.hom_ext ((Y.rwhiskerLeft_hom _ _).trans (congrArg (_ ◁ ·) (congrArg InducedCategory.Hom.hom hP)))
  have e1 : cmpFM Y (Pw ▷ (RY).wire ((AlphY).rword U)) = (CTY) (wireProj Y (e := e) ▷ (W0)) :=
    (cellTransport_of_openedTr Y (openedTr_of_act Y ((RY).act_whiskerRight hPa _)).1).symm.trans (congrArg (CTY) hR)
  have e2 : cmpFM Y ((RY).wire ((AlphY).rword U) ◁ Pw) = (CTY) ((W0) ◁ wireProj Y (e := e)) :=
    (cellTransport_of_openedTr Y (openedTr_of_act Y ((RY).act_whiskerLeft _ hPa)).1).symm.trans (congrArg (CTY) hL)
  have e3 : cmpFM Y xw = (CTY) (wireCross Y Pp) :=
    (cellTransport_of_openedTr Y (openedTr_of_act Y hxa).1).symm.trans (congrArg (CTY) hx)
  exact eq_transfer₃ (P := fun A B C => (A * kronConj (Y.O.res.α g₀) B) * kronConj (Y.O.res.α g₀) C *
      (kronConj (Y.O.res.α g₀) A * B) * C * (A * kronConj (Y.O.res.α g₀) B) = A * kronConj (Y.O.res.α g₀) B)
    e1 e2 e3 (h g₀)

/-- **The carried projection of a host as a map of the reading at the pair.** -/
def hostWireProj : (RY).wire ((AlphY).rword U) ⟶ (RY).wire ((AlphY).rword U) :=
  ObjectProperty.homMk (wireProj Y (e := e))

/-- **The carried crossing of a host as a map of the reading at the pair.** -/
def hostWireCross : (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U) ⟶
    (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U) :=
  ObjectProperty.homMk (wireCross Y Pp)

include K in
/-- The host wire projection is actual. -/
theorem hostWireProj_act : (RY).act (hostWireProj Y (e := e)) :=
  (EActY).comp_mem ((EActY).comp_mem ((EActY).adjoint_mem (hostIncl_actual Y U)) (CellWordCode.he K))
    (hostIncl_actual Y U)

include K in
/-- The host wire crossing is actual. -/
theorem hostWireCross_act : (RY).act (hostWireCross Y Pp) :=
  (EActY).comp_mem ((EActY).whiskerRight_mem _ ((EActY).adjoint_mem (hostIncl_actual Y U)))
    ((EActY).comp_mem (hostCable_actual Y K Pp _) ((EActY).whiskerLeft_mem _ (hostIncl_actual Y U)))

include K in
/-- **For every slot twist an old slot move with the two-pair identity of a host**, from a two-pair symmetry of its
carried projection and crossing (Lemma 15.17): the hypothesis of the involutivity at the base. -/
theorem host_wireSymm_all (h : TwoPairSymm Y (hostWireProj Y (e := e)) (hostWireCross Y Pp)) (k : (Rn).Perms) :
    ∃ g₀ : SlotPerm (S.outer.slotCount Y.O.sort),
      slotPerm Y.O.sort g₀ = FrameChain.oldSlotMove S.outer N.G N.mixed Cd Y.O ((TPk) k) ∧
      ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) *
          kronConj (Y.O.res.α g₀) ((CTY) (wireCross Y Pp)) *
          (kronConj (Y.O.res.α g₀) ((CTY) (wireProj Y (e := e) ▷ (W0))) * (CTY) ((W0) ◁ wireProj Y (e := e))) *
            (CTY) (wireCross Y Pp) *
            ((CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e)))) =
        (CTY) (wireProj Y (e := e) ▷ (W0)) * kronConj (Y.O.res.α g₀) ((CTY) ((W0) ◁ wireProj Y (e := e))) :=
  (exists_oldSlotMove Y N R' X E k).elim fun g₀ hg₀ =>
    ⟨g₀, hg₀, wireSymm_of_twoPairSymm_hom Y Pp rfl rfl (hostWireProj_act Y K) (hostWireCross_act Y K Pp) h g₀⟩

/-- **The double crossing of a host with its slot conjugates on the word of its realization list** (Lemma 15.17, the
relative crossing at two independent slot pairs is an ordinary crossing whose square with the reverse is the
identity): for every slot permutation `g` and maps `P_g`, `x_g` whose opened transports are the conjugates by `α_g` of
those of the carried projection `P` and the carried crossing `x`, `(P ⊗ P_g) x (P_g ⊗ P) x_g (P ⊗ P_g) = P ⊗ P_g`. -/
def HostLiftCore : Prop :=
  ∀ (g : SlotPerm (S.outer.slotCount Y.O.sort)) (Pg : (RY).wire ((AlphY).rword U) ⟶ (RY).wire ((AlphY).rword U))
    (xg : (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U) ⟶
      (RY).wire ((AlphY).rword U) ⊗ (RY).wire ((AlphY).rword U)),
    OpenedTr Y Pg.hom (kronConj (Y.O.res.α g) (cmpFM Y (hostWireProj Y (e := e)))) →
    OpenedTr Y xg.hom (kronConj (Y.O.res.α g) (cmpFM Y (hostWireCross Y Pp))) →
    (((RY).wire ((AlphY).rword U) ◁ Pg) ≫ (hostWireProj Y (e := e) ▷ (RY).wire ((AlphY).rword U))) ≫
        hostWireCross Y Pp ≫
        (((RY).wire ((AlphY).rword U) ◁ hostWireProj Y (e := e)) ≫ (Pg ▷ (RY).wire ((AlphY).rword U))) ≫ xg ≫
        (((RY).wire ((AlphY).rword U) ◁ Pg) ≫ (hostWireProj Y (e := e) ▷ (RY).wire ((AlphY).rword U))) =
      ((RY).wire ((AlphY).rword U) ◁ Pg) ≫ (hostWireProj Y (e := e) ▷ (RY).wire ((AlphY).rword U))

set_option maxHeartbeats 3300000 in
include K in
/-- **The two-pair symmetry of a host from the double crossing with its slot conjugates** (Lemma 15.17). -/
theorem host_twoPairSymm (hcore : HostLiftCore Y Pp) :
    TwoPairSymm Y (hostWireProj Y (e := e)) (hostWireCross Y Pp) := by
  refine Y.twoPairSymm_of_realized (hostWireProj_act Y K) (hostWireCross_act Y K Pp) fun g => ?_
  obtain ⟨Pg, tP⟩ := Y.exists_slotConj_act (hostWireProj_act Y K) g
  obtain ⟨xg, tx⟩ := Y.exists_slotConj_act (hostWireCross_act Y K Pp) g
  exact ⟨Pg, xg, tP, tx, hcore g Pg xg tP tx⟩

end RNatCell

end SymPlGH.Evaluation.Odd.Record
