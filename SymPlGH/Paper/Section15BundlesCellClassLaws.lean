module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentMemberCorner
public import SymPlGH.Evaluation.Odd.Record.Bent.BentFrameRestCorner
public import SymPlGH.Paper.Section15NewCodesPairReaders
public import SymPlGH.Evaluation.Odd.Record.Slot.SlotComparisonFix
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceChart
public import SymPlGH.Evaluation.Odd.Record.RefinedPieceReads
public import SymPlGH.Evaluation.Odd.Record.R.RNatBentLandRight

/-!
# The vacua of the pieces at the bundles (Lemmas 15.17 and 15.68)

At the bundles the pieces are the labels of the bundles of `J` and `J′` acting on the doubled wire (Lemma 15.68):
the reader of a piece is the projection of a label, which has no decomposition through the places of the two outer
sorts. The vacuum of a piece at a member `e` is therefore read from the member: a position at which `e` lies below
the incidence of a whole type whose cut units act as the identity on the piece cut by `e`
(`bundleVSelPos`), chosen from the set of such positions, so that two pieces at two members with the same positions of
types have the same vacuum (`bundleVSelPos_eq_of_iff`). The types of the pieces at the members
(`RNatCell.BentCellPremises.PieceTypesMem`) at these vacua are the existence of such types
(`pieceTypesMem_bundleVSelPos`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace SymPlGH.Paper.Section15Steps

open CategoryTheory MonoidalCategory
open Matrix SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Summation SymPlGH.Decision.Spaces
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Record
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.CopyPartition
open SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Codes PhysicalFrame
open SymPlGH.Even.Record (pointReaders)
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum RecordDatum.WholeLifts
open scoped Kronecker

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]
  {cell : RNatCell S C finite} {N : FrobNewCodes S} {Np : N.Placement} {Cd : N.family.Coords} {k' : ℕ}
  {R' : Cd.FrameResolution k'}
  {X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R'))}
  {E : X.ExtendedReaders}

open scoped RNatCell.Notation.Eb RNatCell.Notation.Ib RNatCell.Notation.Wb RNatCell.Notation.hWb
  RNatCell.Notation.PFB_qB_etc SymPlGH.Evaluation.Odd.Record.Notation.WFPB RNatCell.Notation.Rb
  RNatCell.Notation.lawsb RNatCell.Notation.wW RNatCell.Notation.dW RNatCell.Notation.HW RNatCell.Notation.baseW
  RNatCell.Notation.rdW RNatCell.Notation.hbW_hιW SymPlGH.Evaluation.Odd.Record.Notation.SAB

/-- **A type of a piece at a member** (Lemma 15.17): a whole type with the member below its incidence whose cut
units act as the identity on the piece cut by the member. -/
def MemberPieceType (B : RNatCell.BentCellPremises cell Np R' X E) (e : (Rb).Reg → (Ib).L.K)
    (a : Fin (Ib).datum.slotMatePieces) (t : B.Cw.vacua.WT) : Prop :=
  (Rb).prod e (B.Cw.vacua.wholeLifts.inc t) = e ∧
    RNatCell.PieceUnitLaws Np R' X E B.Cw B.Fl B.hH B.bp B.ξ B.hfl e a t

/-- **The vacua carrying a type of a piece at a member** (Lemma 15.17). -/
def PieceVacua (B : RNatCell.BentCellPremises cell Np R' X E) (e : (Rb).Reg → (Ib).L.K)
    (a : Fin (Ib).datum.slotMatePieces) (v : B.Cw.vacua.V) : Prop :=
  ∃ t, t.1 = v ∧ MemberPieceType B e a t

/-- **A choice of a vacuum from a set of vacua**: a vacuum of the set when it is not empty, a vacuum independent of
the set where it is. -/
def vacuumOf {Vt : Type} (Pv : Vt → Prop) (hV : Nonempty Vt) : Vt :=
  open Classical in if h : ∃ v, Pv v then Classical.choose h else Classical.choice hV

theorem vacuumOf_spec {Vt : Type} {Pv : Vt → Prop} (hV : Nonempty Vt) (h : ∃ v, Pv v) : Pv (vacuumOf Pv hV) := by
  unfold vacuumOf
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- **The vacuum of a piece at a member at the bundles** (Lemmas 15.17 and 15.68): a vacuum carrying a type of the
piece at the member (`MemberPieceType`), chosen from the set of such vacua, so that two pieces at two members with the
same vacua of types have the same vacuum. -/
def bundleVSelPos (B : RNatCell.BentCellPremises cell Np R' X E) (e : (Rb).Reg → (Ib).L.K)
    (a : Fin (Ib).datum.slotMatePieces) : B.Cw.vacua.V :=
  vacuumOf (PieceVacua B e a) ⟨B.vsel e a⟩

/-- **Two pieces at two members with the same vacua of types have the same vacuum.** -/
theorem bundleVSelPos_eq_of_iff (B : RNatCell.BentCellPremises cell Np R' X E) {e e' : (Rb).Reg → (Ib).L.K}
    {a a' : Fin (Ib).datum.slotMatePieces} (h : ∀ v, PieceVacua B e a v ↔ PieceVacua B e' a' v) :
    bundleVSelPos B e a = bundleVSelPos B e' a' := by
  have hP : PieceVacua B e a = PieceVacua B e' a' := funext fun v => propext (h v)
  unfold bundleVSelPos
  rw [hP]

/-- **A type of a piece at a member lies at its vacuum** whenever the piece has a type there. -/
theorem exists_memberPieceType_bundleVSelPos (B : RNatCell.BentCellPremises cell Np R' X E)
    {e : (Rb).Reg → (Ib).L.K} {a : Fin (Ib).datum.slotMatePieces} (h : ∃ t, MemberPieceType B e a t) :
    ∃ t, t.1 = bundleVSelPos B e a ∧ MemberPieceType B e a t :=
  vacuumOf_spec (Pv := PieceVacua B e a) ⟨B.vsel e a⟩ (h.elim fun t ht => ⟨t.1, t, rfl, ht⟩)

/-- **The types of the pieces at the members at the vacua of the bundles** (Lemma 15.17 and Theorem 15.20): the types
of the pieces at the members at `bundleVSelPos` are the existence, at every member below an atom read as `1` and every
live piece, of a type of the piece at the member. -/
theorem pieceTypesMem_bundleVSelPos (B : RNatCell.BentCellPremises cell Np R' X E)
    (Mb : ((Rb).Reg → (Ib).L.K) → ((Rb).Reg → (Ib).L.K) → Prop) :
    B.PieceTypesMem Mb (bundleVSelPos B) ↔
      ∀ {c₀ : (Rb).Reg → (Ib).L.K}, (SAB).IsAtom c₀ → ∑ i, (Rb).reading i * c₀ i = 1 → ∀ e, Mb c₀ e →
        ∀ a, ocut (Rb) e (rdW a) ≠ 0 → ∃ t, MemberPieceType B e a t := by
  constructor
  · intro hP c₀ hc hζ e he a ha
    obtain ⟨t, -, ht⟩ := hP hc hζ e he a ha
    exact ⟨t, ht⟩
  · intro h c₀ hc hζ e he a ha
    obtain ⟨t, ht, ht'⟩ := exists_memberPieceType_bundleVSelPos B (h hc hζ e he a ha)
    exact ⟨t, ht, ht'⟩

section SlotFix

variable {qP : ℕ} {Pr : Presentation qP qP} {Rq : ResiduePalette Pr} {Dq : FramedProductData Pr Rq} {per : ℕ}
  [NeZero per] {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {kk : ℕ}
  {Fr : ResolvedFrame (SlotPerm slots) kk}
  {Lt : ResolvedLetters Fr (2 * per) (fun _ => qP)} {letterSort : Fin (2 * per) → σ}
  {lrd : (a : Fin (2 * per)) → Fin (slots (letterSort a)) → Matrix (Fin kk × Fin qP) (Fin kk × Fin qP) ℂ}
  {Xq : ResolvedChargedData Dq per Fr Lt letterSort lrd} (Eq : Xq.ExtendedReaders)

set_option hygiene false in
local notation "IbQ" => Xq.fusedInputsSys Eq.srt Eq.rs Eq.readerL Eq.readerLaws

set_option hygiene false in
local notation "WbQ" => RecordDatum.WireLetters.toBend (Xq.fused_dual_dualSys Eq.srt Eq.rs Eq.readerL)
  (Xq.fusedWireSys Eq.srt Eq.rs Eq.readerL false)

set_option hygiene false in
local notation "hWbQ" => RecordDatum.WireLetters.Laws.toBend (Xq.fused_dual_dualSys Eq.srt Eq.rs Eq.readerL)
  (Xq.fusedWire_lawsSys Eq.srt Eq.rs Eq.readerL false)

set_option hygiene false in
local notation "RbQ" => (IbQ).datum.adjoinWire (WbQ)

set_option hygiene false in
local notation "lawsbQ" => RecordDatum.adjoinWire_laws (IbQ).laws (hWbQ)

set_option maxHeartbeats 1500000 in
/-- **The reader of the slot of a piece fixes the member cut of the reader of the piece when the pieces are the
slots** (Lemma 15.17, at the readers of an action, Lemma 15.68): with no head cuts the reader of a slot piece at the
bend datum is the reader of its slot reindexed, an idempotent, so the reader of the slot fixes the reader of the piece
after left multiplication by any `x`. -/
theorem slot_fix_member_of_slots (p : Fin (IbQ).datum.slotMatePieces) (s : (IbQ).datum.SlotPiece)
    (hp : (IbQ).datum.slotMateEquiv.symm p = Sum.inl s) (hs : s.2.val < (IbQ).datum.readerCount s.1)
    (x : (RbQ).Reg → Xq.L.K) :
    let e := (ResolvedChargedData.ExtendedReaders.wireSplitG Eq ((IbQ).datum.smBase p)).symm
    let f := RecordDatum.slotWordEquiv (WbQ) hp (ResolvedChargedData.ExtendedReaders.cd (X := Xq) s.1)
    let d := Equiv.prodCongr (Equiv.refl (RbQ).Reg) (e.trans f)
    let a := Equiv.prodCongr (Equiv.refl (RbQ).Reg) e
    let D := Xq.legPairReader Eq.srt Eq.rs Eq.img Eq.act s.1 ⟨s.2.val, hs⟩
    let Θ := ((RbQ).unitValC (lawsbQ) (RecordDatum.wireSmReader (WbQ) (IbQ).laws p)).submatrix a a
    D.submatrix d d * (((RbQ).leftMulC x ⊗ₖ 1) * Θ) = ((RbQ).leftMulC x ⊗ₖ 1) * Θ := by
  intro e f d a D Θ
  have hd : D * D = D := (Eq.orth s.1 _ _).trans (ite_eq_left rfl)
  have ht := RecordDatum.unitValC_wireSmReader_slot_mat (IbQ).laws (hWbQ) p s hp hs _ _
    (Eq.map_rL s.1 ⟨s.2.val, hs⟩)
  have ht' : (RbQ).unitValC (lawsbQ) (RecordDatum.wireSmReader (WbQ) (IbQ).laws p) =
      (1 * D).submatrix (Equiv.prodCongr (Equiv.refl _) f) (Equiv.prodCongr (Equiv.refl _) f) := by
    rw [Matrix.one_mul]; exact ht
  exact SymPlGH.Evaluation.Odd.Record.fix_member_of_split_reader (lawsbQ)
    (RecordDatum.wireSmReader (WbQ) (IbQ).laws p)
    (RecordDatum.obimod_wireSmReader (W := WbQ) (IbQ).laws (hWbQ) p) e f 1 D
    ((Matrix.one_mul D).trans (Matrix.mul_one D).symm) hd ht' x

end SlotFix

section Land

open SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair SymPlGH.Evaluation.Odd.Detectors
  SymPlGH.OrderedCoordinateMatrix

variable {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport]

open scoped RNatCell.Notation.AlphY RNatCell.Notation.EActY

/-- **The realized position of a cell is the cut of the empty identity by a central idempotent**
(Lemma 15.16): at any new codes for which the transport of the position is natural. -/
theorem exists_cellPos_eq_ocut_of_natural (Y : RNatCell S C finite) {N : FrobNewCodes S}
    {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (E : X.ExtendedReaders)
    (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K)
    (hO : MatOverL X.L Y.O.res.ι) (hN : RNatCell.CellNatural Y N R' X E (RNatCell.cellPosAW Y)) :
    ∃ x : (X.adjoinWireDatum E false).Reg → X.L.K, (X.adjoinWireDatum E false).IsCentral x ∧
      (X.adjoinWireDatum E false).prod x x = x ∧
      RNatCell.realNat Y N R' X E hK hO (RNatCell.cellPosAW Y) (RNatCell.cellPosAW_actual Y) =
        RecordDatum.ocut (X.adjoinWireDatum E false) x (RecordDatum.oid (X.adjoinWireDatum_laws E false)
          (RNatCell.cellWord Y N R' X E (𝟙_ _))) := by
  have hA := RNatCell.cellPosAW_actual Y
  have hb := RNatCell.obimod_realNat Y N R' X E hK hO hA hN
  have hc := (RNatCell.ocomp_realNat Y N R' X E hK hO hA hA).trans
    (RNatCell.realNat_of_eq Y N R' X E hK hO (RNatCell.cellPosAW_idem Y) ((EActY).comp_mem hA hA) hA)
  exact RecordDatum.exists_centralIdem_of_closed (X.adjoinWireDatum_laws E false) _ hb hc

/-- **The second comparison of an action of two of the new codes with the code of the centre** (Lemma 15.68, the
centre acting through its insertion into `J`): at each fused letter `b` a matrix `f` from the coordinates of the
acting code to those of the centre, natural for the passages through the pair carrier and through every code, with
slices `p₀` through which the passages of the centre beside the second leg at the centre are carried, the slices of
the action being `p₀` at the first letter and `p₀` conjugated by the source pin at the second. -/
def PairSecondComparison (Y : RNatCell S C finite) {N : FrobNewCodes S} {Np : N.Placement} {srt : Fin 2 → N.τ}
    (J : PairCompReaders Np srt) (zs : N.τ) (hZ : N.G.code zs = (RNatCell.zWordCode Y).codeR) : Prop :=
  ∀ b : Fin 2,
    let d := Equiv.cast (RNatCell.centreH_eq Y N (RNatCell.zWordCode Y) zs hZ).symm
    let s := Sum.inr (srt b)
    let t := Sum.inr zs
    let A := frobPairCarrier period N.V' N.W' 0
    ∃ (f : Matrix (N.family.code s).H (N.family.code t).H ℂ)
      (p₀ : (N.family.code s).H → Matrix (Fin q × (Fin q × Unit)) (Fin q × (Fin q × Unit)) ℂ),
      MatrixPassNatural (A.pass t) (A.pass s) f ∧
      (∀ u, MatrixPassNatural (N.family.T t u) (N.family.T s u) f) ∧
      (∀ m, (∑ z, passageBlock ((pairFirstCarrier period N.V' N.W' 0).pass t) z m ⊗ₖ
        Y.secondLegAtCentre (d.symm z)) = ∑ c, f c m • p₀ c) ∧
      (∀ c, placeSlice (J.ρ b) c = if b = 0 then p₀ c else
        (pairOneSrc (period := period) D)ᴴ * p₀ c * pairOneSrc (period := period) D)

/-- Move the action of a reader through an equality of readers. -/
theorem fix_of_reader_eq' {I : Type} [Fintype I] {D D' T : Matrix I I ℂ}
    (e : D = D') (h : D * T = T) : D' * T = T := e ▸ h

/-- Put the cut factor beside the two piece factors in a fixed vector. -/
theorem fix_of_kron_split' {r n o : Type} [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype o]
    {X : Matrix r r ℂ} {M : Matrix n n ℂ} {Θ : Matrix (r × n) o ℂ} {F : Matrix (r × n) (r × n) ℂ}
    (h : F * (((1 : Matrix r r ℂ) ⊗ₖ M) * ((X ⊗ₖ (1 : Matrix n n ℂ)) * Θ)) =
      ((1 : Matrix r r ℂ) ⊗ₖ M) * ((X ⊗ₖ (1 : Matrix n n ℂ)) * Θ)) :
    F * ((X ⊗ₖ M) * Θ) = (X ⊗ₖ M) * Θ := by
  rw [kron_unit_mul_left _ X M Θ rfl] at h
  exact h

open scoped RNatCell.Notation.LObjY RNatCell.Notation.ExtCY_2 RNatCell.Notation.UReal
  RNatCell.Notation.LiftsY_2 RNatCell.Notation.FixY_2 RNatCell.Notation.HutY_2 RNatCell.Notation.HostY
  RNatCell.Notation.StrandY_4

set_option hygiene false in
/-- `EP` abbreviates the readers of the fused letters of the action `J`. -/
local notation "EP" => X.extendedReadersOfPair J hmem hright

set_option hygiene false in
/-- `FIP` abbreviates the fused inputs at the readers of the action `J`. -/
local notation "FIP" => X.fusedInputsSys (EP).srt (EP).rs (EP).readerL (EP).readerLaws

set_option maxHeartbeats 8000000 in
/-- **A right block lands at a member at a vacuum where a left block lands, at the readers of an action**
(Lemmas 15.17 and 15.68): for new codes with an action `J` of two of their codes on the pair words, at a record frame
whose fused letters are read by the action (no head cuts: the pieces are the labels), at a member `e` below an atom
of the scalars of the whole lifts passing the letters and a piece live at `e`, at every vacuum `v` at which a left
block lands on the copy of the reader of the piece, some right block lands there. The comparison reader of the slot
of the piece fixes the cut reader because the reader of the piece is the reader of its slot
(`slot_fix_member_of_slots`), the action being the reader's place action (`PairCompReaders.hρ`); the forward
comparison of the centre is the second comparison of the action (`PairSecondComparison`). -/
theorem bundleRootRightLand_of_left (Y : RNatCell S C finite) {N : FrobNewCodes S} (Np : N.Placement)
    {srt : Fin 2 → N.τ} (J : PairCompReaders Np srt) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
    (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
    (hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
      X.pairReader J j i p q ∈ X.L.complexEmbedding.range)
    (hright : X.ActionReadersRight (ResolvedChargedData.pairSrt srt) (Λ := ResolvedChargedData.pairΛ srt) X.pairImg
      (X.pairSlice J))
    {hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K}
    {hO : MatOverL X.L Y.O.res.ι}
    (B : RNatCell.CellBentInputs Y Np R' X (EP) hK hO) (hper : 2 < period)
    (hNB : RNatCell.BlockPassesNatural Y N R' X (EP)) (hNC : RNatCell.ChartsNatural Y N R' X (EP))
    (hNs : (∀ b, RNatCell.CellNatural Y N R' X (EP) (𝟙 (StrandY b).obj)) ∧
      (∀ x b, RNatCell.CellNatural Y N R' X (EP) ((StrandY x).pass (RNatCell.blockWord Y b))))
    (hNE : RNatCell.CellNatural Y N R' X (EP) (𝟙 (RNatCell.blockWord Y false)))
    (hNpos : RNatCell.CellNatural Y N R' X (EP) (RNatCell.cellPosAW Y))
    (hTM : ∃ hA : RNatCell.CellHostCrossInputs Y N R' X (EP),
      RNatCell.CellTurnedModLaws hK hO hA (RNatCell.cellTurnedScale Y X))
    (hP : ∀ l, (N.family.code l).P = 1)
    (hE : ∀ z ∈ RNatCell.centreEntries Y Cd, z ∈ X.L.complexEmbedding.range)
    (hsec : PairSecondComparison Y J B.zs B.hZ)
    (e : (X.bendWireDatum (EP) false).Reg → X.L.K) (hAc : (X.bendWireDatum (EP) false).IsCentral e)
    (hAt : ∃ c, ((RecordDatum.WireCell.lifts B.data.cw).scalarLetterAlgebra
      (RecordDatum.WireCell.lifts_laws B.data.laws) (Set.range RecordDatum.wemb)).IsAtom c ∧
        (X.bendWireDatum (EP) false).prod c e = e)
    (b : Fin (FIP).datum.letters) (j : Fin ((FIP).datum.readerCount b))
    (ha : B.data.LiveCut e ((FIP).datum.smPieceAt b (some j)))
    (v : B.data.cw.vacua.V)
    (hL : RNatCell.RootLeftLandAt Y Np R' X (EP) hK hO B.hN B.hper B.hNe B.hNm B.hNu B.zs B.hZ B.hF
      ⟨B.hcd, B.hQs⟩ e (B.data.cellPieceA ((FIP).datum.smPieceAt b (some j)))
      (B.data.cellPieceB ((FIP).datum.smPieceAt b (some j)))
      (RNatCell.cellReaderCoords (X := X) (E := EP) ((FIP).datum.smPieceAt b (some j))) v rfl) :
    RNatCell.RootRightLandAt Y Np R' X (EP) hK hO B.hN B.hper B.hNe B.hNm B.hNu B.zs B.hZ B.hF
      ⟨B.hcd, B.hQs⟩ e (B.data.cellPieceA ((FIP).datum.smPieceAt b (some j)))
      (B.data.cellPieceB ((FIP).datum.smPieceAt b (some j)))
      (RNatCell.cellReaderCoords (X := X) (E := EP) ((FIP).datum.smPieceAt b (some j))) v rfl := by
  classical
  have Rr : RNatCell.CellBentRest Y Np R' X (EP) hK hO B.zs B.hZ B.hF := ⟨B.hcd, B.hQs⟩
  have hpivN := X.adjoinWireDatum_pivotalBends' (EP) false
  have hob2 := RNatCell.bentOneLetter_pinned_and_column_at Y R' X (EP) hK hO
    hNB hNC hNE (RNatCell.cupWire_actual Y) hpivN B.zs B.hZ
  have hX := RecordDatum.WireCell.record_laws (RNatCell.CellBentData.laws B.data)
  have hsn := RecordDatum.adjoinWire_snake
    (X.fusedBend_snakeSys (EP).srt (EP).rs (EP).readerL)
    (RecordDatum.WireLetters.Laws.toBend (X.fused_dual_dualSys (EP).srt (EP).rs (EP).readerL)
      (X.fusedWire_lawsSys (EP).srt (EP).rs (EP).readerL false))
  have hl := kapp% (X.bendWirePair_laws R' (EP)) hsn hpivN (by kernel_refl)
  -- the coordinates of the piece
  let eP := (RNatCell.cellPieceG (X := X) (E := EP) ((FIP).datum.smPieceAt b (some j))).symm.trans
    (RecordDatum.slotWordEquiv
      (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EP).srt (EP).rs (EP).readerL)
        (X.fusedWireSys (EP).srt (EP).rs (EP).readerL false))
      ((FIP).datum.slotMateEquiv_symm_pieceAt b j) (ResolvedChargedData.ExtendedReaders.cd (X := X) b))
  have hh : ∀ y₁ y₂, eP (y₁, y₂) = (y₁.1, y₂) := fun y₁ y₂ =>
    (ResolvedChargedData.ExtendedReaders.slotWordEquiv_wireSplitG (EP)
      ((FIP).datum.smPieceAt b (some j)) ⟨b, (FIP).datum.slotOfOption b (some j)⟩
      ((FIP).datum.slotMateEquiv_symm_pieceAt b j) y₁ y₂).trans rfl
  -- the reader of the slot fixes the cut reader: the pieces are the slots
  have hD := slot_fix_member_of_slots (EP)
    ((FIP).datum.smPieceAt b (some j)) ⟨b, (FIP).datum.slotOfOption b (some j)⟩
    ((FIP).datum.slotMateEquiv_symm_pieceAt b j) j.isLt e
  have hspl := CentreSelector.split_reader R'.toSlotFrame.mul
    (R'.copyImage (Sum.inr (srt b)) ⟨j.val, j.isLt⟩) (J.ρ b) eP
  have hDs := fix_of_reader_eq' hspl hD
  have hps := CentreSelector.splitPlace_laws (J.hρ b) eP
  have hne := B.data.copies_ne_zero hAc ((FIP).datum.smPieceAt b (some j)) (by kernel_exact ha)
  have hvf := B.data.member_copy_over ((FIP).datum.smPieceAt b (some j)) e (B.data.rdW
    ((FIP).datum.smPieceAt b (some j)))
  have hob12 := exists_cellPos_eq_ocut_of_natural Y R' X (EP) hK hO hNpos
  let d := Equiv.cast (RNatCell.centreH_eq Y N (RNatCell.zWordCode Y) B.zs B.hZ).symm
  let M := fun z => Y.secondLegAtCentre (d.symm z)
  have hc := hsec b
  have hob16 := kapp% (B.data.forward_of_second_comparison hper Y.M b j eP hh
    (Sum.inr (srt b)) (Sum.inr B.zs) (J.ρ b) M) hc
  have hpassR := fun k : B.data.cw.vacua.ι v => B.hcpass _ (Or.inl rfl) (B.data.A.act
    (B.data.O.shift v)⁻¹ k)
  have hce := fun k : B.data.cw.vacua.ι v =>
    (B.hcd (B.data.A.act (B.data.O.shift v)⁻¹ k)).c_e
  have hiL := hL
  kernel_exact (land_app% (app_unchecked% (@RNatCell.cellBent_rightLand_from_left) q P Rp D period
    (inferInstance : NeZero period) pair S C finite _ _ Y N Np Cd k' R' X (EP) hK hO B.hN
    B.hper B.hNe B.hNm B.hNu B.zs B.hZ B.hF Rr) (hX) (hNB) (hNC) (hNs.1) (hNs.2)
    (RNatCell.cupWire_actual Y) (hpivN) (X.bendWirePairW R' (EP) hsn) (hl.1) (B.data) (hP) (hE)
    (hTM.choose) (hTM.choose_spec) (hob12.choose) (hob12.choose_spec.1) (hob12.choose_spec.2.2) v
    (by kernel_refl) (Sum.inr (srt b)) (⟨j.val, j.isLt⟩)
    (CentreSelector.splitPlace (J.ρ b) eP) hps (Equiv.refl _) e hAt
    (B.data.cellPieceA ((FIP).datum.smPieceAt b (some j)))
    (B.data.cellPieceB ((FIP).datum.smPieceAt b (some j)))
    (RNatCell.cellReaderCoords (X := X) (E := EP) ((FIP).datum.smPieceAt b (some j))) hDs hne hvf
    (hiL.choose) (fix_of_kron_split' hiL.choose_spec) (hob16.choose) (hob16.choose_spec.1) (hob16.choose_spec.2.1) M
    (hob16.choose_spec.2.2) hpassR hce (hob2.choose) (hob2.choose_spec.1) (hob2.choose_spec.2))

end Land

set_option hygiene false in
/-- `PremB` abbreviates the premises of the host of the cell from its inputs `B` at the bundles. -/
local notation "PremB" => B.data.premises rd hδ hsupp (B.data.readers rd hδ hsupp hw)
  (B.data.physVacua rd hδ hav hsupp hc₀) hc

set_option hygiene false in
/-- `EB` abbreviates the readers of the fused letters of the action `J` of two of the new codes. -/
local notation "EB" => X.extendedReadersOfPair J hmem (hright X)

set_option hygiene false in
/-- `RbB` abbreviates the bend datum at the readers of the action. -/
local notation "RbB" => X.bendWireDatum (EB) false

set_option hygiene false in
/-- `IbB` abbreviates the fused inputs at the readers of the action. -/
local notation "IbB" => X.fusedInputsSys (EB).srt (EB).rs (EB).readerL (EB).readerLaws

/-- **The class corners of the premises of the host of the cell at the bundles** (Lemmas 15.17 and 15.68 and Theorem 15.20):
for new codes `N` of the verification component with a placement, an action `J` of two of their codes on the pair
words whose opened readers are right linear (at the bundles, the actions `υ_J` of the bundles of `J` and `J′` on the
doubled wire), at every record frame with the readers of the fused letters those of the action (the pieces are the
labels), and for every inputs of the host of the cell there, with the naturality of the passages of the blocks, of
their charts and of the twists of the charts: a relation of class corners below the corners with the member laws and
types of the pieces at them, passing the vacua, the readers and their mates, closed, covering the top labels and
orthogonal, the type of each live piece at a member lying at the vacuum of the piece (`bundleVSelPos`). -/
def BundleBentClassLaws : Prop :=
  ∀ {q : ℕ} {P : Presentation q q} {Rp : ResiduePalette P} {D : FramedProductData P Rp} {s : ℕ}
  (C : FramedCyclicPresentation D (2 ^ s)), 1 < s → ∀ finite : C.HasFiniteRawType, D.ConjugationRoots →
  ∀ (pair : OddSupportPair (FramedCyclicPresentation.localPalette D (2 ^ s))) [Nonempty pair.rightSupport]
  [Nonempty pair.leftSupport] (S : ChargedSupportInputs D (2 ^ s) pair) (cell : RNatCell S C finite)
  {N : FrobNewCodes S} (Np : N.Placement) {srt : Fin 2 → N.τ} (J : PairCompReaders Np srt)
  {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  (hright : ∀ X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
      (pointReaders R'.toSlotFrame (N.points R') (N.readers R')),
    X.ActionReadersRight (ResolvedChargedData.pairSrt srt) (Λ := ResolvedChargedData.pairΛ srt) X.pairImg
      (X.pairSlice J))
  (X : ResolvedChargedData D (2 ^ s) R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame (N.points R') (N.readers R')))
  (hmem : ∀ j (i : Fin (X.base.slots (ResolvedChargedData.pairSrt srt j))) p q,
    X.pairReader J j i p q ∈ X.L.complexEmbedding.range)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd cell.O R').K)
  (hO : MatOverL X.L cell.O.res.ι)
  (_hR : MatOverL X.L R'.ι) (_hE : ∀ z ∈ RNatCell.centreEntries cell Cd, z ∈ X.L.complexEmbedding.range)
  (hav : ComplexRecordData.MinimalAvailableProj (C := X.complexData)
    ((Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).rangeFrameAct Cd R') X.h)
  (hsupp : X.SupportRecord pair)
  (_hcore : RNatCell.HostLiftCore cell (RNatCell.hostLetterPassesWhole cell))
  (_hNB : RNatCell.BlockPassesNatural cell N R' X (EB))
  (_hNC : RNatCell.ChartsNatural cell N R' X (EB))
  (_hnat : RNatCell.ChartTwistsNatural cell N R' X (EB) hK hO)
  (rd : ∀ j t, R'.toMergedFrameFull.ReadImg (((EB).rs j).w.get t) ((EB).img j t))
  (hδ : (Np.familyRanges cell.xfer cell.roots C cell.conj cell.keep).FusedReadersActual Cd R' X (EB) rd)
  (B : RNatCell.CellBentInputs cell Np R' X (EB) hK hO)
  (hc : FusedSlotCountsAt B.data.dB X (EB))
  (hw : B.data.cw.vacua.ProjRuleOn B.data.fl.wire (fun {_} f =>
    (Np.bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EB) false).ORealized R'.ι
      (X.bendWireDatum_laws (EB) false) f))
  (hc₀ : ∀ i,
    (Np.bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EB) false).URealized R'.ι
      (X.bendWireDatum_laws (EB) false) (B.data.c₀ i) ∧
    (Np.bendWireFramePlacement R' cell.xfer cell.roots C cell.conj cell.keep X (EB) false).URealized R'.ι
      (X.bendWireDatum_laws (EB) false) (RecordDatum.oadj (X.bendWireDatum_laws (EB) false) (B.data.c₀ i))),
  ∃ (Mb : ((RbB).Reg → (IbB).L.K) → ((RbB).Reg → (IbB).L.K) → Prop)
    (vsel : ((RbB).Reg → (IbB).L.K) → Fin (IbB).datum.slotMatePieces → (PremB).Cw.vacua.V)
    (_ : RNatCell.MemberLaws R' X (EB) Mb) (_ : (PremB).PieceTypesMem Mb vsel),
    (PremB).MemberVacua Mb ∧ (PremB).ClassMates Mb ∧ (PremB).ClassReaders Mb ∧ (PremB).ClassClosed Mb ∧
      (PremB).MemberCover Mb ∧ (PremB).MemberCoverRoot Mb ∧ (PremB).ClassOrth Mb ∧ (PremB).ClassScalar Mb ∧
      ∀ c₀ e, Mb c₀ e → ∀ a, RecordDatum.ocut (RbB) e
        (RecordDatum.wireSmReader (RecordDatum.WireLetters.toBend (X.fused_dual_dualSys (EB).srt (EB).rs (EB).readerL)
          (X.fusedWireSys (EB).srt (EB).rs (EB).readerL false)) (IbB).laws a) ≠ 0 →
        vsel e a = bundleVSelPos (PremB) e a

end SymPlGH.Paper.Section15Steps
