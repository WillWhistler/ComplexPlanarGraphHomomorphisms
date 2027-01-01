module

public import SymPlGH.Paper.Section14PlusWrapFamilyCrossHst
public import SymPlGH.Paper.Section14PlusWrapCrossBandSlotsAt
public import SymPlGH.Paper.Section14PlusWrapCrossCupLift
public import SymPlGH.Paper.Section14PlusKeyXcnDone

/-!
# The slots of the crossing wraps by a string at the stage of the wraps (Lemma 14.51)

With the front numbers `plusSeamFrZ`, the facts `hcrossF` and `hcrossT` of the stage of the wraps (the slots
`PlusWrapCrossBandSlotsAt` at the stations of the fold) follow from the reads and the laws of the gate at the tuples of
the disc of the root (`plusWrap_hcrossF_seam`, `plusWrap_hcrossT_seam`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
  SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs
open SymPlGH.Record.Direct.CompileProg (NB)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)


variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)
  (Cp₀ : FramedCyclicPresentation D period) (finite : Cp₀.HasFiniteRawType)
  (hcoupon : PlusTDCouponsMemT X (routeTyping X) (concExtra X))
  [Nonempty (Fin (plusML X (routeTyping X) (concExtra X)).blocks)]

set_option quotPrecheck false
set_option hygiene false

local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐂" => concreteCat X
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐋'" x => plusRunList' X H.concrete (plusSeamCands X) x
local notation "𝐰𝐜𝐓" => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)
local notation "𝐓𝐬𝐓" => turnLetters (𝐗) (runWs X Cp r) (letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))) plusTabTurns (runText X Cp r) 0 0
local notation "𝐁𝐨" => Record.occOf (concreteCat X) (recordKit X Cp.tagPeriod) r o
local notation "𝐭𝐰𝐬" => Record.tws (concreteCat X) (recordKit X Cp.tagPeriod) r

variable (words : List GroupWordNode) (s₁ : Fin (𝐓𝐃).slotWidth)

/-- The data of the root. -/
local notation "rd" => plusRootRunOf X H.concrete (rotT := (fun r => rotTextKeys (concreteCat X) r.program (r.exprLegs (recordKit X Cp.tagPeriod)))) (rotD := (fun r => rotDiscKeysS (concreteCat X) r.program (Record.discLeg (concreteCat X) (recordKit X Cp.tagPeriod) r) (recordKit X Cp.tagPeriod) (r.exprLegs (recordKit X Cp.tagPeriod)) seamCtrA seamCtrI)) (s₁ := s₁) (hS := (fun _ _ _ h => plusDiscText_starts H h))

local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
local notation "𝐥" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐊" => recordKit X Cp.tagPeriod
/-- The input of the conversion of the entry at `t`. -/
local notation "𝐈" x:max t:max ht:max => (((t, plusRunEntry' X H.concrete (plusSeamCands X) x
  ((plusRunList' X H.concrete (plusSeamCands X) x)[t]'ht)), x) : (ℕ × (DiscEntry (plusDataAt X (routeTyping X) (concExtra X)) ×
    (Equiv.Perm (ClassVariant D DL DR C) × Fin (plusML X (routeTyping X) (concExtra X)).blocks))) × Input D)
/-- The matchings of the nodes of the strings of an input. -/
local notation "𝐌𝐭" x:max => plusMAt X H.concrete Cp₀ finite hcoupon words x (plusFoldText X H.concrete x)
/-- The station of the wrapped disc along the node of the key: the inverse matching at the offset `π_{Y_n} ρ`. -/
local notation "𝐜𝐅" x:max t:max ht:max Yn:max o:max z:max =>
  ((𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapOffP X H.concrete).run (𝐈 x t ht))).symm ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2
/-- The station of the wrapped disc along the dual of the node of the key: the matching at the offset `ρ`. -/
local notation "𝐜𝐓" x:max t:max ht:max Yn:max o:max z:max =>
  (𝐌𝐭 x).m Yn (plusWrapAoOf X Cp₀ finite hcoupon Yn o (plusFoldText X H.concrete x) z) z
    ((plusWrapRhoP X).run (𝐈 x t ht)) ((plusRunList' X H.concrete (plusSeamCands X) x)[t]).2.2

variable (dflt : (r : Record) → (t : PlusClosedText X Cp r) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words).code s)))

include dflt in
set_option maxHeartbeats 16000000 in
/-- **The slots of the crossing wraps by a string of the fold, false side** (the facts `hcrossF` of the stage of the
wraps, Lemma 14.51): with the front numbers `plusSeamFrZ`, the cup lifts `plusWrapCrossCupLift` and the right
transports `plusWrapCrossRightTrans_run`, the slots `PlusWrapCrossBandSlotsAt` hold at the station of the fold where at the
tuples of the disc of the root naming the labels with their codes in the route domain the reads and the laws of the
gate hold (`hrf`). -/
theorem plusWrap_hcrossF_seam (hrf : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandReadFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = false → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapCrossBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) p chi d x₀ Xs
        (𝐜𝐅 x t ht Yn o z) z :=
  fun x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz =>
    plusWrapCrossBandSlotsAt_seam X H s₁ ht hk _ z
      (plusWrapCross_hgfF X (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) (H := H) (words := words)
        (s₁ := s₁) (hcl := plusWrapCrossCupLift X H)
        (htr := plusWrapCrossRightTrans_run X H words s₁ dflt) (hrf := hrf) x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz)

include dflt in
set_option maxHeartbeats 16000000 in
/-- **The slots of the crossing wraps by a string of the fold, true side** (the facts `hcrossT` of the stage of the
wraps, Lemma 14.51): with the front numbers `plusSeamFrZ`, the cup lifts `plusWrapCrossCupLift` and the right
transports `plusWrapCrossRightTrans_run`, the slots `PlusWrapCrossBandSlotsAt` hold at the station of the fold where at the
tuples of the disc of the root naming the labels with their codes in the route domain the reads and the laws of the
gate hold (`hrf`). -/
theorem plusWrap_hcrossT_seam (hrf : ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      plusTextNamedOf X (fun r tT zT => ∀ ℓT : Fin tT.ps.length → Fin (textLabelCount 𝐓𝐃),
        plusLab (runWs X Cp r) tT.hE zT = some ℓT → ∀ zD : (rd x r tT).tD.Tuple,
        plusLab (runWs X Cp r) (rd x r tT).tD.hE zD = some ((rd x r tT).relabel ℓT) →
        PlusRouteDomAt (runWs X Cp r) (rd x r tT).tD.hE zD →
        CrossBandReadFacts X (plusSeamFrZ X (Cp := Cp)) (r₀ := r) (rd x r tT).tD ((𝐋' x)[t]) p chi d x₀ Xs zD)
        (plusFoldText X H.concrete x) z) :
    ∀ x r root, (H.concrete.pieces.run x).outcome = some (r, root) →
      ∀ t (ht : t < (𝐋' x).length) (p : List Letter)
        (chi : Term Letter (Section14Composite.Piece (plusDataAt X (routeTyping X) (concExtra X)))) (d : 𝔻)
        (x₀ : Letter) (Xs : List Letter),
      ((𝐋' x)[t]).1 = .wrap p (x₀ :: Xs) chi d → PlusCrossChiShape (𝐂) r.program p chi (x₀ :: Xs) →
      ∀ (Yn : ℕ) (o : List (ℕ × ℕ) × ℕ),
        (plusRunEntry' X H.concrete (plusSeamCands X) x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o) →
      (plusWrapSideOP X H.concrete).run (𝐈 x t ht) = true → ∀ z, plusFoldDom X H.concrete words x z →
      PlusWrapCrossBandSlotsAt X H (plusSeamFrZ X (Cp := Cp)) s₁ x ((𝐋' x)[t]) p chi d x₀ Xs
        (𝐜𝐓 x t ht Yn o z) z :=
  fun x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz =>
    plusWrapCrossBandSlotsAt_seam X H s₁ ht hk _ z
      (plusWrapCross_hgfT X (Cp₀ := Cp₀) (finite := finite) (hcoupon := hcoupon) (H := H) (words := words)
        (s₁ := s₁) (hcl := plusWrapCrossCupLift X H)
        (htr := plusWrapCrossRightTrans_run X H words s₁ dflt) (hrf := hrf) x r root h t ht p chi d x₀ Xs hk hsh Yn o hkey hs z hz)

end SymPlGH.Paper.Section14Record
