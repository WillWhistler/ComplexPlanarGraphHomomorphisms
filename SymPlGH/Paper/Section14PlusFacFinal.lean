module

public import SymPlGH.Paper.Section14PlusFacIn
public import SymPlGH.Paper.Section14PlusFacCupsRD
public import SymPlGH.Paper.Section14PlusFacChi

/-! # The factorisation slot facts at a crossing on the route domain -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record



open SymPlGH.Paper.StepsDiscs SymPlGH.Paper.Section14Composite
open Matrix SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed SymPlGH.Paper.StepsDirections SymPlGH.Paper.MovingNames
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Complexity.Structured
open SymPlGH.Paper.Decorations SymPlGH.Paper.Section14RecordKit
open SymPlGH.Paper.StepsDiscs.GateValue

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}

set_option quotPrecheck false
set_option hygiene false

/-- The section of the field of the letters. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the letters. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion of the run on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- The readers of the letters of the untyped datum. -/
local notation "𝐫𝐝" => fun a => (plusRD X (routeTyping X) (concExtra X)).readerCount a
/-- The readers of the typed letters at the lifts. -/
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐦𝐌" => routeMatM (plusCore X (routeTyping X) (concExtra X)) 𝐟 𝐜
local notation "𝐥𝐰" => plusTD_laws X (routeTyping X) (concExtra X)
local notation "𝐀" => plusTwist X (routeTyping X) (concExtra X)
local notation "𝐚𝐜𝐭" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐌" => plusML X (routeTyping X) (concExtra X)
local notation "𝐌𝐋" => plusMLs X (routeTyping X) (concExtra X)
local notation "𝐕" => ClassVariant D DL DR C
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐏" => (plusTDatum X (routeTyping X) (concExtra X)).Perms
/-- The slot width of the expansion of the run. -/
local notation "𝐝" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth


/-- The letter map of the expansion. -/
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
/-- The datum letters of the duals of the letters. -/
local notation "𝐡𝐝" => (plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
  (conj := starRingEnd (routeLetters X).K.K)
/-- The kinds of the terms over the program of a record. -/
local notation "𝐊" r₀ => plusKinds (concreteCat X) (Record.program r₀)
/-- The coordinates of the colour turns of the closed expression of a record. -/
local notation "𝐜𝐪" r₀ => plusColourCoords X (routeTyping X) (concExtra X) (concreteCat X) (Record.program r₀)
  ws (c)


variable {words : List GroupWordNode}
  (hid : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → t.Tuple → ℕ → Fin (textLabelCount 𝐓𝐃))
  (frZ : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) → PlusDiscKey X → t.Tuple → ℕ → ∀ a, Fin (𝐫𝐝 a))
  (dfl : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    (t : ClosedTextOn X ws c) →
    (s : Fin (plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).starts) →
      Fin (((plusTDatum X (routeTyping X) (concExtra X)).sortFrame (le_refl _) Finset.univ).size
        ((plusLayout (le_refl _) (plusX X (routeTyping X) (concExtra X)) ws t.hE words).code s)))
  (cq : (r₀ : Record) → {ws : WordProgram} → {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature} →
    ClosedTextOn X ws c → ℕ → Bool)




local notation "𝐂" => plusKeyGD X
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐮" => fun x => wordPerm_eq_of_untwisted (plusRC X (routeTyping X) (concExtra X) x)
  (untwisted_plusRC X (routeTyping X) (concExtra X) x)
local notation "𝐛" => cups (plusKeyGD X) (𝐔).embedIdx (𝐔).input_embedIdx (𝐔).output_embedIdx 𝐫𝐜 𝐮
local notation "𝐘𝐋" xs:arg => bandLeftW (𝐥𝐨) xs
local notation "𝐘𝐑" xs:arg => bandRightW (fun x => 𝐥𝐨 (dualLetter x)) xs
local notation "𝐐" r₀:arg o:arg => fun i => (𝐜𝐪 r₀) (i + o)


set_option maxHeartbeats 8000000 in
theorem crossFacInSlotsOn_rd {r₀ : Record} {ws : WordProgram} {c : CExpr (𝐔).signature} (t : ClosedTextOn X ws c)
    {k : PlusDiscKey X} (hws : ws = (concreteCat X).plusProgram r₀.program)
    {Δ : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {leaf : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X))) → Bool}
    {dimE : ℕ → ℕ} (h : PieceHyps (concreteCat X) r₀.program dimE)
    (hv : Δ.Valid (𝐊 r₀)) (hfront : Δ.front (𝐊 r₀) = [])
    (hd : PartsDen (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hpair : PlusPairings (concreteCat X) r₀.program Δ)
    (hc : c = flatten (concreteCat X) r₀.program (Δ.term (𝐊 r₀)))
    (hmem : k ∈ plusDiscList Δ leaf (plusStations (𝐓𝐋𝐔) (𝐌) (plusRootStepLift X r₀ (Δ.term (𝐊 r₀)))))
    (hfold : ∀ a ∈ k.1.front (𝐊 r₀), a.1 ∈ (concreteCat X).oldNames)
    (hone : PlusOneStart X ws c) (hlink : PlusTurnsLinkedOn X r₀ ws c)
    {p : List Letter} {chi : Term Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {da : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    {x : Letter} {Xs : List Letter} (hk : k.1 = .wrap p (x :: Xs) chi da)
    (hs : PlusCrossChiShape (concreteCat X) r₀.program p chi (x :: Xs)) (hne : p ≠ [])
    (hq : GateChiBound (concreteCat X) r₀.program chi)
    (hfr : ∀ (k' : PlusDiscKey X) (z' : t.Tuple), frZ r₀ t k' z' =
      plusFrontVarNumsOn X r₀ t (plusHidOn X r₀ t) (plusKeyFrontVars X r₀ t.E leaf Δ k'.2.1) z')
    {z : t.Tuple} (hdom : PlusRouteDomAt ws t.hE z) {ς' : Equiv.Perm 𝐕} {c' : Fin (𝐌).blocks}
    (hls :
      bandInLift (𝐓𝐋𝐔) (𝐫𝐝) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 = ς' ∧
      bandInStation (𝐓𝐋𝐔) (𝐫𝐝) (𝐡𝐫) (M := 𝐌) (frontOfNums ((x :: Xs).map fun x => 𝐥𝐨 (dualLetter x))
        (fun m => frZ r₀ t k z ((x :: Xs).length + (da.front (𝐊 r₀)).length + ((x :: Xs).length - 1 - m)))) k.2.2.1 k.2.2.2 = c')
    {nP : ℕ} (tops : Fin nP → 𝐏) (g : Fin nP)
    {ℓ : PlusTextLabOn t} (hz : plusLab ws t.hE z = some ℓ)
    (hg : tops g = (plusKeyDiscSumOn X (plusHidOn X) frZ dfl (plusColourCoordsOn X)
      r₀ t k (words := words)).top ℓ) :
    CrossFacInSlotsOn X (plusHidOn X) frZ r₀ t k p chi da x Xs z tops g ς' c' := by
  exact crossFacInSlotsOn_read_at X frZ dfl (words := words) t hws h hv hfront hd hpair hc hmem hfold hone hlink
    hk hs hne hq hfr hdom hls tops g hz hg
    (facGateCups_of_rd X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hfr hdom)
    (facGateChi_of_rd X frZ t hws h hv hfront hd hpair hc hmem hfold hone hlink hk hs hq hfr hdom)


end SymPlGH.Paper.Section14Record
