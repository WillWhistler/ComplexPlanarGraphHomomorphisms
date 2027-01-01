module

public import SymPlGH.Paper.Section14PlusCrossOwnSimple
public import SymPlGH.Paper.Section14PlusCrossOwnBoth
public import SymPlGH.Paper.Section14PlusCrossOwnRotNode
public import SymPlGH.Paper.Section14PlusCrossOwnPlace
public import SymPlGH.Paper.Section14PlusCrossOwnDetNode
public import SymPlGH.Paper.Section14PlusCrossOwnDetAll
public import SymPlGH.Paper.Section14PlusDiscFamilyEntDetBelow
public import SymPlGH.Paper.Section14PlusDiscFamilyEntBankAt
public import SymPlGH.Paper.Section14PlusWrapOwnRun

/-! The lifts of all nonempty crossing entries, by induction on the node of the record. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (outPC)
open SymPlGH.Paper.Section14Composite SymPlGH.Decision.Even.Exist SymPlGH.Paper.Decorations

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)
  {RT : RecordDatum P.L} {H : Type} [Group H] (T : LiftedLetters RT P.R.letters H)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐊" => plusKinds Cat r.program
local notation "𝐈" => Record.CrossEntryAt Cat K r leg cands T

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

set_option maxHeartbeats 3000000 in
/-- Every reachable node carries the stations of its nonempty entries at their original cups. -/
theorem Record.crossEntryAt_all (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hσc : ∀ s c, T.σ (P.X.letterOf (Cat.colourLetter s c)) = 1)
    (hW : Cat.WordsListed r.program) (wl : ℕ → Word)
    (hf : Cat.flat r.program = flatD wl r.program)
    (ha : Cat.flatAddr r.program = flatAddrD wl r.program)
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hlin : r.ExprsLinear) :
    ∀ i o, WrapNodeAt Cat K r i o → 𝐈 i o := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o hw
  have hchild : ∀ {E : ENode} {a : ℕ} {p : List Step}, r.exprs[i]? = some E → WrapChild E a p →
      𝐈 a (Record.childOff Cat K r i p o) := by
    intro E a p he hch
    obtain ⟨ha,hwa⟩ := Record.childAt Cat K r hw he hch
    exact ih a ha _ hwa
  cases he : r.exprs[i]? with
  | none => exact Record.CrossEntryAt.of_ge Cat K r leg cands T (List.getElem?_eq_none_iff.mp he)
  | some E =>
    cases E with
    | cup p => exact Record.CrossEntryAt.cup Cat K r leg cands T hw he
    | scalar s a => exact Record.CrossEntryAt.scalar Cat K r leg cands T hw he ih
    | close a n p => exact Record.CrossEntryAt.close Cat K r leg cands T hw he ih
    | rotate a k => exact Record.crossLift_rotate hσ hW HD.typed hlin hshape hw he ih
    | rotMap tR tL j k => exact Record.crossLift_rotMap hσ hW hw he ih
    | bend a n => exact Record.CrossEntryAt.bend Cat K r leg cands T hw he ih
    | detached t w =>
      exact Record.CrossLiftAt.toEntry Cat K r leg cands T
        (Record.crossLift_detached_of Cat K r leg cands T hσc hw he
          (fun s => Record.detTreeLift_all Cat K r leg T hσ hW HD.back wl hf ha i s t (detEntBelow HD.below he)))
    | juxt a b => exact Record.crossLift_juxt HD hnc hrot hS he hw (hchild he .juxtL) (hchild he .juxtR)
    | mtensor a b => exact Record.crossLift_mtensor HD hnc hrot hS he hw (hchild he .mtensorL) (hchild he .mtensorR)
    | apply m a => exact Record.CrossEntryAt.apply Cat K r leg cands T hw he ih
    | mcomp a b => exact Record.CrossEntryAt.mcomp Cat K r leg cands T hw he ih
    | placeCup p a n =>
      exact Record.CrossEntryAt.placeCup Cat K r leg cands T hσ HD hnc hrot hS wl hf ha HD.back
        (hcupW i p (.inr ⟨a, n, he⟩)) hw he ih
    | _ => exact Record.CrossEntryAt.rowless Cat K r leg cands T he trivial

/-- The initial occurrence of the root has the trivial lift. -/
theorem Record.crossEntry_root {Δ : Disc Letter (Section14Composite.Piece P)}
    (hi : 𝐈 r.rootNode 0)
    (hΔ : Record.discAt' Cat leg cands K r r.rootNode = some Δ) :
    Record.CrossEntryLift Cat K r T (Δ.term 𝐊) (Record.wrapEs' Cat K r leg cands r.rootNode 0).1 1 :=
  (hi 0 0 1 (.refl)).1 Δ hΔ

end SymPlGH.Paper.Section14Record

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Paper.Section14Composite
open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Complexity SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute
  SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'}
  {W : RouteWireSystem X} (H : Section14ConcreteParts X Cp W)

set_option quotPrecheck false
set_option hygiene false
local notation "𝐂" => (concreteCat X : PlusCatalogue (plusDataAt X (routeTyping X) (concExtra X)))
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐬𝐜" => plusSeamCands X
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

set_option maxHeartbeats 5000000 in
/-- At an outcome of the concrete run, every nonempty entry of the root disc has its required lift. -/
theorem plusCrossEntry_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    Record.CrossEntryLift 𝐂 𝐊 r 𝐓𝐋𝐔
      ((plusRunDisc' X H.concrete 𝐬𝐜 x).term (plusKinds 𝐂 r.program))
      (Record.wrapEs' 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1 1 := by
  obtain ⟨-, -, -, -, hinv, -, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hΔ := plusRunDisc'_at_run X H h
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ₀, -⟩ := discAt'_exists hS hΔ
  obtain ⟨hH, -⟩ := p2_run_facts H h hΔ₀
  rw [← hroot] at hΔ
  refine Record.crossEntry_root 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐓𝐋𝐔 ?_ hΔ
  exact Record.crossEntryAt_all 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐓𝐋𝐔 hH.value hH.noColour
    (route_rotLaws X Cp.tagPeriod) hS (plusWord_hmate X (routeTyping X) (concExtra X))
    (entColour_concrete X) (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (routeBlocks X).wl rfl rfl
    (c1_cupWords H h) (H.concrete.pieces.outcome_tgtShape h) hinv.exprLinear _ _ (c1_wrapNode_root H h)


end SymPlGH.Paper.Section14Record
