module

public import SymPlGH.Paper.Section14PlusWrapOwnSimple
public import SymPlGH.Paper.Section14PlusWrapOwnBoth
public import SymPlGH.Paper.Section14PlusWrapOwnRotNode
public import SymPlGH.Paper.Section14PlusWrapOwnPlace
public import SymPlGH.Paper.Section14PlusWrapOwnRun

/-! The lifts of all band rows, by induction on the node of the record. -/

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
local notation "𝐖" => Cat.plusProgram r.program
local notation "𝐎" => outPC T P.X 𝐖
local notation "𝐅" => bandTLift Cat K r T
local notation "𝐓" => Record.plusD Cat K r

local notation "𝐈" => Record.BandLiftAt Cat K r leg cands T

variable {dimE : ℕ → ℕ} {wk : ℕ → Word} {m : ℕ}

set_option maxHeartbeats 3000000 in
/-- Every reachable node inherits the band lifts of its children. -/
theorem Record.bandLiftAt_all (HD : ValueHyps Cat dimE K wk m leg r) (hnc : NoColourLegs Cat K r)
    (hrot : RotLaws Cat dimE K) (hS : SeamWiresExist Cat r.program cands)
    (hσ : ∀ a : Letter, T.σ (P.X.letterOf (dualLetter a)) = (T.σ (P.X.letterOf a))⁻¹)
    (hW : Cat.WordsListed r.program)
    (hcupW : ∀ (i p : ℕ), (r.exprs[i]? = some (ENode.cup p) ∨ ∃ a n, r.exprs[i]? = some (ENode.placeCup p a n)) →
      p < r.program.length)
    (hshape : ExprsTgtShape r.exprs) (hlin : r.ExprsLinear) :
    ∀ i o, WrapNodeAt Cat K r i o → 𝐈 i o := by
  have hs := Record.bandRows_sound Cat K r leg cands hcupW hshape HD.back HD.typed hlin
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
  | none => exact Record.BandLiftAt.of_ge Cat K r leg cands T (List.getElem?_eq_none_iff.mp he)
  | some E =>
    cases E with
    | cup p => exact Record.BandLiftAt.cup Cat K r leg cands T hw he
    | scalar s a => exact Record.BandLiftAt.scalar Cat K r leg cands T hw he ih
    | close a n p => exact Record.BandLiftAt.close Cat K r leg cands T hw he ih
    | rotate a k => exact Record.bandLift_rotate hσ hW HD.typed hlin hshape hw he ih
    | rotMap tR tL j k => exact Record.bandLift_rotMap hσ hW hw he ih
    | juxt a b => exact Record.bandLiftAt_juxt HD hnc hrot hS he hw (hs _ _) (hchild he .juxtL) (hchild he .juxtR)
    | mtensor a b => exact Record.bandLiftAt_mtensor HD hnc hrot hS he hw (hs _ _) (hchild he .mtensorL) (hchild he .mtensorR)
    | apply m a => exact Record.bandLiftAt_apply he hw (hchild he .applyR)
    | mcomp a b => exact Record.bandLiftAt_mcomp he hw (hchild he .mcompL) (hchild he .mcompR)
    | placeCup p a n => exact Record.bandLiftAt_placeCup hσ HD hnc hrot hS he hw (hs _ _) (hchild he .placeCup)
    | _ => exact Record.BandLiftAt.rowless Cat K r leg cands T he trivial

/-- The initial occurrence of the root has the trivial lift. -/
theorem Record.bandLift_root {Δ : Disc Letter (Section14Composite.Piece P)}
    (hi : 𝐈 r.rootNode 0)
    (hΔ : Record.discAt' Cat leg cands K r r.rootNode = some Δ) :
    BandRowLift Cat r.program T (𝐅) (Δ.term 𝐊) (Record.bandRows Cat K r leg cands r.rootNode 0).1 1 :=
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
local notation "𝐋'" x:max => plusRunList' X H.concrete 𝐬𝐜 x

set_option maxHeartbeats 5000000 in
/-- At an outcome of the concrete run every root row has its required lift. -/
theorem plusWrapLift_root {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root)) :
    BandRowLift 𝐂 r.program 𝐓𝐋𝐔 (bandTLift 𝐂 𝐊 r 𝐓𝐋𝐔)
      ((plusRunDisc' X H.concrete 𝐬𝐜 x).term (plusKinds 𝐂 r.program))
      (Record.bandRows 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 r.rootNode 0).1 1 := by
  obtain ⟨-, -, -, -, hinv, -, -, hroot, -, -⟩ := H.concrete.pieces.outcome_spec h
  have hΔ := plusRunDisc'_at_run X H h
  have hS := plusSeamWiresExist X r.program
  obtain ⟨Δ, hΔ₀, -⟩ := discAt'_exists hS hΔ
  obtain ⟨hH, -⟩ := p2_run_facts H h hΔ₀
  rw [← hroot] at hΔ
  refine Record.bandLift_root 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐓𝐋𝐔 ?_ hΔ
  exact Record.bandLiftAt_all 𝐂 𝐊 r (Record.discLeg 𝐂 𝐊 r) 𝐬𝐜 𝐓𝐋𝐔 hH.value hH.noColour
    (route_rotLaws X Cp.tagPeriod) hS (plusWord_hmate X (routeTyping X) (concExtra X))
    (plusCatalogue_wordsListed X (routeBlocks X) (routeBanks X) r.program)
    (c1_cupWords H h) (H.concrete.pieces.outcome_tgtShape h) hinv.exprLinear _ _ (c1_wrapNode_root H h)

set_option maxHeartbeats 5000000 in
/-- The station of an actual band entry is the right lift of its own cup letter. -/
theorem plusWrapLift_own {x : Input D} {r : Record} {root : ℕ}
    (h : (H.concrete.pieces.run x).outcome = some (r, root))
    {t : ℕ} (ht : t < (𝐋' x).length) {Yw : List Letter}
    {d : Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))}
    (hk : ((𝐋' x)[t]).1 = .wrap [] Yw (.ident Yw) d) (hne : Yw ≠ [])
    {Yn : ℕ} {o : List (ℕ × ℕ) × ℕ}
    (hkey : (plusRunEntry' X H.concrete 𝐬𝐜 x ((𝐋' x)[t])).1.2.2.2.2 = some (Yn, o)) :
    bandTLift 𝐂 𝐊 r 𝐓𝐋𝐔 (Record.occOf 𝐂 𝐊 r o).leaf (Record.occOf 𝐂 𝐊 r o).off ((𝐋' x)[t]).2.2.1 :=
  plusWrapLift_station X H h ht hk hne hkey (plusWrapLift_root X H h)


end SymPlGH.Paper.Section14Record
