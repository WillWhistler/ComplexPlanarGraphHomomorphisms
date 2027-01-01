module
public import SymPlGH.Paper.Section14PlusKeyGateWire
public import SymPlGH.Paper.Section14PlusDiscFamilyBandWire
public import SymPlGH.Paper.Section14PlusDiscFamilyRotLift
public import SymPlGH.Paper.Section14PlusWrapCrossBandKeyOn

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option quotPrecheck false
set_option hygiene false

/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))

local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) ws) c
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X))
  (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K))
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐔" => plusRD X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => ws
local notation "𝐜𝐭" => c
local notation "𝐓𝐬" => turnLetters (𝐗) (𝐰) (𝐜𝐮) plusTabTurns (𝐜𝐭) 0 0

open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

local notation "𝐇" => Equiv.Perm (ClassVariant D DL DR C)
local notation "𝐥𝐨" => plusLo X (routeTyping X) (concExtra X)
local notation "𝐫𝐝" => fun a => (𝐔).readerCount a
local notation "𝐡𝐫" => fun l a => plusTD_readerCount_lifted X (routeTyping X) (concExtra X)
  (rangeSection (routeLetters X).K) (starRingEnd (routeLetters X).K.K) (routePerm X) l a
local notation "𝐀" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐡" => plusHiddenName ws hE (plusDiscTurns ws hE) z
local notation "𝐧" => plusPresNum (𝐰) hE (plusHiddenName ws hE (plusDiscTurns ws hE)) z

local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (𝐗) ws hE) j) → Fin (𝐃).slotWidth

variable {ws : WordProgram} {c : CExpr (𝐔).signature} {E : Expr (𝐔).signature [] []}
  {ps : List ℕ} {hE : CExpr.expandVars (𝐗) ws c = some (⟨[], [], E⟩, ps)}

set_option maxHeartbeats 5000000

local notation "𝐰𝐄" => wrapYE eP cupE (idsE (bandLeftW (𝐥𝐨) Xs)) (idsE (bandRightW (fun x => 𝐥𝐨 (dualLetter x)) Xs)) chiE ed h₁
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐈" => compressedBase c p 0 + leafCount ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)) + 2*i
local notation "𝐑" => Xs.length + vd.length + (Xs.length - 1 - i)
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap port Xs chi da).term (𝐊))
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ ((Xs.drop i).map (𝐥𝐨))
  (leftLift (𝐓𝐋𝐔).σ (vd ++ bandRightW (𝐝) Xs) ρ)
local notation "𝐠" => Expr.top ed (wrapYInner (lab z))
local notation "𝐚" => plusLo X (routeTyping X) (concExtra X) x
local notation "𝐛" => plusLo X (routeTyping X) (concExtra X) (dualLetter x)
local notation "𝐀𝐱" => (𝐓𝐋𝐔).lo (𝐋) (𝐚)
local notation "𝐅" => FeedsTurn (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c
  (List.ofFn (plusCodes ws hE z)) (fun w j => ∃ n, (𝐰𝐜)[n]? = some j ∧ (w, n) ∈ 𝐓𝐬)

local notation "𝐌" => WireMove (R₀ := 𝐔) (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀)
  (inPC (𝐓𝐋𝐔) (𝐗) ws) (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))
local notation "𝐢" => (𝐧) (fr.getD i 0) (𝐚)
local notation "𝐣" => (𝐧) (fr.getD (𝐑) 0) (𝐛)

local notation "𝐏" => plusDataKit X (routeBlocks X) (routeBanks X)
local notation "𝐢𝐧" => inPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐨𝐮𝐭" => outPC (𝐓𝐋𝐔) (𝐗) ws
local notation "𝐓𝐩" => topCL (textLabelCode (𝐃)) (𝐀) (𝐢𝐧) (𝐨𝐮𝐭)
local notation "𝐲" => List.ofFn (plusCodes ws hE z)

private theorem gate_topCL
    {p : List Step} {g₁ g₂ i₁ i₂ b : CExpr (𝐔).signature} {Xs : Word}
    {wP wP' Cw up vd : List (Fin (𝐔).letters)}
    {eP : Expr (𝐔).signature wP wP'} {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) Xs) (bandLeftW (𝐥𝐨) Xs ++ up)}
    {ed : Expr (𝐔).signature up vd}
    {h₁ : (wP' ++ bandLeftW (𝐥𝐨) Xs) ++ bandRightW (𝐝) Xs = wP' ++ Cw}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    {hid : 𝒵 → ℕ → Fin (textLabelCount (𝐃))}
    (hp : compressedSub c p = some (.comp g₁ (.comp g₂ (.tensor i₁ (.tensor b i₂)))))
    (hzero : nVars i₁ = 0)
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE hid) p W o ρ) (z : 𝒵) :
    wireLift (𝐨𝐮𝐭) c p 1 = ρ ∧ CExpr.Typed (𝐗) ws b up vd ∧
    (𝐓𝐩) b (((𝐲).drop (wireBaseV c p 0 + nVars g₁ + nVars g₂)).take (nVars b))
        (permLift ((𝐨𝐮𝐭) i₂) ρ) = Expr.top ed (wrapYInner (lab z)) := by
  have hs : compressedSub c (p ++ wrapSteps) = some b := by
    refine (compressedSub_append (P := 𝐏) wrapSteps hp).trans ?_
    simp only [wrapSteps, compressedSub]
    cases b <;> rfl
  have hρ := (plusRootLab_topCL hp ha z).1
  have hi := (wrapYInnerAt (R := 𝐃) (𝐓𝐋𝐔).σ eP cupE _ _ chiE ed h₁ lab ρ).trans ha
  obtain ⟨ps', h'⟩ := compressedSub_expandVars_discAt hE hs hi
  obtain ⟨hl, ht⟩ := plusRootLab_topCL hs hi z
  rw [wireLift_append _ _ hp, hρ] at hl
  rw [wireBaseV_append _ hp] at ht
  simp only [wireLift, wrapSteps] at hl
  rw [← hl] at ht
  refine ⟨hρ, ⟨ed,ps',h'⟩, ?_⟩
  simpa only [wireBaseV, wrapSteps, hzero, Nat.add_zero] using ht

theorem plusCross_gate_wireEnds (z : 𝒵)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs port : Word} {chi : Term Letter (Section14Composite.Piece (𝐏))} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    (hs : PlusCrossChiShape (𝐂) r.program port chi Xs) (hq : GateChiBound (𝐂) r.program chi)
    {wP wP' Cw up vd : List (Fin (𝐔).letters)}
    {eP : Expr (𝐔).signature wP wP'} {cupE : Expr (𝐔).signature [] Cw}
    {chiE : Expr (𝐔).signature (wP' ++ bandLeftW (𝐥𝐨) Xs) (bandLeftW (𝐥𝐨) Xs ++ up)}
    {ed : Expr (𝐔).signature up vd}
    {h₁ : (wP' ++ bandLeftW (𝐥𝐨) Xs) ++ bandRightW (𝐝) Xs = wP' ++ Cw}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    (hχ : ∃ pχ, CExpr.expandVars (𝐗) ws (flatten (𝐂) r.program chi) = some (⟨_,_,chiE⟩,pχ))
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr)
    {i : ℕ} {x : Letter} (hx : Xs[i]? = some x) :
    (∃ w, (𝐌) (𝐈, 0) w (moveAtEquiv (R := 𝐃) (𝐠) (𝐀𝐱)) ∧
      ∃ n, (𝐰𝐜)[n]? = some (fr.getD i 0) ∧ (w,n) ∈ 𝐓𝐬) ∧
    (∃ w, (𝐌) (𝐈, 0) w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some (fr.getD (𝐑) 0) ∧ (w,n) ∈ 𝐓𝐬) := by
  let K := concreteCat X
  let R := r.program
  let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
  let G := CExpr.tensor (I port) (K.cupPorts R (Section14Composite.leafPorts K R Xs))
  let b := flatten K R (da.term (plusKinds K R))
  change compressedSub c p = some (.comp G (.comp (.tensor (flatten K R chi) (I (dualStr (plusKinds K R) Xs)))
    (.tensor (I Xs) (.tensor b (I (dualStr (plusKinds K R) Xs)))))) at hp
  change FrontFeeds ws _ (.comp G (.comp (.tensor (flatten K R chi) (I (dualStr (plusKinds K R) Xs)))
    (.tensor (I Xs) (.tensor b (I (dualStr (plusKinds K R) Xs)))))) _ fr at hfr
  rw [dualStr_eq] at hp hfr
  obtain ⟨hρ,hb,ht⟩ := gate_topCL X hp (bandIds_zero K R Xs) ha z
  obtain ⟨i',hpos⟩ := (show PosAtL (𝐨𝐮𝐭) 1 c c 0 0 0 1 from .refl).rot_subAt hp
  rw [hρ] at hpos
  subst ws
  obtain ⟨pχ,hxχ⟩ := hχ
  exact crossGate_wire_lift (plusAct_unit X (routeTyping X) (concExtra X))
    (plusCatalogue_wordsListed X _ _ r.program) hs hq hl hpos hb (wP' := wP') ⟨chiE,pχ,hxχ⟩ hfr ht hx

end SymPlGH.Paper.Section14Record
