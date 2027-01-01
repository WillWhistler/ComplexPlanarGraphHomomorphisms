module
public import SymPlGH.Paper.Section14PlusKeyGateEnds
public import SymPlGH.Paper.Section14PlusBendCupNames
public import SymPlGH.Paper.Section14PlusWrapSlotsRouteDom
public import SymPlGH.Paper.Section14PlusDiscFamilyBandFront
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

private theorem gate_sub_nil {n : ℕ} {S : CouponSignature n} (c : CExpr S) :
    compressedSub c [] = some c := by cases c <;> rfl

private theorem gate_base_nil {n : ℕ} {S : CouponSignature n} (c : CExpr S) (o : ℕ) :
    compressedBase c [] o = o := by cases c <;> rfl

private theorem gate_reader_inverse {F : PlanarCounting.Statement.ExactFieldPresentation} {B : RecordDatum F}
    (g : B.Perms) (a : Fin B.letters) (i : Fin (B.readerCount a)) (j : ℕ)
    (h : i.val = moveAtEquiv g a j) : (B.readerAct g⁻¹ a i).val = j := by
  have he : (moveAtEquiv g a).symm i.val = j := (Equiv.symm_apply_eq _).mpr h
  change B.moveAt g⁻¹ a i.val = j at he
  rw [RecordDatum.moveAt, dite_eq_left i.isLt] at he
  exact he

include hE in
private theorem gate_turn_coord {x : ℕ × ℕ} {m : ℕ} (h : (x, m) ∈ 𝐓𝐬) : ∃ i, (𝐰𝐜)[m]? = some i := by
  obtain ⟨hT, hl⟩ := turnLetters_carriers (X := X) (R := routeTyping X) (ex := concExtra X) (ws := ws) c 0 0 hE
  rw [hT, List.mem_iff_getElem] at h
  obtain ⟨k, hk, he⟩ := h
  simp only [List.getElem_mapIdx, Prod.mk.injEq, Nat.zero_add] at he
  rw [List.length_mapIdx] at hk
  obtain ⟨-, rfl⟩ := he
  have : k < (𝐰𝐜).length := by
    rw [hl] at hk
    exact hk
  exact ⟨_, List.getElem?_eq_getElem this⟩

/-- Each letter at the front of a crossing is transported from the same cup as its opposite
letter. The actual route codes therefore give the diagonal at the lift of the left letter. -/
theorem plusCross_gate_diag_rd (hone : PlusOneStart X ws c) {z : 𝒵}
    (hz : PlusRouteDomAt ws hE z)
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
    (hk : FrontKinds (𝐓𝐋𝐔) E 1 ρ (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (𝐝) Xs)) fr)
    (hlink : PlusTurnsLinkedOn X r ws c)
    (hold : ∀ a ∈ Xs, a.1 ∈ (𝐂).oldNames)
    {i : ℕ} {x : Letter} (hx : Xs[i]? = some x) :
    ((𝐃).readerAct (𝐠)⁻¹ (𝐀𝐱) (finCongr ((𝐡𝐫) (𝐋) (𝐚)).symm (𝐢))).val = (𝐣).val := by
  obtain ⟨⟨_,hL,n,hn,hv⟩,⟨_,hR,n',hn',hv'⟩⟩ := plusCross_gate_wireEnds X (hE := hE) z hws hp hl hs hq ha hχ hfr hx
  obtain ⟨⟨_,hk₃⟩,⟨_,hk₄⟩⟩ := hk.band_ends hx
  have hu : ∃ (m : ℕ) (a : ℕ × ℕ) (v : ℕ) (s : List (FlowStep × Bool)),
      ((𝐈, 0), m) ∈ 𝐓𝐬 ∧ (a, v) ∈ varLetters c 0 0 ∧
      LetterChainOK ws (plusPasses ws) c a s (𝐈, 0) := by
    subst ws
    let K := concreteCat X
    let R := r.program
    let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
    let G := CExpr.tensor (I port) (K.cupPorts R (Section14Composite.leafPorts K R Xs))
    let b := flatten K R (da.term (plusKinds K R))
    change compressedSub c p = some (.comp G (.comp (.tensor (flatten K R chi) (I (dualStr (plusKinds K R) Xs)))
      (.tensor (I Xs) (.tensor b (I (dualStr (plusKinds K R) Xs)))))) at hp
    let cpath := [Step.compL, Step.tens_r]
    have hcs : compressedSub c (p ++ cpath) = some ((𝐂).cupPorts r.program (Section14Composite.leafPorts (𝐂) r.program Xs)) := by
      rw [compressedSub_append_bind, hp]
      simp only [Option.bind_some, cpath, G, compressedSub]
      exact gate_sub_nil _
    have hbase : compressedBase c (p ++ cpath) 0 = compressedBase c p 0 + leafCount ((𝐂).idPorts r.program (Section14Composite.leafPorts (𝐂) r.program port)) := by
      rw [compressedBase_append_at cpath hp]
      simp only [cpath, G, compressedBase, I, K, R]
      exact gate_base_nil _ _
    have hi := (List.getElem?_eq_some_iff.mp hx).1
    have hne : Xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    have u1 := compressedSub_turnLetter hcs
      (fun tb o => (plusCupPorts_turnLetters X r.program Xs hne hl i hi tb o).1) 0 0
    simp only [Nat.zero_add] at u1
    have hnc := plusCupPorts_not_colourTurnC X hl hcs hi (hold _ (List.getElem_mem hi))
    let t : ClosedTextOn X ((𝐂).plusProgram r.program) c := ⟨E,ps,hE⟩
    obtain ⟨a,v,s,hv0,hs0⟩ := plusTurn_chain_of_linked X t hlink u1 hnc
    rw [← hbase]
    exact ⟨_,a,v,s,u1,hv0,hs0⟩
  obtain ⟨m,a,k,s,u1,hv0,hs0⟩ := hu
  obtain ⟨j,hm⟩ := gate_turn_coord X (hE := hE) u1
  have hi' : (𝐢).val = moveAtEquiv (R := 𝐃) (𝐠) (𝐀𝐱) (𝐡 j).val :=
    (plusPresNum_hidden_rd X (hE := hE) hz hn hk₃).trans (wrapDisc_wire X (hE := hE) hone z hv0 hs0 hm hn u1 hv hL)
  have hj' : (𝐣).val = (𝐡 j).val :=
    (plusPresNum_hidden_rd X (hE := hE) hz hn' hk₄).trans (wrapDisc_wire X (hE := hE) hone z hv0 hs0 hm hn' u1 hv' hR)
  exact (gate_reader_inverse (B := 𝐃) (𝐠) (𝐀𝐱) (finCongr ((𝐡𝐫) (𝐋) (𝐚)).symm (𝐢)) _ hi').trans hj'.symm

end SymPlGH.Paper.Section14Record
