module

public import SymPlGH.Paper.Section14PlusDiscFamilyBandLift
public import SymPlGH.Paper.Section14PlusDiscFamilyBandTop
public import SymPlGH.Paper.Section14PlusDiscFamilyBandDiag

/-! Reading the two ends of a letter in the actual compressed root (Lemma 14.36). -/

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

local notation "𝐰𝐄" => plusBandX X (routeTyping X) (concExtra X) Xs ed
local notation "𝐫𝐜" => plusRC X (routeTyping X) (concExtra X)
local notation "𝐝" => fun t => 𝐥𝐨 (dualLetter t)
local notation "𝐂" => concreteCat X
local notation "𝐊" => plusKinds (𝐂) r.program
local notation "𝔻" => Disc Letter (Section14Composite.Piece (plusDataKit X (routeBlocks X) (routeBanks X)))
local notation "𝐈" => compressedBase c p 0 + 1 + 2*i
local notation "𝐑" => Xs.length + vd.length + (Xs.length - 1 - i)
local notation "𝐖𝐜" => flatten (𝐂) r.program ((Disc.wrap [] Xs (.ident Xs) da).term (𝐊))
local notation "𝐋" => leftLift (𝐓𝐋𝐔).σ ((Xs.drop i).map (𝐥𝐨))
  (leftLift (𝐓𝐋𝐔).σ (vd ++ bandRightW (𝐝) Xs) ρ)
local notation "𝐠" => Expr.top ed (bandInner (fa := 𝐥𝐨) (fb := 𝐝) (𝐫𝐜) Xs ed (lab z))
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

/-- The two endpoint paths for the i-th letter, inside the actual wrap. -/
theorem plusBand_wireEnds (z : 𝒵)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs : Word} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    {i : ℕ} {x : Letter} (hx : Xs[i]? = some x)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr) :
    (∃ w, (𝐌) (𝐈, 0) w (moveAtEquiv (R := 𝐃) (𝐠) (𝐀𝐱)) ∧
      ∃ n, (𝐰𝐜)[n]? = some (fr.getD i 0) ∧ (w,n) ∈ 𝐓𝐬) ∧
    (∃ w, (𝐌) (𝐈, 0) w 1 ∧ ∃ n, (𝐰𝐜)[n]? = some (fr.getD (𝐑) 0) ∧ (w,n) ∈ 𝐓𝐬) := by
  let K := concreteCat X
  let R := r.program
  let I := fun ys => K.idPorts R (Section14Composite.leafPorts K R ys)
  let b := flatten K R (da.term (plusKinds K R))
  let G := CExpr.tensor (CExpr.identity (S := (𝐔).signature) (K.emptyAddr R,false))
    (K.cupPorts R (Section14Composite.leafPorts K R Xs))
  rw [Disc.term, dualStr_eq] at hp hfr
  change compressedSub c p = some (.comp G (.comp (.tensor (I Xs) (I (WordNode.dualWord Xs)))
    (.tensor (I Xs) (.tensor b (I (WordNode.dualWord Xs)))))) at hp
  have h := (WireBands.root (𝐓𝐋𝐔) (textLabelCode (𝐃)) (𝐀) (inPC (𝐓𝐋𝐔) (𝐗) ws)
    (outPC (𝐓𝐋𝐔) (𝐗) ws) (𝐗) ws (plusPasses ws) 1 c (List.ofFn (plusCodes ws hE z))).subAt hp
  obtain ⟨hρ, ht⟩ := plusBand_topCL X hp (bandIds_zero K R Xs) ha z
  rw [hρ] at h
  have hb := plusBand_topCL_typed X hp ha
  subst ws
  exact h.bandGate_lift (plusAct_unit X (routeTyping X) (concExtra X)) hl hb hfr ht hx


/-- Read the two ends and the two actual cup coordinates. The chain is
needed only at the first turn of this cup. -/
theorem plusBand_disc_ends (hone : PlusOneStart X ws c)
    {words : List GroupWordNode} {z : 𝒵} (hz : plusInv (le_refl _) (𝐗) ws hE words z)
    {r : Record} (hws : ws = (𝐂).plusProgram r.program)
    {p : List Step} {Xs : Word} {da : 𝔻}
    (hp : compressedSub c p = some (𝐖𝐜)) (hl : (𝐂).Listed Xs)
    {i : ℕ} {x : Letter} (hx : Xs[i]? = some x)
    {vd : List (Fin (𝐔).letters)} {ed : OExpr (𝐔).signature [] vd}
    {lab : 𝒵 → Expr.Labels (𝐃).Perms (𝐫𝐝) (𝐰𝐄)}
    {W : List (Fin (𝐔).letters)} {o : ℕ} {ρ : 𝐇}
    (ha : DiscAt (𝐓𝐋𝐔).σ (𝐰𝐄) lab 1 E (plusRootLab ws hE (plusHiddenName ws hE (plusDiscTurns ws hE))) p W o ρ)
    {fr : List ℕ} (hfr : FrontFeeds ws (𝐅) (𝐖𝐜) (compressedBase c p 0) fr)
    {ρ' : 𝐇} (hk : FrontKinds (𝐓𝐋𝐔) E 1 ρ'
      (bandLeftW (𝐥𝐨) Xs ++ (vd ++ bandRightW (𝐝) Xs)) fr)
    {m i₁ i₂ : ℕ} (hm : (𝐰𝐜)[m]? = some i₁) (hm' : (𝐰𝐜)[m+1]? = some i₂)
    (ht : ((𝐈,0),m) ∈ 𝐓𝐬) (ht' : ((𝐈,0),m+1) ∈ 𝐓𝐬)
    {l₁ l₂ : 𝐇}
    (hk₁ : (𝐓𝐋𝐔).kindAt 1 E i₁ = .reader ((𝐓𝐋𝐔).lo l₁ (𝐚)))
    (hk₂ : (𝐓𝐋𝐔).kindAt 1 E i₂ = .reader ((𝐓𝐋𝐔).lo l₂ (𝐛)))
    (hstart : (plusChainAt X (routeTyping X) (concExtra X) ws c m).isSome) :
    ((𝐃).readerAct (𝐠)⁻¹ (𝐀𝐱) (finCongr ((𝐡𝐫) (𝐋) (𝐚)).symm (𝐢))).val = (𝐣).val ∧
    (𝐧 i₁ (𝐚)).val = (𝐣).val ∧ (𝐧 i₂ (𝐛)).val = (𝐣).val ∧ (𝐣).val = (𝐡 i₁).val := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hstart
  obtain ⟨a, w, hav, hc, hw⟩ := plusChainAt_spec hs
  have he : w = (𝐈, 0) := plusCarrier_unique (hE := hE) hw ht
  subst w
  obtain ⟨hL, hR⟩ := plusBand_wireEnds X z hws hp hl hx ha hfr
  obtain ⟨⟨_,hk₃⟩, ⟨_,hk₄⟩⟩ := hk.band_ends hx
  exact plusBand_slots_of_wires X (hE := hE) hone hz x (𝐋) (𝐠)
    hm hm' ht ht' hav hc hL hR hk₁ hk₂ hk₃ hk₄

end SymPlGH.Paper.Section14Record
