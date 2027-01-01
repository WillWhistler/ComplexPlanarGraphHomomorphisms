module

public import SymPlGH.Paper.Section14PlusHidValue
public import SymPlGH.Paper.Section14PlusGateChains

/-!
# The name at a turn, computed along any chain (Lemma 14.36)

A chain of letters ending at a turn computes the same name as the chain chosen by the search (`plusHiddenName_reach`);
between two turns with different carriers the connecting chain carries the first name to the second, and a chain with
no moves identifies their numbers (`plusHiddenName_move`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper.WalkTransport
open SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.MovingNames
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)
open SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute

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
/-- The genuine cups of the letters. -/
local notation "𝐜𝐮" => letterCupOf (R := plusRD X (routeTyping X) (concExtra X)) (plusLo X (routeTyping X) (concExtra X))
  ((plusCore X (routeTyping X) (concExtra X)).lo_dual_datum (f := rangeSection (routeLetters X).K) (conj := starRingEnd (routeLetters X).K.K))
/-- The number of the labels of the text. -/
local notation "𝐝" => textLabelCount (plusTDatum X (routeTyping X) (concExtra X))
/-- The code of the labels of the text. -/
local notation "𝐜𝐨𝐝𝐞" => textLabelCode (plusTDatum X (routeTyping X) (concExtra X))
/-- The tuples of positions of the text. -/
local notation "𝒵" => Fin (∑ j, (𝐓𝐋𝐔).textWidth (plusTD_laws X (routeTyping X) (concExtra X)) (le_refl _) E
  (CExpr.selectOf (plusX X (routeTyping X) (concExtra X)) ws hE) j) → Fin (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The turn coordinates of the expansion. -/
local notation "𝐰𝐜" => wordCoords ws (plusX X (routeTyping X) (concExtra X)) (plusWp X (routeTyping X) (concExtra X) ws) c
/-- The move along a chain of letters of the text at a text tuple. -/
local notation "𝐂𝐓" => chainTransport (𝐓𝐋𝐔) (𝐜𝐨𝐝𝐞) (plusAct X (routeTyping X) (concExtra X)) (inPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws)
  (outPC (𝐓𝐋𝐔) (plusX X (routeTyping X) (concExtra X)) ws) (plusX X (routeTyping X) (concExtra X)) ws 1 c
/-- The darts of the chains of letters of the text. -/
local notation "𝐨𝐤" => chainDartOK (fun _ => true) (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) (plusPasses ws) plusTabTurns c
/-- The letters carrying the turn coordinates. -/
local notation "𝐓𝐋" => turnLetters (plusX X (routeTyping X) (concExtra X)) ws (𝐜𝐮) plusTabTurns c 0 0

variable {X}
variable {ws : WordProgram} {c : CExpr (plusRD X (routeTyping X) (concExtra X)).signature}
  {E : Expr (plusRD X (routeTyping X) (concExtra X)).signature [] []} {ps : List ℕ}
  {hE : CExpr.expandVars (plusX X (routeTyping X) (concExtra X)) ws c = some (⟨[], [], E⟩, ps)}

local notation "𝐏𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐚𝐜" => plusAct X (routeTyping X) (concExtra X)
local notation "𝐲" => List.ofFn (plusCodes ws hE z)
local notation "𝐍" => plusHiddenName ws hE (plusDiscTurns ws hE)

private theorem slotVal_lt_text {d : ℕ} (hd : 0 < d) (l : List (Fin d)) (v : ℕ) : slotVal l v < d := by
  unfold slotVal
  cases l[v]? with
  | none => exact hd
  | some w => exact w.isLt

set_option maxHeartbeats 2500000 in
/-- A chain ending at a turn computes the same name as the chain chosen by the search. -/
theorem plusHiddenName_reach (hpass : TablesPassC (𝐓𝐋𝐔) (𝐏𝐗) ws c)
    (hone : PlusOneStart X ws c) (z : 𝒵)
    {m : ℕ} (hm : m < (𝐰𝐜).length) {u v : ℕ × ℕ} {k : ℕ} {s : List (FlowStep × Bool)}
    (hu : (u, k) ∈ varLetters c 0 0) (hs : LetterChainOK ws (plusPasses ws) c u s v)
    (ht : (v, m) ∈ 𝐓𝐋) :
    (𝐍 z (𝐰𝐜)[m]).val = 𝐂𝐓 (𝐲) s (slotVal (𝐲) k) := by
  have hd : 0 < 𝐝 := Nat.zero_lt_of_lt (𝐜𝐨𝐝𝐞 1).isLt
  have hnd : (𝐰𝐜).Nodup := nodup_wordCoords (𝐏𝐗) ws (turnCoords_lt (fun _ => rfl))
    (fun g _ => turnCoords_nodup (𝐏𝐗) _ ws g) c hE
  cases hp : plusChainAt X (routeTyping X) (concExtra X) ws c m with
  | none => exact (plusChainAt_none hp hu hs ht).elim
  | some p =>
    obtain ⟨u', v', hu', hs', ht'⟩ := plusChainAt_spec hp
    have ev : v' = v := plusCarrier_unique (hE := hE) ht' ht
    subst v'
    have eu : u = u' := hone.1 u u' v v k p.1 m s p.2 hu hu' hs hs' ht ht
    subst u'
    have ek : k = p.1 := varLetters_unique c 0 0 hu hu'
    obtain ⟨e, s₀, he, hend⟩ := hone.2 u k hu
    have et := chainTransport_eq_of_end (T := 𝐓𝐋𝐔) (code := 𝐜𝐨𝐝𝐞) (act := 𝐚𝐜)
      (inProgram := inPC (𝐓𝐋𝐔) (𝐏𝐗) ws) (outP := outPC (𝐓𝐋𝐔) (𝐏𝐗) ws) (ρ := 1)
      (y := 𝐲) (plusTables_hcl hpass) hend he hs hs'
    rw [plusHiddenName_eq_chainAt hd hm (hnd.idxOf_getElem m hm) hm hp z, et, ek]
    exact Nat.mod_eq_of_lt (chainTransport_lt_of_le _ _ _ _ _ _ _ (readerCount_le_textLabelCount _)
      _ _ _ _ _ (slotVal_lt_text hd _ _))

/-- The two turns need not have the same carrier. The connecting chain transports
the first name to the second. A chain with no moves identifies their numbers. -/
theorem plusHiddenName_move (hpass : TablesPassC (𝐓𝐋𝐔) (𝐏𝐗) ws c)
    (hone : PlusOneStart X ws c) (z : 𝒵)
    {m n : ℕ} (hm : m < (𝐰𝐜).length) (hn : n < (𝐰𝐜).length)
    {u v w : ℕ × ℕ} {k : ℕ} {s p : List (FlowStep × Bool)}
    (hu : (u, k) ∈ varLetters c 0 0) (hs : LetterChainOK ws (plusPasses ws) c u s v)
    (hv : (v, m) ∈ 𝐓𝐋) (hw : (w, n) ∈ 𝐓𝐋)
    (hp : LetterChainOK ws (plusPasses ws) c v p w) :
    (𝐍 z (𝐰𝐜)[n]).val = 𝐂𝐓 (𝐲) p (𝐍 z (𝐰𝐜)[m]).val := by
  have h := letterChainOK_cat ws (plusPasses ws) c s p u v w hs hp
  rw [plusHiddenName_reach (hE := hE) hpass hone z hn hu h hw,
    plusHiddenName_reach (hE := hE) hpass hone z hm hu hs hv, chainTransport_cat, Equiv.Perm.mul_apply]

end SymPlGH.Paper.Section14Record
