module

public import SymPlGH.Paper.Section14PlusDiscTotalReach
public import SymPlGH.Paper.Section14PlusDiscTotalSim
public import SymPlGH.Paper.Section14PlusWrapAddress
public import SymPlGH.Paper.Section14PlusWrapItem
public import SymPlGH.Paper.Section14PlusTextDiscBridge
public import SymPlGH.Paper.Section14PlusSupportFold
public import SymPlGH.Paper.Section14DiscRoot

/-! Reachability of a turn in the interior of a compressed cup of the expanded text. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite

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
  {period' : ℕ} {Cp : FramedCyclicPresentation D period'} (S : Section14Concrete X Cp)

set_option quotPrecheck false
set_option hygiene false

local notation "𝐂" => concreteCat X
local notation "𝐊" => recordKit X Cp.tagPeriod
local notation "𝐓𝐋𝐔" => concTL X
local notation "𝐃" => plusTDatum X (routeTyping X) (concExtra X)
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
local notation "𝐰" => runWs X Cp r
local notation "𝐜𝐭" => runText X Cp r
local notation "𝐏𝐂" => PairChainOK (𝐓𝐋𝐔) (textLabelCode (𝐃)) (plusAct X (routeTyping X) (concExtra X))
  (inPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (outPC (𝐓𝐋𝐔) (𝐗) (𝐰)) (𝐗) (𝐰) (plusPasses (𝐰)) 1

/-- Every labelled occurrence has a chain from a variable for every list of codes. -/
theorem c1TurnReach_concrete {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (y : List (Fin (textLabelCount (𝐃))))
    {Y : ℕ} {xo : Occ} (hx : xo ∈ (Record.ribbonDiagram 𝐂 𝐊 r).path Y)
    {p : ℕ} (hp : p < ((𝐰).word Y).length) (hl : Record.labD 𝐂 𝐊 r Y p) :
    ∃ x₀ v Φ, (x₀, v) ∈ varLetters (𝐜𝐭) 0 0 ∧
      𝐏𝐂 (𝐜𝐭) y x₀ (blockLetter (𝐰) Y (Record.occOf 𝐂 𝐊 r xo) p) Φ := by
  obtain ⟨hD, hN, hA, hS, hB⟩ := lemma_14_47_concrete X S h y
  exact reach_of_lemma_14_47 (Cat := 𝐂) (K := 𝐊) (r := r) (TL := concTL X) (hτ := concHτ X)
    (code := textLabelCode (𝐃)) (y := y)
    (plusLifts_mate X (routeTyping X) (concExtra X))
    (fun l x => plusLifts_dual X (routeTyping X) (concExtra X) l x)
    (plusTDatum_sort_dual X (routeTyping X) (concExtra X)) hD hN hA hS hB Y xo hx p hp hl

/-- A non-colour letter of a compressed cup on a flattened node is labelled and reached.
This works at every position of the cup and in either orientation. -/
theorem c1TurnCup_lab_reach {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) {ℓ : ℕ × ℕ} {w : ℕ} {b : Bool} {a : Letter}
    (hcup : (ℓ.1, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0) (hw : w < (𝐂).n0 r.program)
    (ha : (portWordAt (𝐰) (w, b))[ℓ.2]? = some a) (hcol : 𝐂.isColour a = false) :
    Record.labRun 𝐂 𝐊 r ℓ ∧ ∀ y : List (Fin (textLabelCount (𝐃))),
      ∃ x₀ v Φ, (x₀, v) ∈ varLetters (𝐜𝐭) 0 0 ∧ 𝐏𝐂 (𝐜𝐭) y x₀ ℓ Φ := by
  obtain ⟨hcl, -, -, -, -, hplus, -, -, -, -, -⟩ := S.pieces.outcome_spec h
  have htr := plusCatalogue_transColour X (routeBlocks X) (routeBanks X)
  have hflat := flatTops_flatD (concreteCat X) (routeBlocks X).wl (fun _ => rfl) (fun _ => rfl) r.program
  have hj := (List.getElem?_eq_some_iff.mp ha).choose
  let j := if b then (portWordAt (𝐰) (w, b)).length - 1 - ℓ.2 else ℓ.2
  obtain ⟨hp, hle, hv⟩ := p36_wrapPort_letter (𝐰) (q := (w,b)) rfl ℓ.1 ℓ.2 hj
  have hL : 0 < Record.flen 𝐂 𝐊 r w := Nat.lt_of_le_of_lt (Nat.zero_le _) hp
  obtain ⟨-, hxp, hocc⟩ := bend_own_mem_path_closed htr hplus.covered hcl hplus.runs hflat
    (Or.inl rfl) hcup hw hL
  have hd : Record.labD 𝐂 𝐊 r w j := by
    intro a' ha'
    change ((𝐰).word w)[j]? = some a' at ha'
    change (portWordAt (𝐰) (w,b))[ℓ.2]? = (((𝐰).word w)[j]?).map (fun z => (z.1, if b then !z.2 else z.2)) at hv
    rw [ha, ha', Option.map_some, Option.some.injEq] at hv
    exact (isColour_fst (Cat := 𝐂) (a := a') (b := a) (by rw [hv])).trans hcol
  have heq : blockLetter (𝐰) w (Record.occOf 𝐂 𝐊 r ([], encB ⟨ℓ.1,0,0,b⟩)) j = ℓ := by
    exact (congrArg (fun B => blockLetter (𝐰) w B j) hocc).trans hle
  have hl := labRun_block hxp hp hd
  refine ⟨?_, fun y => ?_⟩
  · rw [← heq]
    exact hl
  · rw [← heq]
    exact c1TurnReach_concrete X S h y hxp hp hd

/-- The reachability input for a letter witness on an arbitrary domain of the closed text. -/
theorem c1TurnCup_reach {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r)
    (Z : plusTextTupleOf t.hE → Prop) (ℓ : ℕ × ℕ)
    (ht : ∃ w b a, (ℓ.1, CExpr.cup (w, b)) ∈ leavesFrom (𝐜𝐭) 0 ∧ w < (𝐂).n0 r.program ∧
      (portWordAt (𝐰) (w, b))[ℓ.2]? = some a ∧ 𝐂.isColour a = false) :
    ∀ zT : plusTextTupleOf t.hE, Z zT →
      ∃ x₀ v Φ, (x₀, v) ∈ varLetters (𝐜𝐭) 0 0 ∧ 𝐏𝐂 (𝐜𝐭) (List.ofFn (plusCodes (𝐰) t.hE zT)) x₀ ℓ Φ := by
  obtain ⟨w, b, a, hcup, hw, ha, hcol⟩ := ht
  exact fun zT _ => (c1TurnCup_lab_reach X S h (ℓ := ℓ) hcup hw ha hcol).2 _


end SymPlGH.Paper.Section14Record
