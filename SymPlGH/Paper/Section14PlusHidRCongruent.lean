module

public import SymPlGH.Paper.Section14PlusHidReindex
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapDiscDiag
public import SymPlGH.Paper.Section14PlusNameAtoms
public import SymPlGH.Paper.Section14PlusDiscFamilyRootAtom
public import SymPlGH.Paper.Section14PlusFoldLabelMaps

/-!
# The names of the pair keys are label congruences of `φ` (Lemma 14.36, Lemmas 14.54 (ML3) and 14.55 (b))

At the closed text of an outcome, the name from the search at every turn index is a label congruence of `φ` on `Inv`
(`plusHidR_congruent`): without a carrier, or without a start of the run through it, it is a fixed code; otherwise,
on `Inv`, it is the turn of the chains at the index (`plusHidR_eq_of_outcome`), that is the name of the run at a turn
coordinate (`plusDiscTurns_getD_eq`), a reader off the variables of the text (the turn coordinates are reader slots,
`kinds_nodeReadLetters`, disjoint from the variables), whose name is a label congruence (`plusHid_congruent`), or the
code of `1` past the turn coordinates. So every extended name `hidR` at the names from the search is a label
congruence of `φ` on `Inv` (`hidR_plusHidR_congruent`), whatever the keys with names: the field `hH` of Lemma 14.36 at
the table of `D⁺` (`plusFold_hH_hidR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs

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

/-- The typed datum of the expansion. -/
local notation "𝐓𝐃" => plusTDatum X (routeTyping X) (concExtra X)
/-- The slot width of the expansion. -/
local notation "𝐬𝐰" => (plusTDatum X (routeTyping X) (concExtra X)).slotWidth
/-- The fixed slots of the expansion. -/
local notation "𝐒𝐥" => ((𝐓𝐃).sortFrame (le_refl _) Finset.univ).Slot
/-- The expansion. -/
local notation "𝐗" => plusX X (routeTyping X) (concExtra X)
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X (routeTyping X) (concExtra X)) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X (routeTyping X) (concExtra X))
/-- `Inv` at the closed text of the expansion of a record. -/
local notation "𝐈𝐧𝐯" r:max t:max => plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r)
  (PlusClosedText.hE t) words
/-- The turn coordinates of the closed text of the expansion of a record. -/
local notation "𝐰𝐜" r:max => wordCoords (runWs X Cp r) (plusX X (routeTyping X) (concExtra X))
  (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) (runText X Cp r)

variable (words : List GroupWordNode) {op : Fin 𝐬𝐰 → Fin 𝐬𝐰 → Fin 𝐬𝐰 → Fin 𝐬𝐰}
  (hmal : IsMalTsev op) (hop : PlusFamilyOp X (routeTyping X) (concExtra X) (le_refl _) op)

/-- **A label equal on the support to a label congruence is a label congruence**, the support being preserved. -/
theorem labelCongruence_of_eqOn {n : ℕ} {α Q : Type*} {o : α → α → α → α} {P : (Fin n → α) → Prop}
    {f g : (Fin n → α) → Q} (hP : PreservesRelation o P) (hfg : ∀ z, P z → f z = g z)
    (hg : LabelCongruence o P g) : LabelCongruence o P f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  rw [hfg (tupleTernaryOperation o a b c) (hP _ _ _ ha hb hc),
    hfg (tupleTernaryOperation o a' b' c') (hP _ _ _ ha' hb' hc')]
  rw [hfg a ha, hfg a' ha'] at e₁
  rw [hfg b hb, hfg b' hb'] at e₂
  rw [hfg c hc, hfg c' hc'] at e₃
  exact hg a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃

/-- **A label constant on the support is a label congruence.** -/
theorem labelCongruence_of_const {n : ℕ} {α Q : Type*} {o : α → α → α → α} {P : (Fin n → α) → Prop}
    {f : (Fin n → α) → Q} (q₀ : Q) (hf : ∀ z, P z → f z = q₀) (hP : PreservesRelation o P) :
    LabelCongruence o P f := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' _ _ _
  rw [hf (tupleTernaryOperation o a b c) (hP _ _ _ ha hb hc),
    hf (tupleTernaryOperation o a' b' c') (hP _ _ _ ha' hb' hc')]

include hmal hop in
set_option maxHeartbeats 4000000 in
/-- **The turn of the chains at every turn index is a label congruence of `φ` on `Inv`** (Lemma 14.54 (ML3)): at a
turn coordinate it is the name of the run at a reader off the variables of the text, past the turn coordinates the
code of `1`. -/
theorem plusHidM_congruent (r : Record) (t : PlusClosedText X Cp r) (m : ℕ) :
    LabelCongruence op (𝐈𝐧𝐯 r t) (fun z => plusHidM X r t z m) := by
  have hP := plusInv_preserved (le_refl _) (𝐗) (runWs X Cp r) t.hE hmal hop words
  by_cases hm : m < (𝐰𝐜 r).length
  · -- the turn coordinate of the index is a reader off the variables
    have hwp : ∀ J : CExpr (plusRD X (routeTyping X) (concExtra X)).signature, IsWordNode J →
        ∀ {E' : Σ u v, OExpr (plusRD X (routeTyping X) (concExtra X)).signature u v} {ps' : List ℕ},
          CExpr.expandVars (𝐗) (runWs X Cp r) J = some (E', ps') →
            plusWp X (routeTyping X) (concExtra X) (runWs X Cp r) J = readSlots E'.2.2 :=
      fun J hJ _ _ h => plusWp_eq_readSlots X (routeTyping X) (concExtra X) (runWs X Cp r) J hJ h
    have hkinds := kinds_nodeReadLetters (𝐓𝐋𝐔) (𝐗) (runWs X Cp r)
      (plusWp X (routeTyping X) (concExtra X) (runWs X Cp r)) hwp (runText X Cp r) 1 t.hE
    have hlenK := hkinds.length_eq
    have hk : (𝐓𝐋𝐔).kindAt 1 t.E (𝐰𝐜 r)[m] = .reader (_ : Fin (𝐓𝐃).letters) :=
      (List.forall₂_iff_get.mp hkinds).2 m hm (hlenK ▸ hm)
    have hltE : (𝐰𝐜 r)[m] < Expr.arity t.E :=
      readSlots_lt _ _ (plusWordCoords_sub_readSlots X _ _ _ _ t.hE _ (List.getElem_mem hm))
    have hn : (𝐰𝐜 r)[m] ∉ t.ps := wrapDisc_off_vars X (hE := t.hE) (List.getElem_mem hm)
    have e : ∀ z, plusHidM X r t z m = plusRouteHid X r t z (𝐰𝐜 r)[m] := fun z =>
      plusDiscTurns_getD_eq (hE := t.hE) z hm
    intro a b c a' b' c' ha hb hc ha' hb' hc'
    obtain ⟨_, pos, _, _⟩ := ha.1
    simp only [e]
    exact plusHid_congruent hmal hop _ (plusRouteHid_named X r t pos) ⟨hltE, hn, _, hk⟩
      a b c a' b' c' ha hb hc ha' hb' hc'
  · -- past the turn coordinates the turn is the code of `1`
    refine labelCongruence_of_const (textLabelCode (𝐓𝐃) 1) (fun z _ => ?_) hP
    unfold plusHidM
    rw [List.getElem?_eq_none]
    · rfl
    · rw [length_plusDiscTurns]
      split_ifs
      · exact Nat.le_of_not_gt hm
      · exact Nat.zero_le _

include hmal hop in
set_option maxHeartbeats 4000000 in
/-- **The name from the search at every turn index is a label congruence of `φ` on `Inv`**, at the closed text of an
outcome (Lemmas 14.54 (ML3) and 14.55 (b)). -/
theorem plusHidR_congruent (x₀ : 𝐒𝐥) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r) (m : ℕ) :
    LabelCongruence op (𝐈𝐧𝐯 r t) (fun z => plusHidR X x₀ r t z m) := by
  have hP := plusInv_preserved (le_refl _) (𝐗) (runWs X Cp r) t.hE hmal hop words
  cases hc : plusHidCarR X Cp r m with
  | none =>
      refine labelCongruence_of_const (textLabelCode (𝐓𝐃) 1) (fun z _ => ?_) hP
      unfold plusHidR plusHidValR
      rw [hc]
  | some x₁ =>
      cases hw : plusHidSW X Cp r x₁ with
      | none =>
          refine labelCongruence_of_const (⟨0, Fin.pos (textLabelCode (𝐓𝐃) 1)⟩ : Fin _) (fun z _ => ?_) hP
          unfold plusHidR plusHidValR
          rw [hc]
          simp only
          rw [hw]
      | some w =>
          have hok : PlusHidTurnOK X Cp r m := ⟨x₁, hc, by rw [hw]; rfl⟩
          exact labelCongruence_of_eqOn hP (fun z hz => plusHidR_eq_of_outcome X S x₀ h t words hz hok)
            (plusHidM_congruent X words hmal hop r t m)

include hmal hop in
set_option maxHeartbeats 4000000 in
/-- **Every extended name at the names from the search is a label congruence of `φ` on `Inv`**, at the closed text of
an outcome: at `2 m` the name at the turn index `m` (`plusHidR_congruent`), at `2 j + 1` the code of the variable `j`
(`plusRootAtom_congruent`). -/
theorem hidR_plusHidR_congruent (x₀ : 𝐒𝐥) {x : Input D} {r : Record} {root : ℕ}
    (h : (S.pieces.run x).outcome = some (r, root)) (t : PlusClosedText X Cp r) (i : ℕ) :
    LabelCongruence op (𝐈𝐧𝐯 r t) (fun z => hidR X (plusHidR X x₀) r t z i) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' i
  · simp only [hidR_turn]
    exact plusHidR_congruent X S words hmal hop x₀ h t k
  · simp only [hidR_var]
    exact plusRootAtom_congruent X r t words hmal hop k

include hmal hop in
set_option maxHeartbeats 4000000 in
/-- **The field `hH` of Lemma 14.36 at the table of `D⁺`**: at the closed text of every input, the extended name from
the search at every name of every key with names is a label congruence of `φ` on `Inv`. -/
theorem plusFold_hH_hidR (x₀ : 𝐒𝐥) (nk : Input D → List (PlusPairKey X)) :
    ∀ x r t, plusFoldText X S x = some ⟨r, t⟩ → ∀ i, ∀ j ∈ ((nk x).getD i ([], [])).2,
      LabelCongruence op (plusInv (le_refl _) (plusX X (routeTyping X) (concExtra X)) (runWs X Cp r) t.hE words)
        (fun z => hidR X (plusHidR X x₀) r t z j) := by
  intro x r t ho _ j _
  obtain ⟨root, h⟩ := plusFoldText_outcome X S ho
  exact hidR_plusHidR_congruent X S words hmal hop x₀ h t j

end SymPlGH.Paper.Section14Record
