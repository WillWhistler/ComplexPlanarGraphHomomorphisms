module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivCoreFactsKit
public import SymPlGH.Paper.Section14RecordPlusEntryBridgeMatch
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripHandle
public import SymPlGH.Paper.Section14RecordPlusEntryPrivIslandsCouponsIn
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootFacts
public import SymPlGH.Paper.Section14RecordOutcomeFacts
public import SymPlGH.Paper.Section14RecordPlusEntryAddedReadersRecord

/-!
# The closed expansion of the evaluation expression at the closed record of the run (Section 14.10; Lemma 14.43)

An expansion over one expansion of the datum gives one over another with the same letters, every cup and cap, and a
table entry wherever the first has one at the table nodes (`expandVars_of_tablesSome`). The island table of the probes
has an entry wherever the island table of the evaluation has one, at a table reading undualled letters at the closure
labels (`kitIslandTableI_isSome`); the tables of the evaluation expression at the kit are transports or closures of
island cores reading the bank currents (`kit_evalTables_closeWords`). So at the closed record at the end of the run at
the record kit of the route, the evaluation expression, which matches `D⁺` over the expansion with the island table
of the evaluation, has a closed expansion over the expansion with unread rail caps and the island table of the probes
(`evalWith_closed_outcome`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.Section14RecordKit

section Transfer

variable {n : ℕ} {S : CouponSignature n} (X X' : CompressedExpansion S) (hlo : X'.letterOf = X.letterOf)
  (hcup : ∀ w, (X'.cup w).isSome) (hcap : ∀ w, (X'.cap w).isSome) (ws : WordProgram)

include hlo hcup hcap in
/-- **An expansion over one expansion of the datum gives an expansion over another of the same letters**, of the same
source and target, when the other expansion has every cup and cap and a table entry wherever the first one has one at
the table nodes. -/
theorem expandVars_of_tablesSome : ∀ (c : CExpr S),
    c.TablesAll (fun l s t => (X.table l (portWordAt ws s) (portWordAt ws t)).isSome →
      (X'.table l (portWordAt ws s) (portWordAt ws t)).isSome) →
    ∀ {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) →
      ∃ (E' : Σ u v, OExpr S u v) (ps' : List ℕ), CExpr.expandVars X' ws c = some (E', ps') ∧
        E'.1 = E.1 ∧ E'.2.1 = E.2.1
  | .occ k, _, E, ps, he => ⟨E, ps, by simpa [CExpr.expandVars] using he, rfl, rfl⟩
  | .read a, _, E, ps, he => ⟨E, ps, by simpa [CExpr.expandVars] using he, rfl, rfl⟩
  | .select ls, _, E, ps, he => ⟨E, ps, by simpa [CExpr.expandVars] using he, rfl, rfl⟩
  | .identity w, _, E, ps, he => by
      simp only [CExpr.expandVars, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨_, _, rfl, by simp [hlo], by simp [hlo]⟩
  | .table l s t, hT, E, ps, he => by
      simp only [CExpr.expandVars] at he
      obtain ⟨e, he1, he2⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he2
      obtain ⟨rfl, rfl⟩ := he2
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hT (by rw [he1]; rfl))
      exact ⟨⟨_, _, e'⟩, [], by simp [CExpr.expandVars, he'], by simp [hlo], by simp [hlo]⟩
  | .cup w, _, E, ps, he => by
      simp only [CExpr.expandVars] at he
      obtain ⟨e, -, he2⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he2
      obtain ⟨rfl, rfl⟩ := he2
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hcup (portWordAt ws w))
      exact ⟨⟨_, _, e'⟩, [], by simp [CExpr.expandVars, he'], rfl, by simp [hlo]⟩
  | .cap w, _, E, ps, he => by
      simp only [CExpr.expandVars] at he
      obtain ⟨e, -, he2⟩ := Option.map_eq_some_iff.mp he
      simp only [Prod.mk.injEq] at he2
      obtain ⟨rfl, rfl⟩ := he2
      obtain ⟨e', he'⟩ := Option.isSome_iff_exists.mp (hcap (portWordAt ws w))
      exact ⟨⟨_, _, e'⟩, [], by simp [CExpr.expandVars, he'], by simp [hlo], rfl⟩
  | .comp f g, hT, E, ps, he => by
      obtain ⟨u, v, w, e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_comp_inv he
      obtain ⟨⟨u₁, v₁, e₁⟩, pf₁, hf₁, h₁, h₂⟩ := expandVars_of_tablesSome f hT.1 hf
      obtain ⟨⟨v₂, w₂, e₂⟩, pg₂, hg₂, h₃, h₄⟩ := expandVars_of_tablesSome g hT.2 hg
      simp only at h₁ h₂ h₃ h₄
      subst h₁ h₂ h₃ h₄
      exact ⟨_, _, expandVars_comp_eq hf₁ hg₂, rfl, rfl⟩
  | .tensor f g, hT, E, ps, he => by
      obtain ⟨u, v, u', v', e, e', pf, pg, hf, hg, rfl, -⟩ := expandVars_tensor_inv he
      obtain ⟨⟨u₁, v₁, e₁⟩, pf₁, hf₁, h₁, h₂⟩ := expandVars_of_tablesSome f hT.1 hf
      obtain ⟨⟨u₂, v₂, e₂⟩, pg₂, hg₂, h₃, h₄⟩ := expandVars_of_tablesSome g hT.2 hg
      simp only at h₁ h₂ h₃ h₄
      subst h₁ h₂ h₃ h₄
      exact ⟨_, _, expandVars_tensor_eq hf₁ hg₂, rfl, rfl⟩

end Transfer

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (B : KitBlocks X) (V : KitBanks B)

set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐱" => kitExtra X B V
set_option hygiene false in
local notation "𝐤" => routeCoreOf (routeTable X (routeTyping X)) (routeTable X (routeTyping X)).islandLabel

/-- **The island table of the probes has an entry wherever the island table of the evaluation has one** at a table
whose input word reads only undualled letters at the closure labels. -/
theorem kitIslandTableI_isSome {l : ℕ} {u v : Word} (hu : coreCloseL 𝐤 l = true → ∀ a ∈ u, a.2 = true)
    (h : (kitIslandTable X B V l u v).isSome) : (kitIslandTableI X B V l u v).isSome := by
  unfold kitIslandTable at h
  unfold kitIslandTableI
  cases hc : kitCloseTable X B V l u v with
  | none =>
      rw [hc] at h
      cases kitCloseTableI X B V l u v <;> simp_all
  | some x =>
      obtain ⟨p, hp, hpx⟩ := List.exists_of_findSome?_eq_some hc
      simp only [kitCloseKeys, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
      obtain ⟨s, -, b, hb, hp | hp⟩ := hp
      · have hI : (kitCloseTableI X B V l u v).isSome := by
          unfold kitCloseTableI
          rw [List.findSome?_isSome_iff]
          refine ⟨p, ?_, by rw [hpx]; rfl⟩
          simp only [kitCloseKeysI, List.mem_flatMap, List.mem_map]
          exact ⟨s, by cases s <;> simp, b, hb, hp.symm⟩
        cases hI' : kitCloseTableI X B V l u v with
        | none => rw [hI'] at hI; cases hI
        | some y => rfl
      · subst hp
        simp only at hpx
        split_ifs at hpx with hl
        subst hl
        obtain ⟨k, hk, -⟩ := Option.bind_eq_some_iff.mp hpx
        unfold keyAt at hk
        split_ifs at hk with hkey
        have hw := hkey.2
        simp only [plusWords, closureKeyU, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at hw
        have hcl := kitCloseLabel_closeL X B V s hb
        have hM := hu hcl
        rw [← hw.1, V.bankWord s b hb] at hM
        simp [WordNode.dualWord] at hM

section Tables

variable {n : ℕ} {S : CouponSignature n} {island : CExpr S → Bool} {Lf Core : CExpr S → Prop}
  {P : ℕ → ℕ × Bool → ℕ × Bool → Prop}

/-- **The tables of an expression with its leaves outside the cores** have a property when the tables outside the cores
and every core have it. -/
theorem tablesAll_of_leavesOut (hLf : ∀ l a b, Lf (.table l a b) → P l a b) (hC : ∀ J, Core J → J.TablesAll P) :
    ∀ c : CExpr S, LeavesOut island Lf Core c → c.TablesAll P
  | .comp f g, h => by
      rcases h with ⟨-, hc⟩ | ⟨hf, hg⟩
      · exact hC _ hc
      · exact ⟨tablesAll_of_leavesOut hLf hC f hf, tablesAll_of_leavesOut hLf hC g hg⟩
  | .tensor f g, h => ⟨tablesAll_of_leavesOut hLf hC f h.1, tablesAll_of_leavesOut hLf hC g h.2⟩
  | .table l a b, h => hLf l a b h
  | .occ _, _ | .read _, _ | .select _, _ | .identity _, _ | .cup _, _ | .cap _, _ => trivial

end Tables

section Words

variable (K : RecordKit)

set_option hygiene false in
local notation "𝐂𝐚𝐭" => plusCatalogue X B V
set_option hygiene false in
local notation "𝐄𝐯" => kitEvalData X B V
set_option hygiene false in
local notation "𝕋" => routeTable X (routeTyping X)

/-- A label of an island core of the route of another kind than a closure is no closure label. -/
theorem coreCloseL_of_coreOf {l : ℕ} {k : CoreKind} (h : (𝐤) l = some k) (hk : ∀ s ch, k ≠ .cl s ch) :
    coreCloseL 𝐤 l = false := by
  unfold coreCloseL
  rw [h]
  cases k with
  | cl s ch => exact absurd rfl (hk s ch)
  | _ => rfl

/-- **The closure tables of the evaluation expression read undualled letters**: at the kit, over a program extending
the program of the evaluation of a covered record, every table of the evaluation expression is a transport or reads only
undualled letters on its input word when it carries a closure label (the closure of an island core reads the bank
current, a string of one undualled letter). -/
theorem kit_evalTables_closeWords (r : Record) (hcov : r.Covered 𝐂𝐚𝐭 K)
    (hold : PlusCatalogue.OldWords 𝐂𝐚𝐭 r.program)
    (hin : ∀ j l, r.exprLegs K j = some l → ∀ it ∈ l.1 ++ l.2, it.InProgram r.program)
    (sel starts : ℕ → ℕ → ℕ → Bool) (ws' : WordProgram) (hws : ∃ m, ws' = Record.evalProgram 𝐂𝐚𝐭 𝐄𝐯 K r ++ m) :
    (Record.evalWithG 𝐂𝐚𝐭 𝐄𝐯 K ((𝐂𝐚𝐭).stdLegS r.program sel starts) r).2.TablesAll fun l s _ =>
      l = plusTrLabel X 𝐑 ∨ (coreCloseL 𝐤 l = true → ∀ a ∈ portWordAt ws' s, a.2 = true) := by
  have hpre := kit_portWord_pre X B V K r ws' hws
  have hCu : ∀ s, coreCloseL 𝐤 ((𝐄𝐯).labCu s) = false := fun s => by
    show coreCloseL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.cu s)) = false
    unfold coreCloseL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hDp : ∀ s, coreCloseL 𝐤 ((𝐄𝐯).labDp s) = false := fun s => by
    show coreCloseL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dp s)) = false
    unfold coreCloseL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hSl : ∀ s, coreCloseL 𝐤 ((𝐄𝐯).labSl s) = false := fun s => by
    show coreCloseL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.sl s)) = false
    unfold coreCloseL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hDl : ∀ s, coreCloseL 𝐤 ((𝐄𝐯).labDl s) = false := fun s => by
    show coreCloseL (𝐤) (coreLabel (𝕋) (𝕋).islandLabel (.dl s)) = false
    unfold coreCloseL
    rw [routeCoreOf_coreLabel (routeCoreNodup X (routeTyping X)) (by cases s <;> simp [coreKinds])]
  have hLO := leavesOut_privOutMem 𝐄𝐯 K r hcov ws' hpre (routeRail X) (routeRail_oldName X B V) hold
    (kitWiresOld X B V) hin (fun _ => True) (fun _ _ _ _ _ => trivial)
    _ (one_le_couponArity_kit X B V) (kit_fixed_le X B V r.program) sel starts
    (island := isIslandC (coreCloseL 𝐤))
    (Core := fun J => J.TablesAll fun l s _ =>
      l = plusTrLabel X 𝐑 ∨ (coreCloseL 𝐤 l = true → ∀ a ∈ portWordAt ws' s, a.2 = true))
    (fun i t w sg core hi hsg hcr => by
      have hb := kitDetached_bank X B V K r hcov (List.mem_of_getElem? hi) hsg
      have hCl : coreCloseL 𝐤 ((𝐄𝐯).labCl sg.1 sg.2.1) = true := kitCloseLabel_closeL X B V sg.1 hb
      refine ⟨isIslandC_islandCore _ (coreCloseL 𝐤) hCl hcr, ?_⟩
      obtain ⟨e, he, rfl⟩ := islandCore_eq _ hcr
      have hbody := (islandBody_occs _ (fun _ => True) (fun l => coreCloseL 𝐤 l = false) (fun _ _ _ => trivial)
        (hDp sg.1) (fun _ => hSl sg.1) (fun _ => hDl sg.1) _ 0 e he).2
      refine ⟨Or.inr fun _ a ha => ?_, Or.inr fun h => absurd h (by
        show ¬ coreCloseL 𝐤 ((𝐄𝐯).labCu sg.1) = true
        rw [hCu sg.1]; decide),
        tablesAll_imp (fun l _ _ hl => Or.inr fun h => absurd h (by rw [hl]; decide)) e hbody⟩
      rw [hpre _ (leafAddr_lt_plusProgram 𝐂𝐚𝐭 r.program _), kitEvalData_bankP_word X B V r.program hb] at ha
      simp only [plusCatalogue, flatLetter, V.bankWord sg.1 sg.2.1 hb] at ha
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at ha
      rw [ha])
  exact tablesAll_of_leavesOut (fun l a b h => Or.inl (h.1 l a b rfl).1) (fun J h => h) _ hLO

end Words

section Route

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐲" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐗𝐈" => datumExpansionAt (plusLo X (routeTyping X) 𝐲)
  ((plusCore X (routeTyping X) 𝐲).lo_dual_datum (f := rangeSection (routeLetters X).K)
    (conj := starRingEnd (routeLetters X).K.K)) (routeRail X) (plusIslandTableI X (routeBlocks X) (routeBanks X))

/-- **At the closed record at the end of the run the evaluation expression has a closed expansion** over the
expansion with unread rail caps and the island table of the probes, at the record kit of the route: `D⁺` has a closed
expansion at the root, the evaluation expression matches it over the expansion with the island table of the evaluation
(`matchAt_plusWith_evalWith_kit`), and there every table entry is one of the island table of the probes, the closures
reading the bank currents (`kit_evalTables_closeWords`, `kitIslandTableI_isSome`). -/
theorem evalWith_closed_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    ∃ (E₀ : OExpr (plusRD X (routeTyping X) 𝐲).signature [] []) (ps₀ : List ℕ),
      CExpr.expandVars 𝐗𝐈 (Record.evalProgram 𝐂 𝐄 (recordKit X r') r)
        (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 =
          some (⟨[], [], E₀⟩, ps₀) := by
  obtain ⟨hwt, hcov, -, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  have hlegs : r.exprLegs (recordKit X r') r.rootNode = some ([], []) := by
    obtain ⟨-, -, -, hfaces⟩ := hcl
    have hroot : r.rootNode = root := by simp [Record.rootNode, hfaces]
    obtain ⟨its, hl, hforall⟩ := h.contentItems ([], [], root) (by rw [hfaces]; exact List.mem_singleton_self _)
    have hits : its = [] := by
      simp only [Record.faceReading, List.reverse_nil, List.flatten_nil] at hforall
      exact List.forall₂_nil_left_iff.1 hforall
    subst hits
    simp only [List.flatten_nil] at hl
    rw [hroot]
    exact hl
  obtain ⟨c, hc, E, ps, hE⟩ := PlusCatalogue.typed_fold r (recordKit X r')
    (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r) (Record.runStarts 𝐂 (recordKit X r') r))
    (fun i j o a ha => PlusCatalogue.typed_stdLegS _ _ i j o a ha) (plusCatalogue_wordsListed X 𝐁 𝐕 r.program)
    (kit_oldWords X 𝐁 𝐕 r.program) hwt r.exprs [] [] 0 rfl rfl rfl hcov (fun j la h => by simp at h) r.rootNode
    ([], []) hlegs
  have h1 := plusFrom_root_of_isSome 𝐂 (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) (by rw [hc]; rfl)
  rw [hc, Option.some.injEq] at h1
  have hpub : CExpr.expandVars 𝐐.X (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).1
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2 = some (⟨[], [], E⟩, ps) := by
    rw [← h1]
    exact hE
  obtain ⟨E', ps', hE', -⟩ := matchAt_plusWith_evalWith_kit X (recordKit X r') (recordKit_detached_src_false X r') r
    h.backward hwt hcov E ps hpub
  have hT := kit_evalTables_closeWords X 𝐁 𝐕 (recordKit X r') r hcov (kit_oldWords X 𝐁 𝐕 r.program)
    (Record.exprLegs_inProgram _ r hwt) (Record.fwdOut 𝐂 (recordKit X r') r) (Record.runStarts 𝐂 (recordKit X r') r)
    (Record.evalProgram 𝐂 𝐄 (recordKit X r') r) ⟨[], (List.append_nil _).symm⟩
  obtain ⟨⟨u, v, e⟩, ps'', h'', hu, hv⟩ := expandVars_of_tablesSome
    { 𝐐.X with table := plusEvalTableT X (routeTyping X) 𝐲 (kitIslandTable X 𝐁 𝐕) } 𝐗𝐈 rfl
    (fun _ => rfl) (fun _ => rfl) _ _ (tablesAll_imp (fun l s t hq hsome => by
      change (plusEvalTableT X (routeTyping X) 𝐲 (kitIslandTable X 𝐁 𝐕) l _ _).isSome at hsome
      change (plusEvalTableT X (routeTyping X) 𝐲 (kitIslandTableI X 𝐁 𝐕) l _ _).isSome
      by_cases hl : l = plusTrLabel X (routeTyping X)
      · subst hl
        rw [plusEvalTableT_tr] at hsome ⊢
        exact hsome
      · rw [plusEvalTableT_ne _ _ _ _ hl] at hsome ⊢
        exact kitIslandTableI_isSome X 𝐁 𝐕 (hq.resolve_left hl) hsome) _ hT) hE'
  simp only at hu hv
  subst hu hv
  exact ⟨e, ps'', h''⟩

end Route

end SymPlGH.Paper.Section14Record
