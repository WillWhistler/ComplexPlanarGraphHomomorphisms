module

public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingRootKitRecord
public import SymPlGH.Paper.Section14RecordPlusEntryPrivReadingMatch
public import SymPlGH.Paper.Section14RecordPlusEntryDecoAppend
public import SymPlGH.Paper.Section14RecordPlusEntryAddedSites
public import SymPlGH.Paper.Section14RecordPlusCloseFold
public import SymPlGH.Paper.Section14RecordPlusPorts
public import SymPlGH.Even.Direct.Route.RouteLiftTables

/-!
# The root facts of the match of `D⁺` with the evaluation expression (Section 14.10; proof of Lemma 14.37)

The match of `D⁺` with its evaluation expression along the public flow (`flowMatch_plus_eval`) starts from facts at
the roots, which hold at the closed record at the end of the run at the record kit:

* every special node has an expansion exactly when it has an evaluation (`specSome_outcome`), the evaluation and `D⁺`
  exist at the root (`evalRoot_outcome`, `plusRoot_outcome`), and the nodes below the root are visited once each
  (`below_nodup_outcome`);
* the variable invariant holds at the roots of the converted tuple (`varsInv_root_outcome`): the tables of `D⁺` are
  transports (`tablesIn_plusD_outcome`);
* the word nodes of `D⁺` agree off the sites (`sameOK_root_outcome`): their ports lie in the program of `D⁺`, which the
  program of the evaluation extends, and its tables are transports, on which the table of the evaluation is that of
  `D⁺`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

/-! ## The special nodes node by node -/

section Nodes

variable {P : PlusData} (Cat : PlusCatalogue P) (Ev : EvalData (P := P)) (K : RecordKit)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)

theorem evalFrom_prefix (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode) (j : ℕ), j < acc.length →
      (evalFrom Cat Ev K leg r legs i acc es).getD j none = acc.getD j none
  | _, acc, [], j, _ => rfl
  | i, acc, e :: rest, j, hj => by
      simp only [evalFrom]
      rw [evalFrom_prefix r legs (i + 1) _ rest j (by simp; omega)]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]

theorem spec_cases {r : Record} {i : ℕ} {e : ENode} (he : r.exprs.getD i (.cup 0) = e)
    (hs : Record.specNode r i = true) :
    (∃ t w, e = .detached t w) ∨ (∃ t s g, e = .fixed t s g) ∨ (∃ t s g, e = .fixedMap t s g) := by
  unfold Record.specNode at hs
  rw [he] at hs
  cases e <;> simp at hs <;> simp

/-- **The expansion of a special node in the list of expansions** is its expansion over no earlier node. -/
theorem plusFrom_getD_spec (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), acc.length = i →
      (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
      ∀ j, i ≤ j → j < i + es.length → Record.specNode r j = true →
        (Cat.plusFrom r.program leg K legs i acc es).getD j none =
          Cat.nodePlus r.program leg K legs (fun _ => none) j (r.exprs.getD j (.cup 0))
  | i, acc, [], _, _, j, h1, h2, _ => by simp at h2; omega
  | i, acc, e :: rest, hl, hes, j, h1, h2, hs => by
      simp only [PlusCatalogue.plusFrom]
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        have he : r.exprs.getD i (.cup 0) = e := by
          have h0 := hes 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0
          exact h0
        rw [plusFrom_prefix Cat r.program leg K legs (i + 1) _ rest i (by simp; omega)]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_singleton]
        rw [he]
        exact nodePlus_spec_env Cat leg K r legs _ _ i e (spec_cases he hs)
      · refine plusFrom_getD_spec r legs (i + 1) _ rest (by simp [hl]) (fun k hk => ?_) j hlt
          (by simp at h2; omega) hs
        have := hes (k + 1) (by simp; omega)
        rw [show i + (k + 1) = i + 1 + k by omega] at this
        simpa using this

/-- **The evaluation of a special node in the list of evaluations** is its evaluation over no earlier node. -/
theorem evalFrom_getD_spec (r : Record) (legs : ℕ → Option (List Item × List Item)) :
    ∀ (i : ℕ) (acc : List (Option (CExpr P.R.signature))) (es : List ENode), acc.length = i →
      (∀ k (hk : k < es.length), r.exprs.getD (i + k) (.cup 0) = es[k]) →
      ∀ j, i ≤ j → j < i + es.length → Record.specNode r j = true →
        (evalFrom Cat Ev K leg r legs i acc es).getD j none =
          evalNode Cat Ev K leg r legs (fun _ => none) j (r.exprs.getD j (.cup 0))
  | i, acc, [], _, _, j, h1, h2, _ => by simp at h2; omega
  | i, acc, e :: rest, hl, hes, j, h1, h2, hs => by
      simp only [evalFrom]
      rcases Nat.eq_or_lt_of_le h1 with heq | hlt
      · subst heq
        have he : r.exprs.getD i (.cup 0) = e := by
          have h0 := hes 0 (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero] at h0
          exact h0
        rw [evalFrom_prefix Cat Ev K leg r legs (i + 1) _ rest i (by simp; omega)]
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
        simp only [hl, Nat.sub_self, List.getElem_singleton]
        rw [he]
        exact evalNode_spec_env Cat leg K Ev r legs _ _ i e (spec_cases he hs)
      · refine evalFrom_getD_spec r legs (i + 1) _ rest (by simp [hl]) (fun k hk => ?_) j hlt
          (by simp at h2; omega) hs
        have := hes (k + 1) (by simp; omega)
        rw [show i + (k + 1) = i + 1 + k by omega] at this
        simpa using this

/-- **Every special node has an expansion exactly when it has an evaluation**, when the expansions and the
evaluations of the nodes are related node by node. -/
theorem specSome_of_forall₂ (r : Record) {R : CExpr P.R.signature → CExpr P.R.signature → Prop}
    (h : List.Forall₂ (OptRel R) (Cat.plusFrom r.program leg K (r.exprLegs K) 0 [] r.exprs)
      (evalFrom Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs)) :
    ∀ i, Record.specNode r i = true →
      ((Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0))).isSome) := by
  intro i hs
  have hi : i < r.exprs.length := by
    by_contra hc
    unfold Record.specNode at hs
    rw [List.getD_eq_default _ _ (by omega)] at hs
    simp at hs
  have hes : ∀ k (hk : k < r.exprs.length), r.exprs.getD (0 + k) (.cup 0) = r.exprs[k] := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have h1 := plusFrom_getD_spec Cat K leg r (r.exprLegs K) 0 [] r.exprs rfl hes i (Nat.zero_le _) (by omega) hs
  have h2 := evalFrom_getD_spec Cat Ev K leg r (r.exprLegs K) 0 [] r.exprs rfl hes i (Nat.zero_le _) (by omega) hs
  have hrel := optRel_getD_of_forall₂ h i
  rw [h1, h2] at hrel
  revert hrel
  cases Cat.nodePlus r.program leg K (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) <;>
    cases evalNode Cat Ev K leg r (r.exprLegs K) (fun _ => none) i (r.exprs.getD i (.cup 0)) <;>
    simp [OptRel]

end Nodes

/-! ## The tables of an expression that expands -/

section Tables

variable {n : ℕ} {S : CouponSignature n}

/-- **An expression that expands has its tables among the labels of the table of the expansion.** -/
theorem tablesIn_of_expandVars (X : CompressedExpansion S) (ws : WordProgram) (L : ℕ → Prop)
    (hX : ∀ l u v, (X.table l u v).isSome → L l) :
    ∀ (c : CExpr S) {E : Σ u v, OExpr S u v} {ps : List ℕ}, CExpr.expandVars X ws c = some (E, ps) → c.TablesIn L
  | .comp f g, _, _, h => by
      obtain ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩ := expandVars_comp_arms h
      exact ⟨tablesIn_of_expandVars X ws L hX f hf, tablesIn_of_expandVars X ws L hX g hg⟩
  | .tensor f g, _, _, h => by
      obtain ⟨⟨_, _, hf⟩, ⟨_, _, hg⟩⟩ := expandVars_tensor_arms h
      exact ⟨tablesIn_of_expandVars X ws L hX f hf, tablesIn_of_expandVars X ws L hX g hg⟩
  | .table l s t, _, _, h => by
      simp only [CExpr.expandVars, Option.map_eq_some_iff] at h
      obtain ⟨e, he, -⟩ := h
      exact hX l _ _ (by rw [he]; rfl)
  | .occ _, _, _, _ => trivial
  | .read _, _, _, _ => trivial
  | .identity _, _, _, _ => trivial
  | .cup _, _, _, _ => trivial
  | .cap _, _, _, _ => trivial
  | .select _, _, _, _ => trivial

end Tables

/-! ## Agreement off the sites on an extended program and table -/

section Same

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R₀ : RecordDatum L} {H : Type} {d : ℕ}

/-- **The word nodes of an expression agree off the sites** between an expansion and the expansion with another
table which is the same on the labels `Lb`, over a program and an extension of it: when the ports of the expression
lie in the program, its tables are in `Lb`, and the two table outputs agree on the tables in `Lb` with ports in the
program. -/
theorem sameOK_wordNodes_ext (X : CompressedExpansion R₀.signature)
    (tbl : ℕ → (u v : Word) → Option (OExpr R₀.signature (u.map X.letterOf) (v.map X.letterOf)))
    (ws more : WordProgram) (letterCup : ∀ a : Letter, OExpr R₀.signature [] [X.letterOf a, X.letterOf (dualLetter a)])
    {Lb : ℕ → Prop} (htbl : ∀ l, Lb l → tbl l = X.table l)
    {tabF tabF' : ℕ → (ℕ × Bool) → (ℕ × Bool) → H → List (Fin d) → TSel R₀.readerCount → TSel R₀.readerCount}
    (hF : ∀ l s t, Lb l → s.1 < ws.length → t.1 < ws.length → tabF' l s t = tabF l s t) :
    ∀ (c : CExpr R₀.signature), c.PortsBelow ws.length → c.TablesIn Lb → ∀ (off o : ℕ),
      ∀ e ∈ wordNodesFrom c off o,
        SameOK X { X with table := tbl } ws (ws ++ more) letterCup letterCup tabF tabF' e.2.2
  | .comp f g, hP, hT, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      rcases he with he | he
      · exact sameOK_wordNodes_ext X tbl ws more letterCup htbl hF f hP.1 hT.1 _ _ e he
      · exact sameOK_wordNodes_ext X tbl ws more letterCup htbl hF g hP.2 hT.2 _ _ e he
  | .tensor f g, hP, hT, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_append] at he
      rcases he with he | he
      · exact sameOK_wordNodes_ext X tbl ws more letterCup htbl hF f hP.1 hT.1 _ _ e he
      · exact sameOK_wordNodes_ext X tbl ws more letterCup htbl hF g hP.2 hT.2 _ _ e he
  | .table l s t, hP, hT, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      have hl : Lb l := hT
      refine ⟨hF l s t hl hP.1 hP.2, portWordAt_append ws more hP.1, portWordAt_append ws more hP.2, ?_⟩
      have hs := portWordAt_append ws more hP.1
      have ht := portWordAt_append ws more hP.2
      simp only [nTurns, wordCoords, turnCoords]
      split
      · rename_i e₁ h₁
        split
        · rename_i e₂ h₂
          revert e₁ h₁
          rw [hs, ht, htbl l hl]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
          rfl
        · rename_i h₂
          revert e₁ h₁
          rw [hs, ht, htbl l hl]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
      · rename_i h₁
        split
        · rename_i e₂ h₂
          revert h₁
          rw [hs, ht, htbl l hl]
          intro h₁
          rw [h₁] at h₂
          cases h₂
        · rfl
  | .identity q, hP, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      exact ⟨portWordAt_append ws more hP, by simp [nTurns, wordCoords, turnCoords]⟩
  | .cup q, hP, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      have hq := portWordAt_append ws more hP
      refine ⟨hq, ?_⟩
      simp only [nTurns, wordCoords, turnCoords]
      generalize portWordAt (ws ++ more) q = w at *
      subst hq
      rfl
  | .cap q, hP, _, off, o, e, he => by
      simp only [wordNodesFrom, List.mem_singleton] at he
      subst he
      have hq := portWordAt_append ws more hP
      refine ⟨hq, ?_⟩
      simp only [nTurns, wordCoords, turnCoords]
      split
      · rename_i e₁ h₁
        split
        · rename_i e₂ h₂
          revert e₁ h₁
          rw [hq]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
          rfl
        · rename_i h₂
          revert e₁ h₁
          rw [hq]
          intro e₁ h₁
          rw [h₁] at h₂
          cases h₂
      · rename_i h₁
        split
        · rename_i e₂ h₂
          revert h₁
          rw [hq]
          intro h₁
          rw [h₁] at h₂
          cases h₂
        · rfl
  | .occ _, _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .read _, _, _, _, _, e, he => by simp [wordNodesFrom] at he
  | .select _, _, _, _, _, e, he => by simp [wordNodesFrom] at he

end Same

/-! ## At the closed record of the run at the record kit -/

section Kit

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle
  SymPlGH.Paper.Section14RecordKit
open SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation
  SymPlGH.UnitEquation

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]

set_option hygiene false in
local notation "𝐁" => routeBlocks X
set_option hygiene false in
local notation "𝐕" => routeBanks X
set_option hygiene false in
local notation "𝐱" => kitExtra X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐑" => routeTyping X
set_option hygiene false in
local notation "𝐂" => plusCatalogue X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐐" => plusDataKit X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐄" => kitEvalData X (routeBlocks X) (routeBanks X)
set_option hygiene false in
local notation "𝐭𝐛𝐥" => plusEvalTableT X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))
  (kitIslandTable X (routeBlocks X) (routeBanks X))
set_option hygiene false in
local notation "𝐢𝐬𝐥" => islandSitesB (kitForced X (routeBlocks X) (routeBanks X))
  ((plusDataKit X (routeBlocks X) (routeBanks X)).code
    (1 : (plusTDatum X (routeTyping X) (kitExtra X (routeBlocks X) (routeBanks X))).Perms))
set_option hygiene false in
local notation "𝐋𝐭" => (fun l : ℕ => l = plusTrLabel X (routeTyping X))

/-- **At the closed record at the end of the run, every special node has an expansion exactly when it has an
evaluation** at the record kit, at the starts of the runs. -/
theorem specSome_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    ∀ i, Record.specNode r i = true →
      ((𝐂.nodePlus r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r)
          (Record.runStarts 𝐂 (recordKit X r') r)) (recordKit X r') (r.exprLegs (recordKit X r')) (fun _ => none)
          i (r.exprs.getD i (.cup 0))).isSome ↔
        (evalNode 𝐂 𝐄 (recordKit X r') (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r)
          (Record.runStarts 𝐂 (recordKit X r') r)) r (r.exprLegs (recordKit X r')) (fun _ => none) i
          (r.exprs.getD i (.cup 0))).isSome) := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 (recordKit X r') r
  exact specSome_of_forall₂ 𝐂 𝐄 (recordKit X r') _ r
    (kit_forall₂_plusFrom_evalFrom X (recordKit X r') (recordKit_detached_src_false X r') r h.backward hwt hcov
      more hmore)

/-- **At the closed record at the end of the run the evaluation exists at the root** at the record kit, at the starts
of the runs. -/
theorem evalRoot_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    ((evalFrom 𝐂 𝐄 (recordKit X r') (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r)
      (Record.runStarts 𝐂 (recordKit X r') r)) r (r.exprLegs (recordKit X r')) 0 [] r.exprs).getD r.rootNode
        none).isSome := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  exact kit_eval_root X (recordKit X r') (recordKit_detached_src_false X r') r h.backward hwt hcov hroot

/-- **At the closed record at the end of the run `D⁺` exists at the root** at the record kit, at the starts of the
runs. -/
theorem plusRoot_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    ((𝐂.plusFrom r.program (𝐂.stdLegS r.program (Record.fwdOut 𝐂 (recordKit X r') r)
      (Record.runStarts 𝐂 (recordKit X r') r)) (recordKit X r') (r.exprLegs (recordKit X r')) 0 [] r.exprs).getD
        r.rootNode none).isSome := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  rw [(kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot).1]
  rfl

/-- **At the closed record at the end of the run the nodes below the root are visited once each.** -/
theorem below_nodup_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hcl : r.IsClosed root) : (r.below (r.exprs.length + 1) r.rootNode).Nodup := by
  obtain ⟨-, -, -, hf⟩ := hcl
  have hb := h.belowSep.1
  rw [hf] at hb
  have hr : r.rootNode = root := by simp [Record.rootNode, hf]
  rw [hr]
  simpa using hb

/-- **The tables of the expansion of the kit are transports.** -/
theorem plusX_table_label (l : ℕ) (u v : Word) (hl : ((𝐐).X.table l u v).isSome) : l = plusTrLabel X 𝐑 := by
  change (plusTableT X 𝐑 𝐱 l u v).isSome at hl
  unfold plusTableT at hl
  split_ifs at hl with h
  · exact h
  · simp at hl

/-- **At the closed record at the end of the run the tables of `D⁺` are transports** at the record kit. -/
theorem tablesIn_plusD_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) :
    (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2.TablesIn 𝐋𝐭 := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot).2
  exact tablesIn_of_expandVars (𝐐).X _ 𝐋𝐭 (plusX_table_label X) _ hE

/-- **At the closed record at the end of the run the variable invariant holds at the roots** of `D⁺` and its
evaluation expression at the record kit, the private tuple the public tuple converted on the sites of the comparison
(the hypothesis `hV` of `flowMatch_plus_eval`). -/
theorem varsInv_root_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) (dflt : Fin (𝐐).labels) (y w : List (Fin (𝐐).labels))
    (hy : y.length = nVars (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2) :
    VarsInv (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 (chainOrIsland 𝐢𝐬𝐥) y
      (fillTuple dflt (siteFrom (𝐐).X (Record.tws 𝐂 (recordKit X r') r) 𝐋𝐭 𝐢𝐬𝐥
        (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
        (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2).1 y w)
      (Record.plusWith 𝐂 (Record.runStarts 𝐂 (recordKit X r') r) (recordKit X r') r).2
      (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).2 0 0 := by
  obtain ⟨hwt, hcov, hroot, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨⟨E, ps⟩, hE⟩ := Option.isSome_iff_exists.mp
    (kit_plus_root X (recordKit X r') r (Record.runStarts 𝐂 (recordKit X r') r) hwt hcov hroot).2
  exact varsInv_fillTuple dflt (lenGood_plusWith_outcome X r' h hp hcl) hE (tablesIn_plusD_outcome X r' h hp hcl)
    y w hy

/-- **At the closed record at the end of the run the word nodes of `D⁺` agree off the sites** with the evaluation
expression at the record kit (the hypothesis `hroot` of `flowMatch_plus_eval`): over the expansion of the kit and its
expansion with the table of the evaluation, the program of `D⁺` and the program of the evaluation, one cup of a
letter for both, and the table outputs at the lifts of the two expansions. -/
theorem sameOK_root_outcome (r' : ℕ) {r : Record} {root : ℕ} (h : RunInv (recordKit X r') r)
    (hp : PlusInv 𝐂 (recordKit X r') r) (hcl : r.IsClosed root) {RT : RecordDatum (𝐐).L} {H : Type} [Group H]
    (T : LiftedLetters RT (𝐐).R.letters H)
    {mat : ∀ k, Matrix (WordIdx T.dim ((𝐐).R.signature.output k)) (WordIdx T.dim ((𝐐).R.signature.input k)) (𝐐).L.K}
    (I : T.CouponImage mat) (laws : RT.Laws) (hreaders : ∀ l a, RT.readerCount (T.lo l a) = (𝐐).R.readerCount a)
    (couponOutL : H → Fin (𝐐).R.signature.coupons → RT.Perms → TSel (𝐐).R.readerCount → TSel (𝐐).R.readerCount)
    {d : ℕ} (letterCup : ∀ a : Letter, OExpr (𝐐).R.signature [] [(𝐐).X.letterOf a, (𝐐).X.letterOf (dualLetter a)]) :
    ∀ e ∈ wordNodesFrom (Record.plusD 𝐂 (recordKit X r') r) 0 0,
      SameOK (𝐐).X { (𝐐).X with table := 𝐭𝐛𝐥 } (Record.tws 𝐂 (recordKit X r') r)
        (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).1 letterCup letterCup
        (T.liftTabF I laws hreaders (𝐐).X (Record.tws 𝐂 (recordKit X r') r) couponOutL (d := d))
        (T.liftTabF I laws hreaders { (𝐐).X with table := 𝐭𝐛𝐥 }
          (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).1 couponOutL) e.2.2 := by
  obtain ⟨hwt, hcov, -⟩ := outcome_facts 𝐂 (recordKit X r') h hp hcl
  obtain ⟨more, hmore⟩ := evalProgram_eq_append 𝐂 𝐄 (recordKit X r') r
  have hws : (Record.evalWith 𝐂 𝐄 (recordKit X r') (Record.runStarts 𝐂 (recordKit X r') r) r).1 =
      Record.tws 𝐂 (recordKit X r') r ++ more := hmore
  rw [hws]
  have htbl : ∀ l, l = plusTrLabel X 𝐑 → 𝐭𝐛𝐥 l = (𝐐).X.table l := by
    rintro l rfl
    funext u v
    exact plusEvalTableT_tr X 𝐑 𝐱 _ u v
  refine sameOK_wordNodes_ext (𝐐).X 𝐭𝐛𝐥 (Record.tws 𝐂 (recordKit X r') r) more letterCup (Lb := 𝐋𝐭) htbl ?_ _
    (Record.plusWith_portsBelow 𝐂 _ (recordKit X r') r hwt hcov) (tablesIn_plusD_outcome X r' h hp hcl) 0 0
  intro l s t hl hs ht
  funext ρ τ tu
  rw [LiftedLetters.liftTabF_eq_liftTabFW, LiftedLetters.liftTabF_eq_liftTabFW, portWordAt_append _ _ hs,
    portWordAt_append _ _ ht]
  unfold LiftedLetters.liftTabFW
  show T.liftEntryF I laws hreaders couponOutL (𝐭𝐛𝐥 l _ _) ρ τ tu = _
  rw [htbl l hl]
  rfl

end Kit

end SymPlGH.Paper.Section14Record
