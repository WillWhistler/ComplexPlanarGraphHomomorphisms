module

public import SymPlGH.Paper.Section14RecordMoveWBClearFlipRec
public import SymPlGH.Paper.Section14RecordMoveWBClearWrapCount
public import SymPlGH.Paper.Section14RecordNormSpec
public import SymPlGH.Paper.Section14RecordPlusWords

/-!
# The crossing on the stem read by the passage (proof of Theorem 14.10, `Clearing`)

The crossing `κ` by the inverse passage on the node `p`, its key on no other crossing, is read by the passage on the
node `.dual p` written after the program (`Record.flipCrossing`): the record keeps the invariants between the stages,
the sound forms, the states it describes and the counts, one program node more (`flipCrossing_spec`). The crossing on
the stem at a root is read so when it is by the inverse passage (`Record.flipStem`, `flipStem_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack

mutual
theorem RTree.keyAt_of_not_mem {κ p : ℕ} : ∀ {t : RTree}, κ ∉ t.keys → t.KeyAt κ p
  | .equality cs, h => RForest.keyAt_of_not_mem (cs := cs) h
  | .crossing k _ _ c, h => by
    simp only [RTree.keys, List.mem_cons, not_or] at h
    exact ⟨fun hk => absurd hk.symm h.1, RTree.keyAt_of_not_mem h.2⟩
  | .readout _ _ _ _, _ => trivial
  | .corner _, _ => trivial
theorem RForest.keyAt_of_not_mem {κ p : ℕ} : ∀ {cs : RForest}, κ ∉ cs.keys → cs.KeyAt κ p
  | .nil, _ => trivial
  | .cons t rest, h => by
    simp only [RForest.keys, List.mem_append, not_or] at h
    exact ⟨RTree.keyAt_of_not_mem h.1, RForest.keyAt_of_not_mem h.2⟩
end

namespace Record

variable {K : RecordKit} {Kt : OpenKit} {letters : List ℕ} {r : Record} {κ p : ℕ}

/-- The record with the node `.dual p` written after the program. -/
theorem flipCrossing_eq : r.flipCrossing κ p = (r.pushWords ([.dual p] : WordProgram)).renameKey κ r.program.length := rfl

theorem word_dual_new (hp : p < r.program.length) :
    (r.program ++ ([.dual p] : WordProgram)).word r.program.length = WordNode.dualWord ((r.program ++ ([.dual p] : WordProgram)).word p) := by
  rw [word_snoc, WordProgram.word_append _ _ hp]
  rfl

/-- **The crossing `κ` read by the passage on the new node `.dual p`**: when every crossing with the key `κ` is by
the inverse passage on `p`, one of them at least, the record keeps the invariants, the sound forms, the states it
describes, and the counts, with one program node more. -/
theorem flipCrossing_spec (hS : StageInv K letters r) (hK : K.DetachedLocal) (hp : p < r.program.length)
    (hkey : ∀ t ∈ r.rtrees, t.KeyAt κ p) (hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true) :
    StageInv K letters (r.flipCrossing κ p) ∧ (r.FormsSound K Kt → (r.flipCrossing κ p).FormsSound K Kt) ∧
      (∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt},
        DenotesE Kt K r nm e st → DenotesE Kt K (r.flipCrossing κ p) nm e st) ∧
      r.PassCost (r.flipCrossing κ p) ∧ (r.flipCrossing κ p).hangCount = r.hangCount ∧
      (r.flipCrossing κ p).faces.map Prod.fst = r.faces.map Prod.fst ∧
      (r.flipCrossing κ p).programNodes = r.programNodes + 1 ∧
      (r.flipCrossing κ p).treeCrossings = r.treeCrossings ∧ (r.flipCrossing κ p).exprNodes = r.exprNodes := by
  set s := r.pushWords ([.dual p] : WordProgram) with hs
  have hwp : r.program.word p ≠ [] := hS.wordsNonempty p hp
  have hB : Backward (r.program ++ ([.dual p] : WordProgram)) := hS.backward.snoc_dual' hp
  have hne : ∀ q < (r.program ++ ([.dual p] : WordProgram)).length, (r.program ++ ([.dual p] : WordProgram)).word q ≠ [] := by
    intro q hq
    by_cases hql : q < r.program.length
    · rw [WordProgram.word_append _ _ hql]; exact hS.wordsNonempty q hql
    · have hq' : q = r.program.length := by simp at hq; omega
      subst hq'
      rw [word_dual_new hp, WordProgram.word_append _ _ hp]
      intro h
      have := congrArg List.length h
      rw [length_dualWord'] at this
      exact hwp (List.length_eq_zero_iff.mp this)
  have hon : ∀ q < (r.program ++ ([.dual p] : WordProgram)).length, MagicBlocks.OnWord letters ((r.program ++ ([.dual p] : WordProgram)).word q) := by
    intro q hq
    by_cases hql : q < r.program.length
    · rw [WordProgram.word_append _ _ hql]; exact hS.programOn q hql
    · have hq' : q = r.program.length := by simp at hq; omega
      subst hq'
      rw [word_dual_new hp, WordProgram.word_append _ _ hp]
      exact MapClosure.onWord_dual (hS.programOn p hp)
  have hSs : StageInv K letters s := pushWords_stageInv hS hK hB hne hon
  have hO : s.RenameOK κ p r.program.length :=
    ⟨word_dual_new hp, by simp [s, Record.pushWords], hkey, hsome⟩
  have hR := renameKey_stageInv hSs hO
  have hc : (r.flipCrossing κ p).treeCrossings = r.treeCrossings := by
    unfold Record.treeCrossings RTree.crossings
    rw [flipCrossing_eq, trees_renameKey, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun t _ => by
      simp [Function.comp_def, RTree.crossingKeys_flipKey])
  have hpl : (r.flipCrossing κ p).program.length = r.program.length + 1 := by
    simp [Record.flipCrossing, Record.renameKey]
  refine ⟨hR, fun hF => ?_, fun hD => renameKey_denotesE hSs hO (pushWords_denotesE hS hK _ hD), ?_, ?_, ?_,
    by unfold Record.programNodes; rw [hpl], hc, rfl⟩
  · refine renameKey_formsSound hO ⟨fun f hf => ?_, hF.2⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hF.1 f hf
    have v₁ := pushWords_value (more := ([.dual p] : WordProgram)) hS hK f.node h₁
    have v₂ := pushWords_value (more := ([.dual p] : WordProgram)) hS hK f.map h₂
    exact ⟨h₁, h₂, by rw [v₂]; exact h₃, by rw [v₁, v₂]; exact h₄, by rw [v₂]; exact h₅⟩
  · have hl : (r.flipCrossing κ p).treeLeaves = r.treeLeaves := by
      unfold Record.treeLeaves
      rw [flipCrossing_eq, trees_renameKey, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => by simp [Function.comp_def, RTree.leaves_flipKey])
    have hk : (r.flipCrossing κ p).treeCorners = r.treeCorners := by
      unfold Record.treeCorners
      rw [flipCrossing_eq, trees_renameKey, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => by simp [Function.comp_def, RTree.corners_flipKey])
    have hρ : (r.flipCrossing κ p).treeReadouts = r.treeReadouts := by
      unfold Record.treeReadouts RTree.readouts
      rw [flipCrossing_eq, trees_renameKey, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun t _ => by
        simp [Function.comp_def, RTree.readoutKeys_flipKey])
    have he : (r.flipCrossing κ p).exprs = r.exprs := rfl
    refine ⟨rfl, rfl, hl, hk, hρ, by simp [Record.flipCrossing, Record.renameKey], by rw [hc], by rw [hc]; omega,
      by unfold Record.programNodes; rw [hc, hpl]; omega, by unfold Record.exprNodes; rw [he]; omega, fun hr => ?_⟩
    refine Record.readoutsSplit_of_leaves hr ⟨([.dual p] : WordProgram), rfl⟩ fun t ht o ho => ?_
    rw [flipCrossing_eq, trees_renameKey] at ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    rw [RTree.readoutLeaves_flipKey] at ho
    exact ⟨u, hu, ho⟩
  · simp [Record.hangCount, Record.flipCrossing, Record.renameKey, Function.comp_def]
  · simp [Record.flipCrossing, Record.renameKey, Function.comp_def]

theorem wbTreeAt_mem_or (r : Record) (j : ℕ) :
    r.wbTreeAt j = .corner 0 ∨ ∃ w ∈ r.vertexTrees, w.1 = j ∧ r.wbTreeAt j = w.2 := by
  unfold Record.wbTreeAt
  cases h : r.vertexTrees.find? (fun w => decide (w.1 = j)) with
  | none => left; rfl
  | some w =>
    right
    refine ⟨w, List.mem_of_find?_eq_some h, by simpa using List.find?_some h, rfl⟩

theorem keyAt_of_unique {ts : List RTree} (hnd : (ts.flatMap RTree.keys).Nodup) {W : RTree} (hW : W ∈ ts)
    (hκ : κ ∈ W.keys) (hWk : W.KeyAt κ p) : ∀ t ∈ ts, t.KeyAt κ p := by
  intro t ht
  by_cases hk : κ ∈ t.keys
  · by_contra hne
    have htW : t ≠ W := fun e => hne (e ▸ hWk)
    have hp' : ts.Pairwise (fun a b : RTree => κ ∈ a.keys → κ ∈ b.keys → False) :=
      (List.nodup_flatMap.mp hnd).2.imp fun h ha hb => h ha hb
    haveI : Std.Symm (fun a b : RTree => κ ∈ a.keys → κ ∈ b.keys → False) := ⟨fun _ _ h ha hb => h hb ha⟩
    exact hp'.forall ht hW htW hk hκ
  · exact RTree.keyAt_of_not_mem hk

/-- **The crossing on the stem at the root `j` read by the passage** keeps the invariants, the sound forms, the
states described and the counts, one program node more. -/
theorem flipStem_spec (hS : StageInv K letters r) (hK : K.DetachedLocal) (j : ℕ) :
    StageInv K letters (r.flipStem j) ∧ (r.FormsSound K Kt → (r.flipStem j).FormsSound K Kt) ∧
      (∀ {Dt : Type} [Fintype Dt] [DecidableEq Dt] {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt},
        DenotesE Kt K r nm e st → ∃ e' : Dt ≃ Fin (r.flipStem j).graph.count, (∀ x, (e' x).val = (e x).val) ∧
          DenotesE Kt K (r.flipStem j) nm e' st) ∧
      r.PassCost (r.flipStem j) ∧ (r.flipStem j).hangCount = r.hangCount ∧
      (r.flipStem j).faces.map Prod.fst = r.faces.map Prod.fst ∧
      (r.flipStem j).programNodes ≤ r.programNodes + 1 ∧
      (r.flipStem j).treeCrossings = r.treeCrossings ∧ (r.flipStem j).exprNodes = r.exprNodes := by
  cases hx : r.stemInv j with
  | none =>
    have hf : r.flipStem j = r := by simp [Record.flipStem, hx]
    rw [hf]
    exact ⟨hS, id, fun {Dt} _ _ {nm e st} hD => ⟨e, fun _ => rfl, hD⟩, r.passCost_refl, rfl, rfl, by omega, rfl,
      rfl⟩
  | some x =>
    obtain ⟨κ, p⟩ := x
    have hf : r.flipStem j = r.flipCrossing κ p := by simp [Record.flipStem, hx]
    rw [hf]
    obtain ⟨c, hst⟩ : ∃ c, r.stemAt j = .crossing κ p true c := by
      unfold Record.stemInv at hx
      split at hx
      · rename_i κ' p' c' h'; cases hx; exact ⟨c', h'⟩
      · cases hx
    have hWst : ∃ W ∈ r.rtrees, (W = .crossing κ p true c ∨ ∃ rest, W = .equality (.cons (.crossing κ p true c) rest)) := by
      unfold Record.stemAt at hst
      rcases wbTreeAt_mem_or r j with h | ⟨w, hw, -, h⟩
      · rw [h] at hst; cases hst
      · refine ⟨w.2, List.mem_append_left _ (List.mem_map_of_mem hw), ?_⟩
        rw [h] at hst
        rcases hw2 : w.2 with cs | ⟨k, q, b, c'⟩ | _ | _ <;> rw [hw2] at hst
        · cases cs with
          | nil => cases hst
          | cons T rest => exact .inr ⟨rest, by simp only at hst; rw [hst]⟩
        · exact .inl hst
        · cases hst
        · cases hst
    obtain ⟨W, hW, hWs⟩ := hWst
    have hndW : W.keys.Nodup := (List.nodup_flatMap.mp hS.keysNodup).1 W hW
    have hb := hS.treesBelow W hW
    have hκ : κ ∈ W.keys := by rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.keys, RForest.keys]
    have hp : p < r.program.length := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · exact hb.1
      · exact hb.1.1
    have hWk : W.KeyAt κ p := by
      rcases hWs with rfl | ⟨rest, rfl⟩
      · simp only [RTree.keys, List.nodup_cons] at hndW
        exact ⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1⟩
      · simp only [RTree.keys, RForest.keys, List.nodup_append, List.nodup_cons] at hndW
        refine ⟨⟨fun _ => ⟨rfl, rfl⟩, RTree.keyAt_of_not_mem hndW.1.1⟩, RForest.keyAt_of_not_mem fun h => ?_⟩
        exact hndW.2.2 κ List.mem_cons_self κ h rfl
    have hsome : ∃ t ∈ r.rtrees, t.invOf κ = some true := by
      refine ⟨W, hW, ?_⟩
      rcases hWs with rfl | ⟨rest, rfl⟩ <;> simp [RTree.invOf, RForest.invOf]
    obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉⟩ :=
      flipCrossing_spec (Kt := Kt) hS hK hp (keyAt_of_unique hS.keysNodup hW hκ hWk) hsome
    exact ⟨f₁, f₂, fun hD => ⟨_, fun _ => rfl, f₃ hD⟩, f₄, f₅, f₆, by omega, f₈, f₉⟩

end Record

end SymPlGH.Paper.Section14Record
