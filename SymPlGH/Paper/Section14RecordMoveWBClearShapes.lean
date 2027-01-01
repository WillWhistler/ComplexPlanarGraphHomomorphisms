module

public import SymPlGH.Paper.Section14RecordMoveWBClearStackRead
public import SymPlGH.Paper.Section14RecordMoveWBClearStemsRec
public import SymPlGH.Paper.Section14RecordMoveWBClearDiskShape
public import SymPlGH.Paper.Section14RecordMoveWBTermVacCross
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields

/-!
# The shapes of the two vertex trees of a cleared white bigon (proof of Theorem 14.10, `Clearing`)

A record describing the canonical cleaned cleared state, whose trees at the roots `i = e d` and `e (φ d)` have a
corner leaf on their stems, has there the deleted corners of `P` and `Q`, below the stacks `psX` and `psY`: one
crossing with the word and the sides of the stack, or none when the word is empty (`StackShape`, `VisitShape`;
`wbClear_shapes`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

theorem roots_nodup_of_wb {D : Type} : ∀ l : List (VRec D),
    ((l.map fun v => (v.root, v.ds)).flatMap fun v => v.1 :: v.2).Nodup → (l.map VRec.root).Nodup
  | [], _ => List.nodup_nil
  | v :: l, h => by
    simp only [List.map_cons, List.flatMap_cons] at h
    have hd := List.disjoint_of_nodup_append h
    have h2 := (List.nodup_append.mp h).2.1
    refine List.nodup_cons.mpr ⟨fun hm => ?_, roots_nodup_of_wb l h2⟩
    obtain ⟨w, hw, hwr⟩ := List.mem_map.mp hm
    refine hd (List.mem_cons_self (a := v.root)) (List.mem_flatMap.mpr ⟨(w.root, w.ds), List.mem_map_of_mem hw, ?_⟩)
    rw [hwr]; exact List.mem_cons_self

/-- **The cleaned tree of a vertex whose first child is a stack on a corner leaf.** -/
theorem stackTree_clean (ps : StripStack) {k : ℕ} (hk : k ≠ markOne ∧ k ≠ markTwo) (rest : List CTree) :
    ((CTree.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))).stripMarks.gclean).clean =
        stackOn (dropE ps) (.leaf k) ∨
      ∃ Z, ((CTree.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))).stripMarks.gclean).clean =
        .copy (.cons (stackOn (dropE ps) (.leaf k)) Z) := by
  obtain ⟨hgA, hngA⟩ := gclean_stackOn_leaf k ps
  have hsA := stripMarks_stackOn_leaf_of_ne hk.1 hk.2 ps
  obtain ⟨e₁, -⟩ := cleanTree_copy hsA hgA hngA (CForest.ofList rest)
  have hA : SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) = stackOn ps (.leaf k) := stackOn_open _ ps
  rw [CForest.ofList, hA, e₁, CTree.clean_copy]
  have hAc : (stackOn ps (.leaf k)).clean = stackOn (dropE ps) (.leaf k) := by
    rw [← stackOn_open, clean_stackOn, stackOn_open]; rfl
  have hne : (stackOn (dropE ps) (.leaf k)).isEmptyCopy = false := by
    cases dropE ps with
    | nil => rfl
    | cons x _ => obtain ⟨W, a, b⟩ := x; rfl
  simp only [CForest.clean, hAc, hne, Bool.false_eq_true, ite_false]
  set Z := (((CForest.ofList rest).substAt markOne (.copy .nil)).substAt markTwo (.copy .nil)).gclean.clean
  cases hZ : Z with
  | nil => left; rfl
  | cons z zs => right; exact ⟨.cons z zs, rfl⟩

/-- The crossing above the corner leaf on the stem. -/
theorem crossAt_stem {W T : RTree} {c : ℕ} (hW : W = T ∨ ∃ rest, W = .equality (.cons T rest))
    (hT : T = .corner c ∨ ∃ κ p inv, T = .crossing κ p inv (.corner c)) (hnd : W.cornerNames.Nodup) :
    W.crossAt c = T.crossAt c := by
  rcases hW with rfl | ⟨rest, rfl⟩
  · rfl
  · have hkT : T.cornerNames = [c] := by rcases hT with rfl | ⟨κ, p, inv, rfl⟩ <;> rfl
    simp only [RTree.cornerNames, RForest.cornerNames, hkT, List.singleton_append, List.nodup_cons] at hnd
    simp only [RTree.crossAt, RForest.crossAt]
    cases T.crossAt c with
    | none => exact RForest.vac_crossAt_none hnd.1
    | some x => rfl

theorem cornerNames_stem {W T : RTree} {c : ℕ} (hW : W = T ∨ ∃ rest, W = .equality (.cons T rest))
    (hT : T = .corner c ∨ ∃ κ p inv, T = .crossing κ p inv (.corner c)) : c ∈ W.cornerNames := by
  have hkT : T.cornerNames = [c] := by rcases hT with rfl | ⟨κ, p, inv, rfl⟩ <;> rfl
  rcases hW with rfl | ⟨rest, rfl⟩
  · rw [hkT]; exact List.mem_singleton_self c
  · simp [RTree.cornerNames, RForest.cornerNames, hkT]

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **A vertex of the state with a stack on its first corner, against the record.** -/
theorem stack_stem_of_denotes {X : OState Dt} (hu : UInv Kt letters decs PM (X.canon Kt))
    {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} (hD : DenotesE Kt K r nm e (X.canon Kt))
    (hS : StageInv K letters r)
    {x : Dt} {dsx : List Dt} {ps : StripStack} {k : ℕ} {rest : List CTree} (hk : k ≠ markOne ∧ k ≠ markTwo)
    (hv : (⟨x, dsx, .copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))⟩ : VRec Dt) ∈
      X.verts)
    {W : RTree} {c : ℕ} {b : Option Bool} (hW : r.vertexTrees.lookup (e x).val = some W) (hs : StemAt W c b) :
    StackShape r nm (e x).val k ps ∧ RootShape r (e x).val (Classical.choose hs) ∧
      (Classical.choose hs = .corner k ∨ ∃ κ p inv, Classical.choose hs = .crossing κ p inv (.corner k)) ∧
      (stackWord ps ≠ [] → ∃ κ p inv, Classical.choose hs = .crossing κ p inv (.corner k) ∧
        (∀ b₀, b = some b₀ → inv = b₀) ∧ crossWord r.program p inv = stackWord ps) ∧
      (stackWord ps = [] → Classical.choose hs = .corner k) := by
  obtain ⟨hWT, hT⟩ := Classical.choose_spec hs
  set T := Classical.choose hs with hTdef
  have hT' : T = .corner c ∨ ∃ κ p inv, T = .crossing κ p inv (.corner c) := by
    rcases hT with h | ⟨κ, p, inv, h, -⟩
    · exact .inl h
    · exact .inr ⟨κ, p, inv, h⟩
  -- the record of the vertex in the canonical state
  have hvc : (⟨x, dsx, (CTree.copy (CForest.ofList (SymPlGH.Decision.Even.Open.stackOn ps (.leaf k) :: rest))).stripMarks.gclean⟩
      : VRec Dt) ∈ (X.canon Kt).verts := by
    show _ ∈ (X.verts.map fun v => (⟨v.root, v.ds, v.tree.stripMarks⟩ : VRec Dt)).map fun v =>
      (⟨v.root, v.ds, v.tree.gclean⟩ : VRec Dt)
    rw [List.map_map]
    exact List.mem_map.mpr ⟨_, hv, rfl⟩
  obtain ⟨-, ⟨-, -, -, -, -, ⟨vs, hvp, hvf⟩, -⟩, -⟩ := hD
  obtain ⟨w, hw, hw1, hwm⟩ := forall₂_mem_left_norm hvf _ (hvp.mem_iff.mpr hvc)
  -- the roots of the record are distinct
  have hrnd : (r.vertexTrees.map Prod.fst).Nodup := by
    have key : ∀ (l : List (VRec Dt)) (m : List (ℕ × RTree)), List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
        (e v.root).val = w.1 ∧ CTree.Matches Kt ((X.canon Kt).C.shore v.root) v.tree (w.2.toCTree r.program nm)) l m →
        m.map Prod.fst = l.map fun v => (e v.root).val := by
      intro l m h
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, ih, h.1]
    rw [key vs r.vertexTrees hvf]
    have h1 : (vs.map VRec.root).Nodup :=
      (hvp.map VRec.root).nodup_iff.mpr (roots_nodup_of_wb _ hu.records.vertNodup)
    have : (vs.map fun v => (e v.root).val) = (vs.map VRec.root).map fun x => (e x).val := by simp
    rw [this]
    exact h1.map fun a b hab => e.injective (Fin.ext hab)
  have hx1 : w.1 = (e x).val := hw1.symm
  have hwmem0 : (w.1, w.2) ∈ r.vertexTrees := hw
  rw [hx1] at hwmem0
  have hw2 : w.2 = W := by
    have := lookup_of_mem_nodup hrnd hwmem0
    rw [hW] at this
    exact (Option.some.inj this).symm
  rw [hw2] at hwm
  -- the cleaned tree of the state
  have hm := hwm.2
  obtain ⟨hck, hc0, hc1⟩ := stem_reads_stack hWT hT' (stackTree_clean ps hk rest) hm
  subst hck
  -- the corner leaves of the record tree are distinct
  have hnd : W.cornerNames.Nodup := by
    have h1 := hm.leaves_eq
    rw [RTree.leaves_toCTree, CTree.leaves_clean] at h1
    rw [h1]
    have := (List.nodup_flatMap.mp hu.leaves_nodup).1 _ hvc
    exact this
  have hcx := crossAt_stem hWT hT' hnd
  have hwmem : ((e x).val, W) ∈ r.vertexTrees := by rw [← hw2]; exact hwmem0
  have hcw : ∀ κ p inv, T = .crossing κ p inv (.corner c) → crossWord r.program p inv ≠ [] := by
    intro κ p inv hTe
    have hp : p < r.program.length := by
      have hb := hS.treesBelow W (List.mem_append_left _ (List.mem_map_of_mem hwmem))
      rcases hWT with h | ⟨rest', h⟩
      · rw [h, hTe] at hb; exact hb.1
      · rw [h, hTe] at hb; exact hb.1.1
    have hne := hS.wordsNonempty p hp
    unfold crossWord
    split
    · intro h
      have := congrArg List.length h
      rw [length_dualWord'] at this
      exact hne (List.length_eq_zero_iff.mp this)
    · exact hne
  obtain ⟨sw, sa, sb⟩ := stack_dropE ps
  refine ⟨⟨((e x).val, W), hwmem, rfl, cornerNames_stem hWT hT', fun hps => ?_, fun hps => ?_⟩, ?_, ?_, ?_, fun hps => ?_⟩
  · rcases hT' with h | ⟨κ, p, inv, h⟩
    · have h0 := stackWord_dropE_nil (hc0 h)
      refine ⟨by rw [hcx, h]; rfl, h0.2.1, h0.2.2⟩
    · exfalso
      obtain ⟨-, hw', -, -⟩ := hc1 κ p inv h
      rw [sw, hps] at hw'
      exact hcw κ p inv h hw'
  · rcases hT' with h | ⟨κ, p, inv, h⟩
    · exact absurd (stackWord_dropE_nil (hc0 h)).1 hps
    · obtain ⟨-, hw', hn, hf⟩ := hc1 κ p inv h
      refine ⟨κ, p, inv, by rw [hcx, h]; simp [RTree.crossAt, RTree.cornerName?], by rw [hw', sw], ?_, ?_⟩
      · rw [← sw, ← hw', hn, sa]
      · rw [← sw, ← hw', hf, sb]
  · unfold RootShape
    rw [wbTreeAt_lookup, hW]
    rcases hWT with h | ⟨rest', h⟩
    · exact .inl (by rw [h]; rfl)
    · exact .inr ⟨rest', by rw [h]; rfl⟩
  · exact hT'
  · intro hps
    rcases hT with h | ⟨κ, p, inv, h, hb⟩
    · exact absurd (stackWord_dropE_nil (hc0 h)).1 hps
    · obtain ⟨-, hw', -, -⟩ := hc1 κ p inv h
      exact ⟨κ, p, inv, h, hb, by rw [hw', sw]⟩
  · rcases hT' with h | ⟨κ, p, inv, h⟩
    · exact h
    · exfalso
      obtain ⟨-, hw', -, -⟩ := hc1 κ p inv h
      rw [sw, hps] at hw'
      exact hcw κ p inv h hw'

end SymPlGH.Paper.Section14Record
