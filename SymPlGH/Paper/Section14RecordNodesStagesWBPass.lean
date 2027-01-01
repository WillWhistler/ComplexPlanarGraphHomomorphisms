module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvProgram
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvItems
public import SymPlGH.Paper.Section14RecordWiringNodesItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormTrace
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStagePassMerge

/-!
# Where the moved stretch of a pass is read (Lemma 14.39 (b))

At the place of a pass at the dart `k` (`PassSpot`), the pieces of the moved stretch, the stretch of the edge `L k`,
are not empty, they are read, item by item, in the entry of `a = R (L k)`, so in an interval of the reading of its face,
and when a crossing stands directly above the corner leaf of `k`, its near side, read at the end of the entry of
`b = L (L k)`, is read just before them (`Record.passReadFacts_of_spot`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- **Where the moved stretch of a pass at `k` is read**: its pieces are not empty, they are an interval of the reading
of a face, each item read as its node with its orientation, and the near side of the crossing directly above the
corner leaf of `k`, when there is one, is read just before them. -/
def Record.PassReadFacts (c : Record) (k : ℕ) : Prop :=
  intervalPieces (c.stretchOf (c.graph.L k)) ≠ [] ∧
    (∃ f ∈ c.faces, intervalPieces (c.stretchOf (c.graph.L k)) <:+: (Record.faceReading f).map c.wlpItemPair) ∧
    ∀ x : ℕ × ℕ × Bool,
      (c.vertexTrees.map fun v => v.2.cornerCrossing (c.graph.cornerNames.getD k 0)).findSome? id = some x →
      ∃ f ∈ c.faces, [(x.2.1, !x.2.2)] ++ intervalPieces (c.stretchOf (c.graph.L k)) <:+:
        (Record.faceReading f).map c.wlpItemPair

/-- The place of a dart in a list with the dart before it absent. -/
theorem idxOf_mid_of_not_mem {l₁ l₂ : List ℕ} {a : ℕ} (h : a ∉ l₁) : (l₁ ++ a :: l₂).idxOf a = l₁.length := by
  induction l₁ with
  | nil => simp
  | cons x xs ih =>
      have hx : x ≠ a := fun e => h (e ▸ List.mem_cons_self)
      have hxs : a ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
      rw [List.cons_append, List.idxOf_cons_ne _ hx, ih hxs]
      rfl

/-- **Two darts one after the other in a face are read one after the other**: the entry of the second, then that of
the first. -/
theorem faceReading_adjacent_entries {f : List ℕ × List (List RItem) × ℕ} {pre post : List ℕ} {a b : ℕ}
    (he : f.1 = pre ++ a :: b :: post) (hn : f.1.Nodup) (hl : f.2.1.length = f.1.length) :
    faceItems f b ++ faceItems f a <:+: Record.faceReading f := by
  obtain ⟨E, hE⟩ : ∃ E, f.2.1 = E := ⟨_, rfl⟩
  have hnd : (pre ++ a :: b :: post).Nodup := he ▸ hn
  have ha : a ∉ pre := fun hm => (List.nodup_append.mp hnd).2.2 _ hm _ List.mem_cons_self rfl
  have hb : b ∉ pre ++ [a] := by
    intro hm
    have hnd' : (pre ++ [a] ++ b :: post).Nodup := by simpa using hnd
    exact (List.nodup_append.mp hnd').2.2 _ hm _ List.mem_cons_self rfl
  have hia : f.1.idxOf a = pre.length := by rw [he]; exact idxOf_mid_of_not_mem ha
  have hib : f.1.idxOf b = pre.length + 1 := by
    rw [he, show pre ++ a :: b :: post = (pre ++ [a]) ++ b :: post by simp, idxOf_mid_of_not_mem hb]
    simp
  have hlen : pre.length + 2 ≤ E.length := by rw [← hE, hl, he]; simp
  obtain ⟨ea, eb, E2, h1⟩ : ∃ ea eb E2, E.drop pre.length = ea :: eb :: E2 := by
    rcases h : E.drop pre.length with _ | ⟨ea, _ | ⟨eb, E2⟩⟩
    · have := congrArg List.length h; simp at this; omega
    · have := congrArg List.length h; simp at this; omega
    · exact ⟨ea, eb, E2, rfl⟩
  have g0 : E[pre.length]? = some ea := by
    have := congrArg (fun l => l[0]?) h1; simpa [List.getElem?_drop] using this
  have g1 : E[pre.length + 1]? = some eb := by
    have := congrArg (fun l => l[1]?) h1; simpa [List.getElem?_drop] using this
  have hfa : faceItems f a = ea := by
    unfold faceItems; rw [hia, hE, List.getD_eq_getElem?_getD, g0]; rfl
  have hfb : faceItems f b = eb := by
    unfold faceItems; rw [hib, hE, List.getD_eq_getElem?_getD, g1]; rfl
  have hsplit : E = E.take pre.length ++ ea :: eb :: E2 := by rw [← h1, List.take_append_drop]
  rw [hfa, hfb]
  unfold Record.faceReading
  rw [hE, hsplit]
  refine ⟨E2.reverse.flatten, (E.take pre.length).reverse.flatten, ?_⟩
  simp [List.reverse_append, List.flatten_append, List.append_assoc]

variable {K : RecordKit} {letters : List ℕ}

/-- **Where the moved stretch of a pass is read**, at the place of the pass. -/
theorem Record.passReadFacts_of_spot {c : Record} {k : ℕ} (hS : StageInv K letters c) (hs : PassSpot c k) :
    c.PassReadFacts k := by
  have hmem : ∀ g ∈ c.stretchOf (c.graph.L k), g.2 ∈ c.rtrees := by
    intro t ht
    cases hl : c.stretches.lookup (c.graph.L k) with
    | none => simp [Record.stretchOf, hl] at ht
    | some l =>
      simp only [Record.stretchOf, hl, Option.getD_some] at ht
      obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.mp hl
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c.graph.L k, l), by rw [e]; simp, ?_⟩)
      exact List.mem_map_of_mem ht
  have hps : intervalPieces (c.stretchOf (c.graph.L k)) = (c.passMoved k).map c.wlpItemPair :=
    (Record.intervalPieces_wlpItemPair hS.keysNodup hmem).symm
  obtain ⟨f, hf, pre, post, he⟩ := hs.face_a
  have hn := face_nodup hS hf
  have hl : f.2.1.length = f.1.length := hS.facesNodup.2.2 f hf
  have htwo := faceReading_adjacent_entries he hn hl
  have hamem : c.passA k ∈ f.1 := by rw [he]; simp
  have hbmem : c.passB k ∈ f.1 := by rw [he]; simp
  have hst : c.passMoved k <+: faceItems f (c.passA k) := by
    have := stretch_prefix hS hf hamem
    rwa [passR_a hs, stretchItems_lk] at this
  refine ⟨hs.pieces_ne, ⟨f, hf, ?_⟩, ?_⟩
  · rw [hps]
    exact (hst.isInfix.trans ((List.infix_append _ _ []).trans (by simpa using htwo))).map _
  · rintro ⟨κ, p, inv⟩ hx
    have hx' : c.passFound k = some (κ, p, inv) := hx
    obtain ⟨f', hf', hb', l, hlb⟩ := hs.near κ p inv hx'
    have e' := face_unique hS hf' hf hb' hbmem
    subst e'
    obtain ⟨v, hv, hcc, -, -⟩ := passFound_spec hS hx'
    have hki : (κ, inv) ∈ v.2.crossingsKI := by
      rw [← RTree.crossT_ki]
      exact List.mem_map_of_mem (f := fun c => (c.1, c.2.2)) (RTree.cornerCrossing_mem_crossT _ v.2 hcc)
    have hvt : v.2 ∈ c.rtrees := List.mem_append_left _ (List.mem_map_of_mem hv)
    have hhead := Record.passHead_of_mem hS.keysNodup hvt hki
    obtain ⟨t, ht⟩ := hst
    refine ⟨f', hf', ?_⟩
    have hin : [(⟨κ, some false, p⟩ : RItem)] ++ c.passMoved k <:+: Record.faceReading f' := by
      refine List.IsInfix.trans ?_ htwo
      rw [hlb, ← ht]
      exact ⟨l, t, by simp⟩
    have hm := hin.map c.wlpItemPair
    rw [List.map_append, List.map_singleton, Record.wlpItemPair_near hhead] at hm
    rw [hps]
    exact hm

end SymPlGH.Paper.Section14Record
