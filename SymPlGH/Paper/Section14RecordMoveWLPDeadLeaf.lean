module

public import SymPlGH.Paper.Section14RecordMoveWLPRunInvShape

/-!
# The unshaded doubled leaf with an empty leaf tree, on records (Lemma 14.11, Lemma 14.23)

When the tree of the leaf vertex is an empty equality tensor (the leaf carries no readout and its white corner no
leg), the hanging tree it would give in the stretch on the edge before `P_z` is a ghost, which the cleaning of the
state removes. The record after the move then leaves it out (`wlpDead`): the stretches are those of the move with the
two stretches of the edges of the leaf only (`Record.leafStretchesDead`). Nothing else changes.

* `wlpDead_rtrees`: the trees are those after the move without one empty equality tensor;
* `wlpDead_counts`: the dart code, the exponent, the program, the expressions, the forms, the faces and the vertex
  trees are kept, and so are the leaves, corner leaves, readout leaves and crossings of the trees;
* `wlpDead_stageInv`, `wlpDead_formsSound`: the invariants between the stages and the sound forms are kept;
* `wlpDeadStep_counts`, `wlpDeadStep_treeReadouts_le`: the counts of the move hold for the move with the empty leaf
  tree left out.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-- An empty equality tensor. -/
def RTree.isEmptyEq : RTree → Bool
  | .equality .nil => true
  | _ => false

theorem RTree.isEmptyEq_iff (t : RTree) : t.isEmptyEq = true ↔ t = .equality .nil := by
  rcases t with ⟨_ | _⟩ | _ | _ | _ <;> simp [RTree.isEmptyEq]

/-- **The stretches after the move with an empty leaf tree**: the stretches of the two edges of the leaf end the
stretch on the edge before `P_z`. -/
def Record.leafStretchesDead (r : Record) (d : ℕ) : List (ℕ × List (Bool × RTree)) :=
  ((List.range r.graph.count).filter fun i => r.graph.leafKeep d i && r.graph.shadedAt i).map fun i =>
    (r.graph.leafRank d i, if i = r.graph.R (r.graph.leafKi d) then
      r.stretchAt i ++ (r.stretchAt (r.graph.R d) ++ r.stretchAt (r.graph.L d)) else r.stretchAt i)

/-- **The record after the move at an unshaded doubled leaf**, the empty leaf tree left out of the stretches. -/
def wlpDead (r : Record) (d : ℕ) (r' : Record) : Record :=
  { r' with stretches := if (r.vertexTreeAt d).isEmptyEq then r.leafStretchesDead d else r'.stretches }

variable {K : RecordKit} {letters : List ℕ} {Kt : SymPlGH.Decision.Even.Open.OpenKit} {bank : Bool → ℕ → Prop}
  {Gen : NVal → Prop} {ops : KitFormOps K Kt letters bank Gen} {lk : LeafEmission} {r r' : Record} {d : ℕ}

theorem wlpDead_live (h : r.vertexTreeAt d ≠ .equality .nil) : wlpDead r d r' = r' := by
  have hf : (r.vertexTreeAt d).isEmptyEq = false := by
    cases e : (r.vertexTreeAt d).isEmptyEq
    · rfl
    · exact absurd ((RTree.isEmptyEq_iff _).mp e) h
  simp only [wlpDead, hf, Bool.false_eq_true, ite_false]

theorem wlpDead_dead (h : r.vertexTreeAt d = .equality .nil) :
    wlpDead r d r' = { r' with stretches := r.leafStretchesDead d } := by
  simp only [wlpDead, (RTree.isEmptyEq_iff _).mpr h, ite_true]

/-- The fields other than the stretches are kept. -/
theorem wlpDead_fields :
    (wlpDead r d r').graph = r'.graph ∧ (wlpDead r d r').q = r'.q ∧ (wlpDead r d r').program = r'.program ∧
      (wlpDead r d r').exprs = r'.exprs ∧ (wlpDead r d r').forms = r'.forms ∧ (wlpDead r d r').faces = r'.faces ∧
      (wlpDead r d r').vertexTrees = r'.vertexTrees := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The trees -/

theorem leafStretchesDead_trees (r : Record) (d : ℕ) :
    (r.leafStretchesDead d).flatMap (fun s => s.2.map Prod.snd) =
      ((r.graph.leafKept d).flatMap fun i => if i = r.graph.R (r.graph.leafKi d) then
        r.stretchAt i ++ (r.stretchAt (r.graph.R d) ++ r.stretchAt (r.graph.L d)) else r.stretchAt i).map Prod.snd := by
  rw [Record.leafStretchesDead, List.flatMap_map, List.map_flatMap]

theorem leafStretchesDead_fst (r : Record) (d : ℕ) :
    (r.leafStretchesDead d).map Prod.fst = (r.leafStretches d).map Prod.fst := by
  simp only [Record.leafStretchesDead, Record.leafStretches, List.map_map]
  rfl

/-- Lookups in two lists with the same keys and the same items for each key. -/
theorem lookup_items_congr (g : ℕ → ℕ) (A B : ℕ → List (Bool × RTree)) :
    ∀ l : List ℕ, (∀ i ∈ l, (A i).flatMap (fun t => t.2.ritems) = (B i).flatMap (fun t => t.2.ritems)) → ∀ k,
      (((l.map fun i => (g i, A i)).lookup k).getD []).flatMap (fun t => t.2.ritems) =
        (((l.map fun i => (g i, B i)).lookup k).getD []).flatMap (fun t => t.2.ritems)
  | [], _, k => rfl
  | i :: l, h, k => by
    simp only [List.map_cons, List.lookup_cons]
    split
    · exact h i List.mem_cons_self
    · exact lookup_items_congr g A B l (fun j hj => h j (List.mem_cons_of_mem _ hj)) k

/-- The empty equality tensor in the trees after the move. -/
theorem wlpStep_rtrees_split (h : wlpStep ops lk r d = some r') (hS : LeafShape r d)
    (hnil : r.vertexTreeAt d = .equality .nil) :
    ∃ l₁ l₂, r'.rtrees = l₁ ++ .equality .nil :: l₂ ∧ (wlpDead r d r').rtrees = l₁ ++ l₂ := by
  obtain ⟨U, cz, th, -, -, hv, hst, -⟩ := wlpStep_parts h
  have hT := hS.trees
  set ki := r.graph.leafKi d
  have hmem : r.graph.R ki ∈ r.graph.leafKept d :=
    DartCode.mem_leafKept.mpr ⟨hT.fromMap.R_lt _ (DartCode.leafKi_lt hT.fromMap hT.dart), hT.keepBefore.1,
      hT.keepBefore.2⟩
  have hnd : (r.graph.leafKept d).Nodup := List.nodup_range.filter _
  obtain ⟨p, s, hps⟩ := List.append_of_mem hmem
  rw [hps] at hnd
  have hnp : r.graph.R ki ∉ p := fun hm =>
    (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (List.mem_append_left _ hm)
  have hns : r.graph.R ki ∉ s := fun hm =>
    (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1 (List.mem_append_right _ hm)
  set G : ℕ → List (Bool × RTree) := fun i => r.stretchAt i
  have ep : ∀ X : List (Bool × RTree), (p.flatMap fun i => if i = r.graph.R ki then G i ++ X else G i) =
      p.flatMap G := fun X => List.flatMap_congr fun i hi => by
    simp only [show i ≠ r.graph.R ki from fun e => hnp (by rw [← e]; exact hi), ite_false]
  have es : ∀ X : List (Bool × RTree), (s.flatMap fun i => if i = r.graph.R ki then G i ++ X else G i) =
      s.flatMap G := fun X => List.flatMap_congr fun i hi => by
    simp only [show i ≠ r.graph.R ki from fun e => hns (by rw [← e]; exact hi), ite_false]
  refine ⟨r'.vertexTrees.map Prod.snd ++ ((p.flatMap G).map Prod.snd ++ ((G (r.graph.R ki)).map Prod.snd ++
      (r.stretchAt (r.graph.R d)).map Prod.snd)), (r.stretchAt (r.graph.L d)).map Prod.snd ++ (s.flatMap G).map Prod.snd,
    ?_, ?_⟩
  · show r'.vertexTrees.map Prod.snd ++ r'.stretches.flatMap (fun s => s.2.map Prod.snd) = _
    rw [hst, leafStretches_trees, hps, List.flatMap_append, List.flatMap_cons, ep, es]
    simp only [show r.graph.R ki = r.graph.R (r.graph.leafKi d) from rfl, ite_true, Record.leafInterval, List.map_append, List.map_cons, List.append_assoc, List.cons_append, hnil, G]
  · rw [wlpDead_dead hnil]
    show r'.vertexTrees.map Prod.snd ++ (r.leafStretchesDead d).flatMap (fun s => s.2.map Prod.snd) = _
    rw [leafStretchesDead_trees, hps, List.flatMap_append, List.flatMap_cons, ep, es]
    simp only [show r.graph.R ki = r.graph.R (r.graph.leafKi d) from rfl, ite_true, List.map_append, List.append_assoc, G]

/-- The stretches after the move with the empty leaf tree left out have the keys of those of the move. -/
theorem wlpStep_dead_fst (h : wlpStep ops lk r d = some r') :
    (wlpDead r d r').stretches.map Prod.fst = r'.stretches.map Prod.fst := by
  obtain ⟨U, cz, th, -, -, -, hst, -⟩ := wlpStep_parts h
  unfold wlpDead
  split
  · show (r.leafStretchesDead d).map Prod.fst = _
    rw [hst, leafStretchesDead_fst]
  · rfl

/-- The stretches after the move with the empty leaf tree left out have the items of those of the move. -/
theorem wlpStep_dead_stretchItems (h : wlpStep ops lk r d = some r') (k : ℕ) :
    (wlpDead r d r').stretchItems k = r'.stretchItems k := by
  obtain ⟨U, cz, th, -, -, -, hst, -⟩ := wlpStep_parts h
  unfold wlpDead
  split
  · rename_i hn
    have hnil := (RTree.isEmptyEq_iff _).mp hn
    show (((r.leafStretchesDead d).lookup k).getD []).flatMap _ = (((r'.stretches).lookup k).getD []).flatMap _
    rw [hst]
    refine lookup_items_congr _ _ _ _ (fun i _ => ?_) k
    split
    · simp [Record.leafInterval, hnil, RTree.ritems, RForest.ritems, List.flatMap_append]
    · rfl
  · rfl

/-! ## The invariants -/

section Transfer

theorem Record.below_congr {a b : Record} (h : a.exprs = b.exprs) : ∀ n i, a.below n i = b.below n i
  | 0, _ => rfl
  | n + 1, i => by
    simp only [Record.below, h]
    congr 1
    exact List.flatMap_congr fun j _ => Record.below_congr h n j

variable {r₀ : Record} {S : List (ℕ × List (Bool × RTree))} {l₁ l₂ : List RTree}

theorem flatMap_nilEq {β : Type} (f : RTree → List β) (hf : f (.equality .nil) = []) :
    (l₁ ++ .equality .nil :: l₂).flatMap f = (l₁ ++ l₂).flatMap f := by
  simp [List.flatMap_append, hf]

theorem sum_nilEq (f : RTree → ℕ) (hf : f (.equality .nil) = 0) :
    ((l₁ ++ .equality .nil :: l₂).map f).sum = ((l₁ ++ l₂).map f).sum := by
  simp [List.sum_append, hf]

theorem reduceOption_nilEq (k : ℕ) :
    ((l₁ ++ .equality .nil :: l₂).map (RTree.invOf k)).reduceOption = ((l₁ ++ l₂).map (RTree.invOf k)).reduceOption := by
  have e : RTree.invOf k (.equality .nil) = none := rfl
  simp only [List.map_append, List.map_cons, List.reduceOption_append, e, List.reduceOption_cons_of_none]

variable (h₁ : r₀.rtrees = l₁ ++ .equality .nil :: l₂) (h₂ : ({ r₀ with stretches := S } : Record).rtrees = l₁ ++ l₂)
include h₁ h₂

theorem rtrees_flatMap_nilEq {β : Type} (f : RTree → List β) (hf : f (.equality .nil) = []) :
    ({ r₀ with stretches := S } : Record).rtrees.flatMap f = r₀.rtrees.flatMap f := by
  rw [h₁, h₂, flatMap_nilEq f hf]

theorem rtrees_sum_nilEq (f : RTree → ℕ) (hf : f (.equality .nil) = 0) :
    (({ r₀ with stretches := S } : Record).rtrees.map f).sum = (r₀.rtrees.map f).sum := by
  rw [h₁, h₂, sum_nilEq f hf]

theorem mem_rtrees_nilEq {t : RTree} (ht : t ∈ ({ r₀ with stretches := S } : Record).rtrees) : t ∈ r₀.rtrees := by
  rw [h₂] at ht
  rw [h₁]
  simp only [List.mem_append, List.mem_cons] at ht ⊢
  tauto

theorem itemWord_nilEq : ({ r₀ with stretches := S } : Record).itemWord = r₀.itemWord := by
  funext it
  unfold Record.itemWord
  rw [h₂, h₁, reduceOption_nilEq]

/-- **The invariants between the stages are kept** when an empty equality tensor leaves the stretches, the keys and
the items of the stretches kept. -/
theorem StageInv.of_nilEq (hI : StageInv K letters r₀)
    (hfst : S.map Prod.fst = r₀.stretches.map Prod.fst)
    (hit : ∀ k, ({ r₀ with stretches := S } : Record).stretchItems k = r₀.stretchItems k) :
    StageInv K letters ({ r₀ with stretches := S } : Record) := by
  have hmem := fun t => mem_rtrees_nilEq (t := t) h₁ h₂
  have hck : ({ r₀ with stretches := S } : Record).crossingKeys = r₀.crossingKeys :=
    rtrees_flatMap_nilEq h₁ h₂ RTree.crossingKeys rfl
  have hrk : ({ r₀ with stretches := S } : Record).readoutKeys = r₀.readoutKeys :=
    rtrees_flatMap_nilEq h₁ h₂ RTree.readoutKeys rfl
  have hiw := itemWord_nilEq h₁ h₂
  have hkey : ∀ s ∈ S, ∃ s' ∈ r₀.stretches, s'.1 = s.1 := by
    intro s hs
    have : s.1 ∈ r₀.stretches.map Prod.fst := by rw [← hfst]; exact List.mem_map_of_mem hs
    obtain ⟨s', hs', e⟩ := List.mem_map.mp this
    exact ⟨s', hs', e⟩
  refine ⟨hI.backward, fun t ht => hI.treesBelow t (hmem t ht), fun t ht => hI.fit t (hmem t ht), ?_, hI.typed,
    hI.exprsBelow, hI.exprLinear, hI.exprBackward, hI.contentsFree, hI.contentItems, ⟨?_, fun s hs => ?_⟩,
    hI.facesNodup, ?_, hI.wordsNonempty, hI.formItems, hI.mapsFree, hI.formsNodup, hI.formsInBanks, hI.formsGen,
    hI.exprTyped, ?_, hI.fixedArity, hI.programOn, ?_, hI.vertexLeaves, fun s hs => ?_, ?_, ?_, ?_⟩
  · refine ⟨hI.keyed.1, fun i hi => ?_⟩
    rw [hck, hrk]
    exact hI.keyed.2 i hi
  · show (S.map Prod.fst).Nodup
    rw [hfst]; exact hI.stretchesKeyed.1
  · obtain ⟨s', hs', e⟩ := hkey s hs
    rw [← e]; exact hI.stretchesKeyed.2 s' hs'
  · show (({ r₀ with stretches := S } : Record).rtrees.flatMap RTree.keys).Nodup
    rw [rtrees_flatMap_nilEq h₁ h₂ RTree.keys rfl]; exact hI.keysNodup
  · intro f hf a ha
    show ({ r₀ with stretches := S } : Record).stretchItems _ <+: _
    rw [hit]; exact hI.entriesStart f hf a ha
  · intro it hit'
    show it ∈ ({ r₀ with stretches := S } : Record).rtrees.flatMap RTree.ritems
    rw [rtrees_flatMap_nilEq h₁ h₂ RTree.ritems rfl]; exact hI.itemsOfTrees it hit'
  · obtain ⟨s', hs', e⟩ := hkey s hs
    rw [← e]; exact hI.stretchesShaded s' hs'
  · intro f hf
    rw [hiw]; exact hI.contentLetters f hf
  · have hb : ({ r₀ with stretches := S } : Record).below = r₀.below := funext fun n => funext fun i =>
      Record.below_congr (a := ({ r₀ with stretches := S } : Record)) (b := r₀) rfl n i
    unfold Record.BelowSep
    rw [hb]; exact hI.belowSep
  · intro f hf
    rw [hiw]; exact hI.contentWord f hf

end Transfer

/-- **The move with the empty leaf tree left out keeps the trees but one empty equality tensor.** -/
theorem wlpDead_rtrees (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    ∃ l₁ l₂, (r'.rtrees = l₁ ++ .equality .nil :: l₂ ∧ (wlpDead r d r').rtrees = l₁ ++ l₂) ∨
      (r'.rtrees = l₁ ∧ (wlpDead r d r').rtrees = l₁) := by
  by_cases hnil : r.vertexTreeAt d = .equality .nil
  · obtain ⟨l₁, l₂, e₁, e₂⟩ := wlpStep_rtrees_split h hS hnil
    exact ⟨l₁, l₂, .inl ⟨e₁, e₂⟩⟩
  · exact ⟨r'.rtrees, [], .inr ⟨rfl, by rw [wlpDead_live hnil]⟩⟩

/-- **The counts after the move with the empty leaf tree left out**: the leaves, corner leaves, readout leaves and
crossings of the trees are those after the move. -/
theorem wlpDead_counts (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) :
    (wlpDead r d r').treeLeaves = r'.treeLeaves ∧ (wlpDead r d r').treeCorners = r'.treeCorners ∧
      (wlpDead r d r').treeReadouts = r'.treeReadouts ∧ (wlpDead r d r').treeCrossings = r'.treeCrossings := by
  by_cases hnil : r.vertexTreeAt d = .equality .nil
  · obtain ⟨l₁, l₂, e₁, e₂⟩ := wlpStep_rtrees_split h hS hnil
    rw [wlpDead_dead hnil] at e₂ ⊢
    exact ⟨rtrees_sum_nilEq e₁ e₂ RTree.leaves rfl, rtrees_sum_nilEq e₁ e₂ RTree.corners rfl,
      rtrees_sum_nilEq e₁ e₂ RTree.readouts rfl, rtrees_sum_nilEq e₁ e₂ RTree.crossings rfl⟩
  · rw [wlpDead_live hnil]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The invariants between the stages are kept** by leaving the empty leaf tree out. -/
theorem wlpDead_stageInv (h : wlpStep ops lk r d = some r') (hS : LeafShape r d) (hI : StageInv K letters r') :
    StageInv K letters (wlpDead r d r') := by
  by_cases hnil : r.vertexTreeAt d = .equality .nil
  · obtain ⟨l₁, l₂, e₁, e₂⟩ := wlpStep_rtrees_split h hS hnil
    have hf := wlpStep_dead_fst h
    have hi := wlpStep_dead_stretchItems h
    rw [wlpDead_dead hnil] at e₂ hf hi ⊢
    exact StageInv.of_nilEq e₁ e₂ hI hf hi
  · rw [wlpDead_live hnil]; exact hI

/-- **The sound forms are kept** by leaving the empty leaf tree out. -/
theorem wlpDead_formsSound {Kt' : SymPlGH.Decision.Even.Open.OpenKit} (h : r'.FormsSound K Kt') :
    (wlpDead r d r').FormsSound K Kt' := h

/-! ## The move with the empty leaf tree left out -/

theorem wlpDeadStep_some (h : (wlpStep ops lk r d).map (wlpDead r d) = some r') :
    ∃ r₀, wlpStep ops lk r d = some r₀ ∧ r' = wlpDead r d r₀ := by
  rcases h' : wlpStep ops lk r d with _ | r₀
  · rw [h'] at h; cases h
  · rw [h', Option.map_some, Option.some.injEq] at h
    exact ⟨r₀, rfl, h.symm⟩

/-- **The counts after the move** with the empty leaf tree left out (as `wlpStep_counts`). -/
theorem wlpDeadStep_counts (hI : StageInv K letters r) (h : (wlpStep ops lk r d).map (wlpDead r d) = some r')
    (hS : LeafShape r d) :
    r'.treeLeaves ≤ r.treeLeaves ∧ r'.graph.count + 4 = r.graph.count ∧ r'.q = r.q ∧
      (2 * (r.treeCorners + r.vertexTrees.length) = r.graph.count →
        2 * (r'.treeCorners + r'.vertexTrees.length) = r'.graph.count) := by
  obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some h
  obtain ⟨c₁, c₂, c₃, c₄⟩ := wlpStep_counts hI h₀ hS
  obtain ⟨k₁, k₂, -, -⟩ := wlpDead_counts h₀ hS
  obtain ⟨f₁, f₂, -, -, -, -, f₇⟩ := wlpDead_fields (r := r) (d := d) (r' := r₀)
  rw [k₁, k₂, f₁, f₂, f₇]
  exact ⟨c₁, c₂, c₃, c₄⟩

/-- **The move adds at most one readout leaf** with the empty leaf tree left out. -/
theorem wlpDeadStep_treeReadouts_le (hI : StageInv K letters r) (h : (wlpStep ops lk r d).map (wlpDead r d) = some r')
    (hS : LeafShape r d) : r'.treeReadouts ≤ r.treeReadouts + 1 := by
  obtain ⟨r₀, h₀, rfl⟩ := wlpDeadStep_some h
  rw [(wlpDead_counts h₀ hS).2.2.1]
  exact wlpStep_treeReadouts_le hI h₀ hS

end SymPlGH.Paper.Section14Record
