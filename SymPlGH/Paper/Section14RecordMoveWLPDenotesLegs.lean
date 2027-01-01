module

public import SymPlGH.Paper.Section14RecordMoveWLPDenotesParts
public import SymPlGH.Paper.Section14RecordMoveWLPFaceFacts

/-!
# The legs and the leaves of the trees around the move at an unshaded doubled leaf (Lemma 14.11)

The trees of the record before the move are, up to order, the tree of the hub, the trees of the other vertices, the
hanging trees of the kept stretches and the hanging trees of the leaf (`wlp_rtrees_split`); after the move the tree
of the hub is replaced (`hubAfter_legs`, `hubAfter_leaves`). The legs of the hanging trees of the leaf are the legs of
the interval (`interval_tree_legs`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-- **The legs of the tree of the hub after the move.** -/
theorem hubAfter_toCTree_legs (ws : WordProgram) (nm : Naming) (n : List ℕ) (th : RForest) (ro : Option (ℕ × ℕ × ℕ))
    (hro : (ro = none ∧ n = []) ∨ ∃ key k p, ro = some (key, k, p) ∧
      (RTree.readout key k p 0).toCTree ws nm = .decoder k n) :
    ((hubAfter ro th).toCTree ws nm).legs = n ++ (th.toCForest ws nm).legs := by
  rcases hro with ⟨rfl, rfl⟩ | ⟨key, k, p, rfl, hr⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩
    · rfl
    · simp [hubAfter, RForest.toCForest, CForest.legs]
    · rfl
  · rcases th with _ | ⟨t, rest⟩
    · show ((RTree.readout key k p 0).toCTree ws nm).legs = _
      rw [hr]; simp [CTree.legs, RForest.toCForest, CForest.legs]
    · show (CTree.copy (.cons ((RTree.readout key k p 0).toCTree ws nm) ((RForest.cons t rest).toCForest ws nm))).legs = _
      rw [hr]; rfl

/-- **The leaves of the tree of the hub after the move.** -/
theorem hubAfter_toCTree_leaves (ws : WordProgram) (nm : Naming) (n : List ℕ) (th : RForest) (ro : Option (ℕ × ℕ × ℕ))
    (hro : (ro = none ∧ n = []) ∨ ∃ key k p, ro = some (key, k, p) ∧
      (RTree.readout key k p 0).toCTree ws nm = .decoder k n) :
    ((hubAfter ro th).toCTree ws nm).leaves = (th.toCForest ws nm).leaves := by
  rcases hro with ⟨rfl, -⟩ | ⟨key, k, p, rfl, hr⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩
    · rfl
    · simp [hubAfter, RForest.toCForest, CForest.leaves]
    · rfl
  · rcases th with _ | ⟨t, rest⟩
    · show ((RTree.readout key k p 0).toCTree ws nm).leaves = _
      rw [hr]; rfl
    · show (CTree.copy (.cons ((RTree.readout key k p 0).toCTree ws nm) ((RForest.cons t rest).toCForest ws nm))).leaves = _
      rw [hr]; simp [CTree.leaves, CForest.leaves]

/-- The trees of the diagram of a record are the trees of the record, read. -/
theorem ctrees_eq_rtrees_map (r : Record) (nm : Naming) :
    r.ctrees nm = r.rtrees.map fun t => t.toCTree r.program nm := by
  simp [Record.ctrees, Record.rtrees, List.map_flatMap, Function.comp_def]

/-- **The legs of the hanging trees** that match fringe trees are the legs of the fringe trees. -/
theorem fringe_tree_legs {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {fs : List (Bool × CTree)} {ts : List (Bool × RTree)}, List.Forall₂ (FringeRel Kt ws nm) fs ts →
      ts.flatMap (fun t => (t.2.toCTree ws nm).legs) = fs.flatMap fun f => f.2.legs
  | [], [], _ => rfl
  | f :: fs, t :: ts, List.Forall₂.cons h hs => by
    rw [List.flatMap_cons, List.flatMap_cons, fringe_tree_legs hs, h.2.1.legs]

/-- The leaves of hanging trees that match fringe trees without leaves. -/
theorem fringe_tree_leaves {Kt : OpenKit} {ws : WordProgram} {nm : Naming} :
    ∀ {fs : List (Bool × CTree)} {ts : List (Bool × RTree)}, List.Forall₂ (FringeRel Kt ws nm) fs ts →
      (∀ f ∈ fs, f.2.leaves = []) → ts.flatMap (fun t => (t.2.toCTree ws nm).leaves) = []
  | [], [], _, _ => rfl
  | f :: fs, t :: ts, List.Forall₂.cons h hs, hl => by
    rw [List.flatMap_cons, fringe_tree_leaves hs fun g hg => hl g (List.mem_cons_of_mem _ hg), ← h.2.1.leaves,
      hl f List.mem_cons_self]
    rfl

/-- **The hanging trees after the move**, up to order: those of the kept stretches and those of the leaf. -/
theorem wlp_leafStretches_split {r : Record} {d : ℕ} (hT : LeafTrees r d)
    (hsh : r.graph.shadedAt (r.graph.R (r.graph.leafKi d)) = true) :
    ((r.leafStretches d).flatMap (fun s => s.2.map Prod.snd)).Perm
      (((r.graph.leafKept d).flatMap r.stretchAt).map Prod.snd ++ (r.leafInterval d).map Prod.snd) := by
  have hlt : r.graph.R (r.graph.leafKi d) < r.graph.count :=
    hT.fromMap.R_lt _ (DartCode.leafKi_lt hT.fromMap hT.dart)
  have hmem : r.graph.R (r.graph.leafKi d) ∈ r.graph.leafKept d :=
    DartCode.mem_leafKept.mpr ⟨hlt, hT.keepBefore.1, hsh⟩
  rw [leafStretches_trees]
  have p₁ := flatMap_ite_perm (r.graph.leafKept d) (List.nodup_range.filter _) (r.graph.R (r.graph.leafKi d))
    r.stretchAt (r.leafInterval d)
  rw [if_pos hmem] at p₁
  rw [← List.map_append]
  exact p₁.map _

/-- The word of the decoder of the readout leaf of (B2), if any. -/
def wlpRoWord (K : StrandKit) : Option (ℕ × ℕ × ℕ) → Word
  | some (_, k, _) => K.decWord k
  | none => []

/-- The readout leaf of (B2) as a readout leaf of a tree, if any. -/
def wlpRoLeaves : Option (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ)
  | some (key, k, p) => [(key, k, p, 0)]
  | none => []

/-- **The word of the tree of the hub after the move.** -/
theorem hubAfter_toCTree_word (K : StrandKit) (ws : WordProgram) (nm : Naming) (n : List ℕ) (th : RForest)
    (ro : Option (ℕ × ℕ × ℕ))
    (hro : (ro = none ∧ n = []) ∨ ∃ key k p, ro = some (key, k, p) ∧
      (RTree.readout key k p 0).toCTree ws nm = .decoder k n) :
    ((hubAfter ro th).toCTree ws nm).word K = wlpRoWord K ro ++ (th.toCForest ws nm).word K := by
  rcases hro with ⟨rfl, -⟩ | ⟨key, k, p, rfl, hr⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩
    · rfl
    · simp [hubAfter, RForest.toCForest, CForest.word, wlpRoWord]
    · rfl
  · rcases th with _ | ⟨t, rest⟩
    · show ((RTree.readout key k p 0).toCTree ws nm).word K = _
      rw [hr]; simp [CTree.word, RForest.toCForest, CForest.word, wlpRoWord]
    · show (CTree.copy (.cons ((RTree.readout key k p 0).toCTree ws nm) ((RForest.cons t rest).toCForest ws nm))).word K = _
      rw [hr]; rfl

/-- The readout leaves of the tree of the hub after the move. -/
theorem hubAfter_readoutLeaves (ro : Option (ℕ × ℕ × ℕ)) (th : RForest) :
    (hubAfter ro th).readoutLeaves = wlpRoLeaves ro ++ th.readoutLeaves := by
  rcases ro with _ | ⟨key, k, p⟩
  · rcases th with _ | ⟨t, _ | ⟨u, rest⟩⟩
    · rfl
    · simp [hubAfter, RForest.readoutLeaves, wlpRoLeaves]
    · rfl
  · rcases th with _ | ⟨t, rest⟩
    · rfl
    · rfl

/-- **The letters of a joined contour.** -/
theorem zip_letters_join (ltr : ℕ → Letter) {A B : List ℕ} {W V : Word} (hl : A.length = W.length)
    (hA : ∀ a ∈ A.zip W, ltr a.1 = a.2) (hB : ∀ a ∈ B.zip V, ltr a.1 = a.2) :
    ∀ a ∈ (A ++ B).zip (W ++ V), ltr a.1 = a.2 := by
  intro a ha
  rw [List.zip_append hl] at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hA a ha
  · exact hB a ha

/-- **The letters of a part of a contour.** -/
theorem zip_letters_right (ltr : ℕ → Letter) {A B : List ℕ} {W V : Word} (hl : A.length = W.length)
    (h : ∀ a ∈ (A ++ B).zip (W ++ V), ltr a.1 = a.2) : ∀ a ∈ B.zip V, ltr a.1 = a.2 :=
  fun a ha => h a (zip_append_right_mem hl ha)

theorem zip_letters_map (ltr : ℕ → Letter) (A : List ℕ) : ∀ a ∈ A.zip (A.map ltr), ltr a.1 = a.2 := by
  intro a ha
  induction A with
  | nil => simp at ha
  | cons x A ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rfl
    · exact ih ha

section Roots

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)
  (move : LeafAt c.S c.OuterP c.markedP pl.d)

include inv dat in
/-- **The names of the root corners after the move**: the hub, rooted at `P_i`, has the name of `P_j`; the other
vertices keep theirs. -/
theorem lp_root_names :
    (c.lpNext Kt move).strip.verts.map (fun v => (c.lpNext Kt move).strip.cname v.root) =
      c.cname (c.lpR₂ pl) :: pl.restV.map fun v => c.cname v.root := by
  have hverts : (c.lpNext Kt move).strip.verts = ((c.lpH' pl :: pl.restV).filterMap
      (VRec.pullTo (move.cut c.C).flag)).map stripV := rfl
  obtain ⟨yH, hyH⟩ := dat.surv_hub inv move (x := c.lpKi pl) List.mem_cons_self
  rw [hverts, List.filterMap_cons, pullTo_of_root (v := c.lpH' pl) hyH, List.map_cons, List.map_cons]
  congr 1
  · show c.lpCname pl ((move.cut c.C).flag yH) = _
    rw [hyH]
    unfold OState.lpCname
    rw [Function.update_self]
  · have key : ∀ l : List (VRec Dt), (∀ v ∈ l, v ∈ pl.restV) →
        ((l.filterMap (VRec.pullTo (move.cut c.C).flag)).map stripV).map
          (fun v => (c.lpNext Kt move).strip.cname v.root) = l.map fun v => c.cname v.root := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons v l ih =>
        intro hl
        have hv := hl v List.mem_cons_self
        obtain ⟨y, hy⟩ := dat.surv_rest inv move hv (x := v.root) List.mem_cons_self
        rw [List.filterMap_cons, pullTo_of_root (v := v) hy, List.map_cons, List.map_cons, List.map_cons,
          ih fun w hw => hl w (List.mem_cons_of_mem _ hw)]
        congr 1
        show c.lpCname pl ((move.cut c.C).flag y) = _
        rw [hy]
        unfold OState.lpCname
        rw [Function.update_of_ne (dat.rest_root_ne inv hv)]
    exact key pl.restV fun v hv => hv

end Roots

end SymPlGH.Paper.Section14Record
