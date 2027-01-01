module

public import SymPlGH.Paper.Section14RecordMoveShadedString
public import SymPlGH.Decision.Even.Open.BBLocal
public import SymPlGH.Decision.Even.Open.TreeReroot

/-!
# The grafts of a shaded bigon on records (Lemma 14.9)

At a shaded bigon with the corners `P_x` of its left vertex and `Q_y` of its right vertex, the corner `P_x` is carried
past the stretch `I` of its first edge, which leaves one crossing by the string of `I` on the leg of `x`; then the
hanging trees of the bigon, in the order `J I` of its trace, are removed from the front: a tree of the right side is
attached to the leg of `y` by an equality tensor, a tree of the left side to the leg of `x`, and the leg of `y` is
crossed by its string (proof of Lemma 14.9).

On a record the two grafts are trees of the record:

* `xgR`: the crossing by the node of the string of `I` (inverse passage), above the equality tensor of the trees of
  the left side;
* `ygR`: along `J I`, an equality tensor for each tree of the right side and a crossing by the node of the string of
  each tree of the left side.

Their trees of the diagram are the grafts `xgTree` and `ygTree` of the open state, when the names of the new
crossings are the new legs of the move and the moved trees read their renamed legs (`toCTree_xgR`, `toCTree_ygR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open

/-! ## Renamed legs -/

/-- **The naming read through a renaming** `σ` of the legs. -/
def renameNaming (σ : ℕ → ℕ) (nm : Naming) : Naming := fun κ s i => σ (nm κ s i)

theorem names_rename (σ : ℕ → ℕ) (nm : Naming) (key side start len : ℕ) :
    names (renameNaming σ nm) key side start len = (names nm key side start len).map σ := by
  simp [names, renameNaming, List.map_map, Function.comp_def]

theorem readoutC_rename (σ : ℕ → ℕ) (nm : Naming) (key k : ℕ) :
    ∀ (Xs : List Word) (start len : ℕ),
      readoutC (renameNaming σ nm) key k Xs start len = (readoutC nm key k Xs start len).mapLegs σ
  | [], start, len => by simp only [readoutC, CTree.mapLegs, names_rename]
  | X :: Xs, start, len => by
    simp only [readoutC, CTree.mapLegs, names_rename, readoutC_rename σ nm key k Xs]

mutual
/-- **The tree of the diagram under a renamed naming** is the tree with its legs renamed. -/
theorem RTree.toCTree_rename (ws : WordProgram) (σ : ℕ → ℕ) (nm : Naming) :
    ∀ t : RTree, t.toCTree ws (renameNaming σ nm) = (t.toCTree ws nm).mapLegs σ
  | .equality cs => by simp only [RTree.toCTree, CTree.mapLegs, RForest.toCForest_rename ws σ nm cs]
  | .crossing key p inv c => by
    simp only [RTree.toCTree, CTree.mapLegs, names_rename, RTree.toCTree_rename ws σ nm c]
  | .readout key k p d => by simp only [RTree.toCTree, readoutC_rename]
  | .corner c => rfl

/-- The forest of the diagram under a renamed naming. -/
theorem RForest.toCForest_rename (ws : WordProgram) (σ : ℕ → ℕ) (nm : Naming) :
    ∀ cs : RForest, cs.toCForest ws (renameNaming σ nm) = (cs.toCForest ws nm).mapLegs σ
  | .nil => rfl
  | .cons t rest => by
    simp only [RForest.toCForest, CForest.mapLegs, RTree.toCTree_rename ws σ nm t,
      RForest.toCForest_rename ws σ nm rest]
end

/-! ## Forests from lists -/

/-- The forest of a list of trees. -/
def RForest.ofListS : List RTree → RForest
  | [] => .nil
  | t :: ts => .cons t (RForest.ofListS ts)

theorem RForest.toCForest_ofListS (ws : WordProgram) (nm : Naming) :
    ∀ ts : List RTree, (RForest.ofListS ts).toCForest ws nm = CForest.ofList (ts.map fun t => t.toCTree ws nm)
  | [] => rfl
  | t :: ts => by
    simp only [RForest.ofListS, RForest.toCForest, List.map_cons, CForest.ofList, RForest.toCForest_ofListS ws nm ts]

/-! ## Hanging trees read as fringes -/

/-- The hanging trees of a stretch, read as trees of the diagram. -/
def stretchC (ws : WordProgram) (nm : Naming) (fs : List (Bool × RTree)) : List (Bool × CTree) :=
  fs.map fun f => (f.1, f.2.toCTree ws nm)

theorem lFringes_stretchC (ws : WordProgram) (nm : Naming) (fs : List (Bool × RTree)) :
    lFringes (stretchC ws nm fs) = stretchC ws nm (fs.filter fun f => !f.1) := by
  simp [lFringes, stretchC, List.filter_map, Function.comp_def]

/-! ## The graft at `P_x` -/

/-- **The graft at the corner `P_x`** on a record: the crossing with key `key` by the node `p` of the string of `I`,
by the inverse passage, above the equality tensor of the trees of the left side of `J I`. -/
def xgR (key : ℕ) (p : Option ℕ) (fs : List (Bool × RTree)) : RTree :=
  match p with
  | some p => .crossing key p true (.equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd)))
  | none => .equality (RForest.ofListS ((fs.filter fun f => !f.1).map Prod.snd))

/-- **The graft at `P_x` of a record is the graft of the open state.** -/
theorem toCTree_xgR (ws : WordProgram) (nm nm' : Naming) (key p : ℕ) (fs : List (Bool × RTree)) (WI : Word)
    (zI zpx : List ℕ) (ρ : ℕ → ℕ) (hw : ws.word p = WI)
    (hnear : names nm' key nearSide 0 WI.length = zI) (hfar : names nm' key farSide 0 WI.length = zpx.reverse)
    (hl : ∀ f ∈ fs, f.1 = false → f.2.toCTree ws nm' = (f.2.toCTree ws nm).mapLegs ρ) :
    (xgR key (some p) fs).toCTree ws nm' = xgTree WI zI zpx (stretchC ws nm fs) ρ := by
  have hc : crossWord ws p true = WordNode.dualWord WI := by simp [crossWord, hw]
  have hlen : (crossWord ws p true).length = WI.length := by rw [hc, dualWord_length]
  simp only [xgR, RTree.toCTree]
  rw [hlen, hnear, hfar, hc]
  simp only [xgTree, xgCopy]
  rw [lFringes_stretchC]
  simp only [RForest.toCForest_ofListS, stretchC, List.map_map]
  refine congrArg (CTree.strip _ _ _) (congrArg CTree.copy (congrArg CForest.ofList (List.map_congr_left fun f hf => ?_)))
  have hf' := List.mem_filter.mp hf
  exact hl f hf'.1 (by simpa using hf'.2)

/-! ## The graft at `Q_y` -/

/-- **The graft at the corner `Q_y`** on a record: along the hanging trees `J I`, an equality tensor for each tree of
the right side, a crossing by the node of its string for each tree of the left side (keys and nodes in order). -/
def ygR : List (Bool × RTree) → List ℕ → List (Option ℕ) → RTree
  | [], _, _ => .equality .nil
  | f :: fs, keys, nodes =>
    if f.1 then .equality (.cons f.2 (.cons (ygR fs keys nodes) .nil))
    else match nodes.headD none with
      | some p => .crossing (keys.headD 0) p true (ygR fs keys.tail nodes.tail)
      | none => ygR fs keys.tail nodes.tail

/-- **The names of the graft at `Q_y`**: a tree of the right side reads its legs renamed to the next legs of `zs`; the
crossing of a tree of the left side reads the next legs of `zs` on its near side and the next legs of `zLs`, reversed,
on its far side, and its node has the string of the tree. -/
def YgOK (Kt : OpenKit) (ws : WordProgram) (nm nm' : Naming) :
    List (Bool × RTree) → List ℕ → List (Option ℕ) → List ℕ → List ℕ → Prop
  | [], _, _, _, _ => True
  | f :: fs, keys, nodes, zs, zLs =>
    if f.1 then
      f.2.toCTree ws nm' = (f.2.toCTree ws nm).mapLegs
        (renameTo (f.2.toCTree ws nm).legs (zs.take (f.2.toCTree ws nm).legs.length)) ∧
      YgOK Kt ws nm nm' fs keys nodes (zs.drop (f.2.toCTree ws nm).legs.length) zLs
    else
      ∃ p, nodes.headD none = some p ∧
      ws.word p = (f.2.toCTree ws nm).word (Kt.strand false) ∧
      names nm' (keys.headD 0) nearSide 0 (ws.word p).length =
        zs.take (f.2.toCTree ws nm).legs.length ∧
      names nm' (keys.headD 0) farSide 0 (ws.word p).length =
        (zLs.take (f.2.toCTree ws nm).legs.length).reverse ∧
      YgOK Kt ws nm nm' fs keys.tail nodes.tail (zs.drop (f.2.toCTree ws nm).legs.length)
        (zLs.drop (f.2.toCTree ws nm).legs.length)

/-- **The graft at `Q_y` of a record is the graft of the open state.** -/
theorem toCTree_ygR (Kt : OpenKit) (ws : WordProgram) (nm nm' : Naming) :
    ∀ (fs : List (Bool × RTree)) (keys : List ℕ) (nodes : List (Option ℕ)) (zs zLs : List ℕ),
      YgOK Kt ws nm nm' fs keys nodes zs zLs →
      (ygR fs keys nodes).toCTree ws nm' = ygTree Kt (stretchC ws nm fs) zs zLs
  | [], _, _, _, _, _ => rfl
  | f :: fs, keys, nodes, zs, zLs, h => by
    rw [show stretchC ws nm (f :: fs) = (f.1, f.2.toCTree ws nm) :: stretchC ws nm fs from rfl]
    by_cases hf : f.1 = true
    · simp only [YgOK, hf, ite_true] at h
      simp only [ygR, hf, ite_true, RTree.toCTree, RForest.toCForest]
      rw [h.1, toCTree_ygR Kt ws nm nm' fs keys nodes _ zLs h.2]
      simp only [ygTree, hf, ite_true]
    · have hf' : f.1 = false := by simpa using hf
      simp only [YgOK, hf', Bool.false_eq_true, ite_false] at h
      obtain ⟨p, hp, hw, hn, hfa, hr⟩ := h
      have hc : crossWord ws p true = WordNode.dualWord ((f.2.toCTree ws nm).word (Kt.strand false)) := by
        simp only [crossWord, ite_true]; rw [hw]
      have hlen : (crossWord ws p true).length = (ws.word p).length :=
        length_crossWord ws _ true
      simp only [ygR, hf', Bool.false_eq_true, ite_false, hp, RTree.toCTree]
      rw [hlen, hn, hfa, hc, toCTree_ygR Kt ws nm nm' fs keys.tail nodes.tail _ _ hr]
      simp only [ygTree, hf', Bool.false_eq_true, ite_false]

end SymPlGH.Paper.Section14Record
