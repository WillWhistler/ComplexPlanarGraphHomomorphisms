module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafPreBoxAlign
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsWrapL

/-!
# The runs of the shaded doubled leaf: the cups of the trees of the left side (Lemma
14.39(d))

In the face `W` of the shaded doubled leaf the cups of the strings of the trees of the left side are placed one tree
after the other, each nested in the middle of those before it, with the crossing of the tree joining the items of the
tree, moved next to the cup, to their old places, all within `W` (`Record.cupWrapIn`). The cups stand before the
stretch `J I` in the reading of `W` (`lo = true`, the leaf at `x`) or after it (`lo = false`, the leaf at `y`). The
record between two of these steps (`Record.SlLeftState`) reads in `W` (`slLeftRead`) a fixed part `Q₁`, the items moved
so far `A₁`, the near sides of their crossings, the last first, `B₁`, a fixed part `Q₂`, the stretch `J I` so far with
each tree of the left side replaced by the far side of its crossing `N₂`, the trees still to come and a fixed part `Q₃`
(for `lo = false` the block `A₁ B₁` stands after `Q₂`); its content is the content after the cups so far, with its
expansion. One more tree keeps the runs of the diagram and the record between two steps (`Record.SlLeftState.cup`), and
so do all of them (`Record.SlLeftState.run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-! ## The readings along the cups -/

/-- **The reading of `W` along the cups of the trees of the left side.** -/
def slLeftRead (lo : Bool) (Q₁ Q₂ Q₃ A₁ B₁ N₂ T : List RItem) : List RItem :=
  if lo then Q₁ ++ A₁ ++ B₁ ++ Q₂ ++ N₂ ++ T ++ Q₃ else Q₁ ++ N₂ ++ T ++ Q₂ ++ A₁ ++ B₁ ++ Q₃

/-- The items before the cups. -/
def slLeftSite (lo : Bool) (Q₁ Q₂ A₁ N₂ T : List RItem) : List RItem :=
  if lo then Q₁ ++ A₁ else Q₁ ++ N₂ ++ T ++ Q₂ ++ A₁

/-- The items after the cups. -/
def slLeftRest (lo : Bool) (Q₂ Q₃ B₁ N₂ T : List RItem) : List RItem :=
  if lo then B₁ ++ Q₂ ++ N₂ ++ T ++ Q₃ else B₁ ++ Q₃

/-- The items before the cup and the moved items. -/
def slLeftPre (lo : Bool) (Q₁ A₁ N₂ : List RItem) : List RItem := if lo then Q₁ ++ A₁ else Q₁ ++ N₂

/-- The items between the cup and the moved items. -/
def slLeftMid (lo : Bool) (Q₂ A₁ B₁ N₂ T : List RItem) : List RItem :=
  if lo then B₁ ++ Q₂ ++ N₂ else T ++ Q₂ ++ A₁

/-- The items after the cup and the moved items. -/
def slLeftPost (lo : Bool) (Q₃ B₁ T : List RItem) : List RItem := if lo then T ++ Q₃ else B₁ ++ Q₃

theorem slLeft_old (lo : Bool) (Q₁ Q₂ Q₃ A₁ B₁ N₂ Mv T : List RItem) :
    slLeftRead lo Q₁ Q₂ Q₃ A₁ B₁ N₂ (Mv ++ T) =
      cupInOld lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ T) Mv (slLeftPost lo Q₃ B₁ T) := by
  cases lo <;> simp [slLeftRead, slLeftPre, slLeftMid, slLeftPost, cupInOld]

theorem slLeft_new (lo : Bool) (Q₁ Q₂ Q₃ A₁ B₁ N₂ Mv T : List RItem) (K₀ Y : ℕ) :
    cupInNew lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ T) Mv (slLeftPost lo Q₃ B₁ T) K₀ Y =
      slLeftRead lo Q₁ Q₂ Q₃ (A₁ ++ Mv) (⟨K₀, some false, Y⟩ :: B₁) (N₂ ++ [⟨K₀, some true, Y⟩]) T := by
  cases lo <;> simp [slLeftRead, slLeftPre, slLeftMid, slLeftPost, cupInNew]

theorem slLeft_site (lo : Bool) (Q₁ Q₂ A₁ B₁ N₂ Mv T : List RItem) :
    cupInSite lo (slLeftPre lo Q₁ A₁ N₂) (slLeftMid lo Q₂ A₁ B₁ N₂ T) Mv = slLeftSite lo Q₁ Q₂ A₁ N₂ (Mv ++ T) := by
  cases lo <;> simp [slLeftSite, slLeftPre, slLeftMid, cupInSite]

theorem slLeft_rest (lo : Bool) (Q₂ Q₃ A₁ B₁ N₂ Mv T : List RItem) :
    cupInRest lo (slLeftMid lo Q₂ A₁ B₁ N₂ T) Mv (slLeftPost lo Q₃ B₁ T) = slLeftRest lo Q₂ Q₃ B₁ N₂ (Mv ++ T) := by
  cases lo <;> simp [slLeftRest, slLeftMid, slLeftPost, cupInRest]

/-! ## The nested cups of a prefix of the pieces -/

theorem slNestCups_append_getElem (ws : WordProgram) : ∀ (a b : List ℕ) (n c pos j : ℕ) (hj : j < a.length),
    (slNestCups ws (a ++ b) n c pos)[j]'(by rw [length_slNestCups]; simp; omega) =
      (slNestCups ws a n c pos)[j]'(by rw [length_slNestCups]; exact hj)
  | [], _, _, _, _, _, hj => absurd hj (by simp)
  | p :: a, b, n, c, pos, 0, _ => by simp [slNestCups_cons]
  | p :: a, b, n, c, pos, j + 1, hj => by
    simp only [List.cons_append, slNestCups_cons, List.getElem_cons_succ]
    exact slNestCups_append_getElem ws a b (n + 1) n _ j (by simpa using hj)

/-! ## The state -/

section Left

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}

variable (Cat K) in
/-- **The record while the cups of the trees of the left side are placed in `W`** (see the head of the file): the
trees `fs` are still to come, on the program `ws` after the strings so far, `k` keys are taken, and the pieces `Prev`
have their cups; the content before the cups of the left side has the target items `TL₁ TL₂`, cut where the cups go,
and the expansion `x₁`. -/
structure Record.SlLeftState (r Rc : Record) (d : ℕ) (lo : Bool) (Q₁ Q₂ Q₃ : List RItem) (TL₁ TL₂ : List Item)
    (x₁ : CExpr P.R.signature) (n₁ c₁ : ℕ) (s : Record) (fs : List (Bool × RTree)) (ws : WordProgram) (k : ℕ)
    (Prev : List ℕ) (A₁ B₁ N₂ : List RItem) (CrD : List (ℕ × RTree)) : Prop where
  wf : Record.WrapFacts Cat K s
  shape : s = { r.slRrE Rc d with vertexTrees := s.vertexTrees, faces := s.faces }
  vtrees : s.vertexTrees = r.sbRrTrees d ++ CrD
  flen : s.faces.length = r.faces.length
  ext : ∃ more, s.program = (leftNodes ws fs).2 ++ more
  endProg : (leftNodes ws fs).2 = (r.sbParts d).sL.2
  wsExt : ∃ more, ws = (r.sbParts d).sI.2 ++ more
  wsB : Backward ws
  noOcc : Record.NoOcc Cat K s ws.length (r.sbParts d).sL.2.length
  rd : Record.faceReading (s.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)) =
    slLeftRead lo Q₁ Q₂ Q₃ A₁ B₁ N₂ ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)))
  node : Record.faceContent s (Section14Record.faceOf r (r.graph.L d)) =
    if Prev = [] then c₁ else n₁ + Prev.length - 1
  exp : Record.ExpAt Cat K Rc (Record.faceContent s (Section14Record.faceOf r (r.graph.L d)))
    (Cat.chainE Rc.program x₁ (Cat.cupDatas Rc.program (TL₁, TL₂) Prev Prev.length))
    (TL₁ ++ fwdItems Prev ++ dualRevItems Prev ++ TL₂)
  slots : Cat.pLen s.program (Cat.ports s.program (TL₁ ++ fwdItems Prev)) =
    (Record.itemSlots Cat s (slLeftSite lo Q₁ Q₂ A₁ N₂
      ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d))))).length
  wordsA : itemsWord s.program (TL₁ ++ fwdItems Prev) =
    (slLeftSite lo Q₁ Q₂ A₁ N₂ ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)))).flatMap s.itemWord
  wordsB : itemsWord s.program (dualRevItems Prev ++ TL₂) =
    (slLeftRest lo Q₂ Q₃ B₁ N₂ ((stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)))).flatMap s.itemWord
  prevLt : ∀ q ∈ Prev, q < ws.length
  tlIn : ∀ it ∈ TL₁ ++ TL₂, it.InProgram (r.sbParts d).sI.2
  pieces : Prev ++ leftPieces ws fs = r.sbLeftPieces d
  keysI : ∀ it ∈ s.allItems, it.key < 2 * r.sbKeyBound + 1 + k
  keysC : ∀ x ∈ Record.crossingItems s, x.1 < 2 * r.sbKeyBound + 1 + k
  keysR : ∀ x ∈ Record.readoutItems s, x.1 < 2 * r.sbKeyBound
  key : ∀ {κ q q' : ℕ}, ((κ, q) ∈ Record.crossingItems s ∨ ∃ e, (κ, q, e) ∈ Record.readoutItems s) →
    ((κ, q') ∈ Record.crossingItems s ∨ ∃ e, (κ, q', e) ∈ Record.readoutItems s) → q = q'
  crN : ∀ x ∈ Record.crossingItems s, x.2 < ws.length
  rdN : ∀ x ∈ Record.readoutItems s, x.2.1 < r.program.length
  crossOld : ∀ x ∈ Record.crossingItems (r.slRr Rc d), x ∈ Record.crossingItems s
  readEq : Record.readoutItems s = Record.readoutItems (r.slRr Rc d)
  sdOld : ∀ κ < 2 * r.sbKeyBound, ∀ c, Record.sideDual s κ c = Record.sideDual (r.slRr Rc d) κ c
  iwOld : ∀ it : RItem, it.key < 2 * r.sbKeyBound → s.itemWord it = (r.slRr Rc d).itemWord it
  fsSub : ∀ f ∈ fs, f ∈ r.sbJI d
  others : ∀ f, f ≠ Section14Record.faceOf r (r.graph.L d) →
    s.faces.getD f ([], [], 0) = (r.slRrE Rc d).faces.getD f ([], [], 0)
  darts : (s.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1 =
    (r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1

variable {r Rc : Record} {d : ℕ} {lo : Bool} {Q₁ Q₂ Q₃ : List RItem} {TL₁ TL₂ : List Item}
  {x₁ : CExpr P.R.signature} {n₁ c₁ : ℕ}

theorem Record.SlLeftState.prog {s : Record} {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ}
    {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.program = Rc.program := by
  rw [st.shape]; rfl

theorem Record.SlLeftState.exprs {s : Record} {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ} {Prev : List ℕ}
    {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.exprs = Rc.exprs := by
  rw [st.shape]; rfl

theorem Record.SlLeftState.stretches {s : Record} {fs : List (Bool × RTree)} {ws : WordProgram} {k : ℕ}
    {Prev : List ℕ} {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁ N₂ CrD) :
    s.stretches = r.stretches := by
  rw [st.shape]; rfl

/-- **A shaded tree** has no string: its items stay where they are. -/
theorem Record.SlLeftState.shaded {s : Record} {f : Bool × RTree} {fs : List (Bool × RTree)} {ws : WordProgram}
    {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = true) :
    Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws k Prev A₁ B₁
      (N₂ ++ f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d))) CrD := by
  have hln : leftNodes ws (f :: fs) = leftNodes ws fs := by simp [leftNodes, hf]
  have hT : (stretchItemsOf (f :: fs)).map (relabel r.sbKeyBound (r.sbRrKeys d)) =
      f.2.ritems.map (relabel r.sbKeyBound (r.sbRrKeys d)) ++
        (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
    simp [stretchItemsOf, List.flatMap_cons]
  have e1 := st.rd
  have e2 := st.slots
  have e3 := st.wordsA
  have e4 := st.wordsB
  rw [hT] at e1 e2 e3 e4
  refine { st with
    ext := ?_, endProg := ?_, rd := ?_, slots := ?_, wordsA := ?_, wordsB := ?_, pieces := ?_,
    fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg) }
  · rw [← hln]; exact st.ext
  · rw [← hln]; exact st.endProg
  · rw [e1]; cases lo <;> simp [slLeftRead]
  · rw [e2]; cases lo <;> simp [slLeftSite]
  · rw [e3]; cases lo <;> simp [slLeftSite]
  · rw [e4]; cases lo <;> simp [slLeftRest]
  · rw [← leftPieces_cons_shaded ws f fs hf]; exact st.pieces

/-- **A tree of the left side without a string** takes its key and changes nothing else. -/
theorem Record.SlLeftState.empty {s : Record} {f : Bool × RTree} {fs : List (Bool × RTree)} {ws : WordProgram}
    {k : ℕ} {Prev : List ℕ} {A₁ B₁ N₂ : List RItem} {CrD : List (ℕ × RTree)}
    (st : Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s (f :: fs) ws k Prev A₁ B₁ N₂ CrD)
    (hf : f.1 = false) (hnone : (pushAll ws f.2.contour).1 = none) :
    Record.SlLeftState Cat K r Rc d lo Q₁ Q₂ Q₃ TL₁ TL₂ x₁ n₁ c₁ s fs ws (k + 1) Prev A₁ B₁ N₂ CrD := by
  have hc : f.2.contour = [] := pushAll_none_iff ws _ hnone
  have hri : f.2.ritems = [] := by
    have h1 := RTree.zitems_fst f.2
    have h2 := RTree.zitems_snd f.2
    rw [hc] at h2
    have : f.2.zitems = [] := List.map_eq_nil_iff.mp h2
    rw [this] at h1; exact h1.symm
  have hws : (pushAll ws f.2.contour).2 = ws := by rw [hc]; rfl
  have hln : leftNodes ws (f :: fs) = ((stringNode ws f.2.contour).1 :: (leftNodes ws fs).1,
      (leftNodes ws fs).2) := by
    simp only [leftNodes, hf, Bool.false_eq_true, ↓reduceIte]
    rw [show stringNode ws f.2.contour = pushAll ws f.2.contour from rfl, hws]
  have hT : (stretchItemsOf (f :: fs)).map (relabel r.sbKeyBound (r.sbRrKeys d)) =
      (stretchItemsOf fs).map (relabel r.sbKeyBound (r.sbRrKeys d)) := by
    simp [stretchItemsOf, List.flatMap_cons, hri]
  have e1 := st.rd
  have e2 := st.slots
  have e3 := st.wordsA
  have e4 := st.wordsB
  rw [hT] at e1 e2 e3 e4
  refine { st with
    rd := e1, slots := e2, wordsA := e3, wordsB := e4,
    ext := ?_, endProg := ?_, pieces := ?_,
    fsSub := fun g hg => st.fsSub g (List.mem_cons_of_mem _ hg),
    keysI := fun it hit => by have := st.keysI it hit; omega,
    keysC := fun x hx => by have := st.keysC x hx; omega }
  · obtain ⟨m, hm⟩ := st.ext; rw [hln] at hm; exact ⟨m, hm⟩
  · have e := st.endProg; rw [hln] at e; exact e
  · rw [← st.pieces, leftPieces_cons_left ws f fs hf, hws, hc]; simp [pushAllPieces]

end Left

end SymPlGH.Paper.Section14Record
