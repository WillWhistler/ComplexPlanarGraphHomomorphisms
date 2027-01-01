module

public import SymPlGH.Decision.Even.Open.StateGraft
public import SymPlGH.Decision.Even.Open.EndMarked
public import SymPlGH.Decision.Even.Open.BigonMerge

/-!
# The end of the open reduction is one end term

Theorem 42.1 (at the end only one or two marked trees remain, joined to old content; each tree is thickened
out to its marks and all old wires are cut at its contour, twice for a returning edge; a tree joining two
boundary arcs leaves two regions, one on each interval, and two trees reaching one boundary arc each leave a
single region with the two intervals; the old content supplies an allowed state `b` on the inputs at that
boundary by planar composition), read on the open
state. A state without darts has no vertices, no black or inner white faces and no corner names; its outer
pieces are trees rooted at the marks. With one tree (rooted at the first mark, its only leaf the second mark) the outer
map is the product of two plane maps split at the second mark, and the value is the end term `oneTree`; with two trees
without leaves the outer map is one plane map, and the value is the end term `twoTrees` (`OState.value_end`). The trees
are read as strand trees by `CTree.toStrand`, the leaf of the second mark becoming the mark (`CTree.val_toStrand`); the
legs before the second mark in the contour are the word of the strand tree before its mark (`CTree.legsBefore_wordB`).

* `CTree.marks_toStrand_eq`, `takeWhile_append_of_mem`, `CTree.legsBefore_wordB`.
* `OState.EndShape`, `OState.value_end`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ### Trees with one leaf as strand trees -/

section Strand

variable {K : StrandKit}

mutual
/-- The marks of the strand tree of a root tree are its leaves. -/
theorem CTree.marks_toStrand_eq : ∀ t : CTree, t.toStrand.marks = t.leaves.length
  | .copy cs => by
      simp only [CTree.toStrand, StrandTree.marks, CTree.leaves]
      exact CForest.marks_toStrand_eq cs
  | .strip _ _ _ c => by
      simp only [CTree.toStrand, StrandTree.marks, CTree.leaves]
      exact CTree.marks_toStrand_eq c
  | .decoder _ _ => rfl
  | .leaf _ => rfl

/-- The number of marks of the strand forest of a forest is its number of leaves. -/
theorem CForest.marks_toStrand_eq : ∀ cs : CForest, cs.toStrand.marks = cs.leaves.length
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.toStrand, StrandForest.marks, CForest.leaves, List.length_append,
        CTree.marks_toStrand_eq t, CForest.marks_toStrand_eq rest]
end

/-- A prefix of a list up to an element failing the test is the prefix of the first part holding it. -/
theorem takeWhile_append_of_mem {α : Type} {p : α → Bool} {a : α} :
    ∀ {l₁ l₂ : List α}, a ∈ l₁ → p a = false → (l₁ ++ l₂).takeWhile p = l₁.takeWhile p
  | [], _, h, _ => absurd h List.not_mem_nil
  | x :: xs, l₂, h, hp => by
      simp only [List.cons_append, List.takeWhile_cons]
      rcases List.mem_cons.mp h with e | e
      · subst e; simp [hp]
      · by_cases hx : p x = true
        · simp only [hx, ↓reduceIte, takeWhile_append_of_mem e hp]
        · simp only [Bool.not_eq_true] at hx
          simp [hx]

mutual
/-- **The legs before the leaf of a tree with one leaf are the word before the mark** of its strand tree. -/
theorem CTree.legsBefore_wordB (letters : List ℕ) (k : ℕ) : ∀ t : CTree, t.WF K letters → t.leaves = [k] →
    (itemLegs (t.items.takeWhile fun x => decide (x ≠ Sum.inr k))).length = (t.toStrand.wordB K).length
  | .copy cs, hw, hl => by
      simp only [CTree.items, CTree.toStrand, StrandTree.wordB]
      exact CForest.legsBefore_wordB letters k cs hw hl
  | .strip W a b c, hw, hl => by
      obtain ⟨ha, -, -, hc⟩ := hw
      have hcl : c.leaves = [k] := hl
      have hm : c.toStrand.marks ≠ 0 := by rw [CTree.marks_toStrand_eq, hcl]; simp
      have hk : Sum.inr k ∈ c.items := by
        rw [CTree.leaves_eq_items] at hcl
        have : k ∈ c.items.filterMap Sum.getRight? := by rw [hcl]; exact List.mem_singleton_self k
        obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp this
        cases x with
        | inl _ => simp at hxk
        | inr j => simp only [Sum.getRight?_inr, Option.some.injEq] at hxk; rw [← hxk]; exact hx
      simp only [CTree.items, CTree.toStrand, StrandTree.wordB, hm, ↓reduceIte, List.length_append,
        WordNode.dualWord, List.length_map, List.length_reverse]
      rw [List.takeWhile_append_of_pos (fun x hx => by
          obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
          simp),
        takeWhile_append_of_mem hk (by simp), itemLegs_append, itemLegs_map_inl, List.length_append, ha,
        CTree.legsBefore_wordB letters k c hc hcl]
  | .decoder _ _, _, hl => by simp [CTree.leaves] at hl
  | .leaf j, _, hl => by
      simp only [CTree.leaves, List.cons.injEq, and_true] at hl
      subst hl
      simp [CTree.items, CTree.toStrand, StrandTree.wordB, itemLegs]

/-- For a well-formed forest with one leaf, the legs before the leaf are as many as the letters of
    the second word. -/
theorem CForest.legsBefore_wordB (letters : List ℕ) (k : ℕ) : ∀ cs : CForest, cs.WF K letters → cs.leaves = [k] →
    (itemLegs (cs.items.takeWhile fun x => decide (x ≠ Sum.inr k))).length = (cs.toStrand.wordB K).length
  | .nil, _, hl => by simp [CForest.leaves] at hl
  | .cons t rest, hw, hl => by
      obtain ⟨ht, hr⟩ := hw
      simp only [CForest.leaves] at hl
      rcases List.append_eq_singleton_iff.mp hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- the leaf is in the rest
        have hm : t.toStrand.marks = 0 := by rw [CTree.marks_toStrand_eq, h1]; rfl
        have hti : t.items = t.legs.map Sum.inl := items_of_leaves_nil h1
        simp only [CForest.items, CForest.toStrand, StrandForest.wordB, hm, ↓reduceIte, List.length_append]
        rw [hti, List.takeWhile_append_of_pos (fun x hx => by
            obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
            simp),
          itemLegs_append, itemLegs_map_inl, List.length_append, CTree.word_toStrand,
          ← CTree.legs_length letters t ht, CForest.legsBefore_wordB letters k rest hr h2]
      · -- the leaf is in the first tree
        have hm : t.toStrand.marks ≠ 0 := by rw [CTree.marks_toStrand_eq, h1]; simp
        have hk : Sum.inr k ∈ t.items := by
          have := CTree.leaves_eq_items t
          rw [h1] at this
          have hmem : k ∈ t.items.filterMap Sum.getRight? := by rw [← this]; exact List.mem_singleton_self k
          obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp hmem
          cases x with
          | inl _ => simp at hxk
          | inr j => simp only [Sum.getRight?_inr, Option.some.injEq] at hxk; rw [← hxk]; exact hx
        simp only [CForest.items, CForest.toStrand, StrandForest.wordB, hm, ↓reduceIte]
        rw [takeWhile_append_of_mem hk (by simp), CTree.legsBefore_wordB letters k t ht h1]
end

end Strand

/-! ### The value at the end -/

variable {D : Type} [Fintype D] [DecidableEq D]

namespace OState

variable (st : OState D)

/-- **The shape of the end** (for Theorem 42.1): one tree rooted at the first mark whose only leaf
is the second mark, or
two trees rooted at the two marks without leaves. -/
def EndShape : Prop :=
  (∃ t : CTree, st.pieces = [.tree markOne t] ∧ t.leaves = [markTwo]) ∨
    ∃ t₁ t₂ : CTree, st.pieces = [.tree markOne t₁, .tree markTwo t₂] ∧ t₁.leaves = [] ∧ t₂.leaves = []

/-- A contour item of a tree that is a name is one of its leaves. -/
theorem inr_mem_items {t : CTree} {k : ℕ} (h : Sum.inr k ∈ t.items) : k ∈ t.leaves := by
  rw [CTree.leaves_eq_items]
  exact List.mem_filterMap.mpr ⟨Sum.inr k, h, rfl⟩

/-- The legs of the contour of a tree. -/
theorem itemLegs_items (t : CTree) : itemLegs t.items = t.legs := by
  unfold itemLegs
  exact (CTree.legs_eq_items t).symm

/-- The reading of a tree piece from its mark is its contour followed by the mark. -/
theorem afterMark_tree {t : CTree} {m : ℕ} (h : m ∉ t.leaves) :
    afterMark (t.items ++ [Sum.inr m]) m = t.items ++ [Sum.inr m] := by
  have hm : Sum.inr m ∉ t.items := fun h' => h (inr_mem_items h')
  unfold afterMark
  rw [List.idxOf_append, ite_eq_right hm]
  simp only [List.idxOf_cons_self, zero_add]
  rw [show t.items.length + 1 = (t.items ++ [Sum.inr m]).length by simp, List.rotate_length]

/-- A state without darts has no black faces. -/
theorem blacks_nil [IsEmpty D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (inv : StateInv Kt letters decs PM st) : st.blacks = [] := by
  cases h : st.blacks with
  | nil => rfl
  | cons L _ =>
    have hL := (inv.records.blackCycle L (by rw [h]; exact List.mem_cons_self)).1
    cases L with
    | nil => exact absurd rfl hL.1
    | cons d _ => exact (IsEmpty.false d).elim

include st in
/-- **The value of a state without darts is one end term** (for Theorem 42.1): the trees of the
marks read as strand trees,
the outer map as the allowed maps of their intervals. -/
theorem value_end (Kt : OpenKit) [IsEmpty D] {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} (inv : StateInv Kt letters decs PM st) (hsh : st.EndShape) :
    ∃ T : EndTerm (Kt.strand false) PM, ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = T.value (Kt.strand false) m₁ m₂ := by
  -- no vertices, no faces, no corner names
  have hv : st.verts = [] := by
    cases h : st.verts with
    | nil => rfl
    | cons v _ => exact (IsEmpty.false v.root).elim
  have hb : st.blacks = [] := st.blacks_nil inv
  have hw : st.whites = [] := by
    cases h : st.whites with
    | nil => rfl
    | cons w _ =>
      have hL := (inv.records.whiteCycle w.ds (by rw [h]; exact List.mem_map_of_mem List.mem_cons_self)).1
      cases hds : w.ds with
      | nil => exact absurd hds hL.1
      | cons d _ => exact (IsEmpty.false d).elim
  have hc : st.corners = [] := by
    have := inv.corners
    rw [hb] at this
    exact List.perm_nil.mp this
  have hld : st.frame.ldim Kt = fun n => Kt.dim (st.ltr n).1 := rfl
  -- the value as a sum over the legs of the outer content
  have hval : ∀ m₁ m₂ : ℕ, st.value Kt m₁ m₂ = sumVars (fun n => Kt.dim (st.ltr n).1) st.legs (fun ℓ =>
      (st.pieces.map fun P => pieceVal Kt P (markBase m₁ m₂) ℓ).prod *
        st.outerMap ((itemLegs st.frame.outerReading).map ℓ)) (fun _ => 0) := by
    intro m₁ m₂
    simp only [OState.value, Frame.value, Frame.integrand, Frame.vertexProd, Frame.hostProd, Frame.regionProd,
      Frame.outerVal]
    simp only [OState.frame, hc, hv, hb, hw, sumVars, List.map_nil, List.prod_nil, one_mul]
    rfl
  -- the legs of the outer content
  have hlegs : ((treePieces st.pieces).flatMap CTree.legs).Perm st.legs := by
    have := inv.legs_obj
    simp only [OState.objLegs, hv, hb, List.flatMap_nil, List.flatten_nil, List.nil_append] at this
    exact this
  have hlnd : st.legs.Nodup := inv.legs_nodup
  rcases hsh with ⟨t, hP, ht⟩ | ⟨t₁, t₂, hP, ht₁, ht₂⟩
  · -- one tree with both marks
    obtain ⟨-, -, htw, htword, -⟩ := inv.piece_ok markOne t (by rw [hP]; exact List.mem_singleton_self _)
    have h12 : markOne ≠ markTwo := by decide
    have hm1 : markOne ∉ t.leaves := by rw [ht]; simpa using h12
    have hread : st.frame.outerReading = t.items ++ [Sum.inr markOne] := by
      simp only [Frame.outerReading, OState.frame, hP, Deco.pieceReading]
      exact afterMark_tree hm1
    have hk2 : Sum.inr markTwo ∈ t.items := by
      have := CTree.leaves_eq_items t
      rw [ht] at this
      have hmem : markTwo ∈ t.items.filterMap Sum.getRight? := by rw [← this]; exact List.mem_singleton_self _
      obtain ⟨x, hx, hxk⟩ := List.mem_filterMap.mp hmem
      cases x with
      | inl _ => simp at hxk
      | inr j => simp only [Sum.getRight?_inr, Option.some.injEq] at hxk; rw [← hxk]; exact hx
    have hlegs_read : itemLegs st.frame.outerReading = t.legs := by
      rw [hread, itemLegs_append, itemLegs_items]
      simp [itemLegs]
    -- the outer map splits at the second mark
    have hop := inv.outer_ok
    simp only [OState.OuterPlane, hP] at hop
    obtain ⟨k, g₁, g₂, hk, hg₁, hg₂, hout⟩ := hop
    have hkB : k = (t.toStrand.wordB (Kt.strand false)).length := by
      rw [hk, hread, takeWhile_append_of_mem hk2 (by simp)]
      exact CTree.legsBefore_wordB letters markTwo t htw ht
    have hword : t.legs.map st.ltr = t.toStrand.wordB (Kt.strand false) ++ t.toStrand.wordA (Kt.strand false) := by
      rw [← StrandTree.word_eq_append, CTree.word_toStrand]
      exact htword.symm
    have hBw : st.legWord (t.legs.take k) = t.toStrand.wordB (Kt.strand false) := by
      simp only [OState.legWord]
      rw [List.map_take, hword, hkB, List.take_left' rfl]
    have hAw : st.legWord (t.legs.drop k) = t.toStrand.wordA (Kt.strand false) := by
      simp only [OState.legWord]
      rw [List.map_drop, hword, hkB, List.drop_left' rfl]
    rw [hlegs_read] at hg₁ hg₂
    have hmarks : t.toStrand.marks = 1 := by rw [CTree.marks_toStrand_eq, ht]; rfl
    refine ⟨.oneTree t.toStrand g₁ g₂ hmarks (PM.cast hg₁ hBw) (PM.cast hg₂ hAw), fun m₁ m₂ => ?_⟩
    rw [hval m₁ m₂, sumVars_perm _ hlegs.symm hlnd]
    simp only [hP, treePieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pieceVal, hlegs_read]
    have hval_t : ∀ ℓ : ℕ → ℕ, t.val (Kt.strand false) (markBase m₁ m₂ markOne) (markBase m₁ m₂) ℓ =
        t.toStrand.val (Kt.strand false) m₁ m₂ (t.legs.map ℓ) := by
      intro ℓ
      rw [CTree.val_toStrand letters m₂ t htw (markBase m₁ m₂) (fun k hk => by
        rw [ht, List.mem_singleton] at hk
        subst hk; simp [markBase, markOne, markTwo])]
      simp [markBase, markOne]
    simp only [hval_t, hout]
    have hnd : t.legs.Nodup := by
      have := hlegs.nodup_iff.mpr hlnd
      simpa [hP, treePieces] using this
    have hdims : t.legs.map (fun n => (st.ltr n).1) =
        (t.toStrand.wordB (Kt.strand false) ++ t.toStrand.wordA (Kt.strand false)).map Prod.fst := by
      rw [← hword, List.map_map]; rfl
    rw [sumVars_block Kt.dim st.ltr t.legs hnd _ hdims (fun o => t.toStrand.val (Kt.strand false) m₁ m₂ o *
      (g₁ (o.take k) * g₂ (o.drop k))) (fun _ => 0)]
    simp only [EndTerm.value]
    rw [sumOver_append_words]
    refine sumOver_congr _ _ fun yb hyb => sumOver_congr _ _ fun ya _ => ?_
    have hlb : yb.length = k := by rw [hkB, ← hyb.length_eq]
    rw [List.take_left' hlb, List.drop_left' hlb]
    ring
  · -- two trees, one mark each
    obtain ⟨-, -, htw₁, htword₁, -⟩ := inv.piece_ok markOne t₁ (by rw [hP]; simp)
    obtain ⟨-, -, htw₂, htword₂, -⟩ := inv.piece_ok markTwo t₂ (by rw [hP]; simp)
    have hread : st.frame.outerReading = (t₁.items ++ [Sum.inr markOne]) ++ (t₂.items ++ [Sum.inr markTwo]) := by
      simp only [Frame.outerReading, OState.frame, hP, Deco.pieceReading]
      rw [afterMark_tree (by rw [ht₁]; exact List.not_mem_nil), afterMark_tree (by rw [ht₂]; exact List.not_mem_nil)]
    have hlegs_read : itemLegs st.frame.outerReading = t₁.legs ++ t₂.legs := by
      have e : ∀ m : ℕ, itemLegs [Sum.inr m] = [] := fun m => rfl
      rw [hread, itemLegs_append, itemLegs_append, itemLegs_append, itemLegs_items, itemLegs_items, e, e]
      simp
    have hop := inv.outer_ok
    simp only [OState.OuterPlane, hP, hlegs_read] at hop
    have hword : st.legWord (t₁.legs ++ t₂.legs) =
        t₁.toStrand.word (Kt.strand false) ++ t₂.toStrand.word (Kt.strand false) := by
      simp only [OState.legWord, List.map_append, CTree.word_toStrand]
      rw [htword₁, htword₂]
      rfl
    have hm₁ : t₁.toStrand.marks = 0 := by rw [CTree.marks_toStrand_eq, ht₁]; rfl
    have hm₂ : t₂.toStrand.marks = 0 := by rw [CTree.marks_toStrand_eq, ht₂]; rfl
    refine ⟨.twoTrees t₁.toStrand t₂.toStrand st.outerMap false hm₁ hm₂ (by simpa using PM.cast hop hword),
      fun m₁ m₂ => ?_⟩
    rw [hval m₁ m₂, sumVars_perm _ hlegs.symm hlnd]
    simp only [hP, treePieces, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, pieceVal, hlegs_read]
    have hv₁ : ∀ ℓ : ℕ → ℕ, t₁.val (Kt.strand false) (markBase m₁ m₂ markOne) (markBase m₁ m₂) ℓ =
        t₁.toStrand.val (Kt.strand false) m₁ 0 (t₁.legs.map ℓ) := by
      intro ℓ
      rw [CTree.val_toStrand letters 0 t₁ htw₁ (markBase m₁ m₂) (fun k hk => by rw [ht₁] at hk; simp at hk)]
      simp [markBase, markOne]
    have hv₂ : ∀ ℓ : ℕ → ℕ, t₂.val (Kt.strand false) (markBase m₁ m₂ markTwo) (markBase m₁ m₂) ℓ =
        t₂.toStrand.val (Kt.strand false) m₂ 0 (t₂.legs.map ℓ) := by
      intro ℓ
      rw [CTree.val_toStrand letters 0 t₂ htw₂ (markBase m₁ m₂) (fun k hk => by rw [ht₂] at hk; simp at hk)]
      simp [markBase, markOne, markTwo]
    simp only [hv₁, hv₂, List.map_append]
    have hnd : (t₁.legs ++ t₂.legs).Nodup := by
      have := hlegs.nodup_iff.mpr hlnd
      simpa [hP, treePieces] using this
    have hnd₁ : t₁.legs.Nodup := (List.nodup_append.mp hnd).1
    have hnd₂ : t₂.legs.Nodup := (List.nodup_append.mp hnd).2.1
    have hd12 : ∀ n ∈ t₁.legs, n ∉ t₂.legs := fun n hn hn' => (List.nodup_append.mp hnd).2.2 n hn n hn' rfl
    have hdims₁ : t₁.legs.map (fun n => (st.ltr n).1) = (t₁.toStrand.word (Kt.strand false)).map Prod.fst := by
      rw [CTree.word_toStrand, htword₁]; simp [OState.legWord, List.map_map]
    have hdims₂ : t₂.legs.map (fun n => (st.ltr n).1) = (t₂.toStrand.word (Kt.strand false)).map Prod.fst := by
      rw [CTree.word_toStrand, htword₂]; simp [OState.legWord, List.map_map]
    rw [sumVars_append]
    simp only [EndTerm.value, Bool.false_eq_true, ↓reduceIte, show (Kt.strand false).dim = Kt.dim from rfl]
    refine (sumVars_congr_on _ _ _ (fun ℓ₁ => (fun y₁ => sumOver Kt.dim (t₂.toStrand.word (Kt.strand false))
      fun y₂ => t₁.toStrand.val (Kt.strand false) m₁ 0 y₁ * st.outerMap (y₁ ++ y₂) *
        t₂.toStrand.val (Kt.strand false) m₂ 0 y₂) (t₁.legs.map ℓ₁)) (fun _ => 0) fun ℓ₁ hv₁' => ?_).trans
      (sumVars_block Kt.dim st.ltr t₁.legs hnd₁ _ hdims₁ (fun y₁ => sumOver Kt.dim (t₂.toStrand.word (Kt.strand false))
        fun y₂ => t₁.toStrand.val (Kt.strand false) m₁ 0 y₁ * st.outerMap (y₁ ++ y₂) *
          t₂.toStrand.val (Kt.strand false) m₂ 0 y₂) (fun _ => 0))
    refine (sumVars_congr_on _ _ _ (fun ℓ₂ => (fun y₂ => t₁.toStrand.val (Kt.strand false) m₁ 0 (t₁.legs.map ℓ₁) *
      st.outerMap (t₁.legs.map ℓ₁ ++ y₂) * t₂.toStrand.val (Kt.strand false) m₂ 0 y₂) (t₂.legs.map ℓ₂)) ℓ₁
      fun ℓ₂ hv₂' => ?_).trans (sumVars_block Kt.dim st.ltr t₂.legs hnd₂ _ hdims₂ (fun y₂ =>
        t₁.toStrand.val (Kt.strand false) m₁ 0 (t₁.legs.map ℓ₁) * st.outerMap (t₁.legs.map ℓ₁ ++ y₂) *
          t₂.toStrand.val (Kt.strand false) m₂ 0 y₂) ℓ₁)
    have e₁ : t₁.legs.map ℓ₂ = t₁.legs.map ℓ₁ := List.map_congr_left fun n hn => hv₂'.2 n (hd12 n hn)
    rw [e₁]
    ring

end OState

end SymPlGH.Decision.Even.Open
