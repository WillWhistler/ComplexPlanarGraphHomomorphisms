module

public import SymPlGH.Paper.Section14OpenUnmarkedValue
public import SymPlGH.Decision.Even.Open.StateVisitTree

/-!
# A crossing on a leg that ends nowhere is removed (the clearing of Lemma 14.5 with `m = 0`)

When a move leaves the leg of a former corner ending in nothing, the leg is an equality tensor with one leg: the
crossing by a string `Y` on it is summed against the end of the leg, and `Σ_z P_zx[Y] = I` removes it (the clearing
`Moving a crossing across an equality tensor` with `m = 0`, before Lemma 14.8). The two sides of the crossing lie in
one unshaded face, next to each other in its reading, and the content of that face is closed along them.

On the open state the crossing is a strip `strip W a b (copy nil)` in a vertex tree: its first side `a` reads the
dual of `W`, its second side `b` reads `W`. `OState.clearStub` replaces it by `copy nil`, drops the legs `a` and `b`
and the items at them from the white corners, and closes the map of the face that read them (`closeMap`: the sum over
an assignment `u` of the string of `a`, with `u` at `a` and `u` reversed at `b`). The step keeps the invariant
`UInv` (`UInv.clearStub`) and the value (`OState.value_clearStub`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14OpenUnmarked

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open
open scoped BigOperators

/-! ## Lists of names read by a function -/

/-- **The index of a name after a closing**: `u` at the names `a`, `u` reversed at the names `b`, and the index list
`l` of the remaining names `Lnew` elsewhere. -/
def fillAt (Lnew l a b u : List ℕ) (n : ℕ) : ℕ :=
  if n ∈ a then u.getD (a.idxOf n) 0 else if n ∈ b then u.reverse.getD (b.idxOf n) 0 else l.getD (Lnew.idxOf n) 0

/-- A nodup list of names read by the function of its own index list returns that list. -/
theorem map_getD_idxOf {X l : List ℕ} (hX : X.Nodup) (hl : l.length = X.length) :
    X.map (fun n => l.getD (X.idxOf n) 0) = l := by
  refine List.ext_getElem (by simp [hl]) fun i h₁ h₂ => ?_
  simp only [List.getElem_map]
  have hi : i < X.length := by simpa using h₁
  have e : List.idxOf X[i] X = i := by simp [hX]
  rw [e, List.getD_eq_getElem _ _ (by omega)]

theorem fillAt_map_a {Lnew l a b u : List ℕ} (ha : a.Nodup) (hu : u.length = a.length) :
    a.map (fillAt Lnew l a b u) = u := by
  rw [← map_getD_idxOf ha hu]
  exact List.map_congr_left fun n hn => by simp [fillAt, hn]

theorem fillAt_map_b {Lnew l a b u : List ℕ} (hb : b.Nodup) (hab : ∀ n ∈ b, n ∉ a)
    (hu : u.length = b.length) : b.map (fillAt Lnew l a b u) = u.reverse := by
  rw [← map_getD_idxOf hb (l := u.reverse) (by simpa using hu)]
  exact List.map_congr_left fun n hn => by simp [fillAt, hn, hab n hn]

theorem fillAt_map_rest {Lnew l a b u : List ℕ} (hn : Lnew.Nodup) (hl : l.length = Lnew.length)
    {X : List ℕ} (hX : ∀ n ∈ X, n ∈ Lnew ∧ n ∉ a ∧ n ∉ b) :
    X.map (fillAt Lnew l a b u) = X.map (fun n => l.getD (Lnew.idxOf n) 0) :=
  List.map_congr_left fun n h => by simp [fillAt, (hX n h).2.1, (hX n h).2.2]

/-- **The map of a face closed along two neighbouring blocks of legs**: on the index list `l` of its remaining legs
`Lnew`, the sum over the assignments `u` of the string `Y` of the block `a` of the old map at its old legs `L`, read
with `u` at `a` and `u` reversed at `b`. -/
def closeMap (dim : ℕ → ℕ) (L Lnew a b : List ℕ) (Y : Word) (R : List ℕ → ℂ) : List ℕ → ℂ := fun l =>
  sumOver dim Y fun u => R (L.map (fillAt Lnew l a b u))

/-! ## Rotations -/

theorem rotate_rotate_sub {α : Type} (x : List α) {j : ℕ} (hj : j ≤ x.length) :
    (x.rotate j).rotate (x.length - j) = x := by
  rw [List.rotate_rotate, Nat.add_sub_cancel' hj, List.rotate_length]

theorem rotate_sub_rotate {α : Type} (x : List α) {j : ℕ} (hj : j ≤ x.length) :
    (x.rotate (x.length - j)).rotate j = x := by
  rw [List.rotate_rotate, Nat.sub_add_cancel hj, List.rotate_length]

/-- A list is a rotation of each of its rotations. -/
theorem exists_rotate_inv {α : Type} (x : List α) (j : ℕ) : ∃ j', (x.rotate j).rotate j' = x := by
  rcases Nat.eq_zero_or_pos x.length with h | h
  · exact ⟨0, by simp [List.length_eq_zero_iff.mp h]⟩
  · refine ⟨x.length - j % x.length, ?_⟩
    have e : x.rotate j = x.rotate (j % x.length) := (List.rotate_mod x j).symm
    rw [e, rotate_rotate_sub x (Nat.le_of_lt (Nat.mod_lt _ h))]

/-- The filter of a rotation is a rotation of the filter. -/
theorem filter_rotate {α : Type} (p : α → Bool) (x : List α) (j : ℕ) :
    ∃ j', (x.rotate j).filter p = (x.filter p).rotate j' := by
  rcases Nat.eq_zero_or_pos x.length with h | h
  · exact ⟨0, by simp [List.length_eq_zero_iff.mp h]⟩
  · rw [← List.rotate_mod, List.rotate_eq_drop_append_take (Nat.le_of_lt (Nat.mod_lt _ h))]
    set m := j % x.length
    refine ⟨(x.take m).filter p |>.length, ?_⟩
    have hx : x.filter p = (x.take m).filter p ++ (x.drop m).filter p := by
      rw [← List.filter_append, List.take_append_drop]
    rw [hx, List.rotate_append_length_eq, List.filter_append]

/-! ## The closed map is a plane map -/

section Plane

variable {dim : ℕ → ℕ} (PM : SymPlGH.Decision.Even.PlaneMaps dim ℂ) (ltr : ℕ → Letter)

/-- **A plane map read on a rotation of its legs** is a plane map. -/
theorem mem_rotate {X : List ℕ} {R : List ℕ → ℂ} (hR : PM.mem (X.map ltr) R) (j : ℕ) :
    ∃ c, (X.rotate j).rotate c = X ∧ PM.mem ((X.rotate j).map ltr) (fun l => R (l.rotate c)) := by
  rcases Nat.eq_zero_or_pos X.length with h0 | hpos
  · have hX : X = [] := List.length_eq_zero_iff.mp h0
    subst hX
    exact ⟨0, rfl, PM.ext (by simpa using hR) fun l _ => by simp⟩
  set m := j % X.length with hm
  have hmle : m ≤ X.length := Nat.le_of_lt (Nat.mod_lt _ hpos)
  have hrot : X.rotate j = X.rotate m := by rw [hm, List.rotate_mod]
  refine ⟨X.length - m, by rw [hrot, rotate_rotate_sub X hmle], ?_⟩
  have split : X.map ltr = (X.take m).map ltr ++ (X.drop m).map ltr := by
    rw [← List.map_append, List.take_append_drop]
  have h1 := PM.rot (PM.cast hR split)
  have e1 : (X.drop m).map ltr ++ (X.take m).map ltr = (X.rotate j).map ltr := by
    rw [hrot, List.rotate_eq_drop_append_take hmle, List.map_append]
  refine PM.ext (PM.cast h1 e1) fun l hl => ?_
  have hll : l.length = X.length := by
    have := List.Forall₂.length_eq hl
    simp at this
    omega
  have hd : ((X.drop m).map ltr).length = X.length - m := by simp
  rw [hd, ← List.rotate_eq_drop_append_take (by omega)]

/-- **The closing of a plane map along two neighbouring blocks of its cyclic reading is a plane map**: if the legs
`L` of a plane map `R`, rotated, are `a ++ b ++ s` with `b` reading the dual of the string of `a`, then the closed map
is a plane map on any rotation `Lnew` of `s`. -/
theorem closeMap_mem {L Lnew a b s : List ℕ} {R : List ℕ → ℂ} (hR : PM.mem (L.map ltr) R)
    (hnd : (a ++ b ++ s).Nodup) {j : ℕ} (hj : L.rotate j = a ++ b ++ s) {j' : ℕ} (hnew : Lnew = s.rotate j')
    (hab : b.map ltr = WordNode.dualWord (a.map ltr)) :
    PM.mem (Lnew.map ltr) (closeMap dim L Lnew a b (a.map ltr) R) := by
  obtain ⟨c₁, hc₁, h1⟩ := mem_rotate PM ltr hR j
  rw [hj] at hc₁ h1
  have e1 : (a ++ b ++ s).map ltr = [] ++ a.map ltr ++ WordNode.dualWord (a.map ltr) ++ s.map ltr := by
    simp [hab]
  have h2 := PM.cap (PM.cast h1 e1)
  obtain ⟨c₂, hc₂, h3⟩ := mem_rotate PM ltr (X := s) (PM.cast h2 (by simp)) j'
  rw [← hnew] at hc₂ h3
  refine PM.ext h3 fun l hl => ?_
  have hll : l.length = Lnew.length := by simpa using (List.Forall₂.length_eq hl).symm
  have nd := List.nodup_append.mp hnd
  have ndab := List.nodup_append.mp nd.1
  have hLn : Lnew.Nodup := by rw [hnew]; exact (List.nodup_rotate).mpr nd.2.1
  have memLn : ∀ n ∈ Lnew, n ∉ a ∧ n ∉ b := by
    intro n hn
    rw [hnew, List.mem_rotate] at hn
    exact ⟨fun h => nd.2.2 n (List.mem_append_left _ h) n hn rfl,
      fun h => nd.2.2 n (List.mem_append_right _ h) n hn rfl⟩
  simp only [closeMap, List.nil_append, List.length_nil, List.take_zero, List.drop_zero]
  refine sumOver_congr dim _ fun u hu => ?_
  have hul : u.length = a.length := by simpa using (List.Forall₂.length_eq hu).symm
  congr 1
  have fLn : Lnew.map (fillAt Lnew l a b u) = l := by
    rw [fillAt_map_rest hLn hll (X := Lnew) fun n hn => ⟨hn, memLn n hn⟩, map_getD_idxOf hLn hll]
  have fs : s.map (fillAt Lnew l a b u) = l.rotate c₂ := by
    rw [← hc₂, List.map_rotate, fLn]
  have hab' : ∀ n ∈ b, n ∉ a := fun n hn ha => ndab.2.2 n ha n hn rfl
  have hbl : u.length = b.length := by
    have := congrArg List.length hab
    simp [dualWord_length] at this
    omega
  rw [← hc₁, List.map_rotate, List.map_append, List.map_append, fillAt_map_a ndab.1 hul,
    fillAt_map_b ndab.2.1 hab' hbl, fs]

end Plane

/-! ## A tree in place of a leaf, split at the leaf -/

section Split

theorem itemLegs_map_inl (a : List ℕ) : itemLegs (a.map Sum.inl) = a := filterMap_getLeft_map_inl a

theorem CForest.legs_eq_items_stub : ∀ cs : CForest, itemLegs cs.items = cs.legs
  | .nil => rfl
  | .cons t rest => by
      simp only [CForest.items, CForest.legs, itemLegs_append, CForest.legs_eq_items_stub rest]
      rw [CTree.legs_eq_items]; rfl

variable {K : StrandKit} {letters : List ℕ}

mutual
/-- **The contour of a tree with a tree in place of the leaf `k`** is the contour before the leaf, the contour of the
new tree, and the contour after the leaf: its word, its legs and its items. -/
theorem CTree.split_substAt (k : ℕ) : ∀ t : CTree, t.WF K letters → k ∈ t.leaves → t.leaves.Nodup →
    ∃ wp ws : Word, ∃ lp ls : List ℕ, ∃ ip is : List Item, lp.length = wp.length ∧
      itemLegs ip = lp ∧ itemLegs is = ls ∧ ∀ s : CTree,
      (t.substAt k s).word K = wp ++ s.word K ++ ws ∧ (t.substAt k s).legs = lp ++ s.legs ++ ls ∧
        (t.substAt k s).items = ip ++ s.items ++ is
  | .copy cs, hw, hk, hn => by
      obtain ⟨wp, ws, lp, ls, ip, is, hl, hip, his, h⟩ := CForest.split_substAt k cs hw
        (by simpa [CTree.leaves] using hk) (by simpa [CTree.leaves] using hn)
      exact ⟨wp, ws, lp, ls, ip, is, hl, hip, his, fun s => by
        simpa only [CTree.substAt, CTree.word, CTree.legs, CTree.items] using h s⟩
  | .strip W a b c, hw, hk, hn => by
      obtain ⟨ha, hb, -, hc⟩ : a.length = W.length ∧ b.length = W.length ∧ MagicBlocks.OnWord letters W ∧
        c.WF K letters := hw
      obtain ⟨wp, ws, lp, ls, ip, is, hl, hip, his, h⟩ := CTree.split_substAt k c hc
        (by simpa [CTree.leaves] using hk) (by simpa [CTree.leaves] using hn)
      refine ⟨WordNode.dualWord W ++ wp, ws ++ W, a ++ lp, ls ++ b, a.map Sum.inl ++ ip, is ++ b.map Sum.inl,
        by simp [hl, ha, dualWord_length], by rw [itemLegs_append, hip, itemLegs_map_inl],
        by rw [itemLegs_append, his, itemLegs_map_inl], fun s => ?_⟩
      obtain ⟨h1, h2, h3⟩ := h s
      simp only [CTree.substAt, CTree.word, CTree.legs, CTree.items, h1, h2, h3, List.append_assoc, and_self]
  | .decoder d a, _, hk, _ => by simp [CTree.leaves] at hk
  | .leaf j, _, hk, _ => by
      have hj : k = j := by simpa [CTree.leaves] using hk
      subst hj
      exact ⟨[], [], [], [], [], [], rfl, rfl, rfl, fun s => by simp [CTree.substAt]⟩

/-- The contour of a forest with a tree in place of the leaf `k`, split at the leaf. -/
theorem CForest.split_substAt (k : ℕ) : ∀ cs : CForest, cs.WF K letters → k ∈ cs.leaves → cs.leaves.Nodup →
    ∃ wp ws : Word, ∃ lp ls : List ℕ, ∃ ip is : List Item, lp.length = wp.length ∧
      itemLegs ip = lp ∧ itemLegs is = ls ∧ ∀ s : CTree,
      (cs.substAt k s).word K = wp ++ s.word K ++ ws ∧ (cs.substAt k s).legs = lp ++ s.legs ++ ls ∧
        (cs.substAt k s).items = ip ++ s.items ++ is
  | .nil, _, hk, _ => by simp [CForest.leaves] at hk
  | .cons t rest, hw, hk, hn => by
      obtain ⟨hwt, hwr⟩ : t.WF K letters ∧ rest.WF K letters := hw
      simp only [CForest.leaves, List.mem_append] at hk
      simp only [CForest.leaves] at hn
      have hn' := List.nodup_append.mp hn
      by_cases ht : k ∈ t.leaves
      · obtain ⟨wp, ws, lp, ls, ip, is, hl, hip, his, h⟩ := CTree.split_substAt k t hwt ht hn'.1
        refine ⟨wp, ws ++ rest.word K, lp, ls ++ rest.legs, ip, is ++ rest.items, hl, hip,
          by rw [itemLegs_append, his, CForest.legs_eq_items_stub], fun s => ?_⟩
        obtain ⟨h1, h2, h3⟩ := h s
        have hr : k ∉ rest.leaves := fun h => hn'.2.2 k ht k h rfl
        simp only [CForest.substAt, CForest.word, CForest.legs, CForest.items, h1, h2, h3,
          CForest.substAt_of_not_mem k s rest hr, List.append_assoc, and_self]
      · have hr : k ∈ rest.leaves := hk.resolve_left ht
        obtain ⟨wp, ws, lp, ls, ip, is, hl, hip, his, h⟩ := CForest.split_substAt k rest hwr hr hn'.2.1
        refine ⟨t.word K ++ wp, ws, t.legs ++ lp, ls, t.items ++ ip, is,
          by simp [hl, CTree.legs_length letters t hwt], by rw [itemLegs_append, hip, CTree.legs_eq_items]; rfl,
          his, fun s => ?_⟩
        obtain ⟨h1, h2, h3⟩ := h s
        simp only [CForest.substAt, CForest.word, CForest.legs, CForest.items, h1, h2, h3,
          CTree.substAt_of_not_mem k s t ht, List.append_assoc, and_self]
end

end Split

/-! ## Rotated lists -/

theorem IsRotated.filter {α : Type} (p : α → Bool) {x y : List α} (h : x ~r y) : x.filter p ~r y.filter p := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨j, hj⟩ := filter_rotate p x n
  exact ⟨j, hj.symm⟩

theorem IsRotated.itemLegs {x y : List Item} (h : x ~r y) : itemLegs x ~r itemLegs y := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨legShift x n, (itemLegs_rotate x n).symm⟩

/-! ## The stub and the state without it -/

variable {D : Type}

/-- **The data of a stub in a state**: the vertex record `v` among the others, its tree `T0` with the leaf `k` at the
place of the stub `strip W a b (copy nil)`, and the face that reads the two sides of the stub: an inner white face
`w` among the others, or the outer face. -/
structure StubPlan (D : Type) where
  pre : List (VRec D)
  v : VRec D
  post : List (VRec D)
  T0 : CTree
  k : ℕ
  W : Word
  a : List ℕ
  b : List ℕ
  inner : Bool
  wpre : List (WRec D)
  w : WRec D
  wpost : List (WRec D)

namespace StubPlan

variable (pl : StubPlan D)

/-- The stub: a crossing on a leg that ends in nothing. -/
def stub : CTree := .strip pl.W pl.a pl.b (.copy .nil)

/-- The legs of the two sides of the stub. -/
def block : List ℕ := pl.a ++ pl.b

/-- An item that is not a leg of the stub. -/
def keep (x : Item) : Bool := decide (x ∉ pl.block.map Sum.inl)

/-- A leg that is not a leg of the stub. -/
def keepLeg (n : ℕ) : Bool := decide (n ∉ pl.block)

/-- The vertex record without the stub. -/
def v' : VRec D := ⟨pl.v.root, pl.v.ds, pl.T0.substAt pl.k (.copy .nil)⟩

theorem itemLegs_filter_keep (l : List Item) : itemLegs (l.filter pl.keep) = (itemLegs l).filter pl.keepLeg := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      rcases x with n | m
      · by_cases h : n ∈ pl.block
        · simp [itemLegs, keep, keepLeg, h] at ih ⊢; exact ih
        · simp [itemLegs, keep, keepLeg, h] at ih ⊢; exact ih
      · simp [itemLegs, keep, keepLeg] at ih ⊢; exact ih

end StubPlan

variable [Fintype D] [DecidableEq D]

section States

variable (Kt : OpenKit) (st : OState D) (pl : StubPlan D)

/-- The state with the legs of the stub erased from the contents of the white corners. -/
def _root_.SymPlGH.Decision.Even.Open.OState.stubSeg : OState D := { st with seg := fun d => (st.seg d).filter pl.keep }

/-- The map of the face of the stub, closed along its two sides. -/
def _root_.SymPlGH.Decision.Even.Open.OState.stubMap (L Lnew : List ℕ) (R : List ℕ → ℂ) : List ℕ → ℂ :=
  closeMap Kt.dim L Lnew pl.a pl.b (st.legWord pl.a) R

/-- **The state with the stub removed** (the clearing of Lemma 14.5 with `m = 0`): the stub replaced by `copy nil`,
its legs no longer summed nor read, and the map of its face closed along its two sides. -/
def _root_.SymPlGH.Decision.Even.Open.OState.clearStub : OState D :=
  { st.stubSeg pl with
    verts := pl.pre ++ pl.v' :: pl.post
    whites := if pl.inner then
        pl.wpre ++ ⟨pl.w.ds, st.stubMap Kt pl (itemLegs (st.deco.reading pl.w.ds))
          (itemLegs ((st.stubSeg pl).deco.reading pl.w.ds)) pl.w.R⟩ :: pl.wpost
      else st.whites
    outerMap := if pl.inner then st.outerMap else
      st.stubMap Kt pl (itemLegs st.frame.outerReading) (itemLegs (st.stubSeg pl).frame.outerReading) st.outerMap
    legs := st.legs.filter pl.keepLeg }

end States

/-- **A stub of a state at a plan**: the vertex record holds the stub at the leaf `k` of `T0`; no fringe has a leg
of the stub; the face of the stub reads its two sides next to each other, with distinct legs; no other face reads a
leg of the stub. -/
structure StubAt (st : OState D) (pl : StubPlan D) : Prop where
  verts : st.verts = pl.pre ++ pl.v :: pl.post
  tree : pl.v.tree = pl.T0.substAt pl.k pl.stub
  kmem : pl.k ∈ pl.T0.leaves
  knd : pl.T0.leaves.Nodup
  fringes : ∀ e, ∀ n ∈ pl.block, n ∉ st.deco.fringeLegs e
  inner : pl.inner = true → st.whites = pl.wpre ++ pl.w :: pl.wpost ∧
    (itemLegs (st.deco.reading pl.w.ds)).Nodup ∧
      ∃ j s, (itemLegs (st.deco.reading pl.w.ds)).rotate j = pl.a ++ pl.b ++ s
  outer : pl.inner = false → st.pieces ≠ [] ∧ (itemLegs st.frame.outerReading).Nodup ∧
    ∃ j s, (itemLegs st.frame.outerReading).rotate j = pl.a ++ pl.b ++ s
  others : ∀ w ∈ (if pl.inner then pl.wpre ++ pl.wpost else st.whites), ∀ n ∈ pl.block,
    n ∉ itemLegs (st.deco.reading w.ds)
  outerOther : pl.inner = true → ∀ n ∈ pl.block, n ∉ itemLegs st.frame.outerReading

section Readings

variable {st : OState D} {pl : StubPlan D}

theorem Deco.chain_filter (dc : Deco D) (P : Item → Bool) (hP : ∀ e, ∀ n ∈ dc.fringeLegs e, P (Sum.inl n) = true)
    (p : D) : ∀ ds : List D,
      (⟨dc.right, dc.shore, dc.cname, fun d => (dc.seg d).filter P, dc.fringes⟩ : Deco D).chain p ds =
        (dc.chain p ds).filter P
  | [] => rfl
  | w :: ws => by
      show Deco.chain _ w ws ++ Deco.entry _ w p = _
      rw [Deco.chain_filter dc P hP w ws]
      have hf : ((dc.fringeLegs (dc.right w)).map Sum.inl).filter P = (dc.fringeLegs (dc.right w)).map Sum.inl :=
        List.filter_eq_self.mpr fun x hx => by
          obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
          exact hP _ n hn
      simp only [Deco.chain, Deco.entry, Deco.fringeLegs, List.filter_append] at hf ⊢
      rw [hf]

theorem StubAt.keep_fringe (h : StubAt st pl) : ∀ e, ∀ n ∈ st.deco.fringeLegs e, pl.keep (Sum.inl n) = true := by
  intro e n hn
  simp only [StubPlan.keep, decide_eq_true_eq, List.mem_map, Sum.inl.injEq, not_exists, not_and]
  intro m hm hmn
  subst hmn
  exact h.fringes e m hm hn

/-- **The readings without the stub** are the old readings without its legs. -/
theorem StubAt.reading (h : StubAt st pl) (ds : List D) :
    (st.stubSeg pl).deco.reading ds = (st.deco.reading ds).filter pl.keep := by
  unfold Deco.reading
  cases ds.getLast? with
  | none => rfl
  | some g => exact Deco.chain_filter st.deco pl.keep h.keep_fringe g ds

end Readings

/-! ## The invariant without the stub -/

section Inv

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} {pl : StubPlan D}

theorem stub_dualWord_dualWord (W : Word) : WordNode.dualWord (WordNode.dualWord W) = W := by
  simp [WordNode.dualWord, List.map_reverse, List.map_map, Function.comp_def]

/-- A contour with no leg of the stub keeps all its items. -/
theorem filter_keep_of_legs (l : List Item) (h : ∀ n ∈ itemLegs l, n ∉ pl.block) : l.filter pl.keep = l := by
  refine List.filter_eq_self.mpr fun x hx => ?_
  rcases x with n | m
  · have hn : n ∈ itemLegs l := List.mem_filterMap.mpr ⟨_, hx, rfl⟩
    simpa [StubPlan.keep] using h n hn
  · simp [StubPlan.keep]

/-- The items of a corner without the stub. -/
theorem cornerItems_clearStub (d : D) :
    (st.clearStub Kt pl).cornerItems d = (st.cornerItems d).filter pl.keep := by
  unfold OState.cornerItems
  by_cases hb : st.black d = true
  · have hb' : (st.clearStub Kt pl).black d = true := hb
    simp only [hb, hb', ite_true]
    simp [StubPlan.keep]
    rfl
  · have hb' : ¬ (st.clearStub Kt pl).black d = true := hb
    simp only [hb, hb', ite_false, Bool.false_eq_true]
    rfl

/-- **The closed map of the face of the stub is a plane map.** -/
theorem stub_mem {L Lnew : List ℕ} {R : List ℕ → ℂ} (hR : PM.mem (L.map st.ltr) R) (hnd : L.Nodup)
    {j : ℕ} {s : List ℕ} (hj : L.rotate j = pl.a ++ pl.b ++ s) (hnew : Lnew ~r L.filter pl.keepLeg)
    (hab : pl.b.map st.ltr = WordNode.dualWord (pl.a.map st.ltr)) :
    PM.mem (Lnew.map st.ltr) (st.stubMap Kt pl L Lnew R) := by
  have hnd' : (pl.a ++ pl.b ++ s).Nodup := hj ▸ List.nodup_rotate.mpr hnd
  have hs : (pl.a ++ pl.b ++ s).filter pl.keepLeg = s := by
    have nd := List.nodup_append.mp hnd'
    rw [List.filter_append]
    have e1 : (pl.a ++ pl.b).filter pl.keepLeg = [] :=
      List.filter_eq_nil_iff.mpr fun x hx => by simp [StubPlan.keepLeg, StubPlan.block, List.mem_append.mp hx]
    have e2 : s.filter pl.keepLeg = s := List.filter_eq_self.mpr fun x hx => by
      have : x ∉ pl.a ++ pl.b := fun h => nd.2.2 x h x hx rfl
      simpa [StubPlan.keepLeg, StubPlan.block] using this
    rw [e1, e2, List.nil_append]
  have hrot : s ~r Lnew := by
    have h1 : L.filter pl.keepLeg ~r s := hs ▸ IsRotated.filter pl.keepLeg ⟨j, hj⟩
    exact (hnew.trans h1).symm
  obtain ⟨j', hj'⟩ := hrot
  exact closeMap_mem PM st.ltr hR hnd' hj hj'.symm hab

/-- The legs of the stub, its contour and the letters of its two sides, read from the invariant. -/
theorem StubAt.contour (inv : UInv Kt letters decs PM st) (h : StubAt st pl) :
    ∃ lp ls : List ℕ, ∃ ip is : List Item,
      pl.v.tree.legs = lp ++ pl.block ++ ls ∧ (pl.T0.substAt pl.k (.copy .nil)).legs = lp ++ ls ∧
      pl.v.tree.items = ip ++ pl.block.map Sum.inl ++ is ∧ (pl.T0.substAt pl.k (.copy .nil)).items = ip ++ is ∧
      itemLegs ip = lp ∧ itemLegs is = ls ∧
      (pl.T0.substAt pl.k (.copy .nil)).WF (Kt.strand (st.C.shore pl.v.root)) letters ∧
      (pl.T0.substAt pl.k (.copy .nil)).word (Kt.strand (st.C.shore pl.v.root)) =
        st.legWord (pl.T0.substAt pl.k (.copy .nil)).legs ∧
      (pl.T0.substAt pl.k (.copy .nil)).DecsIn (decs (st.C.shore pl.v.root)) ∧
      pl.W = pl.b.map st.ltr ∧ WordNode.dualWord pl.W = pl.a.map st.ltr ∧
      pl.b.map st.ltr = WordNode.dualWord (pl.a.map st.ltr) ∧ MagicBlocks.OnWord letters pl.W := by
  have hv : pl.v ∈ st.verts := by rw [h.verts]; simp
  obtain ⟨hwf, hword, hdecs⟩ := inv.tree_ok pl.v hv
  rw [h.tree] at hwf hword hdecs
  set K := Kt.strand (st.C.shore pl.v.root)
  have hwf0 : pl.T0.WF K letters := CTree.WF_of_substAt pl.k pl.stub pl.T0 hwf
  have hwfs : pl.stub.WF K letters := CTree.WF_part_substAt pl.k pl.stub pl.T0 h.kmem hwf
  obtain ⟨ha, hb, hW, -⟩ : pl.a.length = pl.W.length ∧ pl.b.length = pl.W.length ∧ MagicBlocks.OnWord letters pl.W ∧
      (CTree.copy .nil).WF K letters := hwfs
  obtain ⟨wp, ws, lp, ls, ip, is, hl, hip, his, hsp⟩ := CTree.split_substAt (K := K) pl.k pl.T0 hwf0 h.kmem h.knd
  obtain ⟨w1, l1, i1⟩ := hsp pl.stub
  obtain ⟨w2, l2, i2⟩ := hsp (.copy .nil)
  have sw : pl.stub.word K = WordNode.dualWord pl.W ++ pl.W := by simp [StubPlan.stub, CTree.word, CForest.word]
  have sl : pl.stub.legs = pl.a ++ pl.b := by simp [StubPlan.stub, CTree.legs, CForest.legs]
  have si : pl.stub.items = (pl.a ++ pl.b).map Sum.inl := by simp [StubPlan.stub, CTree.items, CForest.items]
  have cw : (CTree.copy .nil).word K = [] := rfl
  have cl : (CTree.copy .nil).legs = [] := rfl
  have ci : (CTree.copy .nil).items = [] := rfl
  rw [w1, l1, sw, sl] at hword
  unfold OState.legWord at hword
  simp only [List.map_append] at hword
  obtain ⟨e1, e2⟩ := List.append_inj hword (by simp [hl, ha, hb, dualWord_length])
  obtain ⟨e3, e4⟩ := List.append_inj e1 (by simp [hl])
  obtain ⟨e5, e6⟩ := List.append_inj e4 (by simp [dualWord_length, ha])
  have hTl : pl.v.tree.legs = lp ++ pl.block ++ ls := by rw [h.tree, l1, sl]; rfl
  have hTi : pl.v.tree.items = ip ++ pl.block.map Sum.inl ++ is := by rw [h.tree, i1, si]; rfl
  have hab : pl.b.map st.ltr = WordNode.dualWord (pl.a.map st.ltr) := by
    rw [← e6, ← e5, stub_dualWord_dualWord]
  refine ⟨lp, ls, ip, is, hTl, by rw [l2, cl]; simp, hTi, by rw [i2, ci]; simp, hip, his,
    CTree.WF_substAt pl.k (s := .copy .nil) trivial pl.T0 hwf0, ?_,
    CTree.DecsIn_substAt _ pl.k (s := .copy .nil) trivial pl.T0 (CTree.decsIn_of_substAt _ pl.k pl.stub pl.T0 hdecs),
    e6, e5, hab, hW⟩
  rw [w2, l2, cw, cl, e3, e2]
  simp [OState.legWord]

/-- The legs of the trees of the vertices are distinct. -/
theorem UInv.vertLegs_nodup (inv : UInv Kt letters decs PM st) :
    (st.verts.flatMap fun v => v.tree.legs).Nodup := by
  have objnd : st.objLegs.Nodup := inv.legs_obj.nodup_iff.mpr inv.legs_nodup
  unfold OState.objLegs at objnd
  exact (List.nodup_append.mp (List.nodup_append.mp objnd).1).1

/-- The legs of the other trees and the legs of the tree of the stub outside it are not legs of the stub. -/
theorem StubAt.disjoint (inv : UInv Kt letters decs PM st) (h : StubAt st pl) {lp ls : List ℕ}
    (hTl : pl.v.tree.legs = lp ++ pl.block ++ ls) :
    (∀ u ∈ pl.pre ++ pl.post, ∀ n ∈ u.tree.legs, n ∉ pl.block) ∧ (∀ n ∈ lp ++ ls, n ∉ pl.block) := by
  have vnd := inv.vertLegs_nodup
  rw [h.verts, List.flatMap_append, List.flatMap_cons, hTl] at vnd
  refine ⟨fun u hu n hn hb => ?_, fun n hn hb => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    · have h1 : n ∈ pl.pre.flatMap fun v => v.tree.legs := List.mem_flatMap.mpr ⟨u, hu, hn⟩
      exact (List.nodup_append.mp vnd).2.2 n h1 n (by simp [hb]) rfl
    · have h1 : n ∈ pl.post.flatMap fun v => v.tree.legs := List.mem_flatMap.mpr ⟨u, hu, hn⟩
      have nd2 := (List.nodup_append.mp (List.nodup_append.mp vnd).2.1)
      exact nd2.2.2 n (by simp [hb]) n h1 rfl
  · have nd2 := (List.nodup_append.mp (List.nodup_append.mp vnd).2.1).1
    rcases List.mem_append.mp hn with hn | hn
    · exact (List.nodup_append.mp (List.nodup_append.mp nd2).1).2.2 n hn n hb rfl
    · exact (List.nodup_append.mp nd2).2.2 n (List.mem_append_right _ hb) n hn rfl

/-- **The state without the stub keeps the invariant.** -/
theorem UInv.clearStub (inv : UInv Kt letters decs PM st) (h : StubAt st pl) :
    UInv Kt letters decs PM (st.clearStub Kt pl) := by
  obtain ⟨lp, ls, ip, is, hTl, hTl', hTi, hTi', hip, his, hwf', hword', hdecs', -, -, hab, -⟩ := h.contour inv
  obtain ⟨dOther, dIn⟩ := h.disjoint inv hTl
  have hv : pl.v ∈ st.verts := by rw [h.verts]; simp
  have memV : ∀ u ∈ (st.clearStub Kt pl).verts, (u ∈ pl.pre ++ pl.post ∧ u ∈ st.verts) ∨ u = pl.v' := by
    intro u hu
    change u ∈ pl.pre ++ pl.v' :: pl.post at hu
    rw [h.verts]
    simp only [List.mem_append, List.mem_cons] at hu ⊢
    tauto
  have keepOther : ∀ u ∈ pl.pre ++ pl.post, u.tree.items.filter pl.keep = u.tree.items := fun u hu =>
    filter_keep_of_legs _ fun n hn => dOther u hu n (by rw [CTree.legs_eq_items]; exact hn)
  have rd : ∀ ds, (st.clearStub Kt pl).deco.reading ds = (st.deco.reading ds).filter pl.keep := h.reading
  have rdSame : ∀ ds, (∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading ds)) →
      (st.clearStub Kt pl).deco.reading ds = st.deco.reading ds := fun ds hds => by
    rw [rd]; exact filter_keep_of_legs _ fun n hn hb => hds n hb hn
  have flat : ∀ ds : List D, (ds.map (st.clearStub Kt pl).cornerItems).flatten =
      (ds.map st.cornerItems).flatten.filter pl.keep := fun ds => by
    rw [List.filter_flatten, List.map_map]
    congr 1
    exact List.map_congr_left fun d _ => cornerItems_clearStub d
  have trees_ok : ∀ u ∈ (st.clearStub Kt pl).verts,
      u.tree.WF (Kt.strand ((st.clearStub Kt pl).C.shore u.root)) letters ∧
      u.tree.word (Kt.strand ((st.clearStub Kt pl).C.shore u.root)) = (st.clearStub Kt pl).legWord u.tree.legs ∧
      u.tree.DecsIn (decs ((st.clearStub Kt pl).C.shore u.root)) := by
    intro u hu
    rcases memV u hu with ⟨-, hu⟩ | rfl
    · exact inv.tree_ok u hu
    · exact ⟨hwf', hword', hdecs'⟩
  have leavesEq : ((st.clearStub Kt pl).verts.flatMap fun v => v.tree.leaves) =
      st.verts.flatMap fun v => v.tree.leaves := by
    have e : (pl.T0.substAt pl.k (.copy .nil)).leaves = pl.v.tree.leaves := by
      rw [h.tree, CTree.leaves_substAt, CTree.leaves_substAt]
      rfl
    change (pl.pre ++ pl.v' :: pl.post).flatMap _ = _
    rw [h.verts]
    simp only [List.flatMap_append, List.flatMap_cons, StubPlan.v', e]
  have objEq : (st.clearStub Kt pl).objLegs = st.objLegs.filter pl.keepLeg := by
    unfold OState.objLegs
    have pieces0 : treePieces st.pieces = [] := by
      rcases inv.pieces_face with ⟨ds, hp⟩ | ⟨hp, -⟩ <;> rw [hp] <;> rfl
    have fr : (st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e).filter pl.keepLeg =
        st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e :=
      List.filter_eq_self.mpr fun n hn => by
        obtain ⟨e, -, hn⟩ := List.mem_flatMap.mp hn
        have : n ∉ pl.block := fun hb => h.fringes e n hb hn
        simpa [StubPlan.keepLeg] using this
    have keepL : ∀ l : List ℕ, (∀ n ∈ l, n ∉ pl.block) → l.filter pl.keepLeg = l := fun l hl =>
      List.filter_eq_self.mpr fun n hn => by simpa [StubPlan.keepLeg] using hl n hn
    have blk : pl.block.filter pl.keepLeg = [] :=
      List.filter_eq_nil_iff.mpr fun n hn => by simp [StubPlan.keepLeg, hn]
    change (pl.pre ++ pl.v' :: pl.post).flatMap (fun v => v.tree.legs) ++
        (st.blacks.flatten.flatMap fun e => st.deco.fringeLegs e) ++ (treePieces st.pieces).flatMap CTree.legs = _
    rw [pieces0, h.verts]
    simp only [List.flatMap_nil, List.append_nil, List.flatMap_append, List.flatMap_cons, List.filter_append, fr]
    rw [hTl, StubPlan.v']
    simp only [hTl', List.filter_append, blk, List.nil_append]
    have kpre : (pl.pre.flatMap fun v => v.tree.legs).filter pl.keepLeg = pl.pre.flatMap fun v => v.tree.legs :=
      keepL _ fun n hn => by
        obtain ⟨u, hu, hn⟩ := List.mem_flatMap.mp hn
        exact dOther u (List.mem_append_left _ hu) n hn
    have kpost : (pl.post.flatMap fun v => v.tree.legs).filter pl.keepLeg = pl.post.flatMap fun v => v.tree.legs :=
      keepL _ fun n hn => by
        obtain ⟨u, hu, hn⟩ := List.mem_flatMap.mp hn
        exact dOther u (List.mem_append_right _ hu) n hn
    have klp : lp.filter pl.keepLeg = lp := keepL _ fun n hn => dIn n (List.mem_append_left _ hn)
    have kls : ls.filter pl.keepLeg = ls := keepL _ fun n hn => dIn n (List.mem_append_right _ hn)
    simp only [kpre, kpost, klp, kls, List.append_assoc, List.nil_append]
  have vmap : (st.clearStub Kt pl).verts.map (fun v => (v.root, v.ds)) = st.verts.map (fun v => (v.root, v.ds)) := by
    change (pl.pre ++ pl.v' :: pl.post).map _ = _
    rw [h.verts]
    simp [StubPlan.v']
  have wmap : (st.clearStub Kt pl).whites.map (·.ds) = st.whites.map (·.ds) := by
    change (if pl.inner then _ else st.whites).map _ = _
    cases hin : pl.inner
    · rfl
    · rw [(h.inner hin).1]
      simp
  -- the outer reading
  have outerRd : st.pieces ≠ [] → ∃ ds₀, st.pieces = [.face ds₀] ∧
      st.frame.outerReading = afterMark (st.deco.reading ds₀) markOne ∧
      (st.clearStub Kt pl).frame.outerReading = afterMark ((st.clearStub Kt pl).deco.reading ds₀) markOne := by
    intro hp
    rcases inv.pieces_face with ⟨ds₀, hp₀⟩ | ⟨hp₀, -⟩
    · refine ⟨ds₀, hp₀, ?_, ?_⟩
      · simp only [OState.frame, Frame.outerReading, hp₀, Deco.pieceReading]
      · change Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
        simp only [Frame.outerReading, hp₀, Deco.pieceReading]
    · exact absurd hp₀ hp
  refine
    { records := ?_
      cname_inj := inv.cname_inj
      cname_mark := inv.cname_mark
      corners := inv.corners
      items := ?_
      seg_legs := fun d hd x hx => inv.seg_legs d hd x (List.mem_filter.mp hx).1
      tree_ok := trees_ok
      leaves_nodup := by rw [leavesEq]; exact inv.leaves_nodup
      fringe_ok := inv.fringe_ok
      legs_nodup := inv.legs_nodup.filter _
      legs_obj := by rw [objEq]; exact inv.legs_obj.filter _
      region_mem := ?_
      pieces_face := inv.pieces_face
      outer_plane := ?_
      sel := inv.sel
      supply := inv.supply }
  · have r := inv.records
    rw [← vmap, ← wmap] at r
    exact r
  · intro u hu
    rw [flat]
    rcases memV u hu with ⟨hu', hu⟩ | rfl
    · rw [← inv.items u hu, keepOther u hu']
    · change (pl.T0.substAt pl.k (.copy .nil)).items = List.filter pl.keep (List.map st.cornerItems pl.v.ds).flatten
      rw [← inv.items pl.v hv, hTi', hTi, List.filter_append, List.filter_append]
      have bi : (pl.block.map Sum.inl).filter pl.keep = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by simp [StubPlan.keep, hx]
      rw [bi, filter_keep_of_legs ip (fun n hn => dIn n (List.mem_append_left _ (hip ▸ hn))),
        filter_keep_of_legs is (fun n hn => dIn n (List.mem_append_right _ (his ▸ hn))), List.append_nil]
  · intro w hw
    cases hin : pl.inner
    · have hw' : w ∈ st.whites := by
        have : (st.clearStub Kt pl).whites = st.whites := by change (if pl.inner then _ else _) = _; rw [hin]; rfl
        rw [this] at hw; exact hw
      rw [rdSame w.ds fun n hn => h.others w (by rw [hin]; exact hw') n hn]
      exact inv.region_mem w hw'
    · obtain ⟨hws, hnd, j, s', hj⟩ := h.inner hin
      have : (st.clearStub Kt pl).whites = pl.wpre ++ ⟨pl.w.ds, st.stubMap Kt pl (itemLegs (st.deco.reading pl.w.ds))
          (itemLegs ((st.stubSeg pl).deco.reading pl.w.ds)) pl.w.R⟩ :: pl.wpost := by
        change (if pl.inner then _ else _) = _; rw [hin]; rfl
      rw [this] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rw [rdSame w.ds fun n hn => h.others w (by rw [hin]; simp [hw]) n hn]
        exact inv.region_mem w (by rw [hws]; simp [hw])
      rcases List.mem_cons.mp hw with rfl | hw
      · refine stub_mem (L := itemLegs (st.deco.reading pl.w.ds)) (inv.region_mem pl.w (by rw [hws]; simp)) hnd hj
          ?_ hab
        change itemLegs ((st.stubSeg pl).deco.reading pl.w.ds) ~r _
        rw [h.reading, StubPlan.itemLegs_filter_keep]
      · rw [rdSame w.ds fun n hn => h.others w (by rw [hin]; simp [hw]) n hn]
        exact inv.region_mem w (by rw [hws]; simp [hw])
  · intro hp
    obtain ⟨ds₀, hp₀, ho, ho'⟩ := outerRd hp
    have rot : ∀ rd : List Item, itemLegs rd ~r itemLegs (afterMark rd markOne) := fun rd =>
      IsRotated.itemLegs ⟨_, rfl⟩
    cases hin : pl.inner
    · obtain ⟨-, hnd, j, s', hj⟩ := h.outer hin
      have hom : (st.clearStub Kt pl).outerMap = st.stubMap Kt pl (itemLegs st.frame.outerReading)
          (itemLegs (st.stubSeg pl).frame.outerReading) st.outerMap := by
        change (if pl.inner then _ else _) = _; rw [hin]; rfl
      rw [hom]
      refine stub_mem (inv.outer_plane hp) hnd hj ?_ hab
      rw [ho', rd, ho]
      refine (rot _).symm.trans ?_
      rw [StubPlan.itemLegs_filter_keep]
      exact IsRotated.filter _ (rot _)
    · have hom : (st.clearStub Kt pl).outerMap = st.outerMap := by
        change (if pl.inner then _ else _) = _; rw [hin]; rfl
      have hno : ∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading ds₀) := fun n hn hm =>
        h.outerOther hin n hn (by rw [ho]; exact (rot _).mem_iff.mp hm)
      rw [hom, ho', rdSame ds₀ hno, ← ho]
      exact inv.outer_plane hp

end Inv

/-! ## The value without the stub -/

section Value

theorem assign_mem (base : ℕ → ℕ) {ns l : List ℕ} (hnd : ns.Nodup) (hl : l.length = ns.length) {n : ℕ}
    (hn : n ∈ ns) : assign base ns l n = l.getD (ns.idxOf n) 0 := by
  have hi : ns.idxOf n < ns.length := List.idxOf_lt_length_of_mem hn
  have e := map_assign base ns l hnd hl
  have e2 : (ns.map (assign base ns l))[ns.idxOf n]'(by simpa using hi) = l[ns.idxOf n]'(by omega) := by
    simp only [e]
  rw [List.getElem_map, List.getElem_idxOf hi] at e2
  rw [e2, List.getD_eq_getElem _ _ (by omega)]

theorem valid_map {dim : ℕ → ℕ} {ltr : ℕ → Letter} {ℓ : ℕ → ℕ} :
    ∀ {ns : List ℕ}, (∀ n ∈ ns, ℓ n < dim (ltr n).1) → Valid dim (ns.map ltr) (ns.map ℓ)
  | [], _ => List.Forall₂.nil
  | n :: ns, h => List.Forall₂.cons (h n List.mem_cons_self) (valid_map fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- **The sum over the legs of the stub** of the delta of the stub times a map reading them is the closed map. -/
theorem sumVars_stub (dim : ℕ → ℕ) (ltr : ℕ → Letter) {a b L Lnew : List ℕ} (hab : (a ++ b).Nodup)
    (hw : b.map ltr = WordNode.dualWord (a.map ltr)) (hLn : Lnew.Nodup) (hin : ∀ n ∈ L, n ∉ a ++ b → n ∈ Lnew)
    (R : List ℕ → ℂ) (ℓ : ℕ → ℕ) :
    sumVars (fun n => dim (ltr n).1) (a ++ b)
        (fun ℓ'' => (if (a.map ℓ'').reverse = b.map ℓ'' then 1 else 0) * R (L.map ℓ'')) ℓ =
      closeMap dim L Lnew a b (a.map ltr) R (Lnew.map ℓ) := by
  have nd := List.nodup_append.mp hab
  have dab : ∀ n ∈ a, n ∉ b := fun n ha hb => nd.2.2 n ha n hb rfl
  have hlen : b.length = a.length := by
    have := congrArg List.length hw
    simp [dualWord_length] at this
    exact this
  rw [sumVars_append]
  have inner : ∀ ℓ₁ : ℕ → ℕ, (∀ n ∈ a, ℓ₁ n < dim (ltr n).1) →
      sumVars (fun n => dim (ltr n).1) b
        (fun ℓ'' => (if (a.map ℓ'').reverse = b.map ℓ'' then 1 else 0) * R (L.map ℓ'')) ℓ₁ =
      R (L.map (assign ℓ₁ b (a.map ℓ₁).reverse)) := by
    intro ℓ₁ hv
    rw [sumVars_eq_sumOver dim ltr b _ ℓ₁]
    have e : ∀ v, Valid dim (b.map ltr) v →
        (if (a.map (assign ℓ₁ b v)).reverse = b.map (assign ℓ₁ b v) then (1 : ℂ) else 0) *
          R (L.map (assign ℓ₁ b v)) =
        (if (a.map ℓ₁).reverse = v then 1 else 0) * R (L.map (assign ℓ₁ b v)) := by
      intro v hv'
      have hvl : v.length = b.length := by simpa using (List.Forall₂.length_eq hv').symm
      rw [map_assign ℓ₁ b v nd.2.1 hvl,
        List.map_congr_left fun n hn => assign_of_not_mem ℓ₁ b v (dab n hn)]
    rw [sumOver_congr dim _ e]
    have hval : Valid dim (b.map ltr) (a.map ℓ₁).reverse := by
      rw [hw]; exact valid_dualWord_reverse (valid_map hv)
    exact MagicBlocks.sumOver_delta dim _ _ hval _
  rw [sumVars_congr_on _ a _ (fun ℓ₁ => R (L.map (assign ℓ₁ b (a.map ℓ₁).reverse))) ℓ fun ℓ₁ hv => inner ℓ₁ hv.1]
  rw [sumVars_eq_sumOver dim ltr a _ ℓ]
  unfold closeMap
  refine sumOver_congr dim _ fun u hu => ?_
  have hul : u.length = a.length := by simpa using (List.Forall₂.length_eq hu).symm
  rw [map_assign ℓ a u nd.1 hul]
  congr 1
  refine List.map_congr_left fun n hn => ?_
  by_cases ha : n ∈ a
  · rw [assign_of_not_mem _ b _ (dab n ha), assign_mem ℓ nd.1 hul ha]
    simp [fillAt, ha]
  by_cases hb : n ∈ b
  · rw [assign_mem _ nd.2.1 (by simp [hul, hlen]) hb]
    simp [fillAt, ha, hb]
  · rw [assign_of_not_mem _ b _ hb, assign_of_not_mem _ a _ ha]
    have hn' : n ∈ Lnew := hin n hn (by simp [ha, hb])
    simp only [fillAt, ha, hb, if_false]
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hn'), List.getElem_map,
      List.getElem_idxOf]

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {st : OState D} {pl : StubPlan D}

/-- **The tree with the stub** is the delta of the two sides of the stub times the tree without it. -/
theorem StubPlan.val_tree (laws : KitLaws Kt letters decs) (pl : StubPlan D) (sd : Bool)
    (hk : pl.k ∈ pl.T0.leaves) (hnd : pl.T0.leaves.Nodup) (hW : MagicBlocks.OnWord letters pl.W) {p : ℕ}
    (hp : p < Kt.q) (κ ℓ : ℕ → ℕ) (va : Valid Kt.dim pl.W (pl.a.map ℓ).reverse) (vb : Valid Kt.dim pl.W (pl.b.map ℓ)) :
    (pl.T0.substAt pl.k pl.stub).val (Kt.strand sd) p κ ℓ =
      (if (pl.a.map ℓ).reverse = pl.b.map ℓ then 1 else 0) *
        (pl.T0.substAt pl.k (.copy .nil)).val (Kt.strand sd) p κ ℓ := by
  rw [CTree.val_substAt pl.k pl.stub (by simp [StubPlan.stub, CTree.leaves, CForest.leaves]) pl.T0 hk hnd p hp,
    CTree.val_substAt pl.k (.copy .nil) (by simp [CTree.leaves, CForest.leaves]) pl.T0 hk hnd p hp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e : pl.stub.val (Kt.strand sd) c.val κ ℓ = if (pl.a.map ℓ).reverse = pl.b.map ℓ then 1 else 0 := by
    simp only [StubPlan.stub, CTree.val, CForest.val, mul_one]
    exact MagicBlocks.wordBlock_row (laws.magic sd) pl.W hW c.val c.isLt _ _ va vb
  rw [e]
  simp only [CTree.val, CForest.val]
  ring

/-- The root corner of a vertex is summed. -/
theorem UInv.cname_root_mem (inv : UInv Kt letters decs PM st) {v : VRec D} (hv : v ∈ st.verts) :
    st.cname v.root ∈ st.corners := by
  have he : st.black v.root = true := inv.records.rootBlack (v.root, v.ds) (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have colour : st.C.faceColour (st.S.right v.root) = true := by
    rw [st.C.colourAcrossEdge, ← st.C.colour_at_next_vertex]
    exact he
  have cover := inv.records.face_cover (st.S.right v.root)
  have inBlack : st.S.right v.root ∈ st.blacks.flatten := by
    simp only [List.flatten_append, List.mem_append] at cover
    rcases cover with (h | h) | h
    · exact h
    · obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp h
      have white := (inv.records.whiteCycle L hL).2 _ hx
      rw [colour] at white
      exact absurd white (by decide)
    · obtain ⟨L, hL, hx⟩ := List.mem_flatten.mp h
      have white := (inv.records.outerCycle L hL).2 _ hx
      rw [colour] at white
      exact absurd white (by decide)
  have mem := inv.corners.mem_iff.mpr (List.mem_map.mpr ⟨st.S.right v.root, inBlack, rfl⟩)
  rwa [st.C.pairInvolutive v.root] at mem

/-- The host traces read only the legs of the fringes. -/
theorem Frame.hostProd_congr (fr : Frame D) (κ : ℕ → ℕ) {ℓ₁ ℓ₂ : ℕ → ℕ}
    (hf : ∀ e, ∀ f ∈ fr.dc.fringes e, ∀ n ∈ f.2.legs, ℓ₁ n = ℓ₂ n) : fr.hostProd Kt κ ℓ₁ = fr.hostProd Kt κ ℓ₂ := by
  unfold Frame.hostProd Deco.hostWord
  refine congrArg List.prod (List.map_congr_left fun ds _ => ?_)
  congr 1
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  congr 1
  unfold fringeMat
  refine congrArg List.prod (List.map_congr_left fun f hf' => ?_)
  congr 1
  funext x
  exact CTree.val_congr_legs _ _ _ (hf e f hf')

/-- **The state without the stub has the value of the state** (the clearing of Lemma 14.5 with `m = 0`). -/
theorem OState.value_clearStub (laws : KitLaws Kt letters decs) (inv : UInv Kt letters decs PM st)
    (h : StubAt st pl) (m₁ m₂ : ℕ) : (st.clearStub Kt pl).value Kt m₁ m₂ = st.value Kt m₁ m₂ := by
  obtain ⟨lp, ls, ip, is, hTl, hTl', -, -, -, -, -, -, -, eb, ea, hab, hW⟩ := h.contour inv
  obtain ⟨dOther, dIn⟩ := h.disjoint inv hTl
  have hv : pl.v ∈ st.verts := by rw [h.verts]; simp
  have vnd : pl.v.tree.legs.Nodup := by
    have := inv.vertLegs_nodup
    rw [h.verts, List.flatMap_append, List.flatMap_cons] at this
    exact (List.nodup_append.mp (List.nodup_append.mp this).2.1).1
  have bnd : pl.block.Nodup := by
    rw [hTl] at vnd
    exact (List.nodup_append.mp (List.nodup_append.mp vnd).1).2.1
  have bmem : ∀ n ∈ pl.block, n ∈ st.legs := fun n hn => by
    have h1 : n ∈ st.objLegs := by
      unfold OState.objLegs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨pl.v, hv, by rw [hTl]; simp [hn]⟩))
    exact inv.legs_obj.mem_iff.mp h1
  have hperm : st.legs.Perm (st.legs.filter pl.keepLeg ++ pl.block) := by
    refine (List.filter_append_perm pl.keepLeg st.legs).symm.trans (List.Perm.append_left _ ?_)
    refine (List.perm_ext_iff_of_nodup (inv.legs_nodup.filter _) bnd).mpr fun n => ?_
    simp only [List.mem_filter, StubPlan.keepLeg, decide_not, Bool.not_not, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h' => ⟨bmem n h', h'⟩⟩
  have offB : ∀ {ℓ ℓ'' : ℕ → ℕ}, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' → ∀ X : List ℕ, (∀ n ∈ X, n ∉ pl.block) →
      X.map ℓ'' = X.map ℓ := fun hv X hX => List.map_congr_left fun n hn => hv.2 n (hX n hn)
  unfold OState.value Frame.value
  refine sumVars_congr_on _ _ _ _ _ fun κ hκ => ?_
  have hp : κ (st.cname pl.v.root) < Kt.q := hκ.1 _ (inv.cname_root_mem hv)
  change sumVars (st.frame.ldim Kt) (st.legs.filter pl.keepLeg) _ (fun _ => 0) =
    sumVars (st.frame.ldim Kt) st.legs _ (fun _ => 0)
  rw [sumVars_perm _ hperm inv.legs_nodup, sumVars_append]
  refine sumVars_congr_on _ _ _ _ _ fun ℓ _ => ?_
  -- the vertices
  have vOld : ∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' →
      st.frame.vertexProd Kt κ ℓ'' = (if (pl.a.map ℓ'').reverse = pl.b.map ℓ'' then 1 else 0) *
        (st.clearStub Kt pl).frame.vertexProd Kt κ ℓ := by
    intro ℓ'' hv''
    have val : (pl.v.tree).val (Kt.strand (st.C.shore pl.v.root)) (κ (st.cname pl.v.root)) κ ℓ'' =
        (if (pl.a.map ℓ'').reverse = pl.b.map ℓ'' then 1 else 0) *
          (pl.T0.substAt pl.k (.copy .nil)).val (Kt.strand (st.C.shore pl.v.root)) (κ (st.cname pl.v.root)) κ ℓ := by
      have hva : ∀ n ∈ pl.block, ℓ'' n < Kt.dim (st.ltr n).1 := hv''.1
      rw [h.tree, StubPlan.val_tree laws pl _ h.kmem h.knd hW hp κ ℓ''
        (by rw [eb, hab]; exact valid_dualWord_reverse (valid_map fun n hn => hva n (List.mem_append_left _ hn)))
        (by rw [eb]; exact valid_map fun n hn => hva n (List.mem_append_right _ hn))]
      congr 1
      exact CTree.val_congr_legs _ _ _ fun n hn => hv''.2 n (dIn n (by rw [hTl'] at hn; exact hn))
    have other : ∀ u ∈ pl.pre ++ pl.post, st.deco.vertexVal Kt u κ ℓ'' = st.deco.vertexVal Kt u κ ℓ :=
      fun u hu => CTree.val_congr_legs _ _ _ fun n hn => hv''.2 n (dOther u hu n hn)
    change ((st.verts.map fun u => st.deco.vertexVal Kt u κ ℓ'').prod) = _ *
      ((pl.pre ++ pl.v' :: pl.post).map fun u => st.deco.vertexVal Kt u κ ℓ).prod
    rw [h.verts]
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [List.map_congr_left fun u hu => other u (List.mem_append_left _ hu),
      List.map_congr_left fun u hu => other u (List.mem_append_right _ hu)]
    change _ * ((pl.v.tree).val (Kt.strand (st.C.shore pl.v.root)) (κ (st.cname pl.v.root)) κ ℓ'' * _) =
      _ * (_ * ((pl.T0.substAt pl.k (.copy .nil)).val (Kt.strand (st.C.shore pl.v.root))
        (κ (st.cname pl.v.root)) κ ℓ * _))
    rw [val]
    ring
  have hostEq : ∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' →
      st.frame.hostProd Kt κ ℓ'' = (st.clearStub Kt pl).frame.hostProd Kt κ ℓ := by
    intro ℓ'' hv''
    refine (Frame.hostProd_congr _ κ fun e f hf n hn => hv''.2 n fun hb => h.fringes e n hb ?_).trans rfl
    exact List.mem_flatMap.mpr ⟨f, hf, hn⟩
  have rd : ∀ ds, (st.clearStub Kt pl).deco.reading ds = (st.deco.reading ds).filter pl.keep := h.reading
  have rdSame : ∀ ds, (∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading ds)) →
      (st.clearStub Kt pl).deco.reading ds = st.deco.reading ds := fun ds hds => by
    rw [rd]; exact filter_keep_of_legs _ fun n hn hb => hds n hb hn
  have regSame : ∀ (ws : List (WRec D)), (∀ w ∈ ws, ∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading w.ds)) →
      ∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' →
      (ws.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ'')).prod =
        (ws.map fun w => w.R ((itemLegs ((st.clearStub Kt pl).deco.reading w.ds)).map ℓ)).prod := by
    intro ws hws ℓ'' hv''
    refine congrArg List.prod (List.map_congr_left fun w hw => ?_)
    rw [rdSame w.ds (hws w hw), offB hv'' _ fun n hn hb => hws w hw n hb hn]
  have keyStub : ∀ (L Lnew : List ℕ) (R : List ℕ → ℂ), L.Nodup → Lnew ~r L.filter pl.keepLeg → ∀ Z : ℂ,
      (∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' → st.frame.integrand Kt κ ℓ'' =
        ((if (pl.a.map ℓ'').reverse = pl.b.map ℓ'' then 1 else 0) * R (L.map ℓ'')) * Z) →
      (st.clearStub Kt pl).frame.integrand Kt κ ℓ = st.stubMap Kt pl L Lnew R (Lnew.map ℓ) * Z →
      sumVars (st.frame.ldim Kt) pl.block (fun ℓ'' => st.frame.integrand Kt κ ℓ'') ℓ =
        (st.clearStub Kt pl).frame.integrand Kt κ ℓ := by
    intro L Lnew R hL hrot Z hI hI'
    rw [sumVars_congr_on _ _ _ _ ℓ hI, sumVars_mul_right, hI']
    congr 1
    have hLn : Lnew.Nodup := hrot.nodup_iff.mpr (hL.filter _)
    exact sumVars_stub Kt.dim st.ltr bnd hab hLn (fun n hn hb => (hrot.mem_iff).mpr
      (List.mem_filter.mpr ⟨hn, by simp only [StubPlan.keepLeg, decide_eq_true_eq]; exact hb⟩)) R ℓ
  have outerRd : st.pieces ≠ [] → ∃ ds₀, st.pieces = [.face ds₀] ∧
      st.frame.outerReading = afterMark (st.deco.reading ds₀) markOne ∧
      (st.clearStub Kt pl).frame.outerReading = afterMark ((st.clearStub Kt pl).deco.reading ds₀) markOne := by
    intro hp
    rcases inv.pieces_face with ⟨ds₀, hp₀⟩ | ⟨hp₀, -⟩
    · refine ⟨ds₀, hp₀, ?_, ?_⟩
      · simp only [OState.frame, Frame.outerReading, hp₀, Deco.pieceReading]
      · change Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
        simp only [Frame.outerReading, hp₀, Deco.pieceReading]
    · exact absurd hp₀ hp
  have rot : ∀ rd : List Item, itemLegs rd ~r itemLegs (afterMark rd markOne) := fun rd =>
    IsRotated.itemLegs ⟨_, rfl⟩
  have piecesOne : ∀ ℓ' : ℕ → ℕ, (st.pieces.map fun P => pieceVal Kt P κ ℓ').prod = 1 := by
    intro ℓ'
    rcases inv.pieces_face with ⟨ds₀, hp₀⟩ | ⟨hp₀, -⟩ <;> rw [hp₀] <;> simp [pieceVal]
  cases hin : pl.inner
  · obtain ⟨hpne, hnd, j, s', hj⟩ := h.outer hin
    obtain ⟨ds₀, hp₀, ho, ho'⟩ := outerRd hpne
    have hws : (st.clearStub Kt pl).whites = st.whites := by
      change (if pl.inner then _ else _) = _; rw [hin]; rfl
    have hom : (st.clearStub Kt pl).outerMap = st.stubMap Kt pl (itemLegs st.frame.outerReading)
        (itemLegs (st.clearStub Kt pl).frame.outerReading) st.outerMap := by
      change (if pl.inner then _ else _) = _; rw [hin]; rfl
    have hfo : st.frame.outerMap = st.outerMap := rfl
    have hrot : itemLegs (st.clearStub Kt pl).frame.outerReading ~r
        (itemLegs st.frame.outerReading).filter pl.keepLeg := by
      rw [ho', rd, ho]
      refine (rot _).symm.trans ?_
      rw [StubPlan.itemLegs_filter_keep]
      exact IsRotated.filter _ (rot _)
    have regs : ∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' →
        st.frame.regionProd ℓ'' = (st.clearStub Kt pl).frame.regionProd ℓ := by
      intro ℓ'' hv''
      change (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ'')).prod =
        ((st.clearStub Kt pl).whites.map fun w => w.R ((itemLegs ((st.clearStub Kt pl).deco.reading w.ds)).map ℓ)).prod
      rw [hws]
      exact regSame st.whites (fun w hw => h.others w (by rw [hin]; exact hw)) ℓ'' hv''
    refine (keyStub (itemLegs st.frame.outerReading) (itemLegs (st.clearStub Kt pl).frame.outerReading)
      st.outerMap (hnd) hrot ((st.clearStub Kt pl).frame.vertexProd Kt κ ℓ *
        (st.clearStub Kt pl).frame.hostProd Kt κ ℓ * (st.clearStub Kt pl).frame.regionProd ℓ) ?_ ?_).symm
    · intro ℓ'' hv''
      unfold Frame.integrand
      rw [vOld ℓ'' hv'', hostEq ℓ'' hv'', regs ℓ'' hv'']
      unfold Frame.outerVal
      change _ * ((st.pieces.map fun P => pieceVal Kt P κ ℓ'').prod * _) = _
      rw [piecesOne, hfo]
      ring
    · unfold Frame.integrand Frame.outerVal
      change _ * ((st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * (st.clearStub Kt pl).outerMap _) = _
      rw [piecesOne, hom]
      ring
  · obtain ⟨hws0, hnd, j, s', hj⟩ := h.inner hin
    have hws : (st.clearStub Kt pl).whites = pl.wpre ++ ⟨pl.w.ds, st.stubMap Kt pl
        (itemLegs (st.deco.reading pl.w.ds)) (itemLegs ((st.clearStub Kt pl).deco.reading pl.w.ds)) pl.w.R⟩ ::
          pl.wpost := by
      change (if pl.inner then _ else _) = _; rw [hin]; rfl
    have hom : (st.clearStub Kt pl).outerMap = st.outerMap := by
      change (if pl.inner then _ else _) = _; rw [hin]; rfl
    have hrot : itemLegs ((st.clearStub Kt pl).deco.reading pl.w.ds) ~r
        (itemLegs (st.deco.reading pl.w.ds)).filter pl.keepLeg := by
      rw [rd, StubPlan.itemLegs_filter_keep]
    have oth : ∀ w ∈ pl.wpre ++ pl.wpost, ∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading w.ds) :=
      fun w hw => h.others w (by rw [hin]; exact hw)
    have outerSame : ∀ ℓ'' : ℕ → ℕ, Visits (st.frame.ldim Kt) pl.block ℓ ℓ'' →
        st.frame.outerVal Kt κ ℓ'' = (st.clearStub Kt pl).frame.outerVal Kt κ ℓ := by
      intro ℓ'' hv''
      unfold Frame.outerVal
      change (st.pieces.map fun P => pieceVal Kt P κ ℓ'').prod * st.outerMap _ =
        (st.pieces.map fun P => pieceVal Kt P κ ℓ).prod * (st.clearStub Kt pl).outerMap _
      rw [piecesOne, piecesOne, hom]
      by_cases hpne : st.pieces = []
      · have e1 : st.frame.outerReading = [] := by simp only [OState.frame, Frame.outerReading, hpne]
        have e2 : (st.clearStub Kt pl).frame.outerReading = [] := by
          change Frame.outerReading ⟨_, _, _, _, st.pieces, _, _, _, _⟩ = _
          simp only [Frame.outerReading, hpne]
        rw [e1, e2]
        rfl
      obtain ⟨ds₀, hp₀, ho, ho'⟩ := outerRd hpne
      have hno : ∀ n ∈ pl.block, n ∉ itemLegs (st.deco.reading ds₀) := fun n hn hm =>
        h.outerOther hin n hn (by rw [ho]; exact (rot _).mem_iff.mp hm)
      rw [ho', rdSame ds₀ hno, ← ho, offB hv'' _ fun n hn hb => h.outerOther hin n hb hn]
    refine (keyStub (itemLegs (st.deco.reading pl.w.ds)) (itemLegs ((st.clearStub Kt pl).deco.reading pl.w.ds))
      pl.w.R hnd hrot ((st.clearStub Kt pl).frame.vertexProd Kt κ ℓ * (st.clearStub Kt pl).frame.hostProd Kt κ ℓ *
        ((pl.wpre.map fun w => w.R ((itemLegs ((st.clearStub Kt pl).deco.reading w.ds)).map ℓ)).prod *
          (pl.wpost.map fun w => w.R ((itemLegs ((st.clearStub Kt pl).deco.reading w.ds)).map ℓ)).prod) *
        (st.clearStub Kt pl).frame.outerVal Kt κ ℓ) ?_ ?_).symm
    · intro ℓ'' hv''
      unfold Frame.integrand
      rw [vOld ℓ'' hv'', hostEq ℓ'' hv'', outerSame ℓ'' hv'']
      change _ * _ * (st.whites.map fun w => w.R ((itemLegs (st.deco.reading w.ds)).map ℓ'')).prod * _ = _
      rw [hws0, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        regSame pl.wpre (fun w hw => oth w (List.mem_append_left _ hw)) ℓ'' hv'',
        regSame pl.wpost (fun w hw => oth w (List.mem_append_right _ hw)) ℓ'' hv'']
      ring
    · unfold Frame.integrand
      change _ * _ * ((st.clearStub Kt pl).whites.map fun w =>
        w.R ((itemLegs ((st.clearStub Kt pl).deco.reading w.ds)).map ℓ)).prod * _ = _
      rw [hws, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
      ring

end Value

end SymPlGH.Paper.Section14OpenUnmarked
