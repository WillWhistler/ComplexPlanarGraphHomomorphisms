module

public import SymPlGH.Paper.Section14RecordMoveShaded

/-!
# The strings written by the shaded bigon, entry by entry (proof of Lemma 14.23)

The node of the string of a list of items (`pushAll`) is written item by item from the last one, each item writing
at most two nodes: the dual of its node for the inverse passage, and the concatenation with the string so far when
there is one. The nodes written depend on the old program only through its length. So the nodes written for the
item `k` of the reversed list are read off the first `k` items (`strNodes`): the length before it (`strLen`) and the
node of the string so far (`strOut`), and `pushAll` is a map over the items (`pushAll_eq`). The strings of the trees
of the left side (`leftNodes`) are then a map over these trees, each written at the length left by the earlier ones
(`leftNodes_eq`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

/-! ## The string of a list of items -/

/-- The number of nodes written by the item `k` (of the reversed list). -/
def strCnt (k : ℕ) (y : ℕ × Bool) : ℕ := (if y.2 then 1 else 0) + (if k = 0 then 0 else 1)

/-- **The length of the program before the item `k`**, from the length `L` before the first. -/
def strLen (L : ℕ) (ys : List (ℕ × Bool)) (k : ℕ) : ℕ := L + ((ys.take k).mapIdx strCnt).sum

/-- **The node of the string of the items up to `k`.** -/
def strOut (L : ℕ) (ys : List (ℕ × Bool)) (k : ℕ) : ℕ :=
  if k = 0 ∧ (ys.headD (0, false)).2 = false then (ys.headD (0, false)).1 else strLen L ys (k + 1) - 1

/-- **The nodes written by the item `k`.** -/
def strNodes (L : ℕ) (ys : List (ℕ × Bool)) (k : ℕ) (y : ℕ × Bool) : List (WordNode ℕ ℕ) :=
  if k = 0 then (if y.2 then [.dual y.1] else [])
  else if y.2 then [.dual y.1, .cat (strLen L ys k) (strOut L ys (k - 1))] else [.cat y.1 (strOut L ys (k - 1))]

/-- **The string of a list of items written at the length `L`**: its node (none for the empty list) and the nodes
written. -/
def strRes (L : ℕ) (l : List (ℕ × Bool)) : Option ℕ × List (WordNode ℕ ℕ) :=
  (if l = [] then none else some (strOut L l.reverse (l.length - 1)),
    (l.reverse.mapIdx (strNodes L l.reverse)).flatten)

theorem length_strNodes (L : ℕ) (ys : List (ℕ × Bool)) (k : ℕ) (y : ℕ × Bool) :
    (strNodes L ys k y).length = strCnt k y := by
  unfold strNodes strCnt
  by_cases hk : k = 0 <;> cases y.2 <;> simp [hk]

theorem strLen_append (L : ℕ) (ys zs : List (ℕ × Bool)) {k : ℕ} (hk : k ≤ ys.length) :
    strLen L (ys ++ zs) k = strLen L ys k := by
  simp [strLen, List.take_append_of_le_length hk]

theorem strOut_append (L : ℕ) (ys zs : List (ℕ × Bool)) {k : ℕ} (hk : k < ys.length) :
    strOut L (ys ++ zs) k = strOut L ys k := by
  have hne : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hh : (ys ++ zs).headD (0, false) = ys.headD (0, false) := by
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    rfl
  simp only [strOut, hh, strLen_append L ys zs (show k + 1 ≤ ys.length by omega)]

theorem strNodes_append (L : ℕ) (ys zs : List (ℕ × Bool)) {k : ℕ} (hk : k < ys.length) (y : ℕ × Bool) :
    strNodes L (ys ++ zs) k y = strNodes L ys k y := by
  unfold strNodes
  by_cases h0 : k = 0
  · simp [h0]
  · simp only [h0, if_false, strLen_append L ys zs (show k ≤ ys.length by omega),
      strOut_append L ys zs (show k - 1 < ys.length by omega)]

theorem length_flatten_strNodes (L : ℕ) (ys : List (ℕ × Bool)) :
    (ys.mapIdx (strNodes L ys)).flatten.length = (ys.mapIdx strCnt).sum := by
  rw [List.length_flatten]
  congr 1
  apply List.ext_getElem <;> simp [length_strNodes]

/-- One step of the string: the item written on the string so far. -/
def strStep (s : Option ℕ × WordProgram) (x : ℕ × Bool) : Option ℕ × WordProgram :=
  (some (pushNodeS s.2 s.1 x.1 x.2).1, (pushNodeS s.2 s.1 x.1 x.2).2)

theorem pushAll_eq_foldl (ws : WordProgram) : ∀ l : List (ℕ × Bool), pushAll ws l = l.reverse.foldl strStep (none, ws)
  | [] => rfl
  | x :: xs => by
    rw [List.reverse_cons, List.foldl_append, ← pushAll_eq_foldl ws xs]
    rfl

theorem foldl_strStep (ws : WordProgram) : ∀ ys : List (ℕ × Bool),
    ys.foldl strStep (none, ws) =
      (if ys = [] then none else some (strOut ws.length ys (ys.length - 1)),
        ws ++ (ys.mapIdx (strNodes ws.length ys)).flatten) := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys y ih =>
    rw [List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, List.append_eq_nil_iff, List.cons_ne_nil, and_false, if_false,
      List.length_append, List.length_singleton, Nat.add_sub_cancel, List.mapIdx_append, List.mapIdx_singleton,
      List.flatten_append, List.flatten_singleton, strStep]
    have hmap : (ys.mapIdx fun i => strNodes ws.length (ys ++ [y]) i) = ys.mapIdx (strNodes ws.length ys) := by
      apply List.ext_getElem (by simp)
      intro i h₁ h₂
      simp only [List.getElem_mapIdx]
      exact strNodes_append _ _ _ (by simpa using h₁) _
    have hlen : (ws ++ (ys.mapIdx (strNodes ws.length ys)).flatten).length = strLen ws.length (ys ++ [y]) ys.length := by
      rw [List.length_append, length_flatten_strNodes, strLen_append _ _ _ le_rfl, strLen, List.take_length]
    rw [hmap]
    by_cases hys : ys = []
    · subst hys
      cases hy : y.2 <;> simp [pushNodeS, strNodes, strOut, strLen, strCnt, hy]
    · have hpos : 0 < ys.length := List.length_pos_of_ne_nil hys
      have hout : strOut ws.length (ys ++ [y]) (ys.length - 1) = strOut ws.length ys (ys.length - 1) :=
        strOut_append _ _ _ (by omega)
      have hk : ys.length ≠ 0 := by omega
      simp only [hys, if_false]
      have hsucc : strLen ws.length (ys ++ [y]) (ys.length + 1) = strLen ws.length (ys ++ [y]) ys.length +
          strCnt ys.length y := by
        simp only [strLen]
        rw [List.take_of_length_le (by simp), List.take_left' rfl, List.mapIdx_append, List.mapIdx_singleton,
          List.sum_append, List.sum_singleton, Nat.zero_add]
        omega
      have hout' : strOut ws.length (ys ++ [y]) ys.length = strLen ws.length (ys ++ [y]) (ys.length + 1) - 1 := by
        simp [strOut, hk]
      cases hy : y.2
      · have hc : strCnt ys.length y = 1 := by simp [strCnt, hk, hy]
        rw [hout', hsucc, hc, ← hlen]
        simp [pushNodeS, strNodes, hk, hy, hout]
      · have hc : strCnt ys.length y = 2 := by simp [strCnt, hk, hy]
        rw [hout', hsucc, hc, ← hlen]
        simp [pushNodeS, strNodes, hk, hy, hout]
        simpa [List.length_flatten] using hlen

/-- **The string of a list of items, item by item**: the nodes written depend on the old program through its
length only. -/
theorem pushAll_eq (ws : WordProgram) (l : List (ℕ × Bool)) :
    pushAll ws l = ((strRes ws.length l).1, ws ++ (strRes ws.length l).2) := by
  rw [pushAll_eq_foldl, foldl_strStep]
  simp [strRes]

/-! ## The strings of the trees of the left side -/

/-- The number of nodes written for a list of items. -/
def strTotal (l : List (ℕ × Bool)) : ℕ := (l.reverse.mapIdx strCnt).sum

theorem length_strRes (L : ℕ) (l : List (ℕ × Bool)) : (strRes L l).2.length = strTotal l :=
  length_flatten_strNodes L l.reverse

/-- The contours of the trees of the left side. -/
def leftContours (fs : List (Bool × RTree)) : List (List (ℕ × Bool)) :=
  (fs.filter fun f => !f.1).map fun f => f.2.contour

/-- **The length before the string of the tree `j` of the left side.** -/
def leftLen (L : ℕ) (cs : List (List (ℕ × Bool))) (j : ℕ) : ℕ := L + ((cs.take j).map strTotal).sum

/-- The strings of a list of lists of items, one after the other. -/
def leftNodesL : WordProgram → List (List (ℕ × Bool)) → List (Option ℕ) × WordProgram
  | ws, [] => ([], ws)
  | ws, l :: ls => ((pushAll ws l).1 :: (leftNodesL (pushAll ws l).2 ls).1, (leftNodesL (pushAll ws l).2 ls).2)

theorem leftNodes_eq_L : ∀ (ws : WordProgram) (fs : List (Bool × RTree)),
    leftNodes ws fs = leftNodesL ws (leftContours fs)
  | _, [] => rfl
  | ws, f :: fs => by
    unfold leftNodes
    by_cases h : f.1
    · simp only [h, if_true, leftContours, List.filter_cons, Bool.not_true, Bool.false_eq_true, if_false]
      exact leftNodes_eq_L ws fs
    · simp only [h, Bool.false_eq_true, if_false, leftContours, List.filter_cons, Bool.not_false, if_true,
        List.map_cons, leftNodesL, stringNode]
      rw [leftNodes_eq_L (pushAll ws f.2.contour).2 fs]
      rfl

theorem leftNodesL_eq : ∀ (ws : WordProgram) (cs : List (List (ℕ × Bool))),
    leftNodesL ws cs = (cs.mapIdx fun j l => (strRes (leftLen ws.length cs j) l).1,
      ws ++ (cs.mapIdx fun j l => (strRes (leftLen ws.length cs j) l).2).flatten)
  | ws, [] => by simp [leftNodesL]
  | ws, l :: ls => by
    rw [leftNodesL, leftNodesL_eq _ ls, pushAll_eq]
    have hL : ∀ j, leftLen (ws ++ (strRes ws.length l).2).length ls j = leftLen ws.length (l :: ls) (j + 1) := by
      intro j
      simp only [leftLen, List.length_append, length_strRes, List.take_succ_cons, List.map_cons, List.sum_cons]
      omega
    have h0 : leftLen ws.length (l :: ls) 0 = ws.length := by simp [leftLen]
    simp only [List.mapIdx_cons, h0, hL, List.flatten_cons, List.append_assoc]

/-- **The strings of the trees of the left side, tree by tree**: each written at the length left by the earlier
ones. -/
theorem leftNodes_eq (ws : WordProgram) (fs : List (Bool × RTree)) :
    leftNodes ws fs = ((leftContours fs).mapIdx fun j l => (strRes (leftLen ws.length (leftContours fs) j) l).1,
      ws ++ ((leftContours fs).mapIdx fun j l => (strRes (leftLen ws.length (leftContours fs) j) l).2).flatten) := by
  rw [leftNodes_eq_L, leftNodesL_eq]

end SymPlGH.Paper.Section14Record
