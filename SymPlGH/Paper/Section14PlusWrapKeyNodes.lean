module

public import SymPlGH.Paper.Section14PlusDiscGeomSeamSound

/-!
# The nodes of the keys of the wraps of the discs with seams (Lemma 14.36)

The key of every entry of `Record.wrapEs'` is an occurrence of a node of one of four kinds: a node of the flattened
program (`flatAddr`), the node of a port of an item (the flattened node of a node item, the leaf of a letter spelling
a wire item), the empty node, or the node `0` (the default of a missing port). So every property of nodes that holds
at these four kinds holds at the node of every key.

* `Record.wrapEs'_keyNodes`: the nodes of the keys of the entries of every node of the expressions;
* `Record.wrapKeys'_keyNodes`: the nodes of the keys of `Record.wrapKeys'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  (leg : ℕ → ℕ → ℕ → Letter → CExpr P.R.signature) (cands : Bool → List Letter)

/-- **The nodes of the keys of a list of entries satisfy `N`.** -/
def KeyNodesIn (N : ℕ → Prop) (es : List GeomEntry) : Prop := ∀ x ∈ es, N x.2.2.1

theorem keyNodesIn_nil (N : ℕ → Prop) : KeyNodesIn N [] := fun _ h => absurd h List.not_mem_nil

theorem keyNodesIn_append {N : ℕ → Prop} {es es' : List GeomEntry} (h : KeyNodesIn N es) (h' : KeyNodesIn N es') :
    KeyNodesIn N (es ++ es') := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact h' x hx

theorem keyNodesIn_prefE {N : ℕ → Prop} {es : List GeomEntry} (h : KeyNodesIn N es) (pre : List Step) :
    KeyNodesIn N (prefE pre es) := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact h y hy

/-- **A node property closed under the four kinds of nodes of keys**: the flattened nodes, the nodes of the ports of
the items, the empty node and the node `0`. -/
structure KeyNodeClosed (N : ℕ → Prop) : Prop where
  flat : ∀ p, N (Cat.flatAddr r.program p)
  item : ∀ (it : Item), ∀ q ∈ Cat.itemPorts r.program it, N q.1
  empty : N (Cat.emptyAddr r.program)
  zero : N 0

variable {Cat r}

section Closed

variable {N : ℕ → Prop} (hN : KeyNodeClosed Cat r N)
include hN

theorem KeyNodeClosed.ports (c : List Item) : ∀ q ∈ Cat.ports r.program c, N q.1 := by
  intro q hq
  obtain ⟨it, -, hit⟩ := List.mem_flatMap.mp hq
  exact hN.item it q hit

theorem KeyNodeClosed.ports_dual (c : List Item) : ∀ q ∈ dualPorts (Cat.ports r.program c), N q.1 := by
  intro q hq
  unfold dualPorts at hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  exact hN.ports c q' (List.mem_reverse.mp hq')

theorem KeyNodeClosed.ports_rot (c : List Item) : ∀ q ∈ rotPorts Cat r.program c, N q.1 := by
  intro q hq
  unfold rotPorts at hq
  cases h : dualPorts (Cat.ports r.program c) with
  | nil =>
      rw [h] at hq
      rcases List.mem_singleton.mp hq with rfl
      exact hN.empty
  | cons a l =>
      rw [h] at hq
      exact hN.ports_dual c q (by rw [h]; exact hq)

theorem KeyNodeClosed.getD {l : List (ℕ × Bool)} (hl : ∀ q ∈ l, N q.1) (t : ℕ) : N (l.getD t (0, false)).1 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[t]? with
  | none => exact hN.zero
  | some q => exact hl q (List.mem_of_getElem? h)

theorem keyNodes_rotateE (c₁ : List Item) (o : ℕ) : KeyNodesIn N (rotateE Cat r.program c₁ o) := by
  intro x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  exact hN.getD (hN.ports_dual c₁) j

theorem keyNodes_rotMapE' {α β : Type} (oR : Option α) (oL : Option β)
    (ss : List (Option (RotSide P) × Option (RotSide P))) (c₁ : List Item) (base : ℕ) {inner : List GeomEntry}
    (hin : KeyNodesIn N inner) : KeyNodesIn N (rotMapE' Cat r.program oR oL ss c₁ base inner) := by
  refine keyNodesIn_append ?_ (keyNodesIn_prefE hin _)
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  exact hN.getD (hN.ports_rot c₁) t

theorem keyNodes_crossWrapsE (o i : ℕ) (b : Bool) (cuts : List ℕ) :
    KeyNodesIn N (crossWrapsE Cat r o i b cuts) := by
  intro x hx
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp hx
  exact hN.flat _

theorem keyNodes_detReadE (k : ℕ) : ∀ (d p o : ℕ) (G : List ℕ), KeyNodesIn N (Record.detReadE Cat K r k d p o G)
  | 0, p, o, G => by simp [Record.detReadE, KeyNodesIn]
  | d + 1, p, o, G => by
      rcases hs : readoutSplit r.program p with _ | ⟨a, b⟩
      · simp [Record.detReadE, hs, KeyNodesIn]
      simp only [Record.detReadE, hs]
      exact keyNodesIn_append (keyNodes_crossWrapsE hN _ _ _ _)
        (keyNodesIn_prefE (keyNodes_detReadE k d b (o + 16) _) _)

mutual
theorem keyNodes_detTreeE (i : ℕ) (s : Bool) : ∀ (t : RTree) (j o : ℕ) (G : List ℕ),
    KeyNodesIn N (Record.detTreeE Cat K r i s t j o G)
  | .equality cs, j, o, G => by
      simp only [Record.detTreeE]
      exact keyNodes_detForestE i s cs j o G
  | .crossing _ p inv c, j, o, G => by
      simp only [Record.detTreeE]
      exact keyNodesIn_append (keyNodes_crossWrapsE hN _ _ _ _)
        (keyNodesIn_prefE (keyNodes_detTreeE i s c j (o + 16) _) _)
  | .readout _ k p d, j, o, G => by
      simp only [Record.detTreeE]
      exact keyNodes_detReadE K hN k d p o G
  | .corner _, j, o, G => by simp [Record.detTreeE, KeyNodesIn]

theorem keyNodes_detForestE (i : ℕ) (s : Bool) : ∀ (ts : RForest) (j o : ℕ) (G : List ℕ),
    KeyNodesIn N (Record.detForestE Cat K r i s ts j o G)
  | .nil, j, o, G => by simp [Record.detForestE, KeyNodesIn]
  | .cons t .nil, j, o, G => by
      simp only [Record.detForestE]
      exact keyNodes_detTreeE i s t j o G
  | .cons t (.cons t' ts), j, o, G => by
      simp only [Record.detForestE]
      exact keyNodesIn_append (keyNodesIn_prefE (keyNodes_detForestE i s (.cons t' ts) _ _ G) _)
        (keyNodesIn_prefE (keyNodes_detTreeE i s t (j + 1) _ _) _)
end

theorem keyNodes_insCupsE {W A : Type} (KK : Kinds W A) (d : Disc W A) (n : ℕ) (Xs : List (List W))
    (kf : ℕ → OccKey) (hkf : ∀ j, N (kf j).1) (es : List (List Step × List W × OccKey))
    (hes : ∀ x ∈ es, N x.2.2.1) : ∀ x ∈ insCupsE KK d n Xs kf es, N x.2.2.1 := by
  intro x hx
  rcases insCupsE_keys d n Xs kf es x hx with ⟨y, hy, hxy⟩ | ⟨j, hj, hxj⟩
  · rw [hxy]; exact hes y hy
  · rw [hxj]; exact hkf j

theorem keyNodes_disc {E : List GeomEntry} (h : KeyNodesIn N E) :
    KeyNodesIn N (E, prefE [Step.tens_l] E).1 ∧ KeyNodesIn N (E, prefE [Step.tens_l] E).2 :=
  ⟨h, keyNodesIn_prefE h _⟩

theorem keyNodes_nil2 :
    KeyNodesIn N (([], []) : List GeomEntry × List GeomEntry).1 ∧
      KeyNodesIn N (([], []) : List GeomEntry × List GeomEntry).2 :=
  ⟨keyNodesIn_nil N, keyNodesIn_nil N⟩

set_option maxHeartbeats 4000000 in
/-- **The nodes of the keys of the entries of every node of the expressions** satisfy every node property closed
under the four kinds of nodes of keys. -/
theorem Record.wrapEs'_keyNodes : ∀ i o, KeyNodesIn N (Record.wrapEs' Cat K r leg cands i o).1 ∧
    KeyNodesIn N (Record.wrapEs' Cat K r leg cands i o).2 := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro o
  have hsub : ∀ (a : ℕ) (p : List Step),
      KeyNodesIn N (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o)
        else ([], [])).1 ∧
      KeyNodesIn N (if a < i then Record.wrapEs' Cat K r leg cands a (Record.childOff Cat K r i p o)
        else ([], [])).2 := by
    intro a p
    split
    · exact ih a ‹_› _
    · exact keyNodes_nil2 hN
  rw [Record.wrapEs']
  by_cases hi : i < r.exprs.length
  swap
  · simp only [hi, ↓reduceDIte]
    exact keyNodes_nil2 hN
  simp only [hi, ↓reduceDIte, dite_eq_ite]
  generalize r.exprs[i] = E
  cases E with
  | cup p =>
      exact keyNodes_disc hN (fun x hx => by
        rcases List.mem_singleton.mp hx with rfl
        exact hN.flat p)
  | juxt a b =>
      exact ⟨keyNodesIn_append (keyNodesIn_prefE (hsub a _).1 _) (keyNodesIn_prefE (hsub b _).1 _),
        keyNodesIn_append (hsub a _).2 (keyNodesIn_prefE (hsub b _).2 _)⟩
  | mtensor a b =>
      exact ⟨keyNodesIn_append (keyNodesIn_prefE (hsub a _).1 _) (keyNodesIn_prefE (hsub b _).1 _),
        keyNodesIn_append (hsub a _).2 (keyNodesIn_prefE (hsub b _).2 _)⟩
  | placeCup p a n =>
      simp only
      split
      · exact keyNodes_disc hN (keyNodes_insCupsE hN _ _ _ _ _ (fun j => hN.flat _) _ (hsub a _).1)
      · exact keyNodes_nil2 hN
  | rotate a k =>
      simp only
      split
      · exact keyNodes_disc hN (keyNodesIn_append (keyNodesIn_prefE (hsub a _).1 _) (keyNodes_rotateE hN _ _))
      · exact keyNodes_nil2 hN
  | close a _ _ => exact keyNodes_disc hN (keyNodesIn_prefE (hsub a _).1 _)
  | apply m _ => exact keyNodes_disc hN (keyNodesIn_prefE (hsub m _).2 _)
  | mcomp a b =>
      refine keyNodes_disc hN ?_
      split
      · split
        · exact (hsub a _).1
        · exact keyNodesIn_prefE (hsub b _).2 _
      · exact keyNodesIn_prefE (hsub b _).2 _
  | scalar _ a => exact hsub a _
  | detached t w =>
      simp only
      split
      · exact keyNodes_disc hN (keyNodesIn_prefE (keyNodes_detTreeE K hN _ _ _ _ _ _) _)
      · exact keyNodes_nil2 hN
  | bend a _ => exact keyNodes_disc hN (keyNodesIn_prefE (hsub a _).1 _)
  | rotMap tR tL j k =>
      simp only
      repeat' split
      all_goals first
        | exact keyNodes_nil2 hN
        | exact keyNodes_disc hN (keyNodes_rotMapE' hN _ _ _ _ _ (ih j ‹_› _).1)
        | exact keyNodes_disc hN (keyNodes_rotMapE' hN _ _ _ _ _ (keyNodesIn_nil N))
  | _ => exact keyNodes_nil2 hN

/-- **The nodes of the keys of `Record.wrapKeys'`** satisfy every node property closed under the four kinds of nodes
of keys. -/
theorem Record.wrapKeys'_keyNodes (i o : ℕ) :
    ∀ y ∈ Record.wrapKeys' Cat K r leg cands i o, N y.2.1 := by
  intro y hy
  obtain ⟨x, hx, -, rfl⟩ := (Record.mem_wrapKeys' Cat K r leg cands).mp hy
  exact (Record.wrapEs'_keyNodes K leg cands hN i o).1 x hx

end Closed

end SymPlGH.Paper.Section14Composite
