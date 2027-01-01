module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleBlocksDown
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsTangleNorm
public import SymPlGH.Paper.Section14RecordPlusRunsMoveNormFlat
public import SymPlGH.Paper.Section14RecordPlusRunsMoveCupSubChains
public import SymPlGH.Paper.Section14RecordMoveShadedLeafOp

/-!
# The ports of a tree after its normal form carry the occurrences down (Lemma 14.40, (R3); Lemma 14.22)

Let `t` be a tree on a program and `t.norm s` its normal form, with items `l`. Every occurrence of a node `q` of the
program before the normal form in a port of the dual of the items `l` is an occurrence in a port of the duals of the
entries of the contour of `t` with its crossings on legs that end nowhere removed, written one node each
(`slRegroupNodes`), at the same places of the letters (`portMap_norm_regroup`), and conversely
(`portMap_norm_regroup_rev`); both come from one relation in the two directions (`portEq_norm_regroup`).

A port relation (`PortRel`) carries the occurrences down and keeps the number of letters; it composes, juxtaposes and
dualizes, and so does the relation in both directions (`PortEq`). A concatenation `m = a b` written later than `q` relates its port to the ports of `a` and `b`, and a dual
`m = j^∨` its port to the dual port of `j` (`PlusCatalogue.FlatCat`). The normal form merges two crossings into one by
a concatenation (and a dual), and absorbs a crossing into a readout leaf by a dual and two concatenations; so the ports
of its items relate to the ports of the contour (`portRel_norm`), and the duals of these to the nodes written for the
entries of the contour.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram}

/-! ## Port relations -/

variable (Cat ws) in
/-- **The ports `W` carry the occurrences of `Q` down to the ports `V`, with as many letters.** -/
def PortRel (Q : ℕ) (W V : List (ℕ × Bool)) : Prop := PortMap Cat ws Q W V ∧ Cat.pLen ws W = Cat.pLen ws V

theorem PortRel.refl (Q : ℕ) (W : List (ℕ × Bool)) : PortRel Cat ws Q W W := ⟨PortMap.refl Q W, rfl⟩

theorem portMap_trans {Q : ℕ} {A B C : List (ℕ × Bool)} (h₁ : PortMap Cat ws Q A B) (h₂ : PortMap Cat ws Q B C) :
    PortMap Cat ws Q A C := by
  intro L w R kd hA hk
  obtain ⟨L', w', R', kd', hB, hk', hp⟩ := h₁ L w R kd hA hk
  obtain ⟨L'', w'', R'', kd'', hC, hk'', hp'⟩ := h₂ L' w' R' kd' hB hk'
  exact ⟨L'', w'', R'', kd'', hC, hk'', fun p hp'' => (hp' p hp'').trans (hp p hp'')⟩

theorem PortRel.trans {Q : ℕ} {A B C : List (ℕ × Bool)} (h₁ : PortRel Cat ws Q A B) (h₂ : PortRel Cat ws Q B C) :
    PortRel Cat ws Q A C := ⟨portMap_trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

theorem portMap_nil (Q : ℕ) (V : List (ℕ × Bool)) : PortMap Cat ws Q [] V := by
  intro L w R kd h; exact absurd h (by simp)

/-- **Port maps juxtapose**, the first two of as many letters. -/
theorem portMap_append {Q : ℕ} {A B A' B' : List (ℕ × Bool)} (h₁ : PortMap Cat ws Q A B) (h₂ : PortMap Cat ws Q A' B')
    (hl : Cat.pLen ws A = Cat.pLen ws B) : PortMap Cat ws Q (A ++ A') (B ++ B') := by
  intro L w R kd hW hk
  have second : ∀ a', L = A ++ a' → A' = a' ++ w :: R → ∃ L' w' R' kd', B ++ B' = L' ++ w' :: R' ∧
      kd' ∈ portOccs (Cat.plusProgram ws) Q w' ∧
      ∀ p < Cat.qLen ws Q, Cat.pLen ws L' + Cat.occPos ws Q kd' p = Cat.pLen ws L + Cat.occPos ws Q kd p := by
    intro a' hL hA'
    obtain ⟨L', w', R', kd', hB', hk', hp⟩ := h₂ a' w R kd hA' hk
    refine ⟨B ++ L', w', R', kd', by rw [hB']; simp, hk', fun p hp' => ?_⟩
    rw [pLen_append, hL, pLen_append, ← hl]; have := hp p hp'; omega
  rcases List.append_eq_append_iff.mp hW with ⟨a', hL, hA'⟩ | ⟨c', hA, hR⟩
  · exact second a' hL hA'
  · cases c' with
    | nil => exact second [] (by simpa using hA.symm) (by simpa using hR.symm)
    | cons c c'' =>
      simp only [List.cons_append, List.cons.injEq] at hR
      obtain ⟨rfl, rfl⟩ := hR
      obtain ⟨L', w', R', kd', hB, hk', hp⟩ := h₁ L w c'' kd hA hk
      exact ⟨L', w', R' ++ B', kd', by rw [hB]; simp, hk', hp⟩

theorem PortRel.append {Q : ℕ} {A B A' B' : List (ℕ × Bool)} (h₁ : PortRel Cat ws Q A B) (h₂ : PortRel Cat ws Q A' B') :
    PortRel Cat ws Q (A ++ A') (B ++ B') :=
  ⟨portMap_append h₁.1 h₂.1 h₁.2, by rw [pLen_append, pLen_append, h₁.2, h₂.2]⟩

theorem dualPorts_mid (L R : List (ℕ × Bool)) (w : ℕ × Bool) :
    dualPorts (L ++ w :: R) = dualPorts R ++ dualP w :: dualPorts L := by
  simp [dualPorts, dualP]

theorem occPos_flipK {Q : ℕ} {w : ℕ × Bool} {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q w) {p : ℕ}
    (hp : p < Cat.qLen ws Q) : Cat.occPos ws Q (Cat.flipK ws Q w kd) p = Cat.plen ws w - 1 - Cat.occPos ws Q kd p := by
  have hle := occ_le Cat ws hk
  unfold PlusCatalogue.occPos PlusCatalogue.flipK
  cases h : kd.2 <;> simp only [Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] <;> omega

theorem pLen_cons_np (w : ℕ × Bool) (R : List (ℕ × Bool)) : Cat.pLen ws (w :: R) = Cat.plen ws w + Cat.pLen ws R := by
  simp [PlusCatalogue.pLen]

/-- **Port relations dualize.** -/
theorem PortRel.dual {Q : ℕ} {W V : List (ℕ × Bool)} (h : PortRel Cat ws Q W V) :
    PortRel Cat ws Q (dualPorts W) (dualPorts V) := by
  refine ⟨fun L₃ w R₃ kd hW hk => ?_, by rw [pLen_dualPorts, pLen_dualPorts, h.2]⟩
  obtain ⟨L₀, w₀, R₀, hW₀, rfl, hL₃⟩ := dualPorts_split hW
  have hk₀ : Cat.flipK ws Q (dualP w₀) kd ∈ portOccs (Cat.plusProgram ws) Q w₀ := by
    have := flipK_mem Cat ws hk; rwa [dualP_dualP] at this
  obtain ⟨L', w', R', kd', hV, hk', hp⟩ := h.1 L₀ w₀ R₀ _ hW₀ hk₀
  refine ⟨dualPorts R', dualP w', dualPorts L', Cat.flipK ws Q w' kd', by rw [hV, dualPorts_mid], flipK_mem Cat ws hk',
    fun p hp' => ?_⟩
  have hT := h.2
  rw [hW₀, hV, pLen_append, pLen_append, pLen_cons_np, pLen_cons_np] at hT
  have e1 := occPos_flipK hk' hp'
  have e2 := occPos_flipK hk hp'
  rw [plen_dualP] at e2
  have b1 := runOccPos_lt Cat ws Q hk' hp'
  have b2 := runOccPos_lt Cat ws Q hk₀ hp'
  have b3 := runOccPos_lt Cat ws Q hk hp'
  rw [plen_dualP] at b3
  have := hp p hp'
  rw [hL₃, pLen_dualPorts, pLen_dualPorts, e1]
  omega

/-! ## Concatenations and duals written after `q` -/

section Nodes

variable (hF : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hF hB hq

omit hF hB hq in
theorem pLen_one (w : ℕ × Bool) : Cat.pLen ws [w] = Cat.plen ws w := by simp [PlusCatalogue.pLen]

/-- **The port of a concatenation is the ports of its two nodes.** -/
theorem portRel_cat {m a b : ℕ} (hm : m < ws.length) (hmq : m ≠ q) (h : ws.getD m .empty = .cat a b)
    (ha : a < m) (hb : b < m) :
    PortRel Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws m, false)] [(Cat.flatAddr ws a, false), (Cat.flatAddr ws b, false)] := by
  refine ⟨fun L w R kd hW hk => ?_, ?_⟩
  · have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons x L => simp at hW
    subst hL
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    rw [((hF ws hB m hm q hq).1 a b h), if_neg hmq, List.nil_append, List.mem_append] at hk
    rcases hk with hk | hk
    · exact ⟨[], _, _, kd, rfl, hk, fun _ _ => rfl⟩
    · obtain ⟨kd₀, hk₀, rfl⟩ := List.mem_map.mp hk
      refine ⟨[(Cat.flatAddr ws a, false)], _, [], kd₀, rfl, hk₀, fun p hp => ?_⟩
      rw [pLen_one, plen_eq]
      simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
      unfold PlusCatalogue.occPos
      split <;> omega
  · show Cat.pLen ws [(Cat.flatAddr ws m, false)] = Cat.pLen ws ([(Cat.flatAddr ws a, false)] ++ [(Cat.flatAddr ws b, false)])
    rw [pLen_append, pLen_one, pLen_one, pLen_one]
    exact bLam_cat Cat hm h ha hb

/-- **The port of a dual is the dual port of its node.** -/
theorem portRel_dualNode {m j : ℕ} (hm : m < ws.length) (hmq : m ≠ q) (h : ws.getD m .empty = .dual j) (hj : j < m) :
    PortRel Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws m, false)] [(Cat.flatAddr ws j, true)] ∧
    PortRel Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws j, true)] [(Cat.flatAddr ws m, false)] := by
  have hocc := (hF ws hB m hm q hq).2.1 j h
  rw [if_neg hmq, List.nil_append] at hocc
  have hlen : Cat.pLen ws [(Cat.flatAddr ws m, false)] = Cat.pLen ws [(Cat.flatAddr ws j, true)] := by
    rw [pLen_one, pLen_one]
    have := bLam_dualNode Cat hm h hj
    have e := plen_dual Cat ws (Cat.flatAddr ws j, true)
    simp only [Bool.not_true] at e
    rw [← e]; exact this
  have single : ∀ w w' : ℕ × Bool, portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w =
      portOccs (Cat.plusProgram ws) (Cat.flatAddr ws q) w' → PortMap Cat ws (Cat.flatAddr ws q) [w] [w'] := by
    intro w w' he L x R kd hW hk
    have hL : L = [] := by
      cases L with
      | nil => rfl
      | cons y L => simp at hW
    subst hL
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], w', [], kd, rfl, by rw [← he]; exact hk, fun _ _ => rfl⟩
  exact ⟨⟨single _ _ hocc, hlen⟩, ⟨single _ _ hocc.symm, hlen.symm⟩⟩


/-- **The ports of the two nodes of a concatenation are its port.** -/
theorem portRel_cat_rev {m a b : ℕ} (hm : m < ws.length) (hmq : m ≠ q) (h : ws.getD m .empty = .cat a b)
    (ha : a < m) (hb : b < m) :
    PortRel Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws a, false), (Cat.flatAddr ws b, false)] [(Cat.flatAddr ws m, false)] := by
  refine ⟨fun L w R kd hW hk => ?_, (portRel_cat hF hB hq hm hmq h ha hb).2.symm⟩
  have hocc := (hF ws hB m hm q hq).1 a b h
  rw [if_neg hmq, List.nil_append] at hocc
  match L, hW with
  | [], hW =>
    simp only [List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, -⟩ := hW
    exact ⟨[], _, [], kd, rfl, by rw [hocc]; exact List.mem_append_left _ hk, fun _ _ => rfl⟩
  | [x], hW =>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hW
    obtain ⟨rfl, rfl, -⟩ := hW
    refine ⟨[], _, [], (kd.1 + ((Cat.plusProgram ws).word (Cat.flatAddr ws a)).length, kd.2), rfl,
      by rw [hocc]; exact List.mem_append_right _ (List.mem_map.mpr ⟨kd, hk, rfl⟩), fun p hp => ?_⟩
    rw [pLen_one, plen_eq]
    simp only [PlusCatalogue.pLen, List.map_nil, List.sum_nil, Nat.zero_add]
    unfold PlusCatalogue.occPos
    split <;> omega
  | x :: y :: L, hW => simp at hW

end Nodes

variable (Cat ws) in
/-- **The ports `W` and `V` carry the occurrences of `Q` to each other, with as many letters.** -/
def PortEq (Q : ℕ) (W V : List (ℕ × Bool)) : Prop := PortRel Cat ws Q W V ∧ PortRel Cat ws Q V W

theorem PortEq.refl (Q : ℕ) (W : List (ℕ × Bool)) : PortEq Cat ws Q W W := ⟨PortRel.refl Q W, PortRel.refl Q W⟩

theorem PortEq.symm {Q : ℕ} {W V : List (ℕ × Bool)} (h : PortEq Cat ws Q W V) : PortEq Cat ws Q V W := ⟨h.2, h.1⟩

theorem PortEq.trans {Q : ℕ} {A B C : List (ℕ × Bool)} (h₁ : PortEq Cat ws Q A B) (h₂ : PortEq Cat ws Q B C) :
    PortEq Cat ws Q A C := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem PortEq.append {Q : ℕ} {A B A' B' : List (ℕ × Bool)} (h₁ : PortEq Cat ws Q A B) (h₂ : PortEq Cat ws Q A' B') :
    PortEq Cat ws Q (A ++ A') (B ++ B') := ⟨h₁.1.append h₂.1, h₁.2.append h₂.2⟩

theorem PortEq.dual {Q : ℕ} {W V : List (ℕ × Bool)} (h : PortEq Cat ws Q W V) :
    PortEq Cat ws Q (dualPorts W) (dualPorts V) := ⟨h.1.dual, h.2.dual⟩

section NodesEq

variable (hF : Cat.FlatCat) (hB : Backward ws) {q : ℕ} (hq : q < ws.length)
include hF hB hq

theorem portEq_cat {m a b : ℕ} (hm : m < ws.length) (hmq : m ≠ q) (h : ws.getD m .empty = .cat a b)
    (ha : a < m) (hb : b < m) :
    PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws m, false)] [(Cat.flatAddr ws a, false), (Cat.flatAddr ws b, false)] :=
  ⟨portRel_cat hF hB hq hm hmq h ha hb, portRel_cat_rev hF hB hq hm hmq h ha hb⟩

theorem portEq_dualNode {m j : ℕ} (hm : m < ws.length) (hmq : m ≠ q) (h : ws.getD m .empty = .dual j) (hj : j < m) :
    PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws m, false)] [(Cat.flatAddr ws j, true)] :=
  portRel_dualNode hF hB hq hm hmq h hj

end NodesEq

/-! ## Items, contours and the normal form -/

variable (Cat ws) in
/-- The ports of the entries of a contour. -/
def contourPorts (c : List (ℕ × Bool)) : List (ℕ × Bool) := c.map fun x => (Cat.flatAddr ws x.1, x.2)

theorem contourPorts_append (a b : List (ℕ × Bool)) :
    contourPorts Cat ws (a ++ b) = contourPorts Cat ws a ++ contourPorts Cat ws b := by simp [contourPorts]

/-- The items of a list of trees, one after the other. -/
def listItems : List RTree → Option (List Item)
  | [] => some []
  | t :: ts => t.items.bind fun l => (listItems ts).map (l ++ ·)

theorem listItems_append : ∀ (A B : List RTree) (l : List Item), listItems (A ++ B) = some l →
    ∃ l₁ l₂, listItems A = some l₁ ∧ listItems B = some l₂ ∧ l = l₁ ++ l₂
  | [], B, l, h => ⟨[], l, rfl, h, rfl⟩
  | t :: A, B, l, h => by
    simp only [List.cons_append, listItems] at h
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨la, ha, rfl⟩ := Option.map_eq_some_iff.mp h'
    obtain ⟨l₁, l₂, h1, h2, rfl⟩ := listItems_append A B la ha
    refine ⟨lt ++ l₁, l₂, ?_, h2, by simp⟩
    simp [listItems, ht, h1]

theorem listItems_ofTrees : ∀ ts : List RTree, (RForest.ofTrees ts).items = listItems ts
  | [] => rfl
  | t :: ts => by simp only [RForest.ofTrees, RForest.items, listItems, listItems_ofTrees ts]

theorem forest_items_trees : ∀ cs : RForest, cs.items = listItems cs.trees
  | .nil => rfl
  | .cons t rest => by simp only [RForest.items, RForest.trees, listItems, forest_items_trees rest]

theorem items_collapse (L : List RTree) : (RTree.collapse L).items = listItems L := by
  match L with
  | [] => rfl
  | [t] =>
    simp only [RTree.collapse, listItems]
    cases t.items <;> simp
  | t :: u :: ts => simp only [RTree.collapse, RTree.items, listItems_ofTrees]

theorem listItems_spliceOne (u : RTree) : listItems u.spliceOne = u.items := by
  cases u with
  | equality cs => simp only [RTree.spliceOne, RTree.items, forest_items_trees]
  | crossing _ _ _ _ => simp only [RTree.spliceOne, listItems]; cases RTree.items _ <;> simp
  | readout _ _ _ _ => simp [RTree.spliceOne, listItems, RTree.items]
  | corner _ => simp [RTree.spliceOne, listItems, RTree.items]

theorem ports_crossingItems (p : ℕ) (inv : Bool) (l : List Item) :
    Cat.ports ws (if inv then Item.node p false :: l ++ [Item.node p true] else Item.node p true :: l ++ [Item.node p false]) =
      [(Cat.flatAddr ws p, !inv)] ++ Cat.ports ws l ++ [(Cat.flatAddr ws p, inv)] := by
  cases inv <;> simp [PlusCatalogue.ports, PlusCatalogue.itemPorts]

mutual
/-- **The items of a tree are nodes.** -/
theorem RTree.items_allNodes : ∀ (t : RTree) (l : List Item), t.items = some l → ∀ it ∈ l, ∃ i b, it = Item.node i b
  | .equality cs, l, h => RForest.items_allNodes cs l h
  | .crossing _ p inv c, l, h => by
    simp only [RTree.items] at h
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := RTree.items_allNodes c l' h'
    intro it hit
    cases inv <;> simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, List.mem_cons, List.mem_append,
      List.mem_singleton, List.not_mem_nil, or_false] at hit <;> rcases hit with rfl | hit | rfl <;> first | exact ⟨_, _, rfl⟩ | exact ih it hit
  | .readout _ _ p _, l, h => by
    simp only [RTree.items, Option.some.injEq] at h
    subst h; intro it hit; simp at hit; exact ⟨_, _, hit⟩
  | .corner _, l, h => by simp [RTree.items] at h

theorem RForest.items_allNodes : ∀ (cs : RForest) (l : List Item), cs.items = some l → ∀ it ∈ l, ∃ i b, it = Item.node i b
  | .nil, l, h => by simp only [RForest.items, Option.some.injEq] at h; subst h; intro it hit; simp at hit
  | .cons t rest, l, h => by
    simp only [RForest.items] at h
    obtain ⟨lt, ht, h'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨lr, hr, rfl⟩ := Option.map_eq_some_iff.mp h'
    intro it hit
    rcases List.mem_append.mp hit with hit | hit
    · exact RTree.items_allNodes t lt ht it hit
    · exact RForest.items_allNodes rest lr hr it hit
end

theorem ports_dualItems_of_nodes : ∀ (l : List Item), (∀ it ∈ l, ∃ i b, it = Item.node i b) →
    Cat.ports ws (dualItems l) = dualPorts (Cat.ports ws l)
  | [], _ => rfl
  | it :: l, h => by
    obtain ⟨i, b, rfl⟩ := h _ List.mem_cons_self
    have ih := ports_dualItems_of_nodes l fun it' h' => h it' (List.mem_cons_of_mem _ h')
    simp only [dualItems, List.reverse_cons, List.map_append, List.map_cons, List.map_nil] at ih ⊢
    simp only [PlusCatalogue.ports, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at ih ⊢
    rw [ih]
    simp [dualPorts, PlusCatalogue.itemPorts, Item.dual]

mutual
theorem RTree.contour_clearStubs_lt : ∀ (t : RTree) (b : ℕ), t.NodesBelow b → ∀ x ∈ t.clearStubs.contour, x.1 < b
  | .equality cs, b, h => by
    simp only [RTree.clearStubs, RTree.contour]; exact RForest.contour_clearStubs_lt cs b h
  | .crossing _ p _ c, b, h => by
    obtain ⟨hp, hc⟩ := h
    simp only [RTree.clearStubs]
    split
    · simp [RTree.contour, RForest.contour]
    · intro x hx
      simp only [RTree.contour, List.mem_cons, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx | rfl
      · exact hp
      · exact RTree.contour_clearStubs_lt c b hc x hx
      · exact hp
  | .readout _ _ p _, b, h => by simp only [RTree.clearStubs, RTree.contour, List.mem_singleton]; rintro x rfl; exact h
  | .corner _, b, _ => by simp [RTree.clearStubs, RTree.contour]

theorem RForest.contour_clearStubs_lt : ∀ (cs : RForest) (b : ℕ), cs.NodesBelow b →
    ∀ x ∈ cs.clearStubs.contour, x.1 < b
  | .nil, _, _ => by simp [RForest.clearStubs, RForest.contour]
  | .cons t rest, b, h => by
    obtain ⟨ht, hr⟩ := h
    simp only [RForest.clearStubs, RForest.contour, List.mem_append]
    rintro x (hx | hx)
    · exact RTree.contour_clearStubs_lt t b ht x hx
    · exact RForest.contour_clearStubs_lt rest b hr x hx
end

/-! ## A crossing over a tree in normal form -/

section Cross

variable (hF : Cat.FlatCat) (hB : Backward ws) {q : ℕ}
include hF hB

/-- **The ports of a crossing over a tree in normal form, merged, absorbed or kept**, relate to the sides of the
crossing around the ports of that tree. -/
theorem portEq_crossOn (key p : ℕ) (inv : Bool) (t' : RTree) (st : WordProgram × ℕ)
    (hp : p < st.1.length) (hc : ∀ k₂ p₂ inv₂ c₂, t' = .crossing k₂ p₂ inv₂ c₂ → p₂ < st.1.length)
    (hr : ∀ kr k z d, t' = .readout kr k z d → z < st.1.length)
    (hws : ∃ more, ws = (t'.crossOn key p inv st).2.1.1 ++ more) (hne : t' ≠ .equality .nil) (hq : q < st.1.length)
    (l : List Item) (hl : (t'.crossOn key p inv st).1.items = some l) :
    ∃ l', t'.items = some l' ∧ PortEq Cat ws (Cat.flatAddr ws q) (Cat.ports ws l)
      ([(Cat.flatAddr ws p, !inv)] ++ Cat.ports ws l' ++ [(Cat.flatAddr ws p, inv)]) := by
  obtain ⟨more, hws⟩ := hws
  have hqn : ∀ i, st.1.length ≤ i → i ≠ q := fun i hi e => by omega
  match t', hc, hr, hws, hne, hl with
  | .equality .nil, _, _, _, hne, _ => exact absurd rfl hne
  | .equality (.cons u us), _, _, _, _, hl =>
    simp only [RTree.crossOn, RTree.items] at hl
    obtain ⟨l', h', rfl⟩ := Option.map_eq_some_iff.mp hl
    exact ⟨l', h', by rw [ports_crossingItems]; exact PortEq.refl _ _⟩
  | .corner _, _, _, _, _, hl => simp [RTree.crossOn, RTree.items] at hl
  | .crossing k₂ p₂ inv₂ c₂, hc, _, hws, _, hl =>
    have hp₂ := hc k₂ p₂ inv₂ c₂ rfl
    simp only [RTree.crossOn, RTree.items] at hl hws
    obtain ⟨l₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp hl
    refine ⟨if inv₂ then Item.node p₂ false :: l₂ ++ [Item.node p₂ true] else
      Item.node p₂ true :: l₂ ++ [Item.node p₂ false], by simp only [RTree.items, h₂, Option.map_some], ?_⟩
    rw [ports_crossingItems, ports_crossingItems]
    -- the merged node relates to the sides of the two crossings
    have hmerge : PortEq Cat ws (Cat.flatAddr ws q)
        [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, !(mergeNodes st.1 p inv p₂ inv₂).2.1)]
        [(Cat.flatAddr ws p, !inv), (Cat.flatAddr ws p₂, !inv₂)] ∧
      PortEq Cat ws (Cat.flatAddr ws q)
        [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, (mergeNodes st.1 p inv p₂ inv₂).2.1)]
        [(Cat.flatAddr ws p₂, inv₂), (Cat.flatAddr ws p, inv)] := by
      unfold mergeNodes at hws ⊢
      by_cases he : inv = inv₂
      · subst he
        rw [if_pos rfl] at hws ⊢
        obtain ⟨hg, hlt⟩ := getD_appended (base := st.1) (new := [mergeNode p p₂ inv]) (more := more)
          (by simpa using hws) (i := 0) (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero, mergeNode] at hg hlt
        have hqw : q < ws.length := by omega
        cases inv
        · simp only [Bool.false_eq_true, ↓reduceIte] at hg
          have R := portEq_cat hF hB hqw hlt (hqn _ le_rfl) hg hp₂ hp
          exact ⟨by simpa [dualPorts] using R.dual, R⟩
        · simp only [↓reduceIte] at hg
          have R := portEq_cat hF hB hqw hlt (hqn _ le_rfl) hg hp hp₂
          exact ⟨R, by simpa [dualPorts] using R.dual⟩
      · rw [if_neg he] at hws ⊢
        cases inv <;> cases inv₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, not_true_eq_false] at he hws ⊢
        · -- `inv = false`, `inv₂ = true`: the dual of `p₂`, then `len p`
          obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := [.dual p₂, .cat st.1.length p]) (more := more)
            (by simpa using hws) (i := 0) (by simp)
          obtain ⟨hg1, hlt1⟩ := getD_appended (base := st.1) (new := [.dual p₂, .cat st.1.length p]) (more := more)
            (by simpa using hws) (i := 1) (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
          have hqw : q < ws.length := by omega
          have Rc := portEq_cat hF hB hqw hlt1 (hqn _ (by omega)) hg1 (by omega) (by omega)
          have Rd := portEq_dualNode hF hB hqw hlt0 (hqn _ le_rfl) hg0 hp₂
          have far : PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws (st.1.length + 1), false)]
              [(Cat.flatAddr ws p₂, true), (Cat.flatAddr ws p, false)] :=
            Rc.trans (Rd.append (PortEq.refl _ [(Cat.flatAddr ws p, false)]))
          exact ⟨by simpa [dualPorts] using far.dual, far⟩
        · -- `inv = true`, `inv₂ = false`: the dual of `p`, then `p₂ len`
          obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := [.dual p, .cat p₂ st.1.length]) (more := more)
            (by simpa using hws) (i := 0) (by simp)
          obtain ⟨hg1, hlt1⟩ := getD_appended (base := st.1) (new := [.dual p, .cat p₂ st.1.length]) (more := more)
            (by simpa using hws) (i := 1) (by simp)
          simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at hg0 hg1 hlt0
          have hqw : q < ws.length := by omega
          have Rc := portEq_cat hF hB hqw hlt1 (hqn _ (by omega)) hg1 (by omega) (by omega)
          have Rd := portEq_dualNode hF hB hqw hlt0 (hqn _ le_rfl) hg0 hp
          have far : PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws (st.1.length + 1), false)]
              [(Cat.flatAddr ws p₂, false), (Cat.flatAddr ws p, true)] :=
            Rc.trans ((PortEq.refl _ [(Cat.flatAddr ws p₂, false)]).append Rd)
          exact ⟨by simpa [dualPorts] using far.dual, far⟩
    have e1 : [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, !(mergeNodes st.1 p inv p₂ inv₂).2.1)] ++
        Cat.ports ws l₂ ++ [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, (mergeNodes st.1 p inv p₂ inv₂).2.1)] =
        [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, !(mergeNodes st.1 p inv p₂ inv₂).2.1)] ++
        (Cat.ports ws l₂ ++ [(Cat.flatAddr ws (mergeNodes st.1 p inv p₂ inv₂).1, (mergeNodes st.1 p inv p₂ inv₂).2.1)]) := by
      simp
    have e2 : [(Cat.flatAddr ws p, !inv)] ++ ([(Cat.flatAddr ws p₂, !inv₂)] ++ Cat.ports ws l₂ ++
        [(Cat.flatAddr ws p₂, inv₂)]) ++ [(Cat.flatAddr ws p, inv)] =
        [(Cat.flatAddr ws p, !inv), (Cat.flatAddr ws p₂, !inv₂)] ++
        (Cat.ports ws l₂ ++ [(Cat.flatAddr ws p₂, inv₂), (Cat.flatAddr ws p, inv)]) := by
      simp
    rw [e1, e2]
    exact hmerge.1.append ((PortEq.refl _ _).append hmerge.2)
  | .readout kr k z d, _, hr, hws, _, hl =>
    have hz := hr kr k z d rfl
    simp only [RTree.crossOn, RTree.items, Option.some.injEq] at hl hws
    subst hl
    refine ⟨[Item.node z false], rfl, ?_⟩
    simp only [PlusCatalogue.ports, PlusCatalogue.itemPorts, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.cons_append, List.nil_append]
    have hlen3 : (absorbNodes st.1 p z inv).length = 3 := by cases inv <;> simp [absorbNodes]
    obtain ⟨hg0, hlt0⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
      (by simpa using hws) (i := 0) (by omega)
    obtain ⟨hg1, hlt1⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
      (by simpa using hws) (i := 1) (by omega)
    obtain ⟨hg2, hlt2⟩ := getD_appended (base := st.1) (new := absorbNodes st.1 p z inv) (more := more)
      (by simpa using hws) (i := 2) (by omega)
    have hqw : q < ws.length := by omega
    cases inv
    · simp only [absorbNodes, Bool.false_eq_true, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ,
        Nat.add_zero] at hg0 hg1 hg2 hlt0
      have R2 := portEq_cat hF hB hqw hlt2 (hqn _ (by omega)) hg2 (by omega) (by omega)
      have R1 := portEq_cat hF hB hqw hlt1 (hqn _ (by omega)) hg1 (by omega) (by omega)
      have R0 := portEq_dualNode hF hB hqw hlt0 (hqn _ le_rfl) hg0 hp
      have := R2.trans ((R1.trans (R0.append (PortEq.refl _ [(Cat.flatAddr ws z, false)]))).append
        (PortEq.refl _ [(Cat.flatAddr ws p, false)]))
      simpa using this
    · simp only [absorbNodes, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at hg0 hg1 hg2 hlt0
      have R2 := portEq_cat hF hB hqw hlt2 (hqn _ (by omega)) hg2 (by omega) (by omega)
      have R1 := portEq_cat hF hB hqw hlt1 (hqn _ (by omega)) hg1 (by omega) (by omega)
      have R0 := portEq_dualNode hF hB hqw hlt0 (hqn _ le_rfl) hg0 hp
      have := R2.trans (R1.append R0)
      simpa using this

end Cross

/-! ## The normal form -/

section Norm

variable (hF : Cat.FlatCat) (hB : Backward ws) (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool) {q : ℕ}
include hF hB Kt sd

mutual
/-- **The ports of the items of the normal form of a tree relate to the ports of its contour** with its crossings on
legs that end nowhere removed. -/
theorem portEq_norm : ∀ (t : RTree) (s : WordProgram × ℕ), Backward s.1 →
    t.NodesBelow s.1.length → (∀ κ ∈ t.keys, κ < s.2) → t.ReadoutsFit s.1 → (∃ more, ws = (t.norm s).2.1.1 ++ more) →
    q < s.1.length → ∀ l, (t.norm s).1.items = some l →
      PortEq Cat ws (Cat.flatAddr ws q) (Cat.ports ws l) (contourPorts Cat ws t.clearStubs.contour)
  | .equality cs, s, hBs, hb, hk, hf, hws, hq, l, hl => by
    simp only [RTree.norm, items_collapse] at hl hws
    simp only [RTree.clearStubs, RTree.contour]
    exact portEq_normF cs s hBs hb hk hf hws hq l hl
  | .crossing key p inv c, s, hBs, hb, hk, hf, hws, hq, l, hl => by
    simp only [RTree.NodesBelow, RTree.keys, List.mem_cons, forall_eq_or_imp, RTree.ReadoutsFit] at hb hk hf
    obtain ⟨hok, hb', hk', hf', -⟩ := RTree.norm_spec Kt sd c s hBs hb.2 hk.2 hf
    obtain ⟨o₁, -, -, -, -, o₆⟩ := RTree.crossOn_spec Kt sd key p inv (c.norm s).1 (c.norm s).2.1 hok.backward
      (lt_of_lt_of_le hb.1 hok.length_le) (lt_of_lt_of_le hk.1 hok.keys) hb' hk' hf' _ rfl
    simp only [RTree.norm] at hws hl ⊢
    have hwsc : ∃ more, ws = (c.norm s).2.1.1 ++ more := prefix_of_grow hws.choose_spec o₁.grow
    by_cases hlv : c.leaves = 0
    · have hn := (RTree.norm_leafless c s hlv).1
      rw [o₆ hn] at hl
      simp only [RTree.items, RForest.items, Option.some.injEq] at hl
      subst hl
      simp only [RTree.clearStubs, hlv, if_true, RTree.contour, RForest.contour]
      exact PortEq.refl _ _
    · have hn : (c.norm s).1 ≠ .equality .nil := fun h => hlv (by rw [← RTree.norm_leaves c s, h]; rfl)
      simp only [RTree.clearStubs, hlv, if_false, RTree.contour]
      obtain ⟨l', hl', R⟩ := portEq_crossOn hF hB key p inv (c.norm s).1 (c.norm s).2.1
        (lt_of_lt_of_le hb.1 hok.length_le)
        (fun k₂ p₂ inv₂ c₂ h => by rw [h] at hb'; exact hb'.1)
        (fun kr k z d h => by rw [h] at hb'; exact hb')
        hws hn (lt_of_lt_of_le hq hok.length_le) l hl
      have ih := portEq_norm c s hBs hb.2 hk.2 hf hwsc hq l' hl'
      refine R.trans ?_
      have e : contourPorts Cat ws ((p, !inv) :: (c.clearStubs.contour ++ [(p, inv)])) =
          [(Cat.flatAddr ws p, !inv)] ++ contourPorts Cat ws c.clearStubs.contour ++ [(Cat.flatAddr ws p, inv)] := by
        simp [contourPorts]
      rw [e]
      exact ((PortEq.refl _ _).append ih).append (PortEq.refl _ _)
  | .readout _ _ p _, s, _, _, _, _, _, _, l, hl => by
    simp only [RTree.norm, RTree.items, Option.some.injEq] at hl
    subst hl
    simp only [RTree.clearStubs, RTree.contour, contourPorts, PlusCatalogue.ports, PlusCatalogue.itemPorts,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil]
    exact PortEq.refl _ _
  | .corner _, s, _, _, _, _, _, _, l, hl => by simp [RTree.norm, RTree.items] at hl

/-- **The ports of the items of the normal form of the further legs of an equality tensor relate to the ports of
their contour.** -/
theorem portEq_normF : ∀ (cs : RForest) (s : WordProgram × ℕ), Backward s.1 →
    cs.NodesBelow s.1.length → (∀ κ ∈ cs.keys, κ < s.2) → RTree.ReadoutsFit s.1 (.equality cs) →
    (∃ more, ws = (cs.norm s).2.1.1 ++ more) → q < s.1.length → ∀ l, listItems (cs.norm s).1 = some l →
      PortEq Cat ws (Cat.flatAddr ws q) (Cat.ports ws l) (contourPorts Cat ws cs.clearStubs.contour)
  | .nil, _, _, _, _, _, _, _, l, hl => by
    simp only [RForest.norm, listItems, Option.some.injEq] at hl
    subst hl
    exact PortEq.refl _ _
  | .cons t rest, s, hBs, hb, hk, hf, hws, hq, l, hl => by
    simp only [RForest.NodesBelow, RForest.keys, List.mem_append] at hb hk
    have hf₁ : t.ReadoutsFit s.1 := hf.1
    have hf₂ : RTree.ReadoutsFit s.1 (.equality rest) := hf.2
    obtain ⟨hok, -, -, -, -⟩ := RTree.norm_spec Kt sd t s hBs hb.1 (fun κ h => hk κ (.inl h)) hf₁
    obtain ⟨hok₂, -, -, -, -⟩ := RForest.norm_spec Kt sd rest (t.norm s).2.1 hok.backward
      (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hBs hb.2 hf₂)
    simp only [RForest.norm] at hws hl
    obtain ⟨l₁, l₂, h₁, h₂, rfl⟩ := listItems_append _ _ l hl
    rw [listItems_spliceOne] at h₁
    have ih := portEq_norm t s hBs hb.1 (fun κ h => hk κ (.inl h)) hf₁
      (prefix_of_grow hws.choose_spec hok₂.grow) hq l₁ h₁
    have jh := portEq_normF rest (t.norm s).2.1 hok.backward
      (RForest.nodesBelow_le hok.length_le rest hb.2)
      (fun κ h => lt_of_lt_of_le (hk κ (.inr h)) hok.keys) (hok.fitF hBs hb.2 hf₂) hws
      (lt_of_lt_of_le hq hok.length_le) l₂ h₂
    simp only [RForest.clearStubs, RForest.contour]
    rw [contourPorts_append]
    have e : Cat.ports ws (l₁ ++ l₂) = Cat.ports ws l₁ ++ Cat.ports ws l₂ := by
      simp [PlusCatalogue.ports]
    rw [e]
    exact ih.append jh
end

end Norm

/-! ## The nodes of the entries of the contour -/

theorem slRegroupNodes_grow_np : ∀ (ws₀ : WordProgram) (D : List (ℕ × Bool)),
    ∃ m, (slRegroupNodes ws₀ D).2 = ws₀ ++ m
  | ws₀, [] => ⟨[], by simp [slRegroupNodes]⟩
  | ws₀, x :: xs => by
    obtain ⟨m, hm⟩ := slRegroupNodes_grow_np (slNearNode ws₀ x.1 x.2).2 xs
    simp only [slRegroupNodes]
    rw [hm]
    unfold slNearNode
    split
    · exact ⟨m, rfl⟩
    · exact ⟨[.dual x.1] ++ m, by simp⟩

/-- **The duals of the ports of the entries of a contour carry the occurrences down to the nodes written for them.** -/
theorem portEq_regroup (hF : Cat.FlatCat) (hB : Backward ws) {q : ℕ} :
    ∀ (D : List (ℕ × Bool)) (ws₀ : WordProgram), (∃ more, ws = (slRegroupNodes ws₀ D).2 ++ more) →
      (∀ x ∈ D, x.1 < ws₀.length) → q < ws₀.length →
      PortEq Cat ws (Cat.flatAddr ws q) (D.map fun x => (Cat.flatAddr ws x.1, !x.2))
        ((slRegroupNodes ws₀ D).1.map fun q' => (Cat.flatAddr ws q', false))
  | [], _, _, _, _ => by simpa [slRegroupNodes] using PortEq.refl (Cat := Cat) (ws := ws) (Cat.flatAddr ws q) []
  | x :: xs, ws₀, hws, hx, hq => by
    obtain ⟨more, hws⟩ := hws
    have hx₁ := hx x List.mem_cons_self
    obtain ⟨m, hm⟩ := slRegroupNodes_grow_np (slNearNode ws₀ x.1 x.2).2 xs
    have hlen : ws₀.length ≤ (slNearNode ws₀ x.1 x.2).2.length := by
      unfold slNearNode; split <;> simp
    simp only [slRegroupNodes] at hws ⊢
    have ih := portEq_regroup hF hB xs (slNearNode ws₀ x.1 x.2).2 ⟨more, hws⟩
      (fun y hy => lt_of_lt_of_le (hx y (List.mem_cons_of_mem _ hy)) hlen) (lt_of_lt_of_le hq hlen)
    have hhead : PortEq Cat ws (Cat.flatAddr ws q) [(Cat.flatAddr ws x.1, !x.2)]
        [(Cat.flatAddr ws (slNearNode ws₀ x.1 x.2).1, false)] := by
      rw [hm] at hws
      unfold slNearNode at hws ⊢
      cases hb : x.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hws ⊢
        obtain ⟨hg, hlt⟩ := getD_appended (base := ws₀) (new := [.dual x.1]) (more := m ++ more)
          (by simpa using hws) (i := 0) (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hg hlt
        have hqw : q < ws.length := by omega
        exact (portEq_dualNode hF hB hqw hlt (by omega) hg hx₁).symm
      · simp only [↓reduceIte, Bool.not_true]
        exact PortEq.refl _ _
    have := hhead.append ih
    simpa using this

/-! ## The ports after the normal form -/

/-- **The dual of the items of the normal form of a tree and the nodes written for the entries of its contour carry
the occurrences of an old node to each other**, with its crossings on legs that end nowhere removed, read backwards. -/
theorem portEq_norm_regroup (hF : Cat.FlatCat) (hB : Backward ws) (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool)
    (t : RTree) (s : WordProgram × ℕ) (hBs : Backward s.1) (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2)
    (hf : t.ReadoutsFit s.1) (hws : ∃ more, ws = (t.norm s).2.1.1 ++ more) {l : List Item}
    (hl : (t.norm s).1.items = some l) {ws₀ : WordProgram}
    (hws₀ : ∃ more, ws = (slRegroupNodes ws₀ t.clearStubs.contour.reverse).2 ++ more)
    (hs₀ : s.1.length ≤ ws₀.length) {n₀ q : ℕ} (hq : q < n₀) (hn₀ : n₀ ≤ s.1.length) :
    PortEq Cat ws (Cat.flatAddr ws q) (Cat.ports ws (dualItems l))
      ((slRegroupNodes ws₀ t.clearStubs.contour.reverse).1.map fun q' => (Cat.flatAddr ws q', false)) := by
  have R := (portEq_norm hF hB Kt sd (q := q) t s hBs hb hk hf hws (by omega) l hl).dual
  rw [← ports_dualItems_of_nodes l (RTree.items_allNodes _ l hl)] at R
  have e : dualPorts (contourPorts Cat ws t.clearStubs.contour) =
      t.clearStubs.contour.reverse.map fun x => (Cat.flatAddr ws x.1, !x.2) := by
    simp [dualPorts, contourPorts, List.map_reverse]
  rw [e] at R
  exact R.trans (portEq_regroup hF hB _ ws₀ hws₀
    (fun x hx => lt_of_lt_of_le (RTree.contour_clearStubs_lt t _ hb x (List.mem_reverse.mp hx)) hs₀) (by omega))

/-- **The dual of the items of the normal form of a tree carries the occurrences of an old node down to the nodes
written for the entries of its contour**, with its crossings on legs that end nowhere removed, read backwards. -/
theorem portMap_norm_regroup (hF : Cat.FlatCat) (hB : Backward ws) (Kt : SymPlGH.Decision.Even.Open.OpenKit) (sd : Bool)
    (t : RTree) (s : WordProgram × ℕ) (hBs : Backward s.1) (hb : t.NodesBelow s.1.length) (hk : ∀ κ ∈ t.keys, κ < s.2)
    (hf : t.ReadoutsFit s.1) (hws : ∃ more, ws = (t.norm s).2.1.1 ++ more) {l : List Item}
    (hl : (t.norm s).1.items = some l) {ws₀ : WordProgram}
    (hws₀ : ∃ more, ws = (slRegroupNodes ws₀ t.clearStubs.contour.reverse).2 ++ more)
    (hs₀ : s.1.length ≤ ws₀.length) {n₀ q : ℕ} (hq : q < n₀) (hn₀ : n₀ ≤ s.1.length) :
    PortMap Cat ws (Cat.flatAddr ws q) (Cat.ports ws (dualItems l))
      ((slRegroupNodes ws₀ t.clearStubs.contour.reverse).1.map fun q' => (Cat.flatAddr ws q', false)) :=
  (portEq_norm_regroup hF hB Kt sd t s hBs hb hk hf hws hl hws₀ hs₀ hq hn₀).1.1

/-- **The nodes written for the entries of the contour of a tree carry the occurrences of an old node to the dual of
the items of its normal form**, at the item that holds each entry. -/
theorem portMap_norm_regroup_rev (hF : Cat.FlatCat) (hB : Backward ws) (Kt : SymPlGH.Decision.Even.Open.OpenKit)
    (sd : Bool) (t : RTree) (s : WordProgram × ℕ) (hBs : Backward s.1) (hb : t.NodesBelow s.1.length)
    (hk : ∀ κ ∈ t.keys, κ < s.2) (hf : t.ReadoutsFit s.1) (hws : ∃ more, ws = (t.norm s).2.1.1 ++ more) {l : List Item}
    (hl : (t.norm s).1.items = some l) {ws₀ : WordProgram}
    (hws₀ : ∃ more, ws = (slRegroupNodes ws₀ t.clearStubs.contour.reverse).2 ++ more)
    (hs₀ : s.1.length ≤ ws₀.length) {n₀ q : ℕ} (hq : q < n₀) (hn₀ : n₀ ≤ s.1.length) :
    PortMap Cat ws (Cat.flatAddr ws q)
      ((slRegroupNodes ws₀ t.clearStubs.contour.reverse).1.map fun q' => (Cat.flatAddr ws q', false))
      (Cat.ports ws (dualItems l)) :=
  (portEq_norm_regroup hF hB Kt sd t s hBs hb hk hf hws hl hws₀ hs₀ hq hn₀).2.1

end SymPlGH.Paper.Section14Record
