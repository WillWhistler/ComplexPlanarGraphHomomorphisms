module

public import SymPlGH.Paper.Section14RecordEntranceRunInvExprs
public import SymPlGH.Paper.Section14RecordEntranceRunInvSectors

/-!
# The contents of the faces of the record of `D₀` (Lemma 14.21): their items

The program of the record `entranceAt` of `D₀` consists of leaves and duals: at a vertex of half-degree `m` with first
node `o`, the leaf `o` of the readout, the leaves `o + 1, …, o + m` of the class wires and their duals
`o + m + 1, …, o + 2m`, the leaves `o + 2m + k` of the wires `W_{s,1}` kept by the split boxes and their duals
(`entrance_programOfLeaves`).

The content of a face is the juxtaposition of its pairs of sectors against the walk; along the walk the shores
alternate, so that each pair has the sector of the right shore first (`walk_reverse_shore`). Every sector has its
incidence leg first, then one leg for each item of its dart (`sector_legs`); in a pair the two closings close the
incidence legs against the legs of the box of the edge, each a wire followed by its dual. So every face tree has its
cuts (`faceTree_cuts`, `outer_cuts`): every subtree has its items, with the words of its value.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Record SymPlGH SymPlGH.Source SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open

/-! ## Programs of leaves and duals from an address -/

/-- **A list of leaves and duals written from the address `s`**: every dual is of an earlier node. -/
def LeavesFrom (s : ℕ) (ws : WordProgram) : Prop :=
  ∀ (i : ℕ) (h : i < ws.length), (∃ a b, ws[i] = .letter a b) ∨ ∃ q, q < s + i ∧ ws[i] = .dual q

theorem leavesFrom_append (s : ℕ) (a b : WordProgram) (ha : LeavesFrom s a) (hb : LeavesFrom (s + a.length) b) :
    LeavesFrom s (a ++ b) := by
  intro i hi
  by_cases h : i < a.length
  · rw [List.getElem_append_left h]; exact ha i h
  · rw [List.getElem_append_right (show a.length ≤ i by omega)]
    rcases hb (i - a.length) (by simp at hi; omega) with h1 | ⟨q, hq, h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨q, by omega, h2⟩

theorem leavesFrom_siteProgram (C : EntranceCodes) (s : Bool) (w m o : ℕ) :
    LeavesFrom o (siteProgram C s w m o) := by
  intro i hi
  simp only [siteProgram, List.getElem_map, List.getElem_range, siteNode]
  rw [length_siteProgram] at hi
  unfold nodesPerSite at hi
  split_ifs with h0 h1 h2 h3 h4
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨o + (i - m), by omega, rfl⟩
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨o + (i + 1 - m), by omega, rfl⟩
  · exact Or.inr ⟨o + 1, by omega, rfl⟩

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ)

/-- The program of a site. -/
abbrev siteProg (v : PublicExteriorSite (seedGraph x)) : WordProgram :=
  siteProgram C (shoreSide v) (C.readoutWire (wt v)) (halfDegree x v) (siteOffset x v)

theorem entrance_program_eq : (entranceAt C x wt).program = (seedSites x).flatMap fun v => siteProg C x wt v := rfl

theorem length_flatMap_siteProg (l : List (PublicExteriorSite (seedGraph x))) :
    (l.flatMap fun v => siteProg C x wt v).length = (l.map fun u => nodesPerSite (halfDegree x u)).sum := by
  induction l with
  | nil => rfl
  | cons v l ih => simp [List.flatMap_cons, ih, length_siteProgram]

/-- The first node of a site is the sum of the blocks before it. -/
theorem siteOffset_split {v : PublicExteriorSite (seedGraph x)} {pre post : List (PublicExteriorSite (seedGraph x))}
    (h : seedSites x = pre ++ v :: post) : siteOffset x v = (pre.map fun u => nodesPerSite (halfDegree x u)).sum := by
  have hv : v ∉ pre := by
    intro hm
    have hn := seedSites_nodup x
    rw [h] at hn
    exact (List.nodup_append.mp hn).2.2 v hm v (by simp) rfl
  unfold siteOffset
  rw [h, List.idxOf_append, if_neg hv, List.idxOf_cons_self, Nat.zero_add, List.take_left' rfl]

theorem leavesFrom_sites : ∀ (pre l : List (PublicExteriorSite (seedGraph x))), seedSites x = pre ++ l →
    LeavesFrom (pre.map fun u => nodesPerSite (halfDegree x u)).sum (l.flatMap fun v => siteProg C x wt v)
  | pre, [], _ => fun i h => by simp at h
  | pre, v :: l, h => by
    rw [List.flatMap_cons]
    refine leavesFrom_append _ _ _ ?_ ?_
    · rw [← siteOffset_split x h]; exact leavesFrom_siteProgram C _ _ _ _
    · have := leavesFrom_sites (pre ++ [v]) l (by rw [h]; simp)
      rw [List.map_append, List.sum_append] at this
      simpa [length_siteProgram] using this

/-- **The program of `D₀` consists of leaves and duals of earlier nodes.** -/
theorem entrance_programOfLeaves : ProgramOfLeaves (entranceAt C x wt).program := by
  have h : LeavesFrom 0 ((seedSites x).flatMap fun v => siteProg C x wt v) := by
    simpa using leavesFrom_sites C x wt [] (seedSites x) rfl
  intro i hi
  rcases h i hi with h1 | ⟨q, hq, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨q, by omega, h2⟩

theorem length_entrance_program : (entranceAt C x wt).program.length = blocksTotal x :=
  entrance_program_length x C wt

/-- **The nodes of a site in the program.** -/
theorem entrance_program_site (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    (entranceAt C x wt).program[siteOffset x v + j]? = some (siteNode C (shoreSide v) (C.readoutWire (wt v))
      (halfDegree x v) (siteOffset x v) j) := by
  rw [entrance_program_eq, ← getElem?_siteProgram C (shoreSide v) (C.readoutWire (wt v)) _ (siteOffset x v) _ hj]
  obtain ⟨pre, post, h⟩ := List.append_of_mem (mem_seedSites x v)
  have hj' : j < (siteProg C x wt v).length := by rw [length_siteProgram]; exact hj
  have hs : ((seedSites x).flatMap fun v => siteProg C x wt v) =
      ((pre ++ v :: post).flatMap fun v => siteProg C x wt v) := by rw [← h]
  have ho := siteOffset_split x h
  rw [hs, List.flatMap_append, List.flatMap_cons, ← List.append_assoc]
  rw [List.getElem?_append_left (by simp only [List.length_append]; rw [length_flatMap_siteProg, ← ho]; omega)]
  rw [List.getElem?_append_right (by rw [length_flatMap_siteProg, ← ho]; omega), length_flatMap_siteProg, ← ho,
    Nat.add_sub_cancel_left]

/-! ## The strings of the nodes -/


theorem word_of_get (i : ℕ) (nd : WordNode ℕ ℕ) (h : (entranceAt C x wt).program[i]? = some nd) :
    ∃ hi : i < (entranceAt C x wt).program.length, (entranceAt C x wt).program[i] = nd := by
  have hi : i < (entranceAt C x wt).program.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  exact ⟨hi, by rw [List.getElem?_eq_getElem hi] at h; exact Option.some.inj h⟩

/-- **The class wires of a site are leaves.** -/
theorem entrance_word_class (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + j) = [(C.classWire (shoreSide v) (halfDegree x v) j, false)] := by
  have := entrance_program_site C x wt v j (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_pos h2] at this
  obtain ⟨hi, hg⟩ := word_of_get C x wt _ _ this
  exact word_letter _ _ hi _ _ hg

/-- **The node `o + m + j` of a site is the dual of the class wire `o + j`.** -/
theorem word_site_dual (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (halfDegree x v + j)) = WordNode.dualWord ((entranceAt C x wt).program.word (siteOffset x v + j)) := by
  have := entrance_program_site C x wt v (halfDegree x v + j) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show halfDegree x v + j - halfDegree x v = j by omega] at this
  obtain ⟨hi, hg⟩ := word_of_get C x wt _ _ this
  exact word_dual _ _ hi _ (by omega) hg

/-- **The wire `W_{s,1}` kept by the split box of the sector `k` is a leaf.** -/
theorem entrance_word_kept (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (2 * halfDegree x v + k)) =
      [(C.classWire (shoreSide v) 1 1, false)] := by
  have := entrance_program_site C x wt v (2 * halfDegree x v + k) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)] at this
  obtain ⟨hi, hg⟩ := word_of_get C x wt _ _ this
  exact word_letter _ _ hi _ _ hg

/-- **The node `o + 3m - 1 + k` of a site is the dual of the kept wire `o + 2m + k`.** -/
theorem word_site_keptDual (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (h1 : 1 ≤ k) (h2 : k < halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (3 * halfDegree x v - 1 + k)) =
      WordNode.dualWord ((entranceAt C x wt).program.word (siteOffset x v + (2 * halfDegree x v + k))) := by
  have := entrance_program_site C x wt v (3 * halfDegree x v - 1 + k) (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 3 * halfDegree x v - 1 + k + 1 - halfDegree x v = 2 * halfDegree x v + k by omega] at this
  obtain ⟨hi, hg⟩ := word_of_get C x wt _ _ this
  exact word_dual _ _ hi _ (by omega) hg

/-- **The last node of a site of half-degree at least two is a second dual of the class wire of the first corner.** -/
theorem word_site_firstDual (v : PublicExteriorSite (seedGraph x)) (h2 : 2 ≤ halfDegree x v) :
    (entranceAt C x wt).program.word (siteOffset x v + (2 * halfDegree x v + 1 + 2 * (halfDegree x v - 1))) =
      WordNode.dualWord ((entranceAt C x wt).program.word (siteOffset x v + 1)) := by
  have := entrance_program_site C x wt v (2 * halfDegree x v + 1 + 2 * (halfDegree x v - 1))
    (by unfold nodesPerSite; omega)
  rw [siteNode, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
  obtain ⟨hi, hg⟩ := word_of_get C x wt _ _ this
  exact word_dual _ _ hi _ (by omega) hg

/-- **The incidence leg of a sector is the dual of the leaf of its wire `W_{s,1}`.** -/
theorem word_keepDual (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    (entranceAt C x wt).program.word (keepDual (halfDegree x v) (siteOffset x v) k) =
      WordNode.dualWord ((entranceAt C x wt).program.word (keepNode (halfDegree x v) (siteOffset x v) k)) := by
  unfold keepDual keepNode
  split_ifs with h0 h2
  · rw [word_site_firstDual C x wt v h2]
  · rw [Nat.add_assoc, word_site_dual C x wt v 1 le_rfl (by omega)]
  · rw [show siteOffset x v + 3 * halfDegree x v - 1 + k = siteOffset x v + (3 * halfDegree x v - 1 + k) by omega,
      word_site_keptDual C x wt v k (by omega) hk, Nat.add_assoc]

theorem site_lt (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j ≤ 2 * halfDegree x v) :
    siteOffset x v + j < (entranceAt C x wt).program.length := by
  have := siteOffset_add_le x v
  unfold nodesPerSite at this
  rw [length_entrance_program]; omega

theorem site_lt_nodes (v : PublicExteriorSite (seedGraph x)) (j : ℕ) (hj : j < nodesPerSite (halfDegree x v)) :
    siteOffset x v + j < (entranceAt C x wt).program.length := by
  have := siteOffset_add_le x v
  rw [length_entrance_program]; omega

theorem entrance_keepNode_lt (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    keepNode (halfDegree x v) (siteOffset x v) k < (entranceAt C x wt).program.length := by
  have := site_lt_nodes C x wt v (if k = 0 then 1 else 2 * halfDegree x v + k) (by
    unfold nodesPerSite; split_ifs <;> omega)
  unfold keepNode; split_ifs at this ⊢ <;> omega

theorem entrance_keepDual_lt (v : PublicExteriorSite (seedGraph x)) (k : ℕ) (hk : k < halfDegree x v) :
    keepDual (halfDegree x v) (siteOffset x v) k < (entranceAt C x wt).program.length := by
  have := site_lt_nodes C x wt v (keepDual (halfDegree x v) 0 k) (by
    unfold nodesPerSite keepDual; split_ifs <;> omega)
  have e : keepDual (halfDegree x v) (siteOffset x v) k = siteOffset x v + keepDual (halfDegree x v) 0 k := by
    unfold keepDual; split_ifs <;> omega
  rw [e]; exact this

/-- Items on nodes of the program have strings of one letter. -/
theorem item_word_one (it : Item) (h : ∃ p b, it = .node p b ∧ p < (entranceAt C x wt).program.length) : (it.word (entranceAt C x wt).program).length = 1 := by
  obtain ⟨p, b, rfl, hp⟩ := h
  have := length_word_of_leaves _ (entrance_programOfLeaves C x wt) p hp
  cases b <;> simp [Item.word, WordNode.dualWord, this]

/-- An item on a node of the program, read forwards or as its dual. -/
def NodeItem (ws : WordProgram) (it : Item) : Prop := ∃ p b, it = .node p b ∧ p < ws.length

theorem split_nodes (k : ℕ) (l : List Item) (hl : ∀ it ∈ l, NodeItem (entranceAt C x wt).program it) (hk : k ≤ l.length) :
    splitItems (entranceAt C x wt).program k l = some (l.take k, l.drop k) :=
  splitItems_ones _ k l (fun it hit => item_word_one C x wt it (hl it hit)) hk

end Instance

/-! ## The items of the expression trees -/

section Items

variable (K : RecordKit) (ws : WordProgram)

theorem legsT_node (e : ENode) : (ETree.node e).legsT K ws = e.legs K ws (fun _ => none) := rfl

theorem legsT_rot (t : ETree) (k : ℕ) : (ETree.rot t k).legsT K ws = (t.legsT K ws).bind fun x =>
    if x.1 = [] then (splitItems ws k x.2).map fun c => (x.1, c.2 ++ c.1) else none := rfl

theorem legsT_juxt (a b : ETree) : (ETree.juxt a b).legsT K ws = (a.legsT K ws).bind fun x =>
    (b.legsT K ws).map fun y => (x.1 ++ y.1, x.2 ++ y.2) := rfl

theorem legsT_close (t : ETree) (i p : ℕ) : (ETree.close t i p).legsT K ws = (t.legsT K ws).bind fun x =>
    (splitItems ws i x.2).bind fun c => (splitItems ws (2 * (ws.word p).length) c.2).bind fun d =>
      if itemsWord ws d.1 = ws.word p ++ WordNode.dualWord (ws.word p) then some (x.1, c.1 ++ d.2) else none := rfl

theorem legsT_scalar (c : ℕ) (t : ETree) : (ETree.scalar c t).legsT K ws = t.legsT K ws := rfl

end Items

section Shapes

variable (K : RecordKit)

theorem cuts_fixed (c : ℕ) (g : List ℕ) (ws : WordProgram) (h : ∀ p ∈ g, p < ws.length) :
    (ETree.node (.fixed c [] g)).Cuts K ws := ⟨rfl, h⟩

theorem cuts_cup (p : ℕ) (ws : WordProgram) (h : p < ws.length) : (ETree.node (.cup p)).Cuts K ws := h

theorem legs_fixed (c : ℕ) (g : List ℕ) (ws : WordProgram) :
    (ETree.node (.fixed c [] g)).legsT K ws = some ([], g.map (Item.node · false)) := rfl

theorem legs_cup (p : ℕ) (ws : WordProgram) :
    (ETree.node (.cup p)).legsT K ws = some ([], [Item.node p false, Item.node p true]) := rfl

theorem split_one (ws : WordProgram) (a : ℕ) (l : List Item) (ha : (ws.word a).length = 1) :
    splitItems ws 1 (Item.node a false :: l) = some ([Item.node a false], l) := by
  cases l <;> simp [splitItems, Item.word, ha]

theorem split_two (ws : WordProgram) (a b : ℕ) (ba bb : Bool) (l : List Item) (ha : (ws.word a).length = 1)
    (hb : (ws.word b).length = 1) :
    splitItems ws 2 (Item.node a ba :: Item.node b bb :: l) = some ([Item.node a ba, Item.node b bb], l) := by
  cases ba <;> cases bb <;> cases l <;> simp [splitItems, Item.word, ha, hb, WordNode.dualWord]

/-- A split box rotated by one leg. -/
theorem legs_rot3 (c a b e : ℕ) (ws : WordProgram) (ha : (ws.word a).length = 1) :
    (ETree.rot (.node (.fixed c [] [a, b, e])) 1).legsT K ws =
      some ([], [Item.node b false, Item.node e false, Item.node a false]) := by
  rw [legsT_rot, legs_fixed]
  simp only [List.map_cons, List.map_nil, Option.bind_some, eq_self_iff_true, if_true]
  rw [split_one ws a _ ha]
  rfl

theorem cuts_rot3 (c a b e : ℕ) (ws : WordProgram) (hg : ∀ p ∈ [a, b, e], p < ws.length)
    (ha : (ws.word a).length = 1) : (ETree.rot (.node (.fixed c [] [a, b, e])) 1).Cuts K ws := by
  refine ⟨cuts_fixed K c _ ws hg, fun y hy => ?_⟩
  rw [legs_fixed] at hy
  cases hy
  simp only [List.map_cons, List.map_nil]
  rw [split_one ws a _ ha]
  rfl

/-- The split box of the last corner, rotated, closed against the box of the weight. -/
theorem legs_juxt_last (c c' a b e f g : ℕ) (ws : WordProgram) (ha : (ws.word a).length = 1) :
    (ETree.juxt (.rot (.node (.fixed c [] [a, b, e])) 1) (.node (.fixed c' [] [f, g]))).legsT K ws =
      some ([], [Item.node b false, Item.node e false, Item.node a false, Item.node f false, Item.node g false]) := by
  rw [legsT_juxt, legs_rot3 K c a b e ws ha, legs_fixed]
  rfl

theorem closeCuts_last (a b e f g : ℕ) (ws : WordProgram) (ha : (ws.word a).length = 1)
    (hb : (ws.word b).length = 1) (he : (ws.word e).length = 1) (hf : ws.word f = WordNode.dualWord (ws.word a)) :
    CloseCuts ws 2 a [Item.node b false, Item.node e false, Item.node a false, Item.node f false,
      Item.node g false] := by
  have hf1 : (ws.word f).length = 1 := by rw [hf]; simp [WordNode.dualWord, ha]
  refine ⟨([Item.node b false, Item.node e false], [Item.node a false, Item.node f false, Item.node g false]),
    split_two ws b e false false _ hb he, ([Item.node a false, Item.node f false], [Item.node g false]), ?_, ?_⟩
  · rw [ha]; exact split_two ws a f false false _ ha hf1
  · simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hf]

theorem legs_last (c c' a b e f g : ℕ) (ws : WordProgram) (ha : (ws.word a).length = 1)
    (hb : (ws.word b).length = 1) (he : (ws.word e).length = 1) (hf : ws.word f = WordNode.dualWord (ws.word a)) :
    (ETree.close (.juxt (.rot (.node (.fixed c [] [a, b, e])) 1) (.node (.fixed c' [] [f, g]))) 2 a).legsT K ws =
      some ([], [Item.node b false, Item.node e false, Item.node g false]) := by
  have hf1 : (ws.word f).length = 1 := by rw [hf]; simp [WordNode.dualWord, ha]
  rw [legsT_close, legs_juxt_last K c c' a b e f g ws ha]
  simp only [Option.bind_some]
  rw [split_two ws b e false false _ hb he]
  simp only [Option.bind_some]
  rw [ha, show 2 * 1 = 2 from rfl, split_two ws a f false false _ ha hf1]
  simp only [Option.bind_some]
  rw [if_pos (by simp only [itemsWord, List.flatMap_cons, List.flatMap_nil, List.append_nil, Item.word, hf])]
  rfl

theorem cuts_last (c c' a b e f g : ℕ) (ws : WordProgram) (hg : ∀ p ∈ [a, b, e], p < ws.length)
    (hg' : ∀ p ∈ [f, g], p < ws.length) (ha : (ws.word a).length = 1) (hb : (ws.word b).length = 1)
    (he : (ws.word e).length = 1) (hf : ws.word f = WordNode.dualWord (ws.word a)) :
    (ETree.close (.juxt (.rot (.node (.fixed c [] [a, b, e])) 1) (.node (.fixed c' [] [f, g]))) 2 a).Cuts K ws := by
  refine ⟨⟨cuts_rot3 K c a b e ws hg ha, cuts_fixed K c' _ ws hg'⟩, hg a (by simp), fun y hy => ?_⟩
  rw [legs_juxt_last K c c' a b e f g ws ha] at hy
  cases hy
  exact closeCuts_last a b e f g ws ha hb he hf

end Shapes

section Instance

variable {n : ℕ} {P : Presentation n n} {R : ResiduePalette P} {D : FramedProductData P R}
variable (C : EntranceCodes) (x : Input D) (wt : PublicExteriorSite (seedGraph x) → ℕ) (K : RecordKit)


/-- **The incidence leg of the sector of a dart**: the dual of the leaf of its wire `W_{s,1}`. -/
def incItem (d : IDart x) : Item := .node (dartKeepDual x d) false

theorem length_sectorItems (o m k : ℕ) : (sectorItems o m k).length =
    (if 1 ≤ k then 1 else 0) + (if k + 1 = m then 1 else 0) + (if k + 1 < m then 1 else 0) := by
  unfold sectorItems; split_ifs <;> simp

theorem nodeItems_of (l : List ℕ) (b : Bool) (h : ∀ p ∈ l, p < (entranceAt C x wt).program.length) :
    ∀ it ∈ l.map (Item.node · b), NodeItem (entranceAt C x wt).program it := by
  intro it hit
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hit
  exact ⟨p, b, rfl, h p hp⟩

/-- **The items of a sector**: its incidence leg, then one leg on a node of the program for each item of its dart;
and the sector has its cuts. -/
theorem sector_legs (d : IDart x) (hd : icol x d = false) :
    (dartTree C x wt d).Cuts K (entranceAt C x wt).program ∧ ∃ contour,
      (dartTree C x wt d).legsT K (entranceAt C x wt).program = some ([], incItem x d :: contour) ∧
      contour.length = (dartItems x d).length ∧ ∀ it ∈ contour, NodeItem (entranceAt C x wt).program it := by
  have hk := sectorIndex_lt x d hd
  have hm := halfDegree_pos x (ihost x d)
  have hl := fun j (hj : j ≤ 2 * halfDegree x (ihost x d)) => site_lt C x wt (ihost x d) j hj
  have hinc := entrance_keepDual_lt C x wt (ihost x d) (sectorIndex x d) hk
  have hw := fun p (hp : p < (entranceAt C x wt).program.length) =>
    length_word_of_leaves _ (entrance_programOfLeaves C x wt) p hp
  have hdual : (entranceAt C x wt).program.word (siteOffset x (ihost x d) + 2 * halfDegree x (ihost x d)) =
      WordNode.dualWord ((entranceAt C x wt).program.word (siteOffset x (ihost x d) + halfDegree x (ihost x d))) := by
    rw [show siteOffset x (ihost x d) + 2 * halfDegree x (ihost x d) =
      siteOffset x (ihost x d) + (halfDegree x (ihost x d) + halfDegree x (ihost x d)) by omega,
      word_site_dual C x wt _ _ hm le_rfl]
  unfold dartTree incItem dartKeepDual
  rw [dartSite_eq]
  unfold dartItems
  rw [dartSite_eq, length_sectorItems]
  unfold sectorTree sectorTreeN
  generalize sectorIndex x d = k at hk hinc ⊢
  generalize ihost x d = v at hk hm hl hinc hdual ⊢
  generalize halfDegree x v = m at hk hm hl hinc hdual ⊢
  generalize siteOffset x v = o at hl hinc hdual ⊢
  have ho0 : o < (entranceAt C x wt).program.length := by simpa using hl 0 (by omega)
  by_cases h1 : m = 1
  · subst h1
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [↓reduceIte]
    refine ⟨cuts_fixed K _ _ _ (fun p hp => ?_), [.node o false], legs_fixed K _ _ _, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hl 2 (by omega)
      · exact ho0
    · simp only [List.length_singleton]; split_ifs <;> omega
    · intro it hit
      simp only [List.mem_singleton] at hit
      exact ⟨_, false, hit, ho0⟩
  · rw [if_neg h1]
    generalize keepDual m o k = q at hinc ⊢
    by_cases h0 : k = 0
    · subst h0
      simp only [↓reduceIte]
      refine ⟨cuts_cup K _ _ hinc, [.node q true], legs_cup K _ _, ?_, ?_⟩
      · simp only [List.length_singleton]; split_ifs <;> omega
      · intro it hit
        simp only [List.mem_singleton] at hit
        exact ⟨_, true, hit, hinc⟩
    · rw [if_neg h0]
      by_cases h2 : k + 1 < m
      · rw [if_pos h2]
        have ha : o + k + 1 < (entranceAt C x wt).program.length := by
          have := hl (k + 1) (by omega); omega
        have he : o + m + k < (entranceAt C x wt).program.length := by
          have := hl (m + k) (by omega); omega
        refine ⟨cuts_rot3 K _ _ _ _ _ (fun p hp => ?_) (hw _ ha), [.node (o + m + k) false, .node (o + k + 1) false],
          legs_rot3 K _ _ _ _ _ (hw _ ha), ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ha
          · exact hinc
          · exact he
        · simp only [List.length_cons, List.length_nil]; split_ifs <;> omega
        · intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact ⟨_, false, rfl, he⟩
          · exact ⟨_, false, rfl, ha⟩
      · rw [if_neg h2]
        have hkm : k + 1 = m := by omega
        have ha : o + m < (entranceAt C x wt).program.length := hl _ (by omega)
        have he : o + 2 * m - 1 < (entranceAt C x wt).program.length := by
          have := hl (2 * m - 1) (by omega); omega
        have hf : o + 2 * m < (entranceAt C x wt).program.length := hl _ le_rfl
        refine ⟨cuts_last K _ _ _ _ _ _ _ _ (fun p hp => ?_) (fun p hp => ?_) (hw _ ha) (hw _ hinc) (hw _ he)
            hdual, [.node (o + 2 * m - 1) false, .node o false],
          legs_last K _ _ _ _ _ _ _ _ (hw _ ha) (hw _ hinc) (hw _ he) hdual, ?_, ?_⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ha
          · exact hinc
          · exact he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · exact hf
          · exact ho0
        · simp only [List.length_cons, List.length_nil]; split_ifs <;> omega
        · intro it hit
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
          rcases hit with rfl | rfl
          · exact ⟨_, false, rfl, he⟩
          · exact ⟨_, false, rfl, ho0⟩

end Instance

end SymPlGH.Paper.Section14Record
