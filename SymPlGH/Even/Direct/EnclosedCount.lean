module

public import SymPlGH.Even.Direct.EnclosedStrands

/-!
# The number of enclosed strands of a state, owner by owner

Lemma 14.23 (the strands are paths and circles), Lemmas 14.34 and 14.37
(Lemma 14.34: every strand has a chosen start) and Lemma 14.23 (the word program is persistent).

The enclosed strands of a recipe read its words only through their letters, so renaming its word addresses by a map
injective on them that keeps their words renames its enclosed starts (`Expr.enclosedStarts_renameWords`). A respelled
owner reads its own copies of its words, and the respelling from a later occurrence or over a longer program is such a
renaming, so the number of enclosed strands of an owner respelled anywhere is a number of the recipe and its words
(`Expr.enclosedCount`, `Expr.length_enclosedStarts_respellFrom`), unchanged when words are appended
(`Expr.enclosedCount_append`). The number of the composite of two recipes is at most theirs and the closed classes of
its middle word (`Expr.enclosedCount_comp_le`), that of a tensor product at most theirs
(`Expr.enclosedCount_tensor_le`), and an atom encloses no strand. The enclosed strands of the owners of the respelled
state are as many as the numbers of its owners together (`length_enclosedStrands_respellState`), and they are at least
as many as the circle cuts (`length_circleCuts_le_enclosedStrands`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace Expr

/-! ## Renaming the word addresses -/

section Rename

variable {ws ws' : WordProgram} (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ) {g : ℕ → ℕ}

/-- **A letter is enclosed exactly when its renaming is enclosed by the renamed recipe**, the renaming injective on the
addresses and keeping their words. -/
theorem enclosedLetter_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) (hi : AddrInj g r)
    {x : ℕ × ℕ} (hx : x ∈ positions ws r) :
    EnclosedLetter ws' listOne tsrc (r.renameWords g) (renPos g x) ↔ EnclosedLetter ws listOne tsrc r x := by
  constructor
  · intro h y hxy b
    have hy : y ∈ positions ws r := (mem_positions_iff_of_linked hxy).mp hx
    have h' := h (renPos g y) (linked_renameWords listOne tsrc hw hxy) b
    rw [srcEnds_renameWords hw, tgtEnds_renameWords hw] at h'
    refine ⟨fun hs => h'.1 ?_, fun ht => h'.2 ?_⟩
    · exact (mem_map_renEnd hi (srcEnds_positions r) (e := (y, b)) hy).mpr hs
    · exact (mem_map_renEnd hi (tgtEnds_positions r) (e := (y, b)) hy).mpr ht
  · intro h y' hxy b
    obtain ⟨y, hy, rfl, hl⟩ := (linked_of_renameWords listOne tsrc hw hi hxy).1 x hx rfl
    rw [srcEnds_renameWords hw, tgtEnds_renameWords hw]
    exact ⟨fun hs => (h y hl b).1 ((mem_map_renEnd hi (srcEnds_positions r) (e := (y, b)) hy).mp hs),
      fun ht => (h y hl b).2 ((mem_map_renEnd hi (tgtEnds_positions r) (e := (y, b)) hy).mp ht)⟩

open Classical in
/-- **The enclosed starts of a renamed recipe are the renamed enclosed starts**, the renaming injective on its
addresses and keeping its words. -/
theorem enclosedStarts_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r) (hi : AddrInj g r) :
    enclosedStarts ws' listOne tsrc (r.renameWords g) = (enclosedStarts ws listOne tsrc r).map (renPos g) := by
  unfold enclosedStarts
  rw [positions_renameWords hw, List.filter_map]
  congr 1
  refine List.filter_congr fun x hx => ?_
  simp only [Function.comp_apply]
  refine decide_eq_decide.mpr (and_congr (enclosedLetter_renameWords listOne tsrc hw hi hx) ?_)
  have hinj : ∀ y ∈ positions ws r, ∀ z ∈ positions ws r, renPos g y = renPos g z → y = z :=
    fun y hy z hz e => renPos_inj hi hy hz e
  constructor
  · intro h y hy hxy
    have := h (renPos g y) (List.mem_map_of_mem hy) ((linked_renameWords_iff listOne tsrc hw hi hx hy).mpr hxy)
    rwa [idxOf_map_of_inj (renPos g) _ x (fun z hz e => hinj z hz x hx e),
      idxOf_map_of_inj (renPos g) _ y (fun z hz e => hinj z hz y hy e)] at this
  · intro h y' hy' hxy
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
    rw [idxOf_map_of_inj (renPos g) _ x (fun z hz e => hinj z hz x hx e),
      idxOf_map_of_inj (renPos g) _ y (fun z hz e => hinj z hz y hy e)]
    exact h y hy ((linked_renameWords_iff listOne tsrc hw hi hx hy).mp hxy)

/-- **A renamed recipe encloses as many strands as the recipe.** -/
theorem length_enclosedStarts_renameWords {r : SymPlGH.Record.Direct.Expr} (hw : WordsKept ws ws' g r)
    (hi : AddrInj g r) :
    (enclosedStarts ws' listOne tsrc (r.renameWords g)).length = (enclosedStarts ws listOne tsrc r).length := by
  rw [enclosedStarts_renameWords listOne tsrc hw hi, List.length_map]

end Rename

/-! ## The number of enclosed strands of a recipe -/

variable (ws : WordProgram) (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The number of enclosed strands of a recipe** (Section 14): the enclosed starts of the recipe respelled from its
first occurrence, every occurrence reading its own copy of its word. -/
def enclosedCount (r : SymPlGH.Record.Direct.Expr) : ℕ :=
  (enclosedStarts (respellWords ws r.addresses.length) listOne tsrc (respellFrom ws.length 0 r).2).length

/-- **A recipe respelled from any occurrence encloses as many strands as its number.** -/
theorem length_enclosedStarts_respellFrom {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) {k M : ℕ}
    (hk : k + r.addresses.length ≤ M) :
    (enclosedStarts (respellWords ws M) listOne tsrc (respellFrom ws.length k r).2).length =
      enclosedCount ws listOne tsrc r := by
  unfold enclosedCount
  rw [show k = k + 0 from rfl, respellFrom_add ws.length r k 0]
  refine length_enclosedStarts_renameWords listOne tsrc (fun b hb => ?_) (fun a _ b _ e => by omega)
  obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
  have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
  rw [show (0 + i + 1) * ws.length + r.addresses[i] + k * ws.length = (k + i + 1) * ws.length + r.addresses[i] by
      ring, (copyRel_respellWords ws M (k + i) (by omega) r.addresses[i] ha).word, show 0 + i + 1 = i + 1 by omega,
    (copyRel_respellWords ws r.addresses.length i hi r.addresses[i] ha).word]

/-- **Appending words keeps the number of enclosed strands of a recipe reading words of the program.** -/
theorem enclosedCount_append {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) (more : WordProgram) :
    enclosedCount (ws ++ more) listOne tsrc r = enclosedCount ws listOne tsrc r := by
  unfold enclosedCount
  rw [List.length_append, respellFrom_scale r 0 hw]
  refine length_enclosedStarts_renameWords listOne tsrc (fun b hb => ?_) (fun b hb b' hb' e => ?_)
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have hlt : r.addresses[i] < (ws ++ more).length := by rw [List.length_append]; omega
    have h₁ := (copyRel_respellWords (ws ++ more) r.addresses.length i hi r.addresses[i] hlt).word
    rw [List.length_append] at h₁
    rw [show 0 + i + 1 = i + 1 by omega, scale_copy ha, h₁, WordProgram.word_append _ _ ha,
      (copyRel_respellWords ws r.addresses.length i hi r.addresses[i] ha).word]
  · obtain ⟨i, hi, rfl⟩ := mem_addresses_respellFrom hb
    obtain ⟨i', hi', rfl⟩ := mem_addresses_respellFrom hb'
    have ha : r.addresses[i] < ws.length := addresses_lt r hw _ (List.getElem_mem hi)
    have ha' : r.addresses[i'] < ws.length := addresses_lt r hw _ (List.getElem_mem hi')
    rw [show 0 + i + 1 = i + 1 by omega, show 0 + i' + 1 = i' + 1 by omega, scale_copy ha, scale_copy ha'] at e
    rw [show 0 + i + 1 = i + 1 by omega, show 0 + i' + 1 = i' + 1 by omega]
    have hN : r.addresses[i] < ws.length + more.length := by omega
    have hN' : r.addresses[i'] < ws.length + more.length := by omega
    have em : r.addresses[i] = r.addresses[i'] := by
      have h₂ : ((i + 1) * (ws.length + more.length) + r.addresses[i]) % (ws.length + more.length) =
          ((i' + 1) * (ws.length + more.length) + r.addresses[i']) % (ws.length + more.length) := by rw [e]
      rwa [Nat.mul_add_mod', Nat.mul_add_mod', Nat.mod_eq_of_lt hN, Nat.mod_eq_of_lt hN'] at h₂
    rw [em] at e ⊢
    have h₃ : (i + 1) * (ws.length + more.length) = (i' + 1) * (ws.length + more.length) := by omega
    have hpos : 0 < ws.length + more.length := by omega
    have h₄ := Nat.eq_of_mul_eq_mul_right hpos h₃
    rw [show i = i' by omega]

/-- **The number of enclosed strands of a composite is at most those of its arms and the closed classes of its middle
word** (Section 14). -/
theorem enclosedCount_comp_le {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.comp f g).Within ws.length)
    (hT : (Expr.comp f g).Typed ws) :
    enclosedCount ws listOne tsrc (.comp f g) ≤ enclosedCount ws listOne tsrc f + enclosedCount ws listOne tsrc g +
      closedMiddle ws listOne tsrc f g := by
  have hM : f.addresses.length + g.addresses.length = (Expr.comp f g).addresses.length := by
    simp [addresses]
  have rf := respellRel_respellFrom ws (Expr.comp f g).addresses.length f 0 hw.1 (by omega)
  have rg := respellRel_respellFrom ws (Expr.comp f g).addresses.length g (0 + f.addresses.length) hw.2 (by omega)
  have hnd := nodup_addresses_respellFrom (r := .comp f g) hw 0
  have hlen : tgtLen ws f = srcLen ws g := by
    rw [tgtLen_eq_length, srcLen_eq_length, hT.2.2]
  unfold enclosedCount
  have e : (respellFrom ws.length 0 (Expr.comp f g)).2 =
      .comp (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_enclosedStarts_comp_le (respellWords ws (Expr.comp f g).addresses.length) listOne tsrc
    hnd (RespellRel.typed rf hT.1) (RespellRel.typed rg hT.2.1)
    (by rw [(RespellRel.lens rf).2, (RespellRel.lens rg).1, hlen])
  rw [length_enclosedStarts_respellFrom ws listOne tsrc hw.1 (by omega),
    length_enclosedStarts_respellFrom ws listOne tsrc hw.2 (by omega), closedMiddle_respell listOne tsrc rf rg] at h
  exact h

/-- **The number of enclosed strands of a tensor product is at most those of its arms.** -/
theorem enclosedCount_tensor_le {f g : SymPlGH.Record.Direct.Expr} (hw : (Expr.tensor f g).Within ws.length) :
    enclosedCount ws listOne tsrc (.tensor f g) ≤
      enclosedCount ws listOne tsrc f + enclosedCount ws listOne tsrc g := by
  have hM : f.addresses.length + g.addresses.length = (Expr.tensor f g).addresses.length := by
    simp [addresses]
  have hnd := nodup_addresses_respellFrom (r := .tensor f g) hw 0
  unfold enclosedCount
  have e : (respellFrom ws.length 0 (Expr.tensor f g)).2 =
      .tensor (respellFrom ws.length 0 f).2 (respellFrom ws.length (0 + f.addresses.length) g).2 := by
    simp only [respellFrom, respellFrom_fst]
  rw [e] at hnd ⊢
  have h := length_enclosedStarts_tensor_le (respellWords ws (Expr.tensor f g).addresses.length) listOne tsrc hnd
  rw [length_enclosedStarts_respellFrom ws listOne tsrc hw.1 (by omega),
    length_enclosedStarts_respellFrom ws listOne tsrc hw.2 (by omega)] at h
  exact h

/-- A coupon encloses no strands. -/
@[simp] theorem enclosedCount_coupon (l s t : ℕ) : enclosedCount ws listOne tsrc (.coupon l s t) = 0 := by
  simp [enclosedCount, respellFrom, enclosedStarts_coupon]

/-- An identity encloses no strands. -/
@[simp] theorem enclosedCount_identity (w : ℕ) : enclosedCount ws listOne tsrc (.identity w) = 0 := by
  simp [enclosedCount, respellFrom, enclosedStarts_identity]

/-- A cup encloses no strands. -/
@[simp] theorem enclosedCount_cup (w : ℕ) : enclosedCount ws listOne tsrc (.cup w) = 0 := by
  simp [enclosedCount, respellFrom, enclosedStarts_cup]

/-- A cap encloses no strands. -/
@[simp] theorem enclosedCount_cap (w : ℕ) : enclosedCount ws listOne tsrc (.cap w) = 0 := by
  simp [enclosedCount, respellFrom, enclosedStarts_cap]

variable (rail : Letter → Bool)

/-- **A recipe has at most as many circle cuts as enclosed strands.** -/
theorem cutCount_le_enclosedCount {r : SymPlGH.Record.Direct.Expr} (hw : r.Within ws.length) :
    cutCount ws listOne tsrc rail r ≤ enclosedCount ws listOne tsrc r :=
  length_circleCutsOf_le_enclosedStarts _ listOne tsrc rail (nodup_addresses_respellFrom hw 0)

end Expr

/-! ## The nodes and the state -/

variable (listOne : ℕ → Bool) (tsrc : ℕ → ℕ → ℕ → ℕ → Option ℕ)

/-- **The enclosed starts of a node**: those of its recipe; none at a coupon. -/
def nodeEnclosedStarts (ws : WordProgram) (v : MacroVertex) : List (ℕ × ℕ) :=
  match v.1 with
  | .inl _ => []
  | .inr r => Expr.enclosedStarts ws listOne tsrc r

/-- **The starts of the strands enclosed by the owners of a state** (Lemmas 14.23 and 14.34), owner by owner in node
order: at an owner, the strands meeting no port. -/
def enclosedStrands (p : MacroState) : List (ℕ × ℕ) := p.1.2.2.flatMap (nodeEnclosedStarts listOne tsrc p.1.1)

/-- **The number of enclosed strands of a node**: that of its recipe; none at a coupon. -/
def nodeEnclosedCount (ws : WordProgram) (v : MacroVertex) : ℕ :=
  match v.1 with
  | .inl _ => 0
  | .inr r => Expr.enclosedCount ws listOne tsrc r

/-- **The number of enclosed strands of a list of nodes.** -/
def nodeEnclosedSum (ws : WordProgram) (vs : List MacroVertex) : ℕ :=
  (vs.map (nodeEnclosedCount listOne tsrc ws)).sum

/-- The respelled nodes enclose the strands of the nodes, owner by owner. -/
theorem length_flatMap_respellNodes_enclosed (ws : WordProgram) (M : ℕ) : ∀ (k : ℕ) (vs : List MacroVertex),
    (∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) → k + (ownerAddresses vs).length ≤ M →
    ((respellNodes ws.length k vs).2.flatMap (nodeEnclosedStarts listOne tsrc (respellWords ws M))).length =
      nodeEnclosedSum listOne tsrc ws vs
  | k, [], _, _ => by simp [respellNodes, nodeEnclosedSum]
  | k, v :: vs, hw, hk => by
      have hw' : ∀ u ∈ vs, ∀ recipe, u.1 = .inr recipe → recipe.Within ws.length :=
        fun u hu => hw u (List.mem_cons_of_mem _ hu)
      rcases hv : v.1 with l | recipe
      · simp only [ownerAddresses, List.flatMap_cons, hv, List.nil_append] at hk
        simp only [respellNodes, hv, List.flatMap_cons, List.length_append, nodeEnclosedSum, List.map_cons,
          List.sum_cons, nodeEnclosedCount]
        rw [length_flatMap_respellNodes_enclosed ws M k vs hw' hk]
        simp [nodeEnclosedStarts, hv, nodeEnclosedSum]
      · simp only [ownerAddresses, List.flatMap_cons, hv, List.length_append] at hk
        have hwv := hw v List.mem_cons_self recipe hv
        simp only [respellNodes, hv, List.flatMap_cons, List.length_append, nodeEnclosedSum, List.map_cons,
          List.sum_cons, nodeEnclosedCount]
        rw [length_flatMap_respellNodes_enclosed ws M _ vs hw'
          (by rw [Expr.respellFrom_fst]; unfold ownerAddresses; omega)]
        simp only [nodeEnclosedStarts]
        rw [Expr.length_enclosedStarts_respellFrom ws listOne tsrc hwv (by omega)]
        rfl

/-- **The number of enclosed strands of the respelled state is the sum of the numbers of its
owners** (Lemmas 14.23 and 14.34), when the owner recipes read words of the program. -/
theorem length_enclosedStrands_respellState {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (enclosedStrands listOne tsrc (respellState p)).length = nodeEnclosedSum listOne tsrc p.1.1 p.1.2.2 :=
  length_flatMap_respellNodes_enclosed listOne tsrc p.1.1 _ 0 p.1.2.2 hwf (by rw [respellNodes_fst])

/-- The number of enclosed strands of a node renamed is that of the node. -/
@[simp] theorem nodeEnclosedCount_renameNode (ws : WordProgram) (σ : ℕ → ℕ) (v : MacroVertex) :
    nodeEnclosedCount listOne tsrc ws (renameNode σ v) = nodeEnclosedCount listOne tsrc ws v := rfl

/-- A coupon node encloses no strands. -/
theorem nodeEnclosedCount_inl (ws : WordProgram) {v : MacroVertex} {l : ℕ} (h : v.1 = .inl l) :
    nodeEnclosedCount listOne tsrc ws v = 0 := by
  simp [nodeEnclosedCount, h]

/-- **Appending words keeps the number of enclosed strands of a node reading words of the program.** -/
theorem nodeEnclosedCount_append {ws : WordProgram} (more : WordProgram) {v : MacroVertex}
    (hv : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeEnclosedCount listOne tsrc (ws ++ more) v = nodeEnclosedCount listOne tsrc ws v := by
  unfold nodeEnclosedCount
  rcases h : v.1 with l | recipe
  · rfl
  · exact Expr.enclosedCount_append ws listOne tsrc (hv recipe h) more

/-- The enclosed sum does not change when words are appended after those used by the nodes. -/
theorem nodeEnclosedSum_append {ws : WordProgram} (more : WordProgram) {vs : List MacroVertex}
    (hv : ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeEnclosedSum listOne tsrc (ws ++ more) vs = nodeEnclosedSum listOne tsrc ws vs := by
  unfold nodeEnclosedSum
  congr 1
  exact List.map_congr_left fun v h => nodeEnclosedCount_append listOne tsrc more (hv v h)

/-- The enclosed sum of no nodes is zero. -/
@[simp] theorem nodeEnclosedSum_nil (ws : WordProgram) : nodeEnclosedSum listOne tsrc ws [] = 0 := rfl

/-- The enclosed sum of a list headed by `v` adds the count of `v`. -/
@[simp] theorem nodeEnclosedSum_cons (ws : WordProgram) (v : MacroVertex) (vs : List MacroVertex) :
    nodeEnclosedSum listOne tsrc ws (v :: vs) =
      nodeEnclosedCount listOne tsrc ws v + nodeEnclosedSum listOne tsrc ws vs := by
  simp [nodeEnclosedSum]

/-- The enclosed sum of one node is its count. -/
theorem nodeEnclosedSum_singleton (ws : WordProgram) (v : MacroVertex) :
    nodeEnclosedSum listOne tsrc ws [v] = nodeEnclosedCount listOne tsrc ws v := by
  simp [nodeEnclosedSum]

/-- The enclosed sum is additive on concatenations. -/
theorem nodeEnclosedSum_append_nodes (ws : WordProgram) (vs vs' : List MacroVertex) :
    nodeEnclosedSum listOne tsrc ws (vs ++ vs') =
      nodeEnclosedSum listOne tsrc ws vs + nodeEnclosedSum listOne tsrc ws vs' := by
  simp [nodeEnclosedSum]

/-- The enclosed sum is invariant under permutations. -/
theorem nodeEnclosedSum_perm (ws : WordProgram) {vs vs' : List MacroVertex} (h : vs.Perm vs') :
    nodeEnclosedSum listOne tsrc ws vs = nodeEnclosedSum listOne tsrc ws vs' :=
  (h.map _).sum_eq

/-- The enclosed sum is invariant under renaming the nodes. -/
theorem nodeEnclosedSum_renameNode (ws : WordProgram) (σ : ℕ → ℕ) (vs : List MacroVertex) :
    nodeEnclosedSum listOne tsrc ws (vs.map (renameNode σ)) = nodeEnclosedSum listOne tsrc ws vs := by
  simp only [nodeEnclosedSum, List.map_map]
  rfl

/-- **A list of coupons encloses no strand.** -/
theorem nodeEnclosedSum_coupons (ws : WordProgram) {vs : List MacroVertex} (h : ∀ v ∈ vs, ∃ l, v.1 = .inl l) :
    nodeEnclosedSum listOne tsrc ws vs = 0 := by
  unfold nodeEnclosedSum
  refine List.sum_eq_zero fun n hn => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  obtain ⟨l, hl⟩ := h v hv
  exact nodeEnclosedCount_inl listOne tsrc ws hl

/-- **The number of enclosed strands of the nodes kept by a filter that keeps every owner** is that of the list. -/
theorem nodeEnclosedSum_filter (ws : WordProgram) (q : MacroVertex → Bool)
    (hq : ∀ v : MacroVertex, ∀ recipe, v.1 = .inr recipe → q v = true) (vs : List MacroVertex) :
    nodeEnclosedSum listOne tsrc ws (vs.filter q) = nodeEnclosedSum listOne tsrc ws vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      by_cases hv : q v = true
      · rw [List.filter_cons_of_pos hv]
        simp only [nodeEnclosedSum, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
      · rw [List.filter_cons_of_neg hv]
        simp only [nodeEnclosedSum, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        rcases h : v.1 with l | recipe
        · simp [nodeEnclosedCount, h]
        · exact absurd (hq v recipe h) hv

/-- Erasing a node without enclosed strands keeps the number of enclosed strands of a list of nodes. -/
theorem nodeEnclosedSum_erase (ws : WordProgram) (vs : List MacroVertex) {v : MacroVertex}
    (hv : nodeEnclosedCount listOne tsrc ws v = 0) :
    nodeEnclosedSum listOne tsrc ws (vs.erase v) = nodeEnclosedSum listOne tsrc ws vs := by
  by_cases hm : v ∈ vs
  · have h := nodeEnclosedSum_perm listOne tsrc ws (List.perm_cons_erase hm)
    rw [h, nodeEnclosedSum_cons, hv, Nat.zero_add]
  · rw [List.erase_of_not_mem hm]

/-! ## The circle cuts are at most the enclosed strands -/

variable (rail : Letter → Bool)

/-- **A node has at most as many circle cuts as enclosed strands.** -/
theorem nodeCutCount_le_nodeEnclosedCount (ws : WordProgram) {v : MacroVertex}
    (hv : ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeCutCount listOne tsrc rail ws v ≤ nodeEnclosedCount listOne tsrc ws v := by
  unfold nodeCutCount nodeEnclosedCount
  rcases h : v.1 with l | recipe
  · exact le_refl _
  · exact Expr.cutCount_le_enclosedCount ws listOne tsrc rail (hv recipe h)

/-- The node cut sum is at most the enclosed sum. -/
theorem nodeCutSum_le_nodeEnclosedSum (ws : WordProgram) {vs : List MacroVertex}
    (hv : ∀ v ∈ vs, ∀ recipe, v.1 = .inr recipe → recipe.Within ws.length) :
    nodeCutSum listOne tsrc rail ws vs ≤ nodeEnclosedSum listOne tsrc ws vs := by
  unfold nodeCutSum nodeEnclosedSum
  exact List.sum_le_sum fun v hv' => nodeCutCount_le_nodeEnclosedCount listOne tsrc rail ws (hv v hv')

/-- **The respelled state has at most as many circle cuts as enclosed strands** (Lemma 14.34), when
the owner recipes read
words of the program. -/
theorem length_circleCuts_le_enclosedStrands {p : MacroState}
    (hwf : ∀ v ∈ p.1.2.2, ∀ recipe, v.1 = .inr recipe → recipe.Within p.1.1.length) :
    (circleCuts listOne tsrc rail (respellState p)).length ≤
      (enclosedStrands listOne tsrc (respellState p)).length := by
  rw [length_circleCuts_respellState listOne tsrc rail hwf, length_enclosedStrands_respellState listOne tsrc hwf]
  exact nodeCutSum_le_nodeEnclosedSum listOne tsrc rail p.1.1 hwf

end SymPlGH.Record.Direct
