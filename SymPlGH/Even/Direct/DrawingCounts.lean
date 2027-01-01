module

public import SymPlGH.Even.Direct.MacroSize
public import SymPlGH.Even.Direct.Replay.ReplayGood
public import SymPlGH.Even.Direct.DrawingStep
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.Bigon.BigonNonPhys

/-!
# The counts of a drawing through its writers

Lemma 14.23 (the count). A writer replaces a region of nodes by new nodes, drops
some ribbons and adds fresh ones, renames ribbons and appends words to the program. The counts of
Lemma 14.23 are sums over
the nodes (`nodeSum`) of functions that read only the label of a node and the number of its ports: the decoders, the
physical nodes, the macro size and the constructors of the recipes. Such a sum is unchanged by a renaming, grows by at
most the sum over the new nodes under a replacement (`nodeSum_replaceRegion_le`), and by exactly the difference of the
two regions when the old region is among the nodes (`nodeSum_replaceRegion`). In a well-formed drawing every ribbon has
two ports, so the macro size is the number of nodes and twice the number of ribbons (`Macro.WellFormed.macroSize_eq`).

* `nodeSum`, `indic`, `length_filter_eq_nodeSum`.
* `ReplayTable.decNode`, `ReplayTable.decoderNodeCount_eq`, `ReplayTable.physNodeCount_eq`, `Macro.macroSize_eq`,
  `recipeSum`.
* `nodeSum_replaceRegion_le`, `nodeSum_replaceRegion`, `ribbons_replaceRegion_le`, `nodeSum_rename`.
* `Macro.WellFormed.portList_length`, `Macro.WellFormed.macroSize_eq`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- A sum over a list of nodes. -/
def nodeSum (f : MacroVertex → ℕ) (l : List MacroVertex) : ℕ := (l.map f).sum

/-- The node sum of no nodes is zero. -/
@[simp] theorem nodeSum_nil (f : MacroVertex → ℕ) : nodeSum f [] = 0 := rfl

/-- The node sum of a list headed by `v` adds `f v`. -/
@[simp] theorem nodeSum_cons (f : MacroVertex → ℕ) (v : MacroVertex) (l : List MacroVertex) :
    nodeSum f (v :: l) = f v + nodeSum f l := by
  simp [nodeSum]

/-- The node sum is additive on concatenations. -/
@[simp] theorem nodeSum_append (f : MacroVertex → ℕ) (l l' : List MacroVertex) :
    nodeSum f (l ++ l') = nodeSum f l + nodeSum f l' := by
  simp [nodeSum]

/-- The node sum is invariant under permutations. -/
theorem nodeSum_perm (f : MacroVertex → ℕ) {l l' : List MacroVertex} (h : l.Perm l') : nodeSum f l = nodeSum f l' :=
  (h.map f).sum_eq

/-- The node sum is monotone along sublists. -/
theorem nodeSum_sublist_le (f : MacroVertex → ℕ) : ∀ {l l' : List MacroVertex}, l.Sublist l' →
    nodeSum f l ≤ nodeSum f l'
  | _, _, .slnil => le_rfl
  | _, _, .cons a h => by
      have := nodeSum_sublist_le f h
      simp only [nodeSum_cons]
      omega
  | _, _, .cons_cons a h => by
      have := nodeSum_sublist_le f h
      simp only [nodeSum_cons]
      omega

/-- A node sum of values at most `c` is at most `c` times the length. -/
theorem nodeSum_le_mul_length (f : MacroVertex → ℕ) (c : ℕ) : ∀ l : List MacroVertex, (∀ v ∈ l, f v ≤ c) →
    nodeSum f l ≤ c * l.length
  | [], _ => by simp
  | v :: l, h => by
      have := nodeSum_le_mul_length f c l fun w hw => h w (List.mem_cons_of_mem _ hw)
      have := h v List.mem_cons_self
      simp only [nodeSum_cons, List.length_cons, Nat.mul_succ]
      omega

/-- A node sum of zero values is zero. -/
theorem nodeSum_eq_zero (f : MacroVertex → ℕ) : ∀ l : List MacroVertex, (∀ v ∈ l, f v = 0) → nodeSum f l = 0
  | [], _ => rfl
  | v :: l, h => by
      simp only [nodeSum_cons, h v List.mem_cons_self, nodeSum_eq_zero f l fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- The node sum is invariant under maps preserving `f`. -/
theorem nodeSum_map (f : MacroVertex → ℕ) (g : MacroVertex → MacroVertex) (hfg : ∀ v, f (g v) = f v) :
    ∀ l : List MacroVertex, nodeSum f (l.map g) = nodeSum f l
  | [] => rfl
  | v :: l => by simp only [List.map_cons, nodeSum_cons, hfg v, nodeSum_map f g hfg l]

/-- The node sum of a flat map is the sum of the node sums. -/
theorem nodeSum_flatMap {α : Type} (f : MacroVertex → ℕ) (g : α → List MacroVertex) :
    ∀ l : List α, nodeSum f (l.flatMap g) = (l.map fun a => nodeSum f (g a)).sum
  | [] => rfl
  | a :: l => by simp only [List.flatMap_cons, nodeSum_append, nodeSum_flatMap f g l, List.map_cons, List.sum_cons]

/-- The indicator of a property of nodes. -/
def indic (p : MacroVertex → Bool) (v : MacroVertex) : ℕ := if p v then 1 else 0

/-- An indicator is at most one. -/
theorem indic_le_one (p : MacroVertex → Bool) (v : MacroVertex) : indic p v ≤ 1 := by
  unfold indic; split <;> omega

/-- The number of nodes satisfying `p` is the node sum of its indicator. -/
theorem length_filter_eq_nodeSum (p : MacroVertex → Bool) : ∀ l : List MacroVertex,
    (l.filter p).length = nodeSum (indic p) l
  | [] => rfl
  | v :: l => by
      have ih := length_filter_eq_nodeSum p l
      by_cases h : p v = true
      · simp [List.filter_cons, h, indic, ih]; omega
      · simp [List.filter_cons, h, indic, ih]

/-! ## Erasing a region -/

/-- Erasing a list gives a sublist. -/
theorem eraseAll_sublist' {α : Type} [DecidableEq α] : ∀ (l R : List α), (eraseAll l R).Sublist l
  | l, [] => List.Sublist.refl l
  | l, r :: rs => (eraseAll_sublist' (l.erase r) rs).trans (List.erase_sublist ..)

/-- Erasing nodes does not increase the node sum. -/
theorem nodeSum_eraseAll_le (f : MacroVertex → ℕ) (l R : List MacroVertex) : nodeSum f (eraseAll l R) ≤ nodeSum f l :=
  nodeSum_sublist_le f (eraseAll_sublist' l R)

/-- The node sum after erasing `R` plus that of `R` is the node sum. -/
theorem nodeSum_eraseAll (f : MacroVertex → ℕ) {l R : List MacroVertex} (sub : R.Subperm l) :
    nodeSum f (eraseAll l R) + nodeSum f R = nodeSum f l := by
  rw [← nodeSum_append]
  exact nodeSum_perm f (eraseAll_append_perm l R sub)

/-- Erasing nodes does not increase the length. -/
theorem length_eraseAll_le {α : Type} [DecidableEq α] (l R : List α) : (eraseAll l R).length ≤ l.length :=
  (eraseAll_sublist' l R).length_le

/-! ## The counts as sums over the nodes -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- A decoder node: a coupon labelled by a decoder of either shore. -/
def decNode (v : MacroVertex) : Bool :=
  match v.1 with
  | .inl l => (T.decoders false).contains l || (T.decoders true).contains l
  | .inr _ => false

/-- The decoder node count is the node sum of the decoder indicator. -/
theorem decoderNodeCount_eq (m : Macro) : T.decoderNodeCount m = nodeSum (indic T.decNode) m.2.2 :=
  length_filter_eq_nodeSum _ _

/-- The physical node count is the node sum of the physical indicator. -/
theorem physNodeCount_eq (m : Macro) : T.physNodeCount m = nodeSum (indic T.physNode) m.2.2 :=
  length_filter_eq_nodeSum _ _

/-- A decoder node is physical. -/
theorem decNode_physNode {v : MacroVertex} (h : T.decNode v = true) : T.physNode v = true := by
  rcases v with ⟨_ | _, ports⟩
  · simp only [decNode] at h
    simp only [physNode, physicalLabel]
    rcases Bool.or_eq_true_iff.mp h with h | h <;> simp_all
  · simp [decNode] at h

/-- Every decoder node is physical. -/
theorem indic_decNode_le (v : MacroVertex) : indic T.decNode v ≤ indic T.physNode v := by
  unfold indic
  by_cases h : T.decNode v = true
  · simp only [h, T.decNode_physNode h, ↓reduceIte, le_refl]
  · simp only [Bool.not_eq_true] at h
    simp only [h, Bool.false_eq_true, ↓reduceIte, zero_le]

end ReplayTable

/-- The macro size of a drawing is a sum over its nodes. -/
theorem Macro.macroSize_eq (m : Macro) : m.macroSize = nodeSum (fun v => 1 + v.2.length) m.2.2 := by
  unfold Macro.macroSize nodeSum
  induction m.2.2 with
  | nil => rfl
  | cons v l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

/-- The constructors of the recipes of a list of nodes. -/
def recipeSum (l : List MacroVertex) : ℕ := nodeSum MacroVertex.recipeCount l

/-- The recipe objects of a state are its recipe sum. -/
theorem objectCount_recipes (m : MacroState) : (m.1.2.2.map MacroVertex.recipeCount).sum = recipeSum m.1.2.2 := rfl

/-! ## The writers -/

/-- The nodes after replacing a region are the remaining nodes followed by the new ones. -/
theorem nodes_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    (m.replaceRegion R R' I fresh).2.2 = eraseAll m.2.2 R ++ R' := rfl

/-- Replacing a region keeps the program. -/
theorem program_replaceRegion (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    (m.replaceRegion R R' I fresh).1 = m.1 := rfl

/-- Replacing a region adds at most the node sum of the new nodes. -/
theorem nodeSum_replaceRegion_le (f : MacroVertex → ℕ) (m : Macro) (R R' : List MacroVertex) (I : List ℕ)
    (fresh : List (ℕ × ℕ)) : nodeSum f (m.replaceRegion R R' I fresh).2.2 ≤ nodeSum f m.2.2 + nodeSum f R' := by
  rw [nodes_replaceRegion, nodeSum_append]
  have := nodeSum_eraseAll_le f m.2.2 R
  omega

/-- Replacing a region adds at most the number of new nodes. -/
theorem length_nodes_replaceRegion_le (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    (m.replaceRegion R R' I fresh).2.2.length ≤ m.2.2.length + R'.length := by
  rw [nodes_replaceRegion, List.length_append]
  have := length_eraseAll_le m.2.2 R
  omega

/-- Replacing a region adds at most the number of fresh ribbons. -/
theorem ribbons_replaceRegion_le (m : Macro) (R R' : List MacroVertex) (I : List ℕ) (fresh : List (ℕ × ℕ)) :
    (m.replaceRegion R R' I fresh).2.1.length ≤ m.2.1.length + fresh.length := by
  show ((m.2.1.filter fun r => decide (r.1 ∉ I)) ++ fresh).length ≤ _
  rw [List.length_append]
  have := List.length_filter_le (fun r => decide (r.1 ∉ I)) m.2.1
  omega

/-- Renaming renames the nodes. -/
theorem nodes_rename (σ : ℕ → ℕ) (m : Macro) : (m.rename σ).2.2 = m.2.2.map (renameNode σ) := rfl

/-- Renaming keeps the program. -/
theorem program_rename (σ : ℕ → ℕ) (m : Macro) : (m.rename σ).1 = m.1 := rfl

/-- Renaming keeps the number of ribbons. -/
theorem ribbons_rename (σ : ℕ → ℕ) (m : Macro) : (m.rename σ).2.1.length = m.2.1.length := by
  simp [Macro.rename]

/-- A sum of a function of the label and of the number of ports is unchanged by a renaming. -/
theorem nodeSum_rename (f : MacroVertex → ℕ) (σ : ℕ → ℕ) (hf : ∀ v, f (renameNode σ v) = f v) (m : Macro) :
    nodeSum f (m.rename σ).2.2 = nodeSum f m.2.2 :=
  nodeSum_map f (renameNode σ) hf m.2.2

/-- Renaming a node keeps its number of ports. -/
theorem renameNode_length (σ : ℕ → ℕ) (v : MacroVertex) : (renameNode σ v).2.length = v.2.length := by
  simp [renameNode]

/-- Extending the words adds the new words. -/
theorem program_extendWords (m : Macro) (more : WordProgram) :
    (m.extendWords more).1.length = m.1.length + more.length := by
  simp [Macro.extendWords]

/-! ## Well-formed drawings -/

/-- Every ribbon of a well-formed drawing has two ports. -/
theorem Macro.WellFormed.portList_length {m : Macro} (wf : m.WellFormed) :
    (m.2.2.flatMap fun v => v.2.map Prod.fst).length = 2 * m.ribbonNames.length := by
  set P := m.2.2.flatMap fun v => v.2.map Prod.fst with hP
  have inN : ∀ x ∈ P, x ∈ m.ribbonNames := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    exact wf.ports v hv q hq
  have perm : P.dedup.Perm m.ribbonNames := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup P) wf.names).mpr fun x => ?_
    rw [List.mem_dedup]
    constructor
    · exact inN x
    · intro hx
      have two := wf.twice x hx
      rw [← hP] at two
      exact List.count_pos_iff.mp (by omega)
  rw [← List.sum_map_count_dedup_eq_length P, (perm.map _).sum_eq]
  have e : (m.ribbonNames.map fun x => P.count x) = m.ribbonNames.map fun _ => 2 :=
    List.map_congr_left fun x hx => by rw [hP]; exact wf.twice x hx
  rw [e, List.map_const', List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- **The macro size of a well-formed drawing** is its number of nodes and twice its number of ribbons. -/
theorem Macro.WellFormed.macroSize_eq {m : Macro} (wf : m.WellFormed) :
    m.macroSize = m.2.2.length + 2 * m.2.1.length := by
  unfold Macro.macroSize
  have h := wf.portList_length
  have e : (m.2.2.map fun v => v.2.length).sum = (m.2.2.flatMap fun v => v.2.map Prod.fst).length := by
    rw [List.length_flatMap]
    simp
  rw [e, h]
  simp [Macro.ribbonNames]

end SymPlGH.Record.Direct
