module

public import SymPlGH.Even.Direct.OwnerForm
public import SymPlGH.Even.Direct.State
public import SymPlGH.Even.Direct.Seed.SeedWords
public import SymPlGH.Even.Direct.Compile.CompileRecipes
public import SymPlGH.Even.Direct.WordProgramNodes

/-!
# Every owner on its own copies of the words

Lemmas 14.23 and 14.34 (an owner recipe is typed by the segments of its words, from the empty word to its ports).
A drawing whose owners read their recipe words at shared addresses is turned into one in which every node owns a
block of the word program (`ownerize`): the word program is followed by an empty word and, for every node, a block of
copies `Cat(a, Z)` of the words at the addresses `a < F`, `Z` the address of the empty word (`copyBlock`); the recipe
of the `k`-th node reads the copies in its block (`ownerAt`, `Expr.shiftWords`).

A copy reads the word it copies (`word_copyBase`), the ribbons read their words as before (`macroWord_ownerize`), and
the value of the state is unchanged (`stateDenote_ownerize`). The recipes at two positions read disjoint addresses
(`ownerAt_addresses_disjoint`), so no recipe word is shared between two owners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ## Moving the words of a recipe -/

/-- Every word address of a recipe moved by `o`. -/
def Expr.shiftWords (o : ℕ) : Expr → Expr
  | .coupon l s t => .coupon l (s + o) (t + o)
  | .identity w => .identity (w + o)
  | .cup w => .cup (w + o)
  | .cap w => .cap (w + o)
  | .comp f g => .comp (f.shiftWords o) (g.shiftWords o)
  | .tensor f g => .tensor (f.shiftWords o) (g.shiftWords o)

namespace Expr

variable (o : ℕ)

/-- The addresses of a shifted recipe are the shifted addresses. -/
@[simp] theorem addresses_shiftWords : ∀ e : Expr, (e.shiftWords o).addresses = e.addresses.map (· + o)
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [shiftWords, addresses, addresses_shiftWords f, addresses_shiftWords g, List.map_append]
  | .tensor f g => by
      simp only [shiftWords, addresses, addresses_shiftWords f, addresses_shiftWords g, List.map_append]

/-- Shifting the words keeps the labels. -/
@[simp] theorem labels_shiftWords : ∀ e : Expr, (e.shiftWords o).labels = e.labels
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by simp only [shiftWords, labels, labels_shiftWords f, labels_shiftWords g]
  | .tensor f g => by simp only [shiftWords, labels, labels_shiftWords f, labels_shiftWords g]

/-- A moved recipe lies below the moved bound. -/
theorem within_shiftWords {n : ℕ} : ∀ e : Expr, e.Within n → (e.shiftWords o).Within (n + o)
  | .coupon _ _ _, h => by simp only [shiftWords, Within] at h ⊢; omega
  | .identity _, h => by simp only [shiftWords, Within] at h ⊢; omega
  | .cup _, h => by simp only [shiftWords, Within] at h ⊢; omega
  | .cap _, h => by simp only [shiftWords, Within] at h ⊢; omega
  | .comp f g, h => ⟨within_shiftWords f h.1, within_shiftWords g h.2⟩
  | .tensor f g, h => ⟨within_shiftWords f h.1, within_shiftWords g h.2⟩

variable {ws ws' : WordProgram} {o}

/-- **A moved recipe reads the same words** when the moved addresses read the words of the original ones. -/
theorem words_shiftWords : ∀ e : Expr, (∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a) →
    (e.shiftWords o).src ws' = e.src ws ∧ (e.shiftWords o).tgt ws' = e.tgt ws
  | .coupon _ s t, h => ⟨h s (by simp [addresses]), h t (by simp [addresses])⟩
  | .identity w, h => ⟨h w (by simp [addresses]), h w (by simp [addresses])⟩
  | .cup w, h => ⟨rfl, by simp only [shiftWords, tgt, h w (by simp [addresses])]⟩
  | .cap w, h => ⟨by simp only [shiftWords, src, h w (by simp [addresses])], rfl⟩
  | .comp f g, h => ⟨(words_shiftWords f fun a ha => h a (List.mem_append_left _ ha)).1,
      (words_shiftWords g fun a ha => h a (List.mem_append_right _ ha)).2⟩
  | .tensor f g, h => by
      have hf := words_shiftWords f fun a ha => h a (List.mem_append_left _ ha)
      have hg := words_shiftWords g fun a ha => h a (List.mem_append_right _ ha)
      exact ⟨by simp only [shiftWords, src, hf.1, hg.1], by simp only [shiftWords, tgt, hf.2, hg.2]⟩

/-- A shifted recipe over copies of its words has the same source. -/
theorem src_shiftWords (e : Expr) (h : ∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a) :
    (e.shiftWords o).src ws' = e.src ws := (words_shiftWords e h).1

/-- A shifted recipe over copies of its words has the same target. -/
theorem tgt_shiftWords (e : Expr) (h : ∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a) :
    (e.shiftWords o).tgt ws' = e.tgt ws := (words_shiftWords e h).2

/-- **A moved recipe has the same value** when the moved addresses read the words of the original ones. -/
theorem eval_shiftWords {K : Type} [CommRing K] (A : Alphabet K) : ∀ e : Expr,
    (∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a) → (e.shiftWords o).eval A ws' = e.eval A ws
  | .coupon l s t, h => by
      funext y x
      simp only [shiftWords, eval, h s (by simp [addresses]), h t (by simp [addresses])]
  | .identity _, _ => rfl
  | .cup w, h => by
      funext y x
      simp only [shiftWords, eval, h w (by simp [addresses])]
  | .cap w, h => by
      funext y x
      simp only [shiftWords, eval, h w (by simp [addresses])]
  | .comp f g, h => by
      have hf : ∀ a ∈ f.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_right _ ha)
      funext y x
      simp only [shiftWords, eval, eval_shiftWords A f hf, eval_shiftWords A g hg, tgt_shiftWords f hf,
        src_shiftWords g hg]
  | .tensor f g, h => by
      have hf : ∀ a ∈ f.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_right _ ha)
      funext y x
      simp only [shiftWords, eval, eval_shiftWords A f hf, eval_shiftWords A g hg, tgt_shiftWords f hf,
        src_shiftWords f hf]

end Expr

/-! ## The words of a program read node by node -/

/-- The word at an address is the node there, read on the words of the nodes before it. -/
theorem WordProgram.word_of_getElem? (ws : WordProgram) {p : ℕ} {n : WordNode ℕ ℕ} (hn : ws[p]? = some n) :
    ws.word p = n.read (WordProgram.word (ws.take p)) := by
  have hp : p < ws.length := (List.getElem?_eq_some_iff.mp hn).1
  have hget : ws[p] = n := (List.getElem?_eq_some_iff.mp hn).2
  have split : ws = (ws.take p ++ [n]) ++ ws.drop (p + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hget, ← List.drop_eq_getElem_cons hp, List.take_append_drop]
  have hlen : (ws.take p).length = p := List.length_take_of_le hp.le
  have hlt : p < (ws.take p ++ [n]).length := by rw [List.length_append, hlen]; simp
  calc ws.word p = WordProgram.word ((ws.take p ++ [n]) ++ ws.drop (p + 1)) p := by rw [← split]
    _ = WordProgram.word (ws.take p ++ [n]) p := WordProgram.word_append _ _ hlt
    _ = n.read (WordProgram.word (ws.take p)) := by
      have := word_snoc (ws.take p) n
      rw [hlen] at this
      exact this

/-- The words of a prefix are those of the program. -/
theorem WordProgram.word_take (ws : WordProgram) {p i : ℕ} (hi : i < p) (hp : p ≤ ws.length) :
    WordProgram.word (ws.take p) i = ws.word i := by
  have hlt : i < (ws.take p).length := by rw [List.length_take_of_le hp]; exact hi
  conv_rhs => rw [← List.take_append_drop p ws]
  exact (WordProgram.word_append _ _ hlt).symm

/-! ## The blocks of copies -/

/-- **The block of copies** of the words at the addresses below `F`: the node `Cat(a, Z)` for every `a < F`, `Z` the
address of an empty word. -/
def copyBlock (Z F : ℕ) : WordProgram := (List.range F).map fun a => .cat a Z

/-- A copy block has `F` nodes. -/
@[simp] theorem length_copyBlock (Z F : ℕ) : (copyBlock Z F).length = F := by simp [copyBlock]

/-- **The base of the block of the `k`-th node**: after the program of length `Z` and its empty word, the blocks of the
nodes before it. -/
def copyBase (Z F k : ℕ) : ℕ := Z + 1 + k * F

/-- The entry of a list of copies of one block. -/
theorem getElem?_flatMap_const {α β : Type} (B : List β) : ∀ (l : List α) (k a : ℕ), k < l.length → a < B.length →
    (l.flatMap fun _ => B)[k * B.length + a]? = B[a]?
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, a, _, ha => by
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem?_append_left ha]
  | _ :: l, k + 1, a, hk, ha => by
      rw [List.flatMap_cons, List.getElem?_append_right (by rw [Nat.succ_mul]; omega)]
      have e : (k + 1) * B.length + a - B.length = k * B.length + a := by rw [Nat.succ_mul]; omega
      rw [e]
      exact getElem?_flatMap_const B l k a (by simp only [List.length_cons] at hk; omega) ha

/-- A flat map of a constant list has length the product of the lengths. -/
theorem length_flatMap_const {α β : Type} (B : List β) (l : List α) :
    (l.flatMap fun _ => B).length = l.length * B.length := by
  induction l with
  | nil => simp
  | cons _ l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]; omega

/-! ## Every owner on its own block -/

/-- **The node at position `k` on its block**: an owner reads the copies of its recipe words in the block of `k`; a
coupon node is unchanged. -/
def ownerAt (Z F k : ℕ) (v : MacroVertex) : MacroVertex := (Sum.map id (Expr.shiftWords (copyBase Z F k)) v.1, v.2)

/-- Placing an owner on its copies keeps its ports. -/
@[simp] theorem ownerAt_snd (Z F k : ℕ) (v : MacroVertex) : (ownerAt Z F k v).2 = v.2 := rfl

/-- Placing a coupon node on copies leaves it unchanged. -/
@[simp] theorem ownerAt_inl (Z F k l : ℕ) (ps : List (ℕ × Bool)) : ownerAt Z F k (.inl l, ps) = (.inl l, ps) := rfl

/-- Placing an owner on its copies shifts its recipe to the copy base. -/
@[simp] theorem ownerAt_inr (Z F k : ℕ) (r : Expr) (ps : List (ℕ × Bool)) :
    ownerAt Z F k (.inr r, ps) = (.inr (r.shiftWords (copyBase Z F k)), ps) := rfl

/-- Placing a node on copies keeps whether it is an owner. -/
theorem ownerAt_isRight (Z F k : ℕ) (v : MacroVertex) : (ownerAt Z F k v).1.isRight = v.1.isRight := by
  rcases v with ⟨l | r, ps⟩ <;> rfl

/-- The program of the owners: the program, an empty word, and the block of every node. -/
def ownerProgram (Z F : ℕ) (m : MacroState) : WordProgram :=
  m.1.1 ++ .empty :: m.1.2.2.flatMap fun _ => copyBlock Z F

/-- **Every owner on its own copies of the words** (for Lemma 14.13): the word program followed by an
empty word and a block of copies for every node, every node at its position on its block. -/
def ownerize (Z F : ℕ) (m : MacroState) : MacroState :=
  ((ownerProgram Z F m, (m.1.2.1, m.1.2.2.mapIdx (ownerAt Z F))), m.2)

section Words

variable {Z F : ℕ} {m : MacroState}

/-- Placing the owners on copies keeps the second component of the state. -/
@[simp] theorem ownerize_snd (Z F : ℕ) (m : MacroState) : (ownerize Z F m).2 = m.2 := rfl

/-- Placing the owners on copies keeps the ribbons. -/
@[simp] theorem ownerize_ribbons (Z F : ℕ) (m : MacroState) : (ownerize Z F m).1.2.1 = m.1.2.1 := rfl

/-- Placing the owners on copies places every node at its index. -/
@[simp] theorem ownerize_nodes (Z F : ℕ) (m : MacroState) :
    (ownerize Z F m).1.2.2 = m.1.2.2.mapIdx (ownerAt Z F) := rfl

/-- The owner program has one empty node and one copy block per node after the words. -/
theorem length_ownerProgram (hZ : m.1.1.length = Z) :
    (ownerProgram Z F m).length = Z + 1 + m.1.2.2.length * F := by
  rw [ownerProgram, List.length_append, List.length_cons, length_flatMap_const, length_copyBlock, hZ]
  omega

/-- The node after the words of the owner program is empty. -/
theorem ownerProgram_empty (hZ : m.1.1.length = Z) : (ownerProgram Z F m)[Z]? = some .empty := by
  rw [ownerProgram, List.getElem?_append_right (by omega), hZ, Nat.sub_self]
  rfl

/-- The copy nodes of the owner program concatenate the copied address with the empty word. -/
theorem ownerProgram_copy (hZ : m.1.1.length = Z) {k a : ℕ} (hk : k < m.1.2.2.length) (ha : a < F) :
    (ownerProgram Z F m)[copyBase Z F k + a]? = some (.cat a Z) := by
  rw [ownerProgram, List.getElem?_append_right (by unfold copyBase; omega), hZ]
  have e : copyBase Z F k + a - Z = (k * (copyBlock Z F).length + a) + 1 := by
    rw [length_copyBlock]; unfold copyBase; omega
  rw [e, List.getElem?_cons_succ, getElem?_flatMap_const _ _ k a hk (by rw [length_copyBlock]; exact ha)]
  simp [copyBlock, ha]

/-- The program of the owners keeps the words of the program. -/
theorem ownerProgram_word (hZ : m.1.1.length = Z) {i : ℕ} (hi : i < Z) :
    (ownerProgram Z F m).word i = m.1.1.word i :=
  WordProgram.word_append _ _ (hZ ▸ hi)

/-- The empty node of the owner program spells the empty word. -/
theorem ownerProgram_word_empty (hZ : m.1.1.length = Z) : (ownerProgram Z F m).word Z = [] := by
  rw [WordProgram.word_of_getElem? _ (ownerProgram_empty hZ)]
  rfl

/-- **A copy reads the word it copies.** -/
theorem word_copyBase (hZ : m.1.1.length = Z) (hF : F ≤ Z) {k a : ℕ} (hk : k < m.1.2.2.length) (ha : a < F) :
    (ownerProgram Z F m).word (copyBase Z F k + a) = m.1.1.word a := by
  have hlen := length_ownerProgram (F := F) hZ
  have hp : copyBase Z F k + a ≤ (ownerProgram Z F m).length := by
    rw [hlen]
    have : k * F + a < m.1.2.2.length * F := by
      calc k * F + a < k * F + F := by omega
        _ = (k + 1) * F := by ring
        _ ≤ m.1.2.2.length * F := Nat.mul_le_mul_right F hk
    unfold copyBase; omega
  rw [WordProgram.word_of_getElem? _ (ownerProgram_copy hZ hk ha)]
  simp only [WordNode.read]
  rw [WordProgram.word_take _ (by unfold copyBase; omega) hp, WordProgram.word_take _ (by unfold copyBase; omega) hp,
    ownerProgram_word hZ (by omega), ownerProgram_word_empty hZ, List.append_nil]

/-- The copies of the `k`-th block read the words of the program: the hypothesis of the lemmas on moved recipes. -/
theorem word_shift_copyBase (hZ : m.1.1.length = Z) (hF : F ≤ Z) {k : ℕ} (hk : k < m.1.2.2.length) {r : Expr}
    (hr : r.Within F) : ∀ a ∈ r.addresses, (ownerProgram Z F m).word (a + copyBase Z F k) = m.1.1.word a := by
  intro a ha
  rw [Nat.add_comm]
  exact word_copyBase hZ hF hk (addresses_lt F r hr a ha)

private theorem within_le {n n' : ℕ} (h : n ≤ n') : ∀ e : Expr, e.Within n → e.Within n' :=
  fun _ w => Expr.Within.mono h w

/-- A moved recipe of a node lies in the program of the owners. -/
theorem within_ownerProgram (hZ : m.1.1.length = Z) {k : ℕ} (hk : k < m.1.2.2.length) {r : Expr}
    (hr : r.Within F) : (r.shiftWords (copyBase Z F k)).Within (ownerProgram Z F m).length := by
  have h := Expr.within_shiftWords (copyBase Z F k) r hr
  have le : F + copyBase Z F k ≤ (ownerProgram Z F m).length := by
    rw [length_ownerProgram hZ]
    have : (k + 1) * F ≤ m.1.2.2.length * F := Nat.mul_le_mul_right F hk
    rw [Nat.succ_mul] at this
    unfold copyBase; omega
  exact within_le le _ h

end Words

/-! ## The nodes on their blocks -/

section Nodes

variable {Z F : ℕ}

/-- A node placed on copies is the placement of a node at some index. -/
theorem mem_mapIdx_ownerAt {l : List MacroVertex} {v : MacroVertex} (hv : v ∈ l.mapIdx (ownerAt Z F)) :
    ∃ (k : ℕ) (hk : k < l.length), v = ownerAt Z F k l[k] := by
  obtain ⟨k, hk, e⟩ := List.mem_mapIdx.mp hv
  exact ⟨k, hk, e.symm⟩

/-- The nodes keep their ports. -/
theorem map_snd_mapIdx_ownerAt (l : List MacroVertex) : (l.mapIdx (ownerAt Z F)).map Prod.snd = l.map Prod.snd := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- A reading of the ports is unchanged. -/
theorem flatMap_mapIdx_ownerAt {α : Type} (g : List (ℕ × Bool) → List α) (l : List MacroVertex) :
    (l.mapIdx (ownerAt Z F)).flatMap (fun v => g v.2) = l.flatMap fun v => g v.2 := by
  have h := congrArg (List.flatMap g) (map_snd_mapIdx_ownerAt (Z := Z) (F := F) l)
  simpa [List.flatMap_map] using h

end Nodes

/-! ## The value of the state -/

section Value

variable {Z F : ℕ} {m : MacroState}

/-- A program reads the empty word off its nodes. -/
alias WordProgram.word_of_length_le := SymPlGH.Record.Direct.WordProgram.word_of_le

/-- **The ribbons read their words as before**: every ribbon address is at most the length of the program (at the
length itself both programs read the empty word). -/
theorem macroWord_ownerize (hZ : m.1.1.length = Z) (hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z) :
    macroWord (ownerize Z F m).1 = macroWord m.1 := by
  funext e
  have hle : (m.1.2.1.lookup e).getD 0 ≤ Z := by
    cases h : m.1.2.1.lookup e with
    | none => exact Nat.zero_le Z
    | some x => exact hr (e, x) (mem_of_lookup h)
  show (ownerProgram Z F m).word ((m.1.2.1.lookup e).getD 0) = m.1.1.word ((m.1.2.1.lookup e).getD 0)
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact ownerProgram_word hZ hlt
  · rw [heq, ownerProgram_word_empty hZ, WordProgram.word_of_length_le _ (by rw [hZ])]

/-- **A node with its recipe moved has the tensor it had**, its moved addresses reading the original words. -/
theorem vertexTensor_shift {K : Type} [CommRing K] (A : Alphabet K) {ws ws' : WordProgram} (word : ℕ → Word)
    (c : ℕ → List ℕ) (o : ℕ) (v : MacroVertex)
    (h : ∀ r, v.1 = .inr r → ∀ a ∈ r.addresses, ws'.word (a + o) = ws.word a) :
    vertexTensor A ws' word c (Sum.map id (Expr.shiftWords o) v.1, v.2) = vertexTensor A ws word c v := by
  rcases v with ⟨l | r, ps⟩
  · rfl
  · simp only [vertexTensor, Sum.map_inr]
    rw [Expr.eval_shiftWords A r (h r rfl)]

/-- **The value of the state is unchanged** (for Lemma 14.13): every node keeps its tensor and every ribbon its word. -/
theorem stateDenote_ownerize {K : Type} [CommRing K] (A : Alphabet K) (hZ : m.1.1.length = Z) (hF : F ≤ Z)
    (hr : ∀ r ∈ m.1.2.1, r.2 ≤ Z) (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F) :
    stateDenote A (ownerize Z F m) = stateDenote A m := by
  unfold stateDenote macroDenote netValue
  rw [macroWord_ownerize hZ hr]
  have nodes : ∀ c : ℕ → List ℕ,
      ((ownerize Z F m).1.2.2.map (vertexTensor A (ownerize Z F m).1.1 (macroWord m.1) c)).prod =
        (m.1.2.2.map (vertexTensor A m.1.1 (macroWord m.1) c)).prod := by
    intro c
    congr 1
    apply List.ext_getElem (by simp)
    intro k h1 h2
    simp only [ownerize_nodes, List.getElem_map, List.getElem_mapIdx]
    have hk : k < m.1.2.2.length := by simpa using h2
    exact vertexTensor_shift A _ c _ _ fun r hrk =>
      word_shift_copyBase hZ hF hk (within _ (List.getElem_mem hk) r hrk)
  simp only [ownerize_ribbons, nodes]

end Value

/-! ## The forms of a moved recipe -/

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {ws ws' : WordProgram} {o : ℕ}

/-- A vacuum factor stays a vacuum factor on copies of its words. -/
theorem vacuumFactor_shiftWords {s : Bool} {e : Expr} (h : ∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a)
    (hv : T.VacuumFactor ws s e) : T.VacuumFactor ws' s (e.shiftWords o) := by
  rcases hv with ⟨w, rfl, hw⟩ | ⟨l, hl, x, y, rfl⟩
  · exact Or.inl ⟨w + o, rfl, by rw [h w (by simp [Expr.addresses]), hw]⟩
  · exact Or.inr ⟨l, hl, x + o, y + o, rfl⟩

/-- An open factor stays an open factor on copies of its words. -/
theorem openFactor_shiftWords {s : Bool} {e : Expr} (h : ∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a)
    (hv : T.OpenFactor ws s e) : T.OpenFactor ws' s (e.shiftWords o) := by
  rcases hv with hv | ⟨w, rfl⟩
  · exact Or.inl (T.vacuumFactor_shiftWords h hv)
  · exact Or.inr ⟨w + o, rfl⟩

private theorem comp_tensor_addresses {vb va J : Expr} {P : ℕ → Prop}
    (h : ∀ a ∈ (Expr.comp (.tensor vb va) J).addresses, P a) :
    (∀ a ∈ vb.addresses, P a) ∧ (∀ a ∈ va.addresses, P a) ∧ ∀ a ∈ J.addresses, P a :=
  ⟨fun a ha => h a (by simp [Expr.addresses, ha]), fun a ha => h a (by simp [Expr.addresses, ha]),
    fun a ha => h a (by simp [Expr.addresses, ha])⟩

/-- **A moved recipe keeps the owner form.** -/
theorem ownerForm_shiftWords {r : Expr} (h : ∀ a ∈ r.addresses, ws'.word (a + o) = ws.word a)
    (hr : T.OwnerForm ws r) : T.OwnerForm ws' (r.shiftWords o) := by
  obtain ⟨vb, va, J, rfl, hb, ha, nat⟩ := hr
  obtain ⟨hvb, hva, hJ⟩ := comp_tensor_addresses h
  refine ⟨vb.shiftWords o, va.shiftWords o, J.shiftWords o, rfl, T.openFactor_shiftWords hvb hb,
    T.openFactor_shiftWords hva ha, fun s => ?_⟩
  rw [Expr.src_shiftWords J hJ, Expr.tgt_shiftWords J hJ, Expr.eval_shiftWords _ J hJ]
  exact nat s

end ReplayTable

/-! ## The typing of a moved recipe -/

namespace Expr

variable {ws ws' : WordProgram} {o : ℕ}

/-- A typed recipe stays typed on copies of its words. -/
theorem typed_shiftWords : ∀ e : Expr, (∀ a ∈ e.addresses, ws'.word (a + o) = ws.word a) →
    e.Typed ws → (e.shiftWords o).Typed ws'
  | .coupon _ _ _, _, _ => trivial
  | .identity _, _, _ => trivial
  | .cup _, _, _ => trivial
  | .cap _, _, _ => trivial
  | .comp f g, h, ⟨tf, tg, same⟩ => by
      have hf : ∀ a ∈ f.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_right _ ha)
      exact ⟨typed_shiftWords f hf tf, typed_shiftWords g hg tg, by
        rw [tgt_shiftWords f hf, src_shiftWords g hg]; exact same⟩
  | .tensor f g, h, ⟨tf, tg⟩ => by
      have hf : ∀ a ∈ f.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_left _ ha)
      have hg : ∀ a ∈ g.addresses, ws'.word (a + o) = ws.word a := fun a ha => h a (List.mem_append_right _ ha)
      exact ⟨typed_shiftWords f hf tf, typed_shiftWords g hg tg⟩

end Expr

/-- **A moved recipe is typed on the same port word.** -/
theorem recipeTyped_shiftWords {ws ws' : WordProgram} {o : ℕ} {r : Expr} {W : Word}
    (h : ∀ a ∈ r.addresses, ws'.word (a + o) = ws.word a) (hr : RecipeTyped ws r W) :
    RecipeTyped ws' (r.shiftWords o) W :=
  ⟨Expr.typed_shiftWords r h hr.1, (Expr.src_shiftWords r h).trans hr.2.1, (Expr.tgt_shiftWords r h).trans hr.2.2⟩

/-- The coupons of a moved recipe, with their moved addresses. -/
theorem recipeTriples_shiftWords (o : ℕ) : ∀ e : Expr,
    recipeTriples (e.shiftWords o) = (recipeTriples e).map fun c => (c.1, c.2.1 + o, c.2.2 + o)
  | .coupon _ _ _ => rfl
  | .identity _ => rfl
  | .cup _ => rfl
  | .cap _ => rfl
  | .comp f g => by
      simp only [Expr.shiftWords, recipeTriples, recipeTriples_shiftWords o f, recipeTriples_shiftWords o g,
        List.map_append]
  | .tensor f g => by
      simp only [Expr.shiftWords, recipeTriples, recipeTriples_shiftWords o f, recipeTriples_shiftWords o g,
        List.map_append]

/-! ## The drawing on its blocks -/

section Drawing

variable {Z F : ℕ} {m : MacroState}

/-- **The drawing on its blocks is well formed**: the same ribbons and ports, every moved recipe in the program of
the owners. -/
theorem wellFormed_ownerize (hZ : m.1.1.length = Z) (wf : m.1.WellFormed)
    (within : ∀ v ∈ m.1.2.2, ∀ r, v.1 = .inr r → r.Within F) : (ownerize Z F m).1.WellFormed := by
  have hlen := length_ownerProgram (F := F) hZ
  refine ⟨wf.names, fun v hv port hp => ?_, fun e he => ?_, fun r hr => ?_, fun v hv recipe hrec => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
    exact wf.ports _ (List.getElem_mem hk) port hp
  · have h := flatMap_mapIdx_ownerAt (Z := Z) (F := F) (fun ps => ps.map Prod.fst) m.1.2.2
    show ((m.1.2.2.mapIdx (ownerAt Z F)).flatMap fun v => v.2.map Prod.fst).count e = 2
    rw [h]
    exact wf.twice e he
  · have := wf.addresses r hr
    show r.2 < (ownerProgram Z F m).length
    rw [hlen, ← hZ]; omega
  · obtain ⟨k, hk, rfl⟩ := mem_mapIdx_ownerAt hv
    rcases hu : m.1.2.2[k] with ⟨l | r, ps⟩
    · rw [hu] at hrec; cases hrec
    · rw [hu] at hrec
      simp only [ownerAt_inr, Sum.inr.injEq] at hrec
      subst hrec
      exact within_ownerProgram hZ hk (within _ (List.getElem_mem hk) r (by rw [hu]))

end Drawing

end SymPlGH.Record.Direct
