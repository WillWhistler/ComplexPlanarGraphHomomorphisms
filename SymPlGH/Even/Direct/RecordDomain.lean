module

public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import SymPlGH.Core.MalTsevCompactness
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Batteries.Tactic.SeqFocus
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# The record domain `Z_*`: slot lists, group words and their preservation

Lemmas 14.34 and 14.36.

The record of the even evaluator has one variable for the start of every strand (a position
of the code of its reader, Lemma 14.34) and one variable for every slot image `g_{f,c}(i)` of
every local occurrence `f` (Lemma 14.34). Labels are
the common alphabet `Fin d`; the positions `Fin q_c` of a code `c` are labels through an
injective map of the frame (`SlotFrame.embed`).

* `SlotFrame`, `SlotFrame.SlotList`: the codes with their sizes and the group
  `G = ∏_c S_{q_c}` of Lemma 14.34.
* `GroupWordNode`, `groupWordValue`: the straight-line programs of group words in the leaf
  lists (Lemmas 14.34 and 14.37), with `map_groupWordValue` and `groupWordValue_mem`.
* `RecordLayout`: the variables, the permitted sets `S_f` (Lemma 14.36), the word program,
  the root list and the circle returns (Lemma 14.36).
* `RecordLayout.Domain` (the set `Z` of Lemma 14.36) and `RecordLayout.Zstar` (`Z_*` of
  Lemma 14.36).
* `SlotOperation`, `SlotOperation.Closed`: a Mal'tsev operation on labels preserving the
  position ranges, the permitted sets and the action graphs `A_{f,c}` (Lemma 14.36).
* `RecordLayout.zstar_preserved`: **Lemma 14.36**: every such operation
  preserves `Z_*`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH

/-- The slot frame of Lemma 14.34: the codes `c` of the family `F` (Section 13) with their sizes
`q_c = dim D_c`, and the label of every position of every code (`embed`, injective on the
positions of one code; for instance the global number of the slot among the slots of all
codes, as on the slot legs of Lemma 13.27). -/
structure SlotFrame (d : ℕ) where
  codes : ℕ
  size : Fin codes → ℕ
  /-- The position `i` of the code `c` as a label. -/
  embed : (c : Fin codes) → Fin (size c) → Fin d
  embed_injective : ∀ c, Function.Injective (embed c)

namespace SlotFrame

variable {d : ℕ} (σ : SlotFrame d)

/-- A slot list `g ∈ G = ∏_c S_{q_c}` (Lemma 14.34). -/
abbrev SlotList := (c : Fin σ.codes) → Equiv.Perm (Fin (σ.size c))

end SlotFrame

/-! ## Group words -/

/-- A node of the straight-line program of group words (Section 14): a leaf list `g_f`, the
unit, a product or an inverse of earlier nodes. -/
inductive GroupWordNode where
  | leaf (occurrence : ℕ)
  | one
  | mul (first second : ℕ)
  | inv (word : ℕ)

namespace GroupWordNode

variable {G : Type} [Group G]

/-- The value of a node from the leaf lists and the values of the earlier nodes (an
address outside the program reads `1`). -/
def read (leaf : ℕ → G) (earlier : List G) : GroupWordNode → G
  | .leaf f => leaf f
  | .one => 1
  | .mul a b => earlier.getD a 1 * earlier.getD b 1
  | .inv a => (earlier.getD a 1)⁻¹

end GroupWordNode

section Words

variable {G H : Type} [Group G] [Group H]

/-- The values of all nodes, after an already evaluated prefix. -/
def groupWordValuesFrom (leaf : ℕ → G) : List G → List GroupWordNode → List G
  | acc, [] => acc
  | acc, n :: rest => groupWordValuesFrom leaf (acc ++ [n.read leaf acc]) rest

/-- The value of the node at an address of the program (`1` off the program). -/
def groupWordValue (words : List GroupWordNode) (leaf : ℕ → G) (i : ℕ) : G :=
  (groupWordValuesFrom leaf [] words).getD i 1

/-- Group homomorphisms commute with the values of a group word program. -/
theorem map_groupWordValuesFrom (h : G →* H) (leaf : ℕ → G) (acc : List G) (words : List GroupWordNode) :
    (groupWordValuesFrom leaf acc words).map h = groupWordValuesFrom (h ∘ leaf) (acc.map h) words := by
  induction words generalizing acc with
  | nil => rfl
  | cons n rest ih =>
      have getD_map : ∀ a, h (acc.getD a 1) = (acc.map h).getD a 1 := fun a => by
        rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
        cases acc[a]? <;> simp
      simp only [groupWordValuesFrom]
      rw [ih,List.map_append,List.map_singleton]
      congr 3
      cases n with
      | leaf f => rfl
      | one => exact map_one h
      | mul a b => simp only [GroupWordNode.read,map_mul,getD_map]
      | inv a => simp only [GroupWordNode.read,map_inv,getD_map]

/-- Group words commute with homomorphisms. -/
theorem map_groupWordValue (h : G →* H) (words : List GroupWordNode) (leaf : ℕ → G) (i : ℕ) :
    h (groupWordValue words leaf i) = groupWordValue words (h ∘ leaf) i := by
  have mapped := map_groupWordValuesFrom h leaf [] words
  rw [List.map_nil] at mapped
  unfold groupWordValue
  rw [← mapped,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (groupWordValuesFrom leaf [] words)[i]? <;> simp

/-- The values of a group word program on leaves in a subgroup stay in it. -/
theorem groupWordValuesFrom_mem (S : Subgroup G) (leaf : ℕ → G) (leaves : ∀ f, leaf f ∈ S) (acc : List G)
    (inside : ∀ x ∈ acc, x ∈ S) (words : List GroupWordNode) : ∀ x ∈ groupWordValuesFrom leaf acc words, x ∈ S := by
  have getD_mem : ∀ (l : List G), (∀ x ∈ l, x ∈ S) → ∀ a, l.getD a 1 ∈ S := fun l hl a => by
    rw [List.getD_eq_getElem?_getD]
    cases e : l[a]? with
    | none => exact S.one_mem
    | some x => exact hl x (List.mem_of_getElem? e)
  induction words generalizing acc with
  | nil => exact inside
  | cons n rest ih =>
      refine ih _ fun x member => ?_
      rcases List.mem_append.mp member with old | new
      · exact inside x old
      · rw [List.mem_singleton.mp new]
        cases n with
        | leaf f => exact leaves f
        | one => exact S.one_mem
        | mul a b => exact S.mul_mem (getD_mem acc inside a) (getD_mem acc inside b)
        | inv a => exact S.inv_mem (getD_mem acc inside a)

/-- Group words in leaves of a subgroup lie in the subgroup. -/
theorem groupWordValue_mem (S : Subgroup G) (words : List GroupWordNode) (leaf : ℕ → G)
    (leaves : ∀ f, leaf f ∈ S) (i : ℕ) : groupWordValue words leaf i ∈ S := by
  unfold groupWordValue
  rw [List.getD_eq_getElem?_getD]
  cases e : (groupWordValuesFrom leaf [] words)[i]? with
  | none => exact S.one_mem
  | some x =>
      exact groupWordValuesFrom_mem S leaf leaves [] (fun _ h => absurd h List.not_mem_nil) words x
        (List.mem_of_getElem? e)

end Words

/-! ## The layout of a record -/

variable {d : ℕ}

/-- The layout of the record of a final program (for Lemma 21.6), on `n` label variables:
the occurrences `f` with the variable of each slot image `g_{f,c}(i)` and the permitted
set `S_f` (Lemma 14.36); the strands with the code of the reader at the start and the
variable of the start position (Lemma 14.34); the word program (Lemma 14.34); the address of
the root list; for every circle the address of its accumulated word and its start at the
cut (Lemma 14.36). -/
structure RecordLayout (σ : SlotFrame d) (n : ℕ) where
  occurrences : ℕ
  slot : Fin occurrences → (c : Fin σ.codes) → Fin (σ.size c) → Fin n
  allowed : Fin occurrences → Set σ.SlotList
  starts : ℕ
  code : Fin starts → Fin σ.codes
  start : Fin starts → Fin n
  words : List GroupWordNode
  root : ℕ
  circles : List (ℕ × Fin starts)

namespace RecordLayout

variable {σ : SlotFrame d} {n : ℕ} (L : RecordLayout σ n)

/-- The leaf lists of the word program from the lists of the occurrences. -/
def leafOf (lists : Fin L.occurrences → σ.SlotList) (f : ℕ) : σ.SlotList :=
  if h : f < L.occurrences then lists ⟨f,h⟩ else 1

/-- The assignment `z` reads the lists `lists` at the occurrences and the positions `pos`
at the starts, every list permitted: `z ∈ Z` of Lemma 14.36, with its decoding. -/
structure Reads (z : Fin n → Fin d) (lists : Fin L.occurrences → σ.SlotList)
    (pos : (s : Fin L.starts) → Fin (σ.size (L.code s))) : Prop where
  allowed : ∀ f, lists f ∈ L.allowed f
  slots : ∀ f c i, z (L.slot f c i) = σ.embed c (lists f c i)
  starts : ∀ s, z (L.start s) = σ.embed (L.code s) (pos s)

/-- The domain `Z` of Lemma 14.36: the product of the permitted sets `S_f` over the
occurrences and of the positions over the starts. -/
def Domain (z : Fin n → Fin d) : Prop := ∃ lists pos, L.Reads z lists pos

/-- The domain `Z_*` of Lemma 14.36: the assignments of `Z` at which the list of the root is
`1` and every circle returns to the position of its cut. -/
def Zstar (z : Fin n → Fin d) : Prop :=
  ∃ lists pos, L.Reads z lists pos ∧ groupWordValue L.words (L.leafOf lists) L.root = 1 ∧
    ∀ circle ∈ L.circles, groupWordValue L.words (L.leafOf lists) circle.1 (L.code circle.2) (pos circle.2) = pos circle.2

/-- A point of `Z_*` lies in the domain. -/
theorem Zstar.domain {z : Fin n → Fin d} (h : L.Zstar z) : L.Domain z :=
  let ⟨lists,pos,reads,_⟩ := h
  ⟨lists,pos,reads⟩

/-- The decoding of a point of `Z` is unique. -/
theorem Reads.unique {z : Fin n → Fin d} {lists lists' : Fin L.occurrences → σ.SlotList}
    {pos pos' : (s : Fin L.starts) → Fin (σ.size (L.code s))}
    (first : L.Reads z lists pos) (second : L.Reads z lists' pos') : lists = lists' ∧ pos = pos' := by
  refine ⟨funext fun f => funext fun c => Equiv.ext fun i => ?_,funext fun s => ?_⟩
  · exact σ.embed_injective c ((first.slots f c i).symm.trans (second.slots f c i))
  · exact σ.embed_injective _ ((first.starts s).symm.trans (second.starts s))

end RecordLayout

/-! ## Preservation of `Z_*` -/

/-- A ternary operation on labels that is Mal'tsev and keeps the positions of every code
(the unary sort relations are supports of members of the family, Lemma 14.35). -/
structure SlotOperation (σ : SlotFrame d) (operation : Fin d → Fin d → Fin d → Fin d) : Prop where
  malTsev : IsMalTsev operation
  range : ∀ c (i j k : Fin (σ.size c)), ∃ l, σ.embed c l = operation (σ.embed c i) (σ.embed c j) (σ.embed c k)

namespace SlotOperation

variable {σ : SlotFrame d} {n : ℕ} {operation : Fin d → Fin d → Fin d → Fin d} (hop : SlotOperation σ operation)

/-- The operation on the positions of one code. -/
def onCode (c : Fin σ.codes) (i j k : Fin (σ.size c)) : Fin (σ.size c) :=
  Classical.choose (hop.range c i j k)

/-- The embedding of the operation on codes is the operation on the embeddings. -/
theorem embed_onCode (c : Fin σ.codes) (i j k : Fin (σ.size c)) :
    σ.embed c (hop.onCode c i j k) = operation (σ.embed c i) (σ.embed c j) (σ.embed c k) :=
  Classical.choose_spec (hop.range c i j k)

/-- The operation on codes is idempotent. -/
theorem onCode_self (c : Fin σ.codes) (i : Fin (σ.size c)) : hop.onCode c i i i = i := by
  apply σ.embed_injective c
  rw [hop.embed_onCode]
  exact hop.malTsev.1 _ _

/-- The commutation relation of Lemma 14.36 on four lists: the slot images of the fourth
list at the combined positions are the combination of the slot images of the first three. -/
def Commutes (g₁ g₂ g₃ g : σ.SlotList) : Prop :=
  ∀ c (i₁ i₂ i₃ : Fin (σ.size c)), g c (hop.onCode c i₁ i₂ i₃) = hop.onCode c (g₁ c i₁) (g₂ c i₂) (g₃ c i₃)

/-- The commuting quadruples form a subgroup: composites and inverses of commuting slot images
commute (Lemma 14.36). -/
def commuting : Subgroup (σ.SlotList × σ.SlotList × σ.SlotList × σ.SlotList) where
  carrier := {g | hop.Commutes g.1 g.2.1 g.2.2.1 g.2.2.2}
  one_mem' := fun c i₁ i₂ i₃ => rfl
  mul_mem' := by
    rintro ⟨a₁,a₂,a₃,a⟩ ⟨b₁,b₂,b₃,b⟩ ha hb c i₁ i₂ i₃
    change a c (b c (hop.onCode c i₁ i₂ i₃)) = hop.onCode c (a₁ c (b₁ c i₁)) (a₂ c (b₂ c i₂)) (a₃ c (b₃ c i₃))
    rw [hb c,ha c]
  inv_mem' := by
    rintro ⟨a₁,a₂,a₃,a⟩ ha c i₁ i₂ i₃
    change (a c)⁻¹ (hop.onCode c i₁ i₂ i₃) =
      hop.onCode c ((a₁ c)⁻¹ i₁) ((a₂ c)⁻¹ i₂) ((a₃ c)⁻¹ i₃)
    have forward := ha c ((a₁ c)⁻¹ i₁) ((a₂ c)⁻¹ i₂) ((a₃ c)⁻¹ i₃)
    change a c _ = hop.onCode c (a₁ c ((a₁ c)⁻¹ i₁)) (a₂ c ((a₂ c)⁻¹ i₂)) (a₃ c ((a₃ c)⁻¹ i₃)) at forward
    have back : ∀ (c' : Fin σ.codes) (g : Equiv.Perm (Fin (σ.size c'))) (x : Fin (σ.size c')), g (g⁻¹ x) = x :=
      fun _ g x => by simp
    rw [back,back,back] at forward
    rw [← forward]
    simp

/-- The conditions of Lemma 14.36 on a layout: the permitted sets `S_f` and the action graphs
`A_{f,c} = {(g,i,j): j = g_c(i)}` are preserved by the operation, read at the slot
variables. -/
structure Closed (L : RecordLayout σ n) : Prop where
  allowed : ∀ f (g₁ g₂ g₃ : σ.SlotList), g₁ ∈ L.allowed f → g₂ ∈ L.allowed f → g₃ ∈ L.allowed f →
    ∃ g ∈ L.allowed f, ∀ c i, g c i = hop.onCode c (g₁ c i) (g₂ c i) (g₃ c i)
  action : ∀ f (g₁ g₂ g₃ g : σ.SlotList), g₁ ∈ L.allowed f → g₂ ∈ L.allowed f → g₃ ∈ L.allowed f →
    g ∈ L.allowed f → (∀ c i, g c i = hop.onCode c (g₁ c i) (g₂ c i) (g₃ c i)) → hop.Commutes g₁ g₂ g₃ g

end SlotOperation

namespace RecordLayout

variable {σ : SlotFrame d} {n : ℕ} (L : RecordLayout σ n)
  {operation : Fin d → Fin d → Fin d → Fin d}

/-- The four leaf functions of a combination. -/
private def quad (l₁ l₂ l₃ l : Fin L.occurrences → σ.SlotList) (f : ℕ) :
    σ.SlotList × σ.SlotList × σ.SlotList × σ.SlotList :=
  (L.leafOf l₁ f,L.leafOf l₂ f,L.leafOf l₃ f,L.leafOf l f)

private theorem word_quad (l₁ l₂ l₃ l : Fin L.occurrences → σ.SlotList) (i : ℕ) :
    groupWordValue L.words (L.quad l₁ l₂ l₃ l) i =
      (groupWordValue L.words (L.leafOf l₁) i,groupWordValue L.words (L.leafOf l₂) i,
        groupWordValue L.words (L.leafOf l₃) i,groupWordValue L.words (L.leafOf l) i) := by
  have p1 := map_groupWordValue (MonoidHom.fst _ _) L.words (L.quad l₁ l₂ l₃ l) i
  have p2 := map_groupWordValue ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _)) L.words (L.quad l₁ l₂ l₃ l) i
  have p3 := map_groupWordValue ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
    L.words (L.quad l₁ l₂ l₃ l) i
  have p4 := map_groupWordValue ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))
    L.words (L.quad l₁ l₂ l₃ l) i
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact p1
  · exact p2
  · exact p3
  · exact p4

/-- **Lemma 14.36.** A Mal'tsev operation keeping the position ranges, the
permitted sets and the action graphs preserves `Z_*`: every slot image of a group word in
the leaf lists commutes with it, so the root condition and the circle returns, pullbacks of
equality, are preserved, constants being fixed by idempotence. -/
theorem zstar_preserved (hop : SlotOperation σ operation) (closed : hop.Closed L) :
    PreservesRelation operation L.Zstar := by
  classical
  rintro z₁ z₂ z₃ ⟨l₁,p₁,r₁,root₁,circ₁⟩ ⟨l₂,p₂,r₂,root₂,circ₂⟩ ⟨l₃,p₃,r₃,root₃,circ₃⟩
  have comb := fun f => closed.allowed f (l₁ f) (l₂ f) (l₃ f) (r₁.allowed f) (r₂.allowed f) (r₃.allowed f)
  let l : Fin L.occurrences → σ.SlotList := fun f => Classical.choose (comb f)
  have lAllowed : ∀ f, l f ∈ L.allowed f := fun f => (Classical.choose_spec (comb f)).1
  have lRead : ∀ f c i, l f c i = hop.onCode c (l₁ f c i) (l₂ f c i) (l₃ f c i) :=
    fun f => (Classical.choose_spec (comb f)).2
  let pos : (s : Fin L.starts) → Fin (σ.size (L.code s)) := fun s => hop.onCode _ (p₁ s) (p₂ s) (p₃ s)
  have leaves : ∀ f, L.quad l₁ l₂ l₃ l f ∈ hop.commuting := by
    intro f
    unfold quad leafOf
    split_ifs with h
    · exact closed.action ⟨f,h⟩ _ _ _ _ (r₁.allowed _) (r₂.allowed _) (r₃.allowed _) (lAllowed _) (lRead _)
    · exact hop.commuting.one_mem
  have words : ∀ i, groupWordValue L.words (L.quad l₁ l₂ l₃ l) i ∈ hop.commuting :=
    groupWordValue_mem hop.commuting L.words _ leaves
  refine ⟨l,pos,⟨lAllowed,fun f c i => ?_,fun s => ?_⟩,?_,?_⟩
  · rw [r₁.slots,r₂.slots,r₃.slots,lRead,hop.embed_onCode]
  · rw [r₁.starts,r₂.starts,r₃.starts,hop.embed_onCode]
  · have commute := words L.root
    rw [word_quad,root₁,root₂,root₃] at commute
    funext c
    refine Equiv.ext fun i => ?_
    have at_i := commute c i i i
    simp only [hop.onCode_self] at at_i
    exact at_i
  · intro circle member
    have commute := words circle.1
    rw [word_quad] at commute
    have at_s := commute (L.code circle.2) (p₁ circle.2) (p₂ circle.2) (p₃ circle.2)
    rw [circ₁ circle member,circ₂ circle member,circ₃ circle member] at at_s
    exact at_s

end RecordLayout

end SymPlGH.Record.Direct
