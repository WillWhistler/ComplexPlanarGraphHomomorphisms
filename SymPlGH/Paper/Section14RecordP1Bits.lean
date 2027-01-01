module

public import SymPlGH.Paper.Section14RecordP1Counts
public import SymPlGH.Encoding.List

/-!
# The bits of a record (proof of Lemma 14.23)

A record is written as one list of natural numbers, its **tokens**: every number of the record in a fixed order,
every list preceded by its length and every node of a tree, of a program or of an expression by a tag. No token list
of a record is a proper prefix of another one (`PrefixFree`), so the tokens determine the record, and the record is
encoded by the self-delimiting bit encoding of its tokens (`recordBits`). The number of tokens is at most
`8 w + 16` for the width `w` of the record (`Record.width`: the lengths of its lists, the nodes of its trees, of its
program and of its expressions, and the strings and trees stored in the nodes of the expressions), and the number
of bits is at most `2 (t (b + 1) + 1)` for `t` tokens of at most `b` bits each.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner

/-! ## Token codes -/

/-- A token code in which no image is a proper prefix of another one. -/
def PrefixFree {α : Type} (f : α → List ℕ) : Prop :=
  ∀ (a b : α) (x y : List ℕ), f a ++ x = f b ++ y → a = b ∧ x = y

theorem PrefixFree.injective {α : Type} {f : α → List ℕ} (h : PrefixFree f) : Function.Injective f :=
  fun a b e => (h a b [] [] (by simpa using e)).1

/-- One number. -/
def natCode (n : ℕ) : List ℕ := [n]

/-- One Boolean. -/
def boolCode (b : Bool) : List ℕ := [b.toNat]

/-- A pair: the two codes one after the other. -/
def pairCode {α β : Type} (f : α → List ℕ) (g : β → List ℕ) (p : α × β) : List ℕ := f p.1 ++ g p.2

/-- A list: its length, then the codes of its members. -/
def listCode {α : Type} (f : α → List ℕ) (l : List α) : List ℕ := l.length :: l.flatMap f

/-- An optional value: a tag, then the code of the value. -/
def optCode {α : Type} (f : α → List ℕ) : Option α → List ℕ
  | none => [0]
  | some a => 1 :: f a

theorem natCode_prefixFree : PrefixFree natCode := by
  intro a b x y h; simpa [natCode] using h

theorem boolCode_prefixFree : PrefixFree boolCode := by
  intro a b x y h
  simp only [boolCode, List.cons_append, List.nil_append, List.cons.injEq] at h
  refine ⟨?_, h.2⟩
  cases a <;> cases b <;> simp_all

theorem pairCode_prefixFree {α β : Type} {f : α → List ℕ} {g : β → List ℕ} (hf : PrefixFree f)
    (hg : PrefixFree g) : PrefixFree (pairCode f g) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ x y h
  simp only [pairCode, List.append_assoc] at h
  obtain ⟨rfl, h2⟩ := hf _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := hg _ _ _ _ h2
  exact ⟨rfl, rfl⟩

private theorem flatMap_prefixFree {α : Type} {f : α → List ℕ} (hf : PrefixFree f) :
    ∀ (l l' : List α) (x y : List ℕ), l.length = l'.length → l.flatMap f ++ x = l'.flatMap f ++ y →
      l = l' ∧ x = y
  | [], [], _, _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: l, b :: l', x, y, hl, h => by
      simp only [List.flatMap_cons, List.append_assoc] at h
      obtain ⟨rfl, h2⟩ := hf _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := flatMap_prefixFree hf l l' x y (by simpa using hl) h2
      exact ⟨rfl, rfl⟩

theorem listCode_prefixFree {α : Type} {f : α → List ℕ} (hf : PrefixFree f) : PrefixFree (listCode f) := by
  intro l l' x y h
  simp only [listCode, List.cons_append, List.cons.injEq] at h
  exact flatMap_prefixFree hf l l' x y h.1 h.2

theorem optCode_prefixFree {α : Type} {f : α → List ℕ} (hf : PrefixFree f) : PrefixFree (optCode f) := by
  rintro (_ | a) (_ | b) x y h <;> simp only [optCode, List.cons_append, List.nil_append, List.cons.injEq] at h
  · exact ⟨rfl, h.2⟩
  · exact absurd h.1 (by omega)
  · exact absurd h.1 (by omega)
  · obtain ⟨rfl, rfl⟩ := hf _ _ _ _ h.2
    exact ⟨rfl, rfl⟩

/-- A code through a map with a left inverse. -/
theorem PrefixFree.comp {α β : Type} {f : β → List ℕ} (hf : PrefixFree f) (φ : α → β) (g : β → Option α)
    (hg : ∀ a, g (φ a) = some a) : PrefixFree (f ∘ φ) := by
  intro a b x y h
  obtain ⟨he, rfl⟩ := hf _ _ _ _ h
  refine ⟨?_, rfl⟩
  have := hg a; rw [he, hg b] at this; exact (Option.some.inj this).symm

@[simp] theorem natCode_length (n : ℕ) : (natCode n).length = 1 := rfl
@[simp] theorem boolCode_length (b : Bool) : (boolCode b).length = 1 := rfl
@[simp] theorem pairCode_length {α β : Type} (f : α → List ℕ) (g : β → List ℕ) (p : α × β) :
    (pairCode f g p).length = (f p.1).length + (g p.2).length := by simp [pairCode]

theorem listCode_length_le {α : Type} (f : α → List ℕ) (l : List α) (c : ℕ) (w : α → ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ c + w a) : (listCode f l).length ≤ 1 + c * l.length + (l.map w).sum := by
  simp only [listCode, List.length_cons]
  induction l with
  | nil => simp
  | cons a l ih =>
      have h1 := hf a (by simp)
      have h2 := ih fun b hb => hf b (by simp [hb])
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.map_cons, List.sum_cons] at h2 ⊢
      nlinarith

theorem optCode_length_le {α : Type} (f : α → List ℕ) (o : Option α) (c : ℕ)
    (hf : ∀ a ∈ o, (f a).length ≤ c) : (optCode f o).length ≤ 1 + c := by
  cases o with
  | none => simp [optCode]
  | some a => have := hf a rfl; simp [optCode]; omega

/-! ## Trees -/

mutual
/-- **The tokens of a tree**, in preorder: `0, k` and the `k` subtrees for an equality tensor with `k` further legs;
`1`, the key, the node and the orientation, then the subtree, for a crossing; `2` and the four numbers of a readout
leaf; `3` and the name of a corner leaf. -/
def RTree.code : RTree → List ℕ
  | .equality cs => 0 :: cs.length :: cs.code
  | .crossing key node inv c => 1 :: key :: node :: inv.toNat :: c.code
  | .readout key k node d => [2, key, k, node, d]
  | .corner c => [3, c]

/-- The tokens of a forest: those of its trees one after the other. -/
def RForest.code : RForest → List ℕ
  | .nil => []
  | .cons t rest => t.code ++ rest.code
end

mutual
theorem RTree.code_prefixFree : ∀ (t u : RTree) (x y : List ℕ), t.code ++ x = u.code ++ y → t = u ∧ x = y
  | .equality cs, .equality ds, x, y, h => by
      simp only [RTree.code, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, hl, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := RForest.code_prefixFree cs ds hl x y h2
      exact ⟨rfl, rfl⟩
  | .crossing k n i c, .crossing k' n' i' c', x, y, h => by
      simp only [RTree.code, List.cons_append, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl, hi, h2⟩ := h
      obtain ⟨rfl, rfl⟩ := RTree.code_prefixFree c c' x y h2
      have : i = i' := by cases i <;> cases i' <;> simp_all
      subst this
      exact ⟨rfl, rfl⟩
  | .readout .., .readout .., x, y, h => by
      simp only [RTree.code, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | .corner _, .corner _, x, y, h => by
      simp only [RTree.code, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
  | .equality _, .crossing .., _, _, h => by simp [RTree.code] at h
  | .equality _, .readout .., _, _, h => by simp [RTree.code] at h
  | .equality _, .corner _, _, _, h => by simp [RTree.code] at h
  | .crossing .., .equality _, _, _, h => by simp [RTree.code] at h
  | .crossing .., .readout .., _, _, h => by simp [RTree.code] at h
  | .crossing .., .corner _, _, _, h => by simp [RTree.code] at h
  | .readout .., .equality _, _, _, h => by simp [RTree.code] at h
  | .readout .., .crossing .., _, _, h => by simp [RTree.code] at h
  | .readout .., .corner _, _, _, h => by simp [RTree.code] at h
  | .corner _, .equality _, _, _, h => by simp [RTree.code] at h
  | .corner _, .crossing .., _, _, h => by simp [RTree.code] at h
  | .corner _, .readout .., _, _, h => by simp [RTree.code] at h

theorem RForest.code_prefixFree : ∀ (cs ds : RForest), cs.length = ds.length → ∀ (x y : List ℕ),
    cs.code ++ x = ds.code ++ y → cs = ds ∧ x = y
  | .nil, .nil, _, x, y, h => ⟨rfl, by simpa [RForest.code] using h⟩
  | .nil, .cons .., hl, _, _, _ => by simp [RForest.length] at hl
  | .cons .., .nil, hl, _, _, _ => by simp [RForest.length] at hl
  | .cons t r, .cons u s, hl, x, y, h => by
      simp only [RForest.code, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := RTree.code_prefixFree t u _ _ h
      obtain ⟨rfl, rfl⟩ := RForest.code_prefixFree r s (by simpa [RForest.length] using hl) x y h'
      exact ⟨rfl, rfl⟩
end

theorem rtree_prefixFree : PrefixFree RTree.code := RTree.code_prefixFree

mutual
theorem RTree.code_length_le : ∀ t : RTree, t.code.length ≤ 5 * t.nodes
  | .equality cs => by
      have := RForest.code_length_le cs
      simp only [RTree.code, RTree.nodes, List.length_cons]; omega
  | .crossing _ _ _ c => by
      have := RTree.code_length_le c
      simp only [RTree.code, RTree.nodes, List.length_cons]; omega
  | .readout .. => by simp [RTree.code, RTree.nodes]
  | .corner _ => by simp [RTree.code, RTree.nodes]

theorem RForest.code_length_le : ∀ cs : RForest, cs.code.length ≤ 5 * cs.nodes
  | .nil => by simp [RForest.code, RForest.nodes]
  | .cons t rest => by
      have h1 := RTree.code_length_le t
      have h2 := RForest.code_length_le rest
      simp only [RForest.code, RForest.nodes, List.length_append]; omega
end

/-! ## Nodes of the program and of the expressions; items, forms and the dart code -/

/-- The fields of a node of the program: a tag and two numbers. -/
def wordNodeFields : WordNode ℕ ℕ → ℕ × ℕ × ℕ
  | .empty => (0, 0, 0)
  | .letter a o => (1, a, o.toNat)
  | .cat x y => (2, x, y)
  | .dual x => (3, x, 0)

/-- The node of the program with given fields. -/
def wordNodeOfFields : ℕ × ℕ × ℕ → Option (WordNode ℕ ℕ)
  | (0, _, _) => some .empty
  | (1, a, o) => some (.letter a (o == 1))
  | (2, x, y) => some (.cat x y)
  | (3, x, _) => some (.dual x)
  | _ => none

/-- The tokens of a node of the program. -/
def wordNodeCode : WordNode ℕ ℕ → List ℕ := pairCode natCode (pairCode natCode natCode) ∘ wordNodeFields

theorem wordNode_prefixFree : PrefixFree wordNodeCode :=
  (pairCode_prefixFree natCode_prefixFree (pairCode_prefixFree natCode_prefixFree natCode_prefixFree)).comp
    _ wordNodeOfFields (by rintro (_ | ⟨_, _ | _⟩ | _ | _) <;> rfl)

theorem wordNodeCode_length (w : WordNode ℕ ℕ) : (wordNodeCode w).length = 3 := by
  simp [wordNodeCode]

/-- The fields of a node of an expression: a tag, its numbers, two lists of nodes of the program and a tree. -/
abbrev ENodeFields := ℕ × List ℕ × List ℕ × List ℕ × Option RTree

/-- The fields of a node of an expression. -/
def ENode.fields : ENode → ENodeFields
  | .fixed t s g => (0, [t], s, g, none)
  | .cup p => (1, [p], [], [], none)
  | .juxt a b => (2, [a, b], [], [], none)
  | .placeCup p a i => (3, [p, a, i], [], [], none)
  | .rotate a k => (4, [a, k], [], [], none)
  | .close a i p => (5, [a, i, p], [], [], none)
  | .apply m a => (6, [m, a], [], [], none)
  | .scalar c a => (7, [c, a], [], [], none)
  | .fixedMap t s g => (8, [t], s, g, none)
  | .transport p w inv => (9, [p, w, inv.toNat], [], [], none)
  | .detached t w => (10, [w], [], [], some t)
  | .mtensor a b => (11, [a, b], [], [], none)
  | .mcomp a b => (12, [a, b], [], [], none)
  | .bend a k => (13, [a, k], [], [], none)
  | .ident p => (14, [p], [], [], none)
  | .rotMap tR tL j k => (15, [tR, tL, j, k], [], [], none)

/-- The node of an expression with given fields. -/
def ENode.ofFields : ENodeFields → Option ENode
  | (0, [t], s, g, none) => some (.fixed t s g)
  | (1, [p], _, _, _) => some (.cup p)
  | (2, [a, b], _, _, _) => some (.juxt a b)
  | (3, [p, a, i], _, _, _) => some (.placeCup p a i)
  | (4, [a, k], _, _, _) => some (.rotate a k)
  | (5, [a, i, p], _, _, _) => some (.close a i p)
  | (6, [m, a], _, _, _) => some (.apply m a)
  | (7, [c, a], _, _, _) => some (.scalar c a)
  | (8, [t], s, g, _) => some (.fixedMap t s g)
  | (9, [p, w, i], _, _, _) => some (.transport p w (i == 1))
  | (10, [w], _, _, some t) => some (.detached t w)
  | (11, [a, b], _, _, _) => some (.mtensor a b)
  | (12, [a, b], _, _, _) => some (.mcomp a b)
  | (13, [a, k], _, _, _) => some (.bend a k)
  | (14, [p], _, _, _) => some (.ident p)
  | (15, [tR, tL, j, k], _, _, _) => some (.rotMap tR tL j k)
  | _ => none

/-- The code of the fields of a node of an expression. -/
def enodeFieldsCode : ENodeFields → List ℕ :=
  pairCode natCode (pairCode (listCode natCode) (pairCode (listCode natCode)
    (pairCode (listCode natCode) (optCode RTree.code))))

/-- **The tokens of a node of an expression.** -/
def ENode.code : ENode → List ℕ := enodeFieldsCode ∘ ENode.fields

theorem enode_prefixFree : PrefixFree ENode.code := by
  refine PrefixFree.comp ?_ ENode.fields ENode.ofFields ?_
  · exact pairCode_prefixFree natCode_prefixFree (pairCode_prefixFree (listCode_prefixFree natCode_prefixFree)
      (pairCode_prefixFree (listCode_prefixFree natCode_prefixFree)
        (pairCode_prefixFree (listCode_prefixFree natCode_prefixFree) (optCode_prefixFree rtree_prefixFree))))
  · intro e
    cases e with
    | transport p w inv => cases inv <;> rfl
    | _ => rfl

/-- **The width of a node of an expression**: the nodes of the program that a fixed tensor or map names, and the
nodes of the tree of a detached tree. -/
def ENode.width : ENode → ℕ
  | .fixed _ s g => s.length + g.length
  | .fixedMap _ s g => s.length + g.length
  | .detached t _ => t.nodes
  | .rotMap _ _ _ _ => 1
  | _ => 0

theorem ENode.code_length_le (e : ENode) : e.code.length ≤ 8 + 5 * e.width := by
  have hl : ∀ l : List ℕ, (listCode natCode l).length = 1 + l.length := by
    intro l; simp [listCode, List.length_flatMap, natCode]; omega
  cases e <;>
    simp only [ENode.code, ENode.fields, enodeFieldsCode, ENode.width, Function.comp_apply, pairCode_length,
      natCode_length, hl, optCode, List.length_cons, List.length_nil] <;> try omega
  rename_i t _
  have := RTree.code_length_le t
  omega

/-- The fields of an item. -/
def RItem.code (i : RItem) : List ℕ := pairCode natCode (pairCode (optCode boolCode) natCode) (i.key, i.side, i.node)

theorem ritem_prefixFree : PrefixFree RItem.code :=
  (pairCode_prefixFree natCode_prefixFree (pairCode_prefixFree (optCode_prefixFree boolCode_prefixFree)
    natCode_prefixFree)).comp (fun i : RItem => (i.key, i.side, i.node)) (fun p => some ⟨p.1, p.2.1, p.2.2⟩)
    (fun _ => rfl)

theorem RItem.code_length_le (i : RItem) : i.code.length ≤ 4 := by
  rcases i with ⟨_, _ | _, _⟩ <;> simp [RItem.code, optCode]

/-- The tokens of a base-vector form. -/
def BVForm.code (b : BVForm) : List ℕ :=
  pairCode natCode (pairCode (optCode natCode) (pairCode (optCode natCode) natCode)) (b.node, b.right, b.left, b.map)

theorem bvform_prefixFree : PrefixFree BVForm.code :=
  (pairCode_prefixFree natCode_prefixFree (pairCode_prefixFree (optCode_prefixFree natCode_prefixFree)
    (pairCode_prefixFree (optCode_prefixFree natCode_prefixFree) natCode_prefixFree))).comp
    (fun b : BVForm => (b.node, b.right, b.left, b.map)) (fun p => some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩)
    (fun _ => rfl)

theorem BVForm.code_length_le (b : BVForm) : b.code.length ≤ 6 := by
  rcases b with ⟨_, _ | _, _ | _, _⟩ <;> simp [BVForm.code, optCode]

/-- The tokens of a dart code. -/
def DartCode.code (d : DartCode) : List ℕ :=
  pairCode natCode (pairCode (listCode natCode) (pairCode (listCode natCode)
    (pairCode (listCode boolCode) (pairCode (listCode boolCode) (listCode natCode)))))
    (d.count, d.left, d.right, d.shore, d.shaded, d.cornerNames)

theorem dartcode_prefixFree : PrefixFree DartCode.code :=
  (pairCode_prefixFree natCode_prefixFree (pairCode_prefixFree (listCode_prefixFree natCode_prefixFree)
    (pairCode_prefixFree (listCode_prefixFree natCode_prefixFree)
      (pairCode_prefixFree (listCode_prefixFree boolCode_prefixFree)
        (pairCode_prefixFree (listCode_prefixFree boolCode_prefixFree) (listCode_prefixFree natCode_prefixFree)))))).comp
    (fun d : DartCode => (d.count, d.left, d.right, d.shore, d.shaded, d.cornerNames))
    (fun p => some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩) (fun _ => rfl)

/-- The length of a dart code: its five lists. -/
def DartCode.width (d : DartCode) : ℕ :=
  d.left.length + d.right.length + d.shore.length + d.shaded.length + d.cornerNames.length

theorem DartCode.code_length (d : DartCode) : d.code.length = 6 + d.width := by
  simp [DartCode.code, DartCode.width, listCode, List.length_flatMap, natCode, boolCode]; omega

/-! ## The record -/

/-- The fields of a record. -/
abbrev RecordFields :=
  DartCode × List (ℕ × RTree) × List (ℕ × List (Bool × RTree)) × List (List ℕ × List (List RItem) × ℕ) × WordProgram ×
    List ENode × List BVForm × ℕ

/-- The code of the fields of a record. -/
def recordFieldsCode : RecordFields → List ℕ :=
  pairCode DartCode.code (pairCode (listCode (pairCode natCode RTree.code))
    (pairCode (listCode (pairCode natCode (listCode (pairCode boolCode RTree.code))))
      (pairCode (listCode (pairCode (listCode natCode) (pairCode (listCode (listCode RItem.code)) natCode)))
        (pairCode (listCode wordNodeCode) (pairCode (listCode ENode.code) (pairCode (listCode BVForm.code)
          natCode))))))

/-- The fields of a record. -/
def Record.fields (r : Record) : RecordFields :=
  (r.graph, r.vertexTrees, r.stretches, r.faces, r.program, r.exprs, r.forms, r.q)

/-- **The tokens of a record.** -/
def Record.tokens (r : Record) : List ℕ := recordFieldsCode r.fields

theorem record_prefixFree : PrefixFree Record.tokens := by
  refine PrefixFree.comp (f := recordFieldsCode) ?_ Record.fields
    (fun p => some ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1, p.2.2.2.2.2.2.2⟩)
    (fun _ => rfl)
  have n := natCode_prefixFree
  have t := rtree_prefixFree
  exact pairCode_prefixFree dartcode_prefixFree (pairCode_prefixFree (listCode_prefixFree (pairCode_prefixFree n t))
    (pairCode_prefixFree (listCode_prefixFree (pairCode_prefixFree n
      (listCode_prefixFree (pairCode_prefixFree boolCode_prefixFree t))))
      (pairCode_prefixFree (listCode_prefixFree (pairCode_prefixFree (listCode_prefixFree n)
        (pairCode_prefixFree (listCode_prefixFree (listCode_prefixFree ritem_prefixFree)) n)))
        (pairCode_prefixFree (listCode_prefixFree wordNode_prefixFree)
          (pairCode_prefixFree (listCode_prefixFree enode_prefixFree)
            (pairCode_prefixFree (listCode_prefixFree bvform_prefixFree) n))))))

/-- The tokens determine the record. -/
theorem Record.tokens_injective : Function.Injective Record.tokens := record_prefixFree.injective

/-- **The bit encoding of a record**: the self-delimiting bit encoding of its tokens. -/
def recordBits : BitEncoding Record where
  encode r := (listBitEncoding natBitEncoding).encode r.tokens
  decode bits := by
    classical
    exact ((listBitEncoding natBitEncoding).decode bits).bind fun l =>
      if h : ∃ r : Record, r.tokens = l then some h.choose else none
  decode_encode r := by
    classical
    simp only [Computability.Encoding.decode_encode, Option.bind_some]
    split_ifs with h
    · exact congrArg some (Record.tokens_injective h.choose_spec)
    · exact absurd ⟨r, rfl⟩ h

theorem recordBits_size (r : Record) : recordBits.size r = (listBitEncoding natBitEncoding).size r.tokens := rfl

/-- **The bits of a record**: at most `2 (t (b + 1) + 1)` for `t` tokens, each at most `N`, of `b` bits. -/
theorem recordBits_size_le (r : Record) {N : ℕ} (hN : ∀ x ∈ r.tokens, x ≤ N) :
    recordBits.size r ≤ 2 * (r.tokens.length * (Nat.size N + 1) + 1) := by
  rw [recordBits_size]
  refine listBitEncoding_size_le _ _ _ fun x hx => ?_
  rw [natBitEncoding_size_eq_natSize]
  exact Nat.size_le_size (hN x hx)

namespace Record

variable (r : Record)

/-- The hanging trees of the stretches. -/
def hangingTrees : ℕ := (r.stretches.map fun s => s.2.length).sum

/-- The darts listed with the readings of the faces. -/
def faceDarts : ℕ := (r.faces.map fun f => f.1.length).sum

/-- The entries (one per dart) of the readings of the faces. -/
def faceEntries : ℕ := (r.faces.map fun f => f.2.1.length).sum

/-- The widths of the nodes of the expressions. -/
def exprWidth : ℕ := (r.exprs.map ENode.width).sum

/-- **The width of a record**: the lists of its dart code, its trees, stretches and hanging trees, the nodes of the
trees, its faces with their darts and items, the nodes of the program and of the expressions with their widths,
and its base-vector forms. -/
def width : ℕ :=
  r.graph.width + r.vertexTrees.length + r.treeNodes + r.stretches.length + r.hangingTrees + r.faces.length +
    r.faceDarts + r.faceEntries + r.items + r.programNodes + r.exprNodes + r.exprWidth + r.forms.length

private theorem sum_map_le_mul {α : Type} (l : List α) (f g : α → ℕ) (k : ℕ) (h : ∀ a ∈ l, f a ≤ k * g a) :
    (l.map f).sum ≤ k * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have := h a (by simp)
      have := ih fun b hb => h b (by simp [hb])
      simp only [List.map_cons, List.sum_cons]; nlinarith

private theorem sum_map_add' {α : Type} (l : List α) (f g : α → ℕ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; omega

/-- **The number of tokens of a record** is at most `8 w + 16` for its width `w`. -/
theorem tokens_length_le : r.tokens.length ≤ 8 * r.width + 16 := by
  -- the five parts of the record
  have hg := r.graph.code_length
  have hv : (listCode (pairCode natCode RTree.code) r.vertexTrees).length ≤
      1 + 1 * r.vertexTrees.length + (r.vertexTrees.map fun v => 5 * v.2.nodes).sum :=
    listCode_length_le _ _ 1 _ fun v _ => by
      have := RTree.code_length_le v.2; simp only [pairCode_length, natCode_length]; omega
  have hv' : (r.vertexTrees.map fun v => 5 * v.2.nodes).sum ≤ 5 * (r.vertexTrees.map fun v => v.2.nodes).sum :=
    sum_map_le_mul _ _ _ 5 fun _ _ => le_refl _
  have hs : (listCode (pairCode natCode (listCode (pairCode boolCode RTree.code))) r.stretches).length ≤
      1 + 2 * r.stretches.length +
        (r.stretches.map fun s => s.2.length + 5 * (s.2.map fun t => t.2.nodes).sum).sum :=
    listCode_length_le _ _ 2 _ fun s _ => by
      have h := listCode_length_le (pairCode boolCode RTree.code) s.2 1 (fun t => 5 * t.2.nodes) fun t _ => by
        have := RTree.code_length_le t.2; simp only [pairCode_length, boolCode_length]; omega
      have h' := sum_map_le_mul s.2 (fun t => 5 * t.2.nodes) (fun t => t.2.nodes) 5 fun _ _ => le_refl _
      simp only [pairCode_length, natCode_length]; omega
  have hs' := sum_map_add' r.stretches (fun s => s.2.length) (fun s => 5 * (s.2.map fun t => t.2.nodes).sum)
  have hs'' := sum_map_le_mul r.stretches (fun s => 5 * (s.2.map fun t => t.2.nodes).sum)
    (fun s => (s.2.map fun t => t.2.nodes).sum) 5 fun _ _ => le_refl _
  have hf : (listCode (pairCode (listCode natCode) (pairCode (listCode (listCode RItem.code)) natCode))
      r.faces).length ≤
      1 + 4 * r.faces.length + (r.faces.map fun f => f.1.length + (f.2.1.length + 4 * f.2.1.flatten.length)).sum :=
    listCode_length_le _ _ 4 _ fun f _ => by
      have h1 : (listCode natCode f.1).length = 1 + f.1.length := by
        simp [listCode, List.length_flatMap, natCode]; omega
      have h2 := listCode_length_le (listCode RItem.code) f.2.1 1 (fun its => 4 * its.length) fun its _ => by
        have h3 := listCode_length_le RItem.code its 4 (fun _ => 0) fun i _ => by
          have := i.code_length_le; omega
        simp only [List.map_const', List.sum_replicate, smul_zero, add_zero] at h3
        omega
      have h4 : (f.2.1.map fun its => 4 * its.length).sum = 4 * f.2.1.flatten.length := by
        rw [List.length_flatten, ← List.sum_map_mul_left]
      simp only [pairCode_length, natCode_length]; omega
  have hf' := sum_map_add' r.faces (fun f => f.1.length) (fun f => f.2.1.length + 4 * f.2.1.flatten.length)
  have hf₂ := sum_map_add' r.faces (fun f => f.2.1.length) (fun f => 4 * f.2.1.flatten.length)
  have hf'' := sum_map_le_mul r.faces (fun f => 4 * f.2.1.flatten.length) (fun f => f.2.1.flatten.length) 4
    fun _ _ => le_refl _
  have hp := listCode_length_le wordNodeCode r.program 3 (fun _ => 0) fun w _ => by
    rw [wordNodeCode_length]
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero] at hp
  have he := listCode_length_le ENode.code r.exprs 8 (fun e => 5 * e.width) fun e _ => e.code_length_le
  have he' := sum_map_le_mul r.exprs (fun e => 5 * e.width) ENode.width 5 fun _ _ => le_refl _
  have hb := listCode_length_le BVForm.code r.forms 6 (fun _ => 0) fun b _ => by
    have := b.code_length_le; omega
  simp only [List.map_const', List.sum_replicate, smul_zero, add_zero] at hb
  simp only [tokens, fields, recordFieldsCode, pairCode_length, natCode_length]
  simp only [width, treeNodes, hangingTrees, faceDarts, faceEntries, items, programNodes, exprNodes, exprWidth]
  omega

end Record

end SymPlGH.Paper.Section14Record
