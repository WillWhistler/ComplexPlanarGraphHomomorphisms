module

public import SymPlGH.Paper.Section14RecordPlusEvalIsland
public import SymPlGH.Even.Direct.IslandWords
public import SymPlGH.Paper.Section14RecordProgramBits

/-!
# The words of the ports of the island core of a detached tree (Section 14.10)

The trees of the strands of the detached trees keep their strings by reference (`GPTree`): a strip carries the port of
a node of the program, a listed readout its number; read on the words they are trees of the strand (`GPTree.toG`).
The island core of a detached tree (`islandCore`) reads, besides the words of the expansion, the words of its own ports:
the root `[Aᵛ, A]`, the enlarged leg `[Aᵛ, Aᵛ, A]` and two enlarged legs, and at every strip at the port `y` the words of
`y`, of its dual and `Y [Aᵛ, Aᵛ, A] Yᵛ`, at every listed readout on `Z` the words `Z` and `[Aᵛ] Z [A]`, in the order of
the enlarged recursion (`islandLists`, `islandPortLists`). They are written after the words of a program by `crossNodesSeq`, each
read on the ports of its letters (`leafP`), at the addresses `islandAddr` (`islandPortsAt`); the written words are
those of the port lists (`word_islandAddr`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable (leafP : Letter → ℕ × Bool) (A : Letter)

/-- The port list of a word, letter by letter. -/
def wordPorts (w : Word) : List (ℕ × Bool) := w.map leafP

/-- The port list of the enlarged leg `[Aᵛ, Aᵛ, A]`. -/
def legPorts : List (ℕ × Bool) := [leafP (A.1, !A.2), leafP (A.1, !A.2), leafP A]

/-! ## Trees of the strand with their strings by reference -/

/-- **A tree of the strand with its strings by reference**: the empty product, the product of two trees, the
crossing of the leg by the string of a node of the program read at a port, and a listed readout by its number. -/
inductive GPTree
  | unit
  | prod (a b : GPTree)
  | strip (y : ℕ × Bool) (c : GPTree)
  | dec (k : ℕ)

namespace GPTree

/-- The nodes of a tree in preorder: the tag (`0` the empty product, `1` a product, `2` a strip, `3` a listed readout)
and the port of a strip or the number of a listed readout. -/
def items : GPTree → List (ℕ × (ℕ × Bool))
  | .unit => [(0, (0, false))]
  | .prod a b => (1, (0, false)) :: (a.items ++ b.items)
  | .strip y c => (2, y) :: c.items
  | .dec k => [(3, (k, false))]

theorem items_prefix : ∀ (a b : GPTree) (l l' : List (ℕ × (ℕ × Bool))), a.items ++ l = b.items ++ l' →
    a = b ∧ l = l'
  | .unit, b, l, l', h => by
      cases b <;> simp [items] at h ⊢ <;> exact h
  | .prod a₁ a₂, b, l, l', h => by
      cases b with
      | prod b₁ b₂ =>
          simp only [items, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
          obtain ⟨rfl, h⟩ := items_prefix a₁ b₁ _ _ h
          obtain ⟨rfl, rfl⟩ := items_prefix a₂ b₂ _ _ (List.append_cancel_left h)
          exact ⟨rfl, rfl⟩
      | _ => simp [items] at h
  | .strip y c, b, l, l', h => by
      cases b with
      | strip y' c' =>
          simp only [items, List.cons_append, List.cons.injEq, Prod.mk.injEq, true_and] at h
          obtain ⟨rfl, h⟩ := h
          obtain ⟨rfl, rfl⟩ := items_prefix c c' _ _ h
          exact ⟨rfl, rfl⟩
      | _ => simp [items] at h
  | .dec k, b, l, l', h => by
      cases b with
      | dec k' =>
          simp only [items, List.cons_append, List.nil_append, List.cons.injEq, Prod.mk.injEq, true_and,
            and_true] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl⟩
      | _ => simp [items] at h

theorem items_injective : Function.Injective items := fun a b h =>
  (items_prefix a b [] [] (by simpa using h)).1

/-- **The tree read on its strings**: the string of the node of a strip at its port, the label and the string of a
listed readout. -/
def toG (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word) : GPTree → GTree
  | .unit => .unit
  | .prod a b => .prod (a.toG word lab Zw) (b.toG word lab Zw)
  | .strip y c => .strip (SymPlGH.Record.Direct.portWord word y) (c.toG word lab Zw)
  | .dec k => .dec (lab k) (Zw k)

/-- The number of written words of a tree: three at a strip, two at a listed readout. -/
def islandWords : GPTree → ℕ
  | .unit => 0
  | .prod a b => a.islandWords + b.islandWords
  | .strip _ c => 3 + c.islandWords
  | .dec _ => 2

theorem islandWords_toG (word : ℕ → Word) (lab : ℕ → ℕ) (Zw : ℕ → Word) :
    ∀ g : GPTree, (g.toG word lab Zw).islandWords = g.islandWords
  | .unit => rfl
  | .prod a b => by simp [toG, GTree.islandWords, islandWords, islandWords_toG word lab Zw a,
      islandWords_toG word lab Zw b]
  | .strip _ c => by simp [toG, GTree.islandWords, islandWords, islandWords_toG word lab Zw c]
  | .dec _ => rfl

/-- The ports of the strips of a tree. -/
def ports : GPTree → List (ℕ × Bool)
  | .unit => []
  | .prod a b => a.ports ++ b.ports
  | .strip y c => y :: c.ports
  | .dec _ => []

/-- The numbers of the listed readouts of a tree. -/
def decs : GPTree → List ℕ
  | .unit => []
  | .prod a b => a.decs ++ b.decs
  | .strip _ c => c.decs
  | .dec k => [k]

end GPTree

/-- **The encoding of a tree with its strings by reference**: its nodes in preorder. -/
def gptreeBits : BitEncoding GPTree :=
  injBits (listBitEncoding (prodBitEncoding NB (prodBitEncoding NB BB))) GPTree.items GPTree.items_injective

/-! ## The port lists of an island core -/

variable (Zw : ℕ → Word)

/-- **The port lists of the words of the enlarged recursion of a tree**: at a strip at the port `y` the words of `y`,
of its dual and `Y [Aᵛ, Aᵛ, A] Yᵛ`, then those of its child; at a listed readout on `Z` the words `Z` and
`[Aᵛ] Z [A]`. -/
def islandLists : GPTree → List (List (ℕ × Bool))
  | .unit => []
  | .prod a b => islandLists a ++ islandLists b
  | .strip y c => [[y], [(y.1, !y.2)], [y] ++ (legPorts leafP A ++ [(y.1, !y.2)])] ++ islandLists c
  | .dec k => [wordPorts leafP (Zw k), [leafP (A.1, !A.2)] ++ (wordPorts leafP (Zw k) ++ [leafP A])]

theorem length_islandLists : ∀ g : GPTree, (islandLists leafP A Zw g).length = g.islandWords
  | .unit => rfl
  | .prod a b => by simp [islandLists, GPTree.islandWords, length_islandLists a, length_islandLists b]
  | .strip _ c => by simp [islandLists, GPTree.islandWords, length_islandLists c]; omega
  | .dec _ => rfl

/-- **The port lists of an island core**: the root `[Aᵛ, A]`, the enlarged leg and two enlarged legs, then the words of
the enlarged recursion. -/
def islandPortLists (g : GPTree) : List (List (ℕ × Bool)) :=
  [[leafP (A.1, !A.2), leafP A], legPorts leafP A, legPorts leafP A ++ legPorts leafP A] ++ islandLists leafP A Zw g

/-- The address of the word `k` of the port lists of an island core written after a program of length `n`. -/
def islandAddr (n : ℕ) (g : GPTree) (k : ℕ) : ℕ := crossSeqAddress id n (islandPortLists leafP A Zw g) k

variable {n : ℕ} {S : CouponSignature n}

/-- **The ports of the island core of a tree** written after a program of length `m`: the ports of the dual strand
and of the strand, the empty word, the written root and enlarged legs, the written words of the recursion, the labels
and the decoders. -/
def islandPortsAt (m : ℕ) (g : GPTree) (empty : ℕ × Bool) (labCl labCu labDp labSl labDl : ℕ)
    (dec : ℕ → Option (Fin S.coupons)) : IslandPorts S where
  aV := leafP (A.1, !A.2)
  a := (leafP A).1
  empty := empty
  root := (islandAddr leafP A Zw m g 0, false)
  leg := (islandAddr leafP A Zw m g 1, false)
  leg2 := (islandAddr leafP A Zw m g 2, false)
  labCl := labCl
  labCu := labCu
  labDp := labDp
  labSl _ := labSl
  labDl _ := labDl
  wp k := (islandAddr leafP A Zw m g (3 + k), false)
  dec := dec

/-- **The written words of an island core are the words of its port lists**, when the ports of the letters
are ports of the program. -/
theorem word_islandAddr (ws : WordProgram) (g : GPTree)
    (good : ∀ ξ ∈ islandPortLists leafP A Zw g, ∀ e ∈ ξ.map Prod.fst, e < ws.length)
    (k : ℕ) (ξ : List (ℕ × Bool)) (hk : (islandPortLists leafP A Zw g)[k]? = some ξ) :
    (ws ++ crossNodesSeq id ws.length (islandPortLists leafP A Zw g)).word (islandAddr leafP A Zw ws.length g k) =
      crossWord ws.word ξ :=
  word_crossNodesSeq ws.word id (islandPortLists leafP A Zw g) ws (fun ξ hξ e he => ⟨good ξ hξ e he, rfl⟩) k ξ hk

/-- The concatenated word of the ports of the letters of a word is the word, when every letter port reads its
letter. -/
theorem crossWord_wordPorts (word : ℕ → Word) (hleaf : ∀ a, SymPlGH.Record.Direct.portWord word (leafP a) = [a]) :
    ∀ w : Word, crossWord word (wordPorts leafP w) = w
  | [] => rfl
  | a :: w => by
      have ih := crossWord_wordPorts word hleaf w
      simp only [wordPorts, crossWord, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [hleaf a, ih]
      rfl

end SymPlGH.Paper.Section14Record
