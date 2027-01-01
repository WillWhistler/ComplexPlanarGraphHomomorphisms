module

public import SymPlGH.Even.Direct.IslandTree
public import SymPlGH.Even.Direct.IslandWords
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.PassWell

/-!
# The words of the plain recipe of the owner of a pure closed root tree

See Section 14. A pure closed root tree in the drawing, a detached
COPY node of the strand of the shore `s` whose every leg carries a grafted decoder, has the region value of its island
state `ψ` read at its contour ports (`RootTree.region_state`). The plain recipe of its owner, `J ∘ (ω ⊗ 1)` (shore R)
or `J ∘ (1 ⊗ ω)` (shore L) with `J` the recipe of an island owner (`islandJ`) on the recipe of the island state
(`TreeAddrs.treeExpr`), reads the letter `[N]` of the current of the vacuum, its dual `[N^v]` and words concatenated
from ports of the tree, written after the word program (`islandProgram`); its words fit the recipe (`islandAddrs_fits`,
`treeAddrs_graftsFit`). The owner written by the retirement, the enlarged recipe on these words and on the words of
its enlarged ports, is in `TreeRetire`.

* `islandLists`, `islandProgram`, `islandAddrs`, `treeAddrs`: the words of the plain owner and their addresses.
* `RootTree.Good.count_inner`: the leg ribbons of a root tree are internal to it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-! ## The words of the owner of a root tree -/

/-- The entry of a concatenation of blocks at an offset in the block `j`. -/
theorem getElem?_flatMap_offset {α β : Type} (F : α → List β) :
    ∀ (xs : List α) (j : ℕ) (x : α), xs[j]? = some x → ∀ r, r < (F x).length →
      (xs.flatMap F)[((xs.take j).flatMap F).length + r]? = (F x)[r]?
  | [], _, _, h, _, _ => by simp at h
  | y :: ys, 0, x, h, r, hr => by
      simp only [List.getElem?_cons_zero,Option.some.injEq] at h
      subst h
      simp only [List.take_zero,List.flatMap_nil,List.length_nil,Nat.zero_add,List.flatMap_cons]
      exact List.getElem?_append_left hr
  | y :: ys, j + 1, x, h, r, hr => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons,List.flatMap_cons,List.length_append]
      rw [Nat.add_assoc,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact getElem?_flatMap_offset F ys j x h r hr

/-- The port lists of the four words of the strip `l` of a branch, the strand read on the leg ribbon `ℓ`: the strip
word `[A] Y' [A^v] Y'^v`, its rest `Y' [A^v] Y'^v` and its parts `Y'`, `Y'^v` (`Y'` the word of the strip as the
branch reads it, `TreeAddrs.stripPart`). -/
def stripLists (ℓ : ℕ) (l : StripLink) : List (List (ℕ × Bool)) :=
  [[(ℓ,false),(l.1,!l.2.2.2),(ℓ,true),(l.1,l.2.2.2)],[(l.1,!l.2.2.2),(ℓ,true),(l.1,l.2.2.2)],[(l.1,!l.2.2.2)],
    [(l.1,l.2.2.2)]]

/-- The port lists of the words of a branch: the words of its strips, then the decoder word `Z [A]` and the input
word `Z`. -/
def branchLists (ℓ : ℕ) (links : List StripLink) (input : ℕ) : List (List (ℕ × Bool)) :=
  links.flatMap (stripLists ℓ) ++ [[(input,false),(ℓ,false)],[(input,false)]]

/-- The port lists of the first ten words of the owner of a root tree: the empty word, the strand `[A]`, its dual,
the pair `[A^v, A]`, the contour word `W`, the strip word `[A] W [A^v] W^v`, the words `W [A]`, `[A^v, A] W` and
`[A^v, A] W [A^v]`, and the legs `[A^v]^n` of the COPY node. -/
def baseLists (ℓ : ℕ) (t : RootTree) : List (List (ℕ × Bool)) :=
  [[],[(ℓ,false)],[(ℓ,true)],[(ℓ,true),(ℓ,false)],t.ports,(ℓ,false) :: (t.ports ++ (ℓ,true) :: ReplayTable.negCross t.ports.reverse),
    t.ports ++ [(ℓ,false)],(ℓ,true) :: (ℓ,false) :: t.ports,(ℓ,true) :: (ℓ,false) :: (t.ports ++ [(ℓ,true)]),
    t.legs.map fun e => (e,true)]

/-- The port lists of all words of the owner of a root tree: the first ten, then the words of the branches. -/
def islandLists (ℓ : ℕ) (t : RootTree) : List (List (ℕ × Bool)) :=
  baseLists ℓ t ++ t.grafts.flatMap fun g => branchLists ℓ g.links g.input

/-- The position of the words of the branch `j` among the words of the branches. -/
def graftOffset (ℓ : ℕ) (gs : List GraftedDecoder) (j : ℕ) : ℕ :=
  ((gs.take j).flatMap fun g => branchLists ℓ g.links g.input).length

/-- There are four strip lists per link. -/
theorem length_flatMap_stripLists (ℓ : ℕ) :
    ∀ links : List StripLink, (links.flatMap (stripLists ℓ)).length = 4 * links.length
  | [] => rfl
  | l :: rest => by
      rw [List.flatMap_cons,List.length_append,length_flatMap_stripLists ℓ rest,List.length_cons]
      simp only [stripLists,List.length_cons,List.length_nil]
      omega

/-- The branch lists have four entries per link plus two. -/
theorem length_branchLists (ℓ input : ℕ) (links : List StripLink) :
    (branchLists ℓ links input).length = 4 * links.length + 2 := by
  rw [branchLists,List.length_append,length_flatMap_stripLists]
  rfl

/-- The branch list at a strip index is the strip list of the link. -/
theorem branchLists_strip (ℓ input : ℕ) (links : List StripLink) (k : ℕ) (l : StripLink) (hk : links[k]? = some l)
    (r : ℕ) (hr : r < 4) : (branchLists ℓ links input)[4 * k + r]? = (stripLists ℓ l)[r]? := by
  obtain ⟨hlen,-⟩ := List.getElem?_eq_some_iff.mp hk
  unfold branchLists
  rw [List.getElem?_append_left (by rw [length_flatMap_stripLists]; omega)]
  have off := getElem?_flatMap_offset (stripLists ℓ) links k l hk r
    (by simp only [stripLists,List.length_cons,List.length_nil]; omega)
  rwa [length_flatMap_stripLists,List.length_take,min_eq_left hlen.le] at off

/-- The last two branch lists are the decoder lists. -/
theorem branchLists_dec (ℓ input : ℕ) (links : List StripLink) :
    (branchLists ℓ links input)[4 * links.length]? = some [(input,false),(ℓ,false)] ∧
      (branchLists ℓ links input)[4 * links.length + 1]? = some [(input,false)] := by
  unfold branchLists
  constructor
  · rw [List.getElem?_append_right (by rw [length_flatMap_stripLists]),length_flatMap_stripLists,Nat.sub_self]
    rfl
  · rw [List.getElem?_append_right (by rw [length_flatMap_stripLists]; omega),length_flatMap_stripLists,
      Nat.add_sub_cancel_left]
    rfl

/-- The island list at a branch index is the branch list there. -/
theorem islandLists_branch (ℓ : ℕ) (t : RootTree) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g)
    (r : ℕ) (hr : r < 4 * g.links.length + 2) :
    (islandLists ℓ t)[10 + graftOffset ℓ t.grafts j + r]? = (branchLists ℓ g.links g.input)[r]? := by
  unfold islandLists graftOffset
  have hb : (baseLists ℓ t).length = 10 := rfl
  rw [Nat.add_assoc,List.getElem?_append_right (by rw [hb]; omega),hb,Nat.add_sub_cancel_left]
  exact getElem?_flatMap_offset (fun g => branchLists ℓ g.links g.input) t.grafts j g hj r
    (by rw [length_branchLists]; exact hr)

/-- **The words of the owner of a root tree** written after a program of length `n` whose ribbons are read at the
addresses `addr` (Section 14): the letter `[N]` of the current of the vacuum and its genuine dual
`[N^v]`, written as the
dual node of the letter, the concatenated words of `islandLists`, and the chart word `[N, A^v, A]`. -/
def islandProgram (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) : WordProgram :=
  [.letter N false,.dual n] ++ (crossNodesSeq addr (n + 2) (islandLists ℓ t) ++
    [.cat n (crossSeqAddress addr (n + 2) (islandLists ℓ t) 3)])

/-- The address of the word `i` of `islandLists` in the program. -/
def islandAt (addr : ℕ → ℕ) (n ℓ : ℕ) (t : RootTree) (i : ℕ) : ℕ :=
  crossSeqAddress addr (n + 2) (islandLists ℓ t) i

/-- The addresses of the recipe of the owner of a root tree. -/
def islandAddrs (addr : ℕ → ℕ) (n ℓ : ℕ) (t : RootTree) : IslandAddrs where
  input := n + 1
  letter := n
  chart := n + 2 + (crossNodesSeq addr (n + 2) (islandLists ℓ t)).length
  empty := islandAt addr n ℓ t 0
  strand := islandAt addr n ℓ t 1
  dualStrand := islandAt addr n ℓ t 2
  pair := islandAt addr n ℓ t 3
  port := islandAt addr n ℓ t 4
  strip := islandAt addr n ℓ t 5
  portStrand := islandAt addr n ℓ t 6
  pairPort := islandAt addr n ℓ t 7
  pairPortDual := islandAt addr n ℓ t 8

/-- The number of strips of the graft `j`. -/
def graftLength (gs : List GraftedDecoder) (j : ℕ) : ℕ := (gs[j]?.map fun g => g.links.length).getD 0

/-- The addresses of the recipe of the island state of a root tree. -/
def treeAddrs (addr : ℕ → ℕ) (n ℓ : ℕ) (t : RootTree) : TreeAddrs where
  strand := islandAt addr n ℓ t 1
  dualStrand := islandAt addr n ℓ t 2
  empty := islandAt addr n ℓ t 0
  legs := islandAt addr n ℓ t 9
  stripWord j k := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + (4 * k + 0))
  stripRest j k := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + (4 * k + 1))
  yFirst j k := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + (4 * k + 2))
  yLast j k := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + (4 * k + 3))
  decWord j := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + 4 * graftLength t.grafts j)
  input j := islandAt addr n ℓ t (10 + graftOffset ℓ t.grafts j + (4 * graftLength t.grafts j + 1))

/-- The concatenated word of the reversed dual ports is the dual word. -/
theorem crossWord_negCross_reverse (word : ℕ → Word) (ξ : List (ℕ × Bool)) :
    crossWord word (ReplayTable.negCross ξ.reverse) = WordNode.dualWord (crossWord word ξ) := by
  rw [dualWord_crossWord]
  simp only [crossWord,ReplayTable.negCross,List.flatMap_map]

/-- The two `Y` parts of a strip of a branch are the words read at the two ends of its first `Y` ribbon. -/
theorem portWord_stripPart (word : ℕ → Word) (l : StripLink) :
    portWord word (l.1,!l.2.2.2) = TreeAddrs.stripPart word l ∧
      portWord word (l.1,l.2.2.2) = WordNode.dualWord (TreeAddrs.stripPart word l) := by
  obtain ⟨y₁,y₂,nx,fr⟩ := l
  cases fr <;> simp [portWord,TreeAddrs.stripPart,dualWord_dualWord]

/-- The legs of the COPY node read dually: the dual strand on every leg. -/
theorem crossWord_dualLegs (word : ℕ → Word) (A : ℕ) :
    ∀ legs : List ℕ, (∀ e ∈ legs, word e = [(A,false)]) →
      crossWord word (legs.map fun e => (e,true)) = List.replicate legs.length (A,true)
  | [], _ => rfl
  | e :: legs, h => by
      have ih := crossWord_dualLegs word A legs fun e' he' => h e' (List.mem_cons_of_mem _ he')
      simp only [crossWord,List.map_cons,List.flatMap_cons] at ih ⊢
      rw [ih,List.length_cons,List.replicate_succ]
      simp [portWord,h e List.mem_cons_self,dualWord_singleton_letter]

/-- The contour word of the grafts of a root tree is its contour word. -/
theorem graftsWord_eq_portWord (word : ℕ → Word) (t : RootTree) : graftsWord word t.grafts = t.portWord word := by
  simp [graftsWord,graftWord,RootTree.portWord,RootTree.ports,List.flatMap_assoc]

section Words

variable (ws : WordProgram) (word : ℕ → Word) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree)

/-- Appending the island program to `ws` appends a letter node for `N` and its dual, then the
    crossing node sequence of the island lists, then a concatenation node. -/
theorem islandProgram_eq :
    ws ++ islandProgram addr ws.length N ℓ t =
      ((ws ++ [.letter N false,.dual ws.length]) ++ crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)) ++
        [.cat ws.length (islandAt addr ws.length ℓ t 3)] := by
  simp [islandProgram,islandAt]

/-- The letters of the current of the vacuum: the letter and its genuine dual. -/
theorem islandProgram_letters :
    (ws ++ islandProgram addr ws.length N ℓ t).word ws.length = [(N,false)] ∧
      (ws ++ islandProgram addr ws.length N ℓ t).word (ws.length + 1) = [(N,true)] := by
  have e : ws ++ islandProgram addr ws.length N ℓ t = ((ws ++ [.letter N false]) ++ [.dual ws.length]) ++
      (crossNodesSeq addr (ws.length + 2) (islandLists ℓ t) ++ [.cat ws.length (islandAt addr ws.length ℓ t 3)]) := by
    simp [islandProgram,islandAt]
  have l₁ : (ws ++ [WordNode.letter N false]).length = ws.length + 1 := by simp
  have lt₀ : ws.length < (ws ++ [WordNode.letter N false]).length := by simp
  have lt₀' : ws.length < ((ws ++ [WordNode.letter N false]) ++ [WordNode.dual ws.length]).length := by simp
  have lt₁ : ws.length + 1 < ((ws ++ [WordNode.letter N false]) ++ [WordNode.dual ws.length]).length := by simp
  have w₀ : (ws ++ [WordNode.letter N false]).word ws.length = [(N,false)] := by
    rw [word_snoc]
    rfl
  rw [e]
  constructor
  · rw [WordProgram.word_append _ _ lt₀',WordProgram.word_append _ _ lt₀,w₀]
  · rw [WordProgram.word_append _ _ lt₁,← l₁,word_snoc]
    show WordNode.dualWord ((ws ++ [WordNode.letter N false]).word ws.length) = _
    rw [w₀]
    rfl

/-- **The words of `islandLists` are written at their addresses.** -/
theorem islandProgram_word_at
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (i : ℕ) (ξ : List (ℕ × Bool)) (hi : (islandLists ℓ t)[i]? = some ξ) :
    (ws ++ islandProgram addr ws.length N ℓ t).word (islandAt addr ws.length ℓ t i) = crossWord word ξ := by
  have hlen : i < (islandLists ℓ t).length := (List.getElem?_eq_some_iff.mp hi).1
  rw [islandProgram_eq ws addr N ℓ t]
  generalize hws₀ : ws ++ [WordNode.letter N false,WordNode.dual ws.length] = ws₀
  have l₀ : ws₀.length = ws.length + 2 := by rw [← hws₀]; simp
  have good₀ : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws₀.length ∧ ws₀.word (addr e) = word e := by
    intro ξ' hξ' e he
    obtain ⟨lt,w⟩ := good ξ' hξ' e he
    exact ⟨by rw [l₀]; omega,by rw [← hws₀,WordProgram.word_append _ _ lt]; exact w⟩
  have key := word_crossNodesSeq word addr (islandLists ℓ t) ws₀ good₀ i ξ hi
  have bound := (crossSeqAddress_lt addr ws₀.length (islandLists ℓ t) i hlen).2
  rw [l₀] at key bound
  have lt : islandAt addr ws.length ℓ t i < (ws₀ ++ crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)).length := by
    rw [List.length_append,l₀]
    exact bound
  rw [WordProgram.word_append _ _ lt]
  exact key

/-- The chart word `[N, A^v, A]`. -/
theorem islandProgram_chart
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e) :
    (ws ++ islandProgram addr ws.length N ℓ t).word
        (ws.length + 2 + (crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)).length) =
      (N,false) :: crossWord word [(ℓ,true),(ℓ,false)] := by
  have h3 : (islandLists ℓ t)[3]? = some [(ℓ,true),(ℓ,false)] := rfl
  have letter := (islandProgram_letters ws addr N ℓ t).1
  have pair := islandProgram_word_at ws word addr N ℓ t good 3 _ h3
  have bound := (crossSeqAddress_lt addr (ws.length + 2) (islandLists ℓ t) 3
    (List.getElem?_eq_some_iff.mp h3).1).2
  rw [islandProgram_eq ws addr N ℓ t] at letter pair ⊢
  generalize hws₁ : (ws ++ [WordNode.letter N false,WordNode.dual ws.length]) ++
    crossNodesSeq addr (ws.length + 2) (islandLists ℓ t) = ws₁ at letter pair ⊢
  have l₁ : ws₁.length = ws.length + 2 + (crossNodesSeq addr (ws.length + 2) (islandLists ℓ t)).length := by
    rw [← hws₁]
    simp only [List.length_append,List.length_cons,List.length_nil]
  have lt₀ : ws.length < ws₁.length := by rw [l₁]; omega
  have lt₃ : islandAt addr ws.length ℓ t 3 < ws₁.length := by rw [l₁]; exact bound
  rw [WordProgram.word_append _ _ lt₀] at letter
  rw [WordProgram.word_append _ _ lt₃] at pair
  rw [← l₁,word_snoc]
  show ws₁.word ws.length ++ ws₁.word (islandAt addr ws.length ℓ t 3) = _
  rw [letter,pair]
  rfl

/-- **The words of the owner fit its recipe** (Lemma 14.22): `N` the letter of the current, `A` the
strand letter read on
the leg ribbon `ℓ`, the contour word of the tree as the port word. -/
theorem islandAddrs_fits
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) :
    (islandAddrs addr ws.length ℓ t).Fits (ws ++ islandProgram addr ws.length N ℓ t) N A (t.portWord word) := by
  have at_ := islandProgram_word_at ws word addr N ℓ t good
  have plainA : portWord word (ℓ,false) = [(A,false)] := by simp [portWord,hℓ]
  have dualA : portWord word (ℓ,true) = [(A,true)] := by simp [portWord,hℓ,dualWord_singleton_letter]
  obtain ⟨wN,wN'⟩ := islandProgram_letters ws addr N ℓ t
  have dualW := crossWord_negCross_reverse word t.ports
  refine ⟨wN',wN,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine (islandProgram_chart ws word addr N ℓ t good).trans ?_
    simp [crossWord,plainA,dualA]
  · exact (at_ 0 [] rfl).trans rfl
  · refine (at_ 1 _ rfl).trans ?_
    simp [crossWord,plainA]
  · refine (at_ 2 _ rfl).trans ?_
    simp [crossWord,dualA]
  · refine (at_ 3 _ rfl).trans ?_
    simp [crossWord,plainA,dualA]
  · exact at_ 4 _ rfl
  · refine (at_ 5 _ rfl).trans ?_
    simp only [crossWord,RootTree.portWord,List.flatMap_cons,List.flatMap_append,plainA,dualA] at dualW ⊢
    rw [dualW]
  · refine (at_ 6 _ rfl).trans ?_
    simp [crossWord,RootTree.portWord,plainA]
  · refine (at_ 7 _ rfl).trans ?_
    simp [crossWord,RootTree.portWord,plainA,dualA]
  · refine (at_ 8 _ rfl).trans ?_
    simp [crossWord,RootTree.portWord,plainA,dualA]

/-- The strand words of the recipe of the island state. -/
theorem treeAddrs_strandFits
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) :
    (treeAddrs addr ws.length ℓ t).StrandFits (ws ++ islandProgram addr ws.length N ℓ t) A := by
  have fits := islandAddrs_fits ws word addr N ℓ t good A hℓ
  exact ⟨fits.strand,fits.dualStrand,fits.empty⟩

/-- The legs of the COPY node: the dual strand on every leg. -/
theorem treeAddrs_legs
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (legWord : ∀ e ∈ t.legs, word e = [(A,false)]) (len : t.legs.length = t.grafts.length) :
    (ws ++ islandProgram addr ws.length N ℓ t).word (treeAddrs addr ws.length ℓ t).legs =
      List.replicate t.grafts.length (A,true) := by
  rw [← len,← crossWord_dualLegs word A t.legs legWord]
  exact islandProgram_word_at ws word addr N ℓ t good 9 _ rfl

/-- **The words of a branch at its addresses**, from the strip `k` on. -/
theorem treeAddrs_chainFits
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g) :
    ∀ (k : ℕ) (rest : List StripLink), rest = g.links.drop k → k + rest.length = g.links.length →
      (treeAddrs addr ws.length ℓ t).ChainFits (ws ++ islandProgram addr ws.length N ℓ t) A word j k rest g.input
  | k, [], _, hk => by
      have hk' : k = g.links.length := by simpa using hk
      have gl : graftLength t.grafts j = g.links.length := by simp [graftLength,hj]
      obtain ⟨d₁,d₂⟩ := branchLists_dec ℓ g.input g.links
      have at_ := islandProgram_word_at ws word addr N ℓ t good
      refine ⟨?_,?_⟩
      · show (ws ++ islandProgram addr ws.length N ℓ t).word
          (islandAt addr ws.length ℓ t (10 + graftOffset ℓ t.grafts j + 4 * graftLength t.grafts j)) = _
        rw [gl,at_ _ _ ((islandLists_branch ℓ t j g hj _ (by omega)).trans d₁)]
        simp [crossWord,portWord,hℓ]
      · show (ws ++ islandProgram addr ws.length N ℓ t).word
          (islandAt addr ws.length ℓ t (10 + graftOffset ℓ t.grafts j + (4 * graftLength t.grafts j + 1))) = _
        rw [gl,at_ _ _ ((islandLists_branch ℓ t j g hj _ (by omega)).trans d₂)]
        simp [crossWord,portWord]
  | k, l :: rest, hrest, hk => by
      have hl : g.links[k]? = some l := by
        have := congrArg (fun L : List StripLink => L[0]?) hrest
        simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at this
        exact this.symm
      have hrest' : rest = g.links.drop (k + 1) := by
        have := congrArg List.tail hrest
        simpa [List.tail_drop] using this
      have hk' : (k + 1) + rest.length = g.links.length := by
        simp only [List.length_cons] at hk
        omega
      have hkl : k < g.links.length := by
        simp only [List.length_cons] at hk
        omega
      have at_ := islandProgram_word_at ws word addr N ℓ t good
      have word_r : ∀ r, r < 4 → ∀ ξ, (stripLists ℓ l)[r]? = some ξ →
          (ws ++ islandProgram addr ws.length N ℓ t).word
            (islandAt addr ws.length ℓ t (10 + graftOffset ℓ t.grafts j + (4 * k + r))) = crossWord word ξ := by
        intro r hr ξ hξ
        exact at_ _ ξ ((islandLists_branch ℓ t j g hj _ (by omega)).trans
          ((branchLists_strip ℓ g.input g.links k l hl r hr).trans hξ))
      have plainA : portWord word (ℓ,false) = [(A,false)] := by simp [portWord,hℓ]
      have dualA : portWord word (ℓ,true) = [(A,true)] := by simp [portWord,hℓ,dualWord_singleton_letter]
      obtain ⟨p₁,p₂⟩ := portWord_stripPart word l
      refine ⟨?_,?_,?_,?_,treeAddrs_chainFits good A hℓ j g hj (k + 1) rest hrest' hk'⟩
      · refine (word_r 0 (by omega) _ rfl).trans ?_
        simp only [crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,plainA,dualA,p₁,p₂]
      · refine (word_r 1 (by omega) _ rfl).trans ?_
        simp only [crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,dualA,p₁,p₂]
      · refine (word_r 2 (by omega) _ rfl).trans ?_
        simp only [crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,p₁]
      · refine (word_r 3 (by omega) _ rfl).trans ?_
        simp only [crossWord,List.flatMap_cons,List.flatMap_nil,List.append_nil,p₂]

/-- **The words of the branches at their addresses** (Section 42). -/
theorem treeAddrs_graftsFit
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs = t.grafts.drop j →
      (treeAddrs addr ws.length ℓ t).GraftsFit (ws ++ islandProgram addr ws.length N ℓ t) A word j gs
  | _, [], _ => trivial
  | j, g :: gs, h => by
      have hj : t.grafts[j]? = some g := by
        have := congrArg (fun L : List GraftedDecoder => L[0]?) h
        simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at this
        exact this.symm
      have h' : gs = t.grafts.drop (j + 1) := by
        have := congrArg List.tail h
        simpa [List.tail_drop] using this
      exact ⟨treeAddrs_chainFits ws word addr N ℓ t good A hℓ j g hj 0 g.links (by simp) (by simp),
        treeAddrs_graftsFit good A hℓ (j + 1) gs h'⟩

end Words

/-! ## The ribbons of a root tree in the drawing -/

section Ribbons

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- Every address of a well-formed drawing with a ribbon lies in its word program. -/
theorem Macro.address_lt_of_mem (m : Macro) (wf : m.WellFormed) {r : ℕ × ℕ} (hr : r ∈ m.2.1) (e : ℕ) :
    m.address e < m.1.length := by
  by_cases he : e ∈ m.2.1.map Prod.fst
  · exact m.address_lt wf e he
  · have none : m.2.1.lookup e = none := lookup_eq_none_of_not_mem _ e he
    simp only [Macro.address,none,Option.getD_none]
    exact lt_of_le_of_lt (Nat.zero_le _) (wf.addresses r hr)

/-- **The leg ribbons of a chain are internal to it**: at the ports of a chain of strips and the decoder at its end,
a ribbon other than the input and the `Y` ribbons occurs as often as in the leg ribbons of the chain and their tail
together. -/
theorem count_chainPorts (label dec input e : ℕ) (hin : input ≠ e) :
    ∀ (prev : ℕ) (links : List StripLink), (∀ l ∈ links, l.1 ≠ e ∧ l.2.1 ≠ e) →
      (portList (linkNodes label prev links ++ [decoderNode dec input (linkEnd prev links)])).count e =
        (linkLegs prev links).count e + (linkLegs prev links).tail.count e
  | prev, [], _ => by
      simp [portList,linkNodes,decoderNode,linkLegs,linkEnd,List.count_cons,hin]
  | prev, (y₁,y₂,nx,fr) :: rest, hy => by
      have ih := count_chainPorts label dec input e hin nx rest fun l hl => hy l (List.mem_cons_of_mem _ hl)
      obtain ⟨h₁,h₂⟩ := hy _ List.mem_cons_self
      have stripCount : ((if fr then stripNode label prev y₁ y₂ nx else stripNode label nx y₁ y₂ prev).2.map
          Prod.fst).count e = [prev].count e + [nx].count e := by
        have b₁ : (y₁ == e) = false := beq_false_of_ne h₁
        have b₂ : (y₂ == e) = false := beq_false_of_ne h₂
        cases fr <;> simp only [stripNode,Bool.false_eq_true,↓reduceIte,List.map_cons,List.map_nil,
          List.count_cons,List.count_nil,b₁,b₂] <;> omega
      have e1 : portList (linkNodes label prev ((y₁,y₂,nx,fr) :: rest) ++
          [decoderNode dec input (linkEnd prev ((y₁,y₂,nx,fr) :: rest))]) =
          (if fr then stripNode label prev y₁ y₂ nx else stripNode label nx y₁ y₂ prev).2.map Prod.fst ++
            portList (linkNodes label nx rest ++ [decoderNode dec input (linkEnd nx rest)]) := by
        simp [linkNodes,linkEnd,portList]
      have c1 : (prev :: linkLegs nx rest).count e = [prev].count e + (linkLegs nx rest).count e := by
        rw [← List.singleton_append,List.count_append]
      have c2 : (linkLegs nx rest).count e = [nx].count e + (linkLegs nx rest).tail.count e := by
        conv_lhs => rw [linkLegs_eq_cons_tail nx rest]
        rw [← List.singleton_append,List.count_append]
      rw [e1,List.count_append,stripCount,ih]
      simp only [linkLegs,List.tail_cons]
      rw [c1]
      omega

/-- The input and the `Y` ribbons of a graft are ports of its nodes. -/
theorem mem_portList_linkNodes (label : ℕ) :
    ∀ (prev : ℕ) (links : List StripLink) (l : StripLink), l ∈ links →
      l.1 ∈ portList (linkNodes label prev links) ∧ l.2.1 ∈ portList (linkNodes label prev links)
  | _, [], l, h => absurd h List.not_mem_nil
  | prev, (y₁,y₂,nx,fr) :: rest, l, h => by
      rcases List.mem_cons.mp h with rfl | h
      · cases fr <;> simp [linkNodes,portList,stripNode]
      · obtain ⟨a,b⟩ := mem_portList_linkNodes label nx rest l h
        simp only [linkNodes,portList,List.flatMap_cons,List.mem_append] at a b ⊢
        exact ⟨Or.inr a,Or.inr b⟩

/-- The input and `y`-names of a graft are ports of its nodes. -/
theorem mem_portList_graft (g : GraftedDecoder) :
    g.input ∈ portList (GraftedDecoder.nodes T g) ∧
      ∀ l ∈ g.links, l.1 ∈ portList (GraftedDecoder.nodes T g) ∧ l.2.1 ∈ portList (GraftedDecoder.nodes T g) := by
  unfold GraftedDecoder.nodes
  refine ⟨by simp [portList,decoderNode],fun l hl => ?_⟩
  obtain ⟨a,b⟩ := mem_portList_linkNodes (T.strip g.shore) g.root g.links l hl
  simp only [portList,List.flatMap_append,List.mem_append] at a b ⊢
  exact ⟨Or.inl a,Or.inl b⟩

/-- The ports of the nodes of a graft of a root tree are ports of the tree. -/
theorem RootTree.portList_graft {t : RootTree} {g : GraftedDecoder} (hg : g ∈ t.grafts) {e : ℕ}
    (he : e ∈ portList (GraftedDecoder.nodes T g)) : e ∈ portList (t.nodes T) := by
  simp only [portList,List.mem_flatMap] at he ⊢
  obtain ⟨v,hv,hev⟩ := he
  exact ⟨v,by simp only [RootTree.nodes,List.mem_cons,List.mem_flatMap]; exact Or.inr ⟨g,hg,hv⟩,hev⟩

/-- The tails of the leg ribbons of the grafts are among the leg ribbons. -/
theorem tails_sublist : ∀ (gs : List GraftedDecoder),
    (gs.flatMap fun g => (linkLegs g.root g.links).tail).Sublist (gs.flatMap fun g => linkLegs g.root g.links)
  | [] => List.Sublist.slnil
  | g :: gs => by
      simp only [List.flatMap_cons]
      exact (List.tail_sublist _).append (tails_sublist gs)

/-- **The leg ribbons of a root tree are internal to it** (Lemma 14.22): each occurs exactly twice at the ports of
its nodes, the legs of the COPY node at the COPY node and at the first node of their graft, the other leg ribbons of
a graft at two consecutive nodes of its chain. -/
theorem RootTree.Good.count_inner {word : ℕ → Word} {t : RootTree} (good : t.Good T word) {e : ℕ}
    (he : e ∈ t.inner) : (portList (t.nodes T)).count e = 2 := by
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := good.roots.symm
  have legsSub : t.legs.Sublist t.allLegs := by rw [legsEq]; exact roots_sublist t.grafts
  have tailsSub : t.tails.Sublist t.allLegs := tails_sublist t.grafts
  have legsNd : t.legs.Nodup := good.legsDistinct.sublist legsSub
  have tailsNd : t.tails.Nodup := good.legsDistinct.sublist tailsSub
  have eAll : e ∈ t.allLegs := by
    rcases List.mem_append.mp he with h | h
    · exact legsSub.subset h
    · exact tailsSub.subset h
  obtain ⟨g₀,hg₀,he₀⟩ := List.mem_flatMap.mp eAll
  have eWord : word e = [(T.L.strand t.shore,false)] := good.legWord T hg₀ he₀
  have notOld : ∀ e', (∀ a ∈ word e', a.1 ∈ T.oldLetters) → e' ≠ e :=
    fun e' h => T.old_ne_strand t.shore h eWord
  have graftsCount : ∀ gs : List GraftedDecoder, (∀ g ∈ gs, g ∈ t.grafts) →
      (portList (gs.flatMap (GraftedDecoder.nodes T))).count e =
        (gs.flatMap fun g => linkLegs g.root g.links).count e +
          (gs.flatMap fun g => (linkLegs g.root g.links).tail).count e := by
    intro gs
    induction gs with
    | nil => intro _; simp [portList]
    | cons g gs ih =>
        intro sub
        have gT := sub g List.mem_cons_self
        have hg : (portList (GraftedDecoder.nodes T g)).count e =
            (linkLegs g.root g.links).count e + (linkLegs g.root g.links).tail.count e :=
          count_chainPorts (T.strip g.shore) g.decoder g.input e (notOld _ (good.inputsOld g gT)) g.root
            g.links (fun l hl => ⟨notOld _ (good.y_old T gT hl).1,notOld _ (good.y_old T gT hl).2⟩)
        have rest := ih fun g' hg' => sub g' (List.mem_cons_of_mem _ hg')
        rw [List.flatMap_cons,portList_append,List.count_append,hg,rest,List.flatMap_cons,List.flatMap_cons,
          List.count_append,List.count_append]
        omega
  have total : (portList (t.nodes T)).count e = t.legs.count e + t.allLegs.count e + t.tails.count e := by
    have := graftsCount t.grafts fun g hg => hg
    rw [RootTree.nodes,portList_cons,List.count_append,this,ports_copyNode]
    unfold RootTree.allLegs RootTree.tails
    omega
  have one := List.count_eq_one_of_mem good.legsDistinct eAll
  rw [total]
  rcases List.mem_append.mp he with h | h
  · have nt : e ∉ t.tails := by
      intro h'
      obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp h'
      exact tail_notRoot good.legsDistinct hg hgt (legsEq ▸ h)
    have c₁ := List.count_eq_one_of_mem legsNd h
    have c₂ := List.count_eq_zero_of_not_mem nt
    omega
  · have nl : e ∉ t.legs := by
      obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp h
      exact fun h' => tail_notRoot good.legsDistinct hg hgt (legsEq ▸ h')
    have c₁ := List.count_eq_one_of_mem tailsNd h
    have c₂ := List.count_eq_zero_of_not_mem nl
    omega

/-- The ribbons summed inside a root tree are distinct. -/
theorem RootTree.Good.inner_nodup {word : ℕ → Word} {t : RootTree} (good : t.Good T word) : t.inner.Nodup := by
  have legsEq : t.legs = t.grafts.map GraftedDecoder.root := good.roots.symm
  have legsNd : t.legs.Nodup := good.legsDistinct.sublist (by rw [legsEq]; exact roots_sublist t.grafts)
  have tailsNd : t.tails.Nodup := good.legsDistinct.sublist (tails_sublist t.grafts)
  refine List.nodup_append.mpr ⟨legsNd,tailsNd,fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨g,hg,hgt⟩ := List.mem_flatMap.mp hb
  exact tail_notRoot good.legsDistinct hg hgt (legsEq ▸ ha)

/-- The contour word of a root tree has old letters. -/
theorem RootTree.Good.portWord_old {word : ℕ → Word} {t : RootTree} (good : t.Good T word) :
    ∀ a ∈ t.portWord word, a.1 ∈ T.oldLetters := by
  intro a ha
  obtain ⟨p,hp,hap⟩ := List.mem_flatMap.mp ha
  obtain ⟨b,hb,hba⟩ := mem_portWord_fst word p hap
  obtain ⟨g,hg,hpg⟩ := List.mem_flatMap.mp hp
  rw [← hba]
  rcases graftPorts_fst g.input g.links p hpg with h | h
  · rw [h] at hb
    exact good.inputsOld g hg b hb
  · obtain ⟨l,hl,hpl⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpl
    rcases hpl with h' | h' <;> rw [h'] at hb
    · exact (good.y_old T hg hl).1 b hb
    · exact (good.y_old T hg hl).2 b hb

/-- The ports of a root tree are its inputs and `Y` ribbons: old ribbons, ports of its nodes. -/
theorem RootTree.Good.port_old {word : ℕ → Word} {t : RootTree} (good : t.Good T word) {p : ℕ × Bool}
    (hp : p ∈ t.ports) : (∀ a ∈ word p.1, a.1 ∈ T.oldLetters) ∧ p.1 ∈ portList (t.nodes T) := by
  obtain ⟨g,hg,hpg⟩ := List.mem_flatMap.mp hp
  obtain ⟨inProgram,yP⟩ := mem_portList_graft T g
  rcases graftPorts_fst g.input g.links p hpg with h | h
  · rw [h]
    exact ⟨good.inputsOld g hg,RootTree.portList_graft T hg inProgram⟩
  · obtain ⟨l,hl,hpl⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hpl
    rcases hpl with h' | h' <;> rw [h']
    · exact ⟨(good.y_old T hg hl).1,RootTree.portList_graft T hg (yP l hl).1⟩
    · exact ⟨(good.y_old T hg hl).2,RootTree.portList_graft T hg (yP l hl).2⟩

end Ribbons

end SymPlGH.Record.Direct
