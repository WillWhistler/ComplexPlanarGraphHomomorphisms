module

public import SymPlGH.Evaluation.Odd.Record.WordTabDefs

/-!
# The tables of the input terms of the word nodes

Lemma 14.36 (at a concatenation `U V` the support is the union over the classes `H'` of
the set where `V(c) ∈ H'` and `U(b_(H')) ∈ H`; at a letter, the union over its positions `p` with `l_p(c) ∈ H` of the
fibres `p(z) = p`; at a concatenation one ranges over the visible class at the cut and intersects
the two child conditions there), with the visible classes of Lemma 14.36 and Lemma 12.4.

The input of a word node of the walk is a selected word kept as a term (Section 27): a concatenation tree whose leaves
are nodes of the decorated word program under accumulated members and literal letters. The tree, its node references
and its literal letters do not depend on the tuple; the members and the slots of the literal letters are values of
readings of the tuple. The nodes of the tree are listed in postorder (`TermNode`, `TermEntry`: a node with its right
lift and its left lift), the empty word, one literal letter with the index of the reading of its slot, a node of the
program in an orientation with the index of the reading of its member, or the concatenation of two earlier entries.

The table of an entry `u` at a right block `c` and a visible class `K` is the set of the tuples of the domain at which
the selected word of the entry carries `c` into `K` at its left lift (`termTab`). Its definition in the fold
(`termDef`, at the index `termIdx B u c K`) is, when the condition `ok` of the right lift and the block holds, the union
of the pieces of the entry (`termPieces`): at the empty word the domain when the block has the class; at a literal
letter the fibres of the reading of its slot at the slots carrying the block into the class; at a node of the program
the fibres of the reading of its member, each with the word table of the node at that member; at a concatenation the
pairs of child tables over the class at the cut, the left child read from the representative of the class.

* `termDefs_refs`: the pieces name the domain, fibres of the readings, word tables and earlier entries;
* `termDefs_denotesAt_pre`: **placed inside the definitions of a fold, the definitions denote the relations of the
  fold**;
* `termDefs_rel`: **the relation of the fold at the index of a key of an entry is the table of the entry**, under the
  laws of the term (`TermLaws`), when the fold has the fibres of the readings and the word tables before them;
* `termDefs_rel_preserved`: the relations are preserved when the tables are (a table is preserved when the class
  condition read on the codes of the slots of the word is, `selTab_preserved`);
* `termLaws_single`, `termDefs_rel_single`: the term of one node of the program.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram DecoNode DecoLetter Letter)
open SymPlGH.Evaluation.Summation (FramePiece FoldDefs FoldDef FoldRel DenotesAt foldRel_eq foldDefRel_none DefRel
  FramePieceRel getD_foldRels_take)

/-! ## The nodes of a term -/

/-- **A node of a term over a decorated word program**, in the postorder list of the nodes of the term: the empty word,
one literal letter `a` with the index `k` of the reading of its slot, the node `i` of the program in the orientation
`b` with the index `k` of the reading of its member, or the concatenation of the entries `x` and `y`. -/
inductive TermNode (n : ℕ) where
  | nil
  | letter (a : Fin n) (k : ℕ)
  | ref (i k : ℕ) (b : Bool)
  | cat (x y : ℕ)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {n : ℕ} {H : Type} [Group H]

variable (R H) in
/-- **An entry of a term**: its node, its right lift and its left lift. -/
abbrev TermEntry := TermNode R.letters × H × H

/-- **The entry `u` of a term** (the empty word at the lift `1` off the list). -/
def termEntry (es : List (TermEntry R H)) (u : ℕ) : TermEntry R H := es.getD u (.nil, 1, 1)

/-- The term entry at a valid position is the entry there. -/
theorem termEntry_eq (es : List (TermEntry R H)) {u : ℕ} (hu : u < es.length) : termEntry es u = es[u] :=
  List.getD_eq_getElem _ _ hu

/-! ## The keys and their numbers -/

section Keys

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M)

/-- The number of the keys of an entry: a right block and a class. -/
abbrev termWidth : ℕ := M.blocks * VC.classes

/-- **The index of the key `(c, K)` of the entry `u`**: the keys of the entries are blocks of `nb · nC` indices after
`B`, numbered by the block and then the class. -/
def termIdx (B u : ℕ) (c : Fin M.blocks) (K : Fin VC.classes) : ℕ :=
  B + u * termWidth VC + (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes))

/-- The term index is the base plus the block offset plus the class offset. -/
theorem termIdx_val (B u : ℕ) (c : Fin M.blocks) (K : Fin VC.classes) :
    termIdx VC B u c K = B + u * termWidth VC + (c * VC.classes + K) := by
  unfold termIdx
  rw [finProdFinEquiv_apply_val]
  ring

/-- The term index is below the end of its block. -/
theorem termIdx_lt (B u : ℕ) (c : Fin M.blocks) (K : Fin VC.classes) :
    termIdx VC B u c K < B + (u + 1) * termWidth VC := by
  have h := (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)).isLt
  unfold termIdx
  rw [Nat.succ_mul]
  unfold termWidth
  omega

/-- **A key of an earlier entry has an earlier index.** -/
theorem termIdx_lt_of_lt {B u x : ℕ} (hx : x < u) (c : Fin M.blocks) (K : Fin VC.classes) (y : ℕ) :
    termIdx VC B x c K < B + (u * termWidth VC + y) := by
  have h := termIdx_lt VC B x c K
  have h' : (x + 1) * termWidth VC ≤ u * termWidth VC := Nat.mul_le_mul_right _ hx
  omega

/-- **Every index of the definitions of a term is the index of a key.** -/
theorem exists_termKey_of_lt {len x : ℕ} (hx : x < len * termWidth VC) :
    ∃ u c K, u < len ∧ x = u * termWidth VC + (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)) := by
  have hW : 0 < termWidth VC := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at hx; exact Nat.not_lt_zero _ hx
  set key := finProdFinEquiv.symm (⟨x % termWidth VC, Nat.mod_lt _ hW⟩ : Fin (M.blocks * VC.classes)) with hkey
  refine ⟨x / termWidth VC, key.1, key.2, (Nat.div_lt_iff_lt_mul hW).mpr hx, ?_⟩
  have e : (finProdFinEquiv (key.1, key.2) : Fin (M.blocks * VC.classes)) = ⟨x % termWidth VC, Nat.mod_lt _ hW⟩ := by
    rw [hkey]
    exact Equiv.apply_symm_apply _ _
  rw [e]
  simp only
  rw [Nat.mul_comm]
  exact (Nat.div_add_mod x _).symm

end Keys

/-! ## The definitions of the tables of a term -/

/-- **An entry of a list mapped to lists of one length** is read at its block of the flattened list. -/
theorem getElem?_flatMap_of_length {α β : Type} (f : α → List β) {w : ℕ} (hf : ∀ a, (f a).length = w) :
    ∀ (l : List α) {u j : ℕ} (hu : u < l.length), j < w → (l.flatMap f)[u * w + j]? = (f l[u])[j]?
  | [], _, _, hu, _ => absurd hu (Nat.not_lt_zero _)
  | a :: l, u, j, hu, hj => by
      rw [List.flatMap_cons]
      rcases u with _ | u
      · rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [hf]; exact hj)]
        rfl
      · have hu' : u < l.length := by simpa using hu
        have hidx : (u + 1) * w + j = w + (u * w + j) := by rw [Nat.succ_mul]; omega
        rw [hidx, List.getElem?_append_right (by rw [hf]; omega), hf, Nat.add_sub_cancel_left,
          getElem?_flatMap_of_length f hf l hu' hj]
        rfl

/-- Flat-mapping lists of a fixed length multiplies the lengths. -/
theorem length_flatMap_of_length {α β : Type} (f : α → List β) {w : ℕ} (hf : ∀ a, (f a).length = w) :
    ∀ l : List α, (l.flatMap f).length = l.length * w
  | [] => by simp
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, hf, length_flatMap_of_length f hf l, List.length_cons, Nat.succ_mul]
      omega

section Defs

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 B : ℕ) (ok : H → Fin M.blocks → Bool) {r : ℕ}
  (rds : List (ℕ × List (Fin r))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)

/-- **The pieces of the key `(c, K)` of an entry** (Lemma 14.36): at the empty word the domain when the block has the
class at the left lift; at a literal letter the fibres of the reading of its slot at the slots carrying the block into
the class; at a node of the program, for every member, the fibre of the reading of the member with the word table of
the node at the member; at a concatenation, for every class at the cut, the table of the right child into the class
and the table of the left child from its representative. -/
def termPieces (e : TermEntry R H) (c : Fin M.blocks) (K : Fin VC.classes) : List FramePiece :=
  match e.1 with
  | .nil => if VC.classOf e.2.2 c = some K then [([], [0])] else []
  | .letter a k =>
      ((List.finRange (R.readerCount a)).filter fun s =>
        (M.leftOf [⟨a, s⟩] c).bind (VC.classOf e.2.2) = some K).map fun s => readingPiece rds k (slotVal ⟨a, s⟩)
  | .ref i k b => gs.map fun m => ([], (readingPiece rds k (pairVal m)).2 ++ [tabIdx VC eH eG L0 i b e.2.1 m c K])
  | .cat x y => (List.finRange VC.classes).map fun K' => ([], [termIdx VC B y c K', termIdx VC B x (VC.rep K').2 K])

/-- **The definition of the table of the key `(c, K)` of an entry**: the union of its pieces when the condition of
its right lift and block holds, the empty union otherwise. -/
def termDef (e : TermEntry R H) (c : Fin M.blocks) (K : Fin VC.classes) : FoldDef r :=
  (if ok e.2.1 c then termPieces VC eH eG L0 B rds gs slotVal pairVal e c K else [], none)

/-- **The definitions of the tables of a term**: the keys of every entry in order, each block numbered by the block
and then the class. -/
def termDefs (es : List (TermEntry R H)) : FoldDefs r :=
  es.flatMap fun e => (List.finRange (termWidth VC)).map fun j =>
    termDef VC eH eG L0 B ok rds gs slotVal pairVal e (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- The term definitions have one block per entry. -/
theorem length_termDefs (es : List (TermEntry R H)) :
    (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length = es.length * termWidth VC :=
  length_flatMap_of_length _ (fun _ => by rw [List.length_map, List.length_finRange]) es

/-- **The definition at the index of a key is the definition of the key.** -/
theorem getElem?_termDefs (es : List (TermEntry R H)) {u : ℕ} (hu : u < es.length) (c : Fin M.blocks)
    (K : Fin VC.classes) :
    (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[u * termWidth VC +
        (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes))]? =
      some (termDef VC eH eG L0 B ok rds gs slotVal pairVal (termEntry es u) c K) := by
  have hj : ((finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)) : ℕ) < termWidth VC :=
    (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)).isLt
  unfold termDefs
  rw [getElem?_flatMap_of_length _ (fun _ => by rw [List.length_map, List.length_finRange]) es hu hj,
    List.getElem?_map, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hj), List.getElem_finRange,
    termEntry_eq es hu]
  simp only [Option.map_some, Fin.cast_mk, Fin.eta, Equiv.symm_apply_apply]

/-- The definition at the index of a key, as an entry of the list. -/
theorem getElem_termDefs (es : List (TermEntry R H)) {u : ℕ} (hu : u < es.length) (c : Fin M.blocks)
    (K : Fin VC.classes)
    (h : u * termWidth VC + (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)) <
      (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length) :
    (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[u * termWidth VC +
        (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes))] =
      termDef VC eH eG L0 B ok rds gs slotVal pairVal (termEntry es u) c K := by
  have e := getElem?_termDefs VC eH eG L0 B ok rds gs slotVal pairVal es hu c K
  rw [List.getElem?_eq_getElem h] at e
  exact Option.some.inj e

/-- **The definitions of a term are unions**, with no fibre. -/
theorem termDefs_fibre (es : List (TermEntry R H)) :
    ∀ j (h : j < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length),
      (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[j].2 = none := by
  have hall : ∀ df ∈ termDefs VC eH eG L0 B ok rds gs slotVal pairVal es, df.2 = none := by
    intro df hdf
    unfold termDefs at hdf
    obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hdf
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp he
    rfl
  exact fun j h => hall _ (List.getElem_mem h)

end Defs

/-! ## The pieces name earlier definitions -/

section Refs

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 B : ℕ) (ok : H → Fin M.blocks → Bool) {r : ℕ}
  (rds : List (ℕ × List (Fin r))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (es : List (TermEntry R H)) (nP : ℕ)

/-- **The shape of a term**: concatenations refer to earlier entries, the nodes of the program are among the first
`nP` and the readings of the members and the slots are readings of the fold. -/
structure TermShape : Prop where
  catEarlier : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → x < u ∧ y < u
  refNode : ∀ u < es.length, ∀ i k b, (termEntry es u).1 = .ref i k b → i < nP ∧ k < rds.length
  letterNode : ∀ u < es.length, ∀ a k, (termEntry es u).1 = .letter a k → k < rds.length

/-- **The pieces of a key name earlier definitions**: the domain, the fibres of the readings, placed before `B`, the
word tables of the first `nP` nodes, placed before `B`, and the keys of earlier entries. -/
theorem termPieces_refs (hB : (fibreDefs id rds).length ≤ B) (hL0 : L0 + nP * tabWidth VC nH nG ≤ B)
    (hshape : TermShape rds es nP) {u : ℕ} (hu : u < es.length) (c : Fin M.blocks) (K : Fin VC.classes) (y : ℕ) :
    ∀ pc ∈ termPieces VC eH eG L0 B rds gs slotVal pairVal (termEntry es u) c K,
      pc.1 = [] ∧ ∀ j ∈ pc.2, j < B + (u * termWidth VC + y) := by
  have h2 : 2 ≤ (fibreDefs id rds).length := by
    rw [length_fibreDefs]
    omega
  have hrd : ∀ k (hk : k < rds.length) (a : Fin r),
      (readingPiece rds k a).1 = [] ∧ ∀ j ∈ (readingPiece rds k a).2, j < B + (u * termWidth VC + y) :=
    fun k hk a => ⟨(readingPiece_lt id rds hk a).1, fun j hj => by
      have := (readingPiece_lt id rds hk a).2 j hj
      omega⟩
  intro pc hpc
  unfold termPieces at hpc
  rcases hn : (termEntry es u).1 with _ | ⟨a, k⟩ | ⟨i, k, b⟩ | ⟨x, y'⟩ <;> simp only [hn] at hpc
  · split_ifs at hpc
    · rw [List.mem_singleton] at hpc
      subst hpc
      exact ⟨rfl, fun j hj => by rw [List.mem_singleton] at hj; omega⟩
    · exact absurd hpc List.not_mem_nil
  · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hpc
    exact hrd k (hshape.letterNode u hu a k hn) _
  · obtain ⟨hi, hk⟩ := hshape.refNode u hu i k b hn
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hpc
    refine ⟨rfl, fun j hj => ?_⟩
    rcases List.mem_append.mp hj with hj | hj
    · exact (hrd k hk _).2 j hj
    · rw [List.mem_singleton] at hj
      subst hj
      have h1 := tabIdx_lt VC eH eG L0 i b (termEntry es u).2.1 m c K
      have h3 : (i + 1) * tabWidth VC nH nG ≤ nP * tabWidth VC nH nG := Nat.mul_le_mul_right _ hi
      omega
  · obtain ⟨hx, hy⟩ := hshape.catEarlier u hu x y' hn
    obtain ⟨K', -, rfl⟩ := List.mem_map.mp hpc
    refine ⟨rfl, fun j hj => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact termIdx_lt_of_lt VC hy _ _ y
    · exact termIdx_lt_of_lt VC hx _ _ y

/-- **The pieces of the definitions of a term name earlier definitions** and no base relation. -/
theorem termDefs_refs (hB : (fibreDefs id rds).length ≤ B) (hL0 : L0 + nP * tabWidth VC nH nG ≤ B)
    (hshape : TermShape rds es nP) :
    ∀ x (h : x < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length),
      ∀ pc ∈ (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[x].1, pc.1 = [] ∧ ∀ j ∈ pc.2, j < B + x := by
  intro x hx pc hpc
  have hx' := hx
  rw [length_termDefs] at hx'
  obtain ⟨u, c, K, hu, rfl⟩ := exists_termKey_of_lt VC hx'
  rw [getElem_termDefs VC eH eG L0 B ok rds gs slotVal pairVal es hu c K hx] at hpc
  unfold termDef at hpc
  split_ifs at hpc
  · exact termPieces_refs VC eH eG L0 B rds gs slotVal pairVal es nP hB hL0 hshape hu c K _ pc hpc
  · exact absurd hpc List.not_mem_nil

/-- **Placed inside the definitions of a fold, the definitions of a term denote the relations of the fold**
(Section 12): their pieces name earlier definitions and no base relation, and they have no fibre. -/
theorem termDefs_denotesAt_pre {N q : ℕ} (D : (Fin N → Fin q) → Prop) (lab : ℕ → (Fin N → Fin q) → Fin r)
    (hB : (fibreDefs id rds).length ≤ B) (hL0 : L0 + nP * tabWidth VC nH nG ≤ B) (hshape : TermShape rds es nP)
    {pre : FoldDefs r}
    (hpre : ∀ j (hj : j < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length),
      ∃ h' : B + j < pre.length, pre[B + j] = (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[j]) :
    DenotesAt D lab B (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)
      (FoldRel D (fun _ _ => False) lab pre) := by
  have hrefs := termDefs_refs VC eH eG L0 B ok rds gs slotVal pairVal es nP hB hL0 hshape
  have hfib := termDefs_fibre VC eH eG L0 B ok rds gs slotVal pairVal es
  refine ⟨hrefs, fun i h ref href => by rw [hfib i h] at href; exact absurd href (by simp), fun i h _ z => ?_,
    fun i h ref href z => by rw [hfib i h] at href; exact absurd href (by simp)⟩
  obtain ⟨h', he⟩ := hpre i h
  rw [foldRel_eq D _ lab pre h', he]
  have hpcs : (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[i] =
      ((termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[i].1, none) := by rw [← hfib i h]
  rw [hpcs, foldDefRel_none]
  unfold DefRel FramePieceRel
  constructor
  · rintro ⟨pc, hpc, hd, -, hj⟩
    refine ⟨hd, pc, hpc, fun j hj' => ?_⟩
    have hlt := (hrefs i h pc hpc).2 j hj'
    have := hj j hj'
    rwa [getD_foldRels_take D _ lab pre (Nat.le_of_lt h') hlt] at this
  · rintro ⟨hd, pc, hpc, hj⟩
    refine ⟨pc, hpc, hd, fun b hb => ?_, fun j hj' => ?_⟩
    · rw [(hrefs i h pc hpc).1] at hb
      exact absurd hb List.not_mem_nil
    · have hlt := (hrefs i h pc hpc).2 j hj'
      rw [getD_foldRels_take D _ lab pre (Nat.le_of_lt h') hlt]
      exact hj j hj'

end Refs

/-! ## The tables of the entries -/

section Sem

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 B : ℕ) (ok : H → Fin M.blocks → Bool) {r : ℕ}
  (rds : List (ℕ × List (Fin r))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (es : List (TermEntry R H)) (nP : ℕ) {N q : ℕ} (P : DecoProgram) (rd : (Fin N → Fin q) → DecoReading R)
  (D : (Fin N → Fin q) → Prop) (llift : ℕ → Bool → H → H) (okT : ℕ → Bool → H → G → Fin M.blocks → Bool)
  (left : G → R.Perms) (W : ℕ → (Fin N → Fin q) → SelWord R) (mem : ℕ → (Fin N → Fin q) → G)
  (lab : ℕ → (Fin N → Fin q) → Fin r) (lineN : ℕ → Prop)

/-- **The entries below an entry**: the entry itself and the entries below the two children of a concatenation. -/
inductive TermBelow : ℕ → ℕ → Prop
  | self (u : ℕ) : TermBelow u u
  | left {u x y v : ℕ} : (termEntry es u).1 = .cat x y → TermBelow v x → TermBelow v u
  | right {u x y v : ℕ} : (termEntry es u).1 = .cat x y → TermBelow v y → TermBelow v u

/-- **The nodes of the program below an entry are line nodes** (Lemma 13.23):
every reference below the entry names a node satisfying `lineN`. -/
def TermLine (u : ℕ) : Prop :=
  ∀ v i k b, TermBelow es v u → (termEntry es v).1 = .ref i k b → lineN i

/-- Below a non-concatenation entry, the only term below is itself. -/
theorem termBelow_of_not_cat {u v : ℕ} (h : TermBelow es v u) (hn : ∀ x y, (termEntry es u).1 ≠ .cat x y) :
    v = u := by
  cases h with
  | self => rfl
  | left he _ => exact absurd he (hn _ _)
  | right he _ => exact absurd he (hn _ _)

/-- At a reference the nodes below are its node. -/
theorem termLine_ref {u i k : ℕ} {b : Bool} (hn : (termEntry es u).1 = .ref i k b) :
    TermLine es lineN u ↔ lineN i := by
  constructor
  · intro h
    exact h u i k b (.self u) hn
  · intro h v i' k' b' hv hv'
    obtain rfl := termBelow_of_not_cat es hv (fun x y e => by rw [hn] at e; cases e)
    rw [hn] at hv'
    cases hv'
    exact h

/-- At the empty word or a letter there is no node below. -/
theorem termLine_of_leaf {u : ℕ} (hn : (termEntry es u).1 = .nil ∨ ∃ a k, (termEntry es u).1 = .letter a k) :
    TermLine es lineN u := by
  intro v i k b hv hv'
  have hnc : ∀ x y, (termEntry es u).1 ≠ .cat x y := fun x y e => by
    rcases hn with hn | ⟨a, k', hn⟩ <;> rw [hn] at e <;> cases e
  obtain rfl := termBelow_of_not_cat es hv hnc
  rcases hn with hn | ⟨a, k', hn⟩ <;> rw [hn] at hv' <;> cases hv'

/-- At a concatenation the nodes below are those below its children. -/
theorem termLine_cat {u x y : ℕ} (hn : (termEntry es u).1 = .cat x y) :
    TermLine es lineN u ↔ TermLine es lineN x ∧ TermLine es lineN y := by
  constructor
  · intro h
    exact ⟨fun v i k b hv hv' => h v i k b (.left hn hv) hv', fun v i k b hv hv' => h v i k b (.right hn hv) hv'⟩
  · rintro ⟨hx, hy⟩ v i k b hv hv'
    cases hv with
    | self => rw [hn] at hv'; cases hv'
    | left he hb =>
        rw [hn] at he
        cases he
        exact hx v i k b hb hv'
    | right he hb =>
        rw [hn] at he
        cases he
        exact hy v i k b hb hv'

/-- **The table of an entry** (Lemma 14.36): when the condition of its right lift and the block holds and the nodes of
the program below it are line nodes, the tuples of the domain at which the selected word `W u` of the entry carries
the block `c` into the class `K` at its left lift. -/
def termTab (u : ℕ) (c : Fin M.blocks) (K : Fin VC.classes) (z : Fin N → Fin q) : Prop :=
  ok (termEntry es u).2.1 c = true ∧ TermLine es lineN u ∧ D z ∧
    (M.leftOf (W u z) c).bind (VC.classOf (termEntry es u).2.2) = some K

/-- **The laws of a term** (Section 12), on the domain: the selected word of an entry is the empty
word, its literal letter at the slot read by its reading, the selected word of its node of the program under the member
read by its reading, or the concatenation of the words of its two children; the readings of the members and the slots
take their values in the lists of the readings, their labels the codes of the values; the left lift of a node of the
program is its left lift from the right lift of the entry, that of a concatenation the left lift of its left child; the
condition of a node of the program passes to the word table at its member, the condition of a concatenation to its
right child at the block and to its left child at the representatives of the classes at the cut; and at a
concatenation the classes are closed along the right child and congruent along the left child (the visible classes are
closed under the selected line letters and every such letter carries a class into one class, Lemma 14.36). The condition
of a node of the program passes to its word table only at a line node, and fails at every other node. -/
structure TermLaws : Prop where
  wNil : ∀ u < es.length, (termEntry es u).1 = .nil → ∀ z, D z → W u z = []
  wLetter : ∀ u < es.length, ∀ a k, (termEntry es u).1 = .letter a k → ∀ z, D z → ∃ s : Fin (R.readerCount a),
    W u z = [⟨a, s⟩] ∧ slotVal ⟨a, s⟩ ∈ (rds.getD k (0, [])).2 ∧ lab (rds.getD k (0, [])).1 z = slotVal ⟨a, s⟩
  wRef : ∀ u < es.length, ∀ i k b, (termEntry es u).1 = .ref i k b → ∀ z, D z →
    W u z = DecoSel.den P (rd z) (.ref i (left (mem k z)) b)
  wCat : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → ∀ z, D z → W u z = W x z ++ W y z
  readRef : ∀ u < es.length, ∀ i k b, (termEntry es u).1 = .ref i k b → ∀ z, D z →
    pairVal (mem k z) ∈ (rds.getD k (0, [])).2 ∧ lab (rds.getD k (0, [])).1 z = pairVal (mem k z)
  liftRef : ∀ u < es.length, ∀ i k b, (termEntry es u).1 = .ref i k b →
    (termEntry es u).2.2 = llift i b (termEntry es u).2.1
  liftCat : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → (termEntry es u).2.2 = (termEntry es x).2.2
  okRef : ∀ u < es.length, ∀ i k b, (termEntry es u).1 = .ref i k b → ∀ c, ok (termEntry es u).2.1 c = true →
    lineN i → ∀ z, D z → okT i b (termEntry es u).2.1 (mem k z) c = true
  okCat : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → ∀ c, ok (termEntry es u).2.1 c = true →
    ok (termEntry es y).2.1 c = true ∧
      ∀ K' : Fin VC.classes, (VC.rep K').1 = (termEntry es y).2.2 → ok (termEntry es x).2.1 (VC.rep K').2 = true
  closedCat : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → ∀ c, ok (termEntry es u).2.1 c = true →
    ∀ z, D z → ∀ d, M.leftOf (W y z) c = some d → (VC.classOf (termEntry es y).2.2 d).isSome
  congrCat : ∀ u < es.length, ∀ x y, (termEntry es u).1 = .cat x y → ∀ c, ok (termEntry es u).2.1 c = true →
    ∀ z, D z → ∀ c₁ c₂ : Fin M.blocks, VC.classOf (termEntry es y).2.2 c₁ = VC.classOf (termEntry es y).2.2 c₂ →
      (VC.classOf (termEntry es y).2.2 c₁).isSome →
        (M.leftOf (W x z) c₁).bind (VC.classOf (termEntry es x).2.2) =
          (M.leftOf (W x z) c₂).bind (VC.classOf (termEntry es x).2.2)
  offRef : ∀ i b l m c, ¬ lineN i → okT i b l m c = false

/-- **The union of the pieces of a key is the table of the entry** (Lemma 14.36), when the relations
of the fibres of the readings, of the word tables and of the keys of the earlier entries are theirs. -/
theorem termDef_union (hshape : TermShape rds es nP)
    (hlaws : TermLaws VC ok rds slotVal pairVal es P rd D llift okT left W mem lab lineN) (hgs : ∀ m, m ∈ gs)
    (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal) {rel : ℕ → (Fin N → Fin q) → Prop}
    (hrel0 : ∀ j < (fibreDefs id rds).length, rel j = FoldRel D (fun _ _ => False) lab (fibreDefs id rds) j)
    (hrelT : ∀ i < nP, ∀ b l m c K, rel (tabIdx VC eH eG L0 i b l m c K) =
      fun z => okT i b l m c = true ∧ wordTab VC P rd D llift i b l (left m) c K z)
    {u : ℕ} (hu : u < es.length) (hrelE : ∀ x < u, ∀ c K, rel (termIdx VC B x c K) = termTab VC ok es D W lineN x c K)
    (c : Fin M.blocks) (K : Fin VC.classes) (z : Fin N → Fin q) :
    termTab VC ok es D W lineN u c K z ↔
      D z ∧ ∃ pc ∈ (termDef VC eH eG L0 B ok rds gs slotVal pairVal (termEntry es u) c K).1, ∀ j ∈ pc.2, rel j z := by
  unfold termDef termTab
  by_cases hok : ok (termEntry es u).2.1 c = true
  swap
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, false_and, List.not_mem_nil, and_false, exists_false]
  simp only [hok, ↓reduceIte, true_and]
  have hrel0' : ∀ z', rel 0 z' ↔ D z' := fun z' => by
    rw [hrel0 0 (by rw [length_fibreDefs]; omega)]
    exact foldRel_fibreDefs_dom id D (fun _ _ => False) lab _ z'
  have hrelN : ∀ j < (fibreDefs id (rds ++ [])).length,
      rel j = FoldRel D (fun _ _ => False) lab (fibreDefs id (rds ++ [])) j := by
    simpa only [List.append_nil] using hrel0
  have hread : ∀ {k : ℕ} (hk : k < rds.length) (read : (Fin N → Fin q) → Fin r),
      (∀ z, D z → read z ∈ (rds.getD k (0, [])).2) → (∀ z, D z → lab (rds.getD k (0, [])).1 z = read z) →
        ∀ (a : Fin r) {z : Fin N → Fin q}, D z → ((∀ j ∈ (readingPiece rds k a).2, rel j z) ↔ read z = a) := by
    intro k hk read hmem hlab a z hz
    have hg : rds.getD k (0, []) = rds[k] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
    exact rel_readingPiece rds [] D hrelN hk read (fun z hz => hg ▸ hmem z hz) (fun z hz => hg ▸ hlab z hz) a hz
  unfold termPieces
  rcases hn : (termEntry es u).1 with _ | ⟨a, k⟩ | ⟨i, k, b⟩ | ⟨x, y⟩ <;> dsimp only
  · -- the empty word
    simp only [iff_true_intro (termLine_of_leaf es lineN (Or.inl hn)), true_and]
    constructor
    · rintro ⟨hz, h⟩
      rw [hlaws.wNil u hu hn z hz] at h
      simp only [MoritaLines.leftOf, Option.bind_some] at h
      refine ⟨hz, ([], [0]), by rw [ite_eq_left h]; exact List.mem_singleton_self _, fun j hj => ?_⟩
      rw [List.mem_singleton] at hj
      subst hj
      exact (hrel0' z).mpr hz
    · rintro ⟨hz, pc, hpc, -⟩
      split_ifs at hpc with h
      · refine ⟨hz, ?_⟩
        rw [hlaws.wNil u hu hn z hz]
        simpa only [MoritaLines.leftOf, Option.bind_some] using h
      · exact absurd hpc List.not_mem_nil
  · -- a literal letter
    simp only [iff_true_intro (termLine_of_leaf es lineN (Or.inr ⟨a, k, hn⟩)), true_and]
    have hk := hshape.letterNode u hu a k hn
    have hinjS : ∀ x s : Fin (R.readerCount a), slotVal ⟨a, x⟩ = slotVal ⟨a, s⟩ ↔ x = s := fun x s => by
      constructor
      · intro h
        have e := hslotVal h
        rw [Sigma.mk.inj_iff] at e
        exact eq_of_heq e.2
      · rintro rfl
        rfl
    have hpiece : ∀ s, D z → ((∀ j ∈ (readingPiece rds k (slotVal ⟨a, s⟩)).2, rel j z) ↔
        lab (rds.getD k (0, [])).1 z = slotVal ⟨a, s⟩) := fun s hz =>
      hread hk (fun z => lab (rds.getD k (0, [])).1 z)
        (fun z hz => by
          obtain ⟨s₀, -, hm, hl⟩ := hlaws.wLetter u hu a k hn z hz
          rw [hl]
          exact hm) (fun _ _ => rfl) _ hz
    constructor
    · rintro ⟨hz, h⟩
      obtain ⟨s₀, hw, -, hl⟩ := hlaws.wLetter u hu a k hn z hz
      rw [hw] at h
      exact ⟨hz, readingPiece rds k (slotVal ⟨a, s₀⟩), List.mem_map.mpr ⟨s₀,
        List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using h⟩, rfl⟩, (hpiece _ hz).mpr hl⟩
    · rintro ⟨hz, pc, hpc, hj⟩
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hpc
      obtain ⟨s₀, hw, -, hl⟩ := hlaws.wLetter u hu a k hn z hz
      have e : s₀ = s := (hinjS s₀ s).mp (hl.symm.trans ((hpiece s hz).mp hj))
      refine ⟨hz, ?_⟩
      rw [hw, e]
      simpa using (List.mem_filter.mp hs).2
  · -- a node of the program
    obtain ⟨hi, hk⟩ := hshape.refNode u hu i k b hn
    have hpiece : ∀ m, D z → ((∀ j ∈ (readingPiece rds k (pairVal m)).2, rel j z) ↔ mem k z = m) := by
      intro m hz
      rw [hread hk (fun z => pairVal (mem k z)) (fun z hz => (hlaws.readRef u hu i k b hn z hz).1)
        (fun z hz => (hlaws.readRef u hu i k b hn z hz).2) _ hz]
      exact hpairVal.eq_iff
    rw [hlaws.liftRef u hu i k b hn, termLine_ref es lineN hn]
    constructor
    · rintro ⟨hli, hz, h⟩
      rw [hlaws.wRef u hu i k b hn z hz] at h
      refine ⟨hz, _, List.mem_map.mpr ⟨mem k z, hgs _, rfl⟩, fun j hj => ?_⟩
      rcases List.mem_append.mp hj with hj | hj
      · exact ((hpiece _ hz).mpr rfl) j hj
      · rw [List.mem_singleton] at hj
        subst hj
        rw [hrelT i hi]
        exact ⟨hlaws.okRef u hu i k b hn c hok hli z hz, hz, h⟩
    · rintro ⟨hz, pc, hpc, hall⟩
      obtain ⟨m, -, rfl⟩ := List.mem_map.mp hpc
      have e := (hpiece m hz).mp fun j hj => hall j (List.mem_append_left _ hj)
      have ht := hall _ (List.mem_append_right _ (List.mem_singleton_self _))
      rw [hrelT i hi] at ht
      have hli : lineN i := by
        by_contra hnl
        rw [hlaws.offRef _ _ _ _ _ hnl] at ht
        exact absurd ht.1 (by simp)
      refine ⟨hli, hz, ?_⟩
      rw [hlaws.wRef u hu i k b hn z hz, e]
      exact ht.2.2
  · -- a concatenation
    obtain ⟨hx, hy⟩ := hshape.catEarlier u hu x y hn
    obtain ⟨hoky, hokx⟩ := hlaws.okCat u hu x y hn c hok
    rw [hlaws.liftCat u hu x y hn, termLine_cat es lineN hn]
    constructor
    · rintro ⟨⟨hlx, hly⟩, hz, h⟩
      rw [hlaws.wCat u hu x y hn z hz] at h
      obtain ⟨K', h₁, h₂⟩ := (VC.append_iff _ _ _ _ c K (hlaws.closedCat u hu x y hn c hok z hz)
        (hlaws.congrCat u hu x y hn c hok z hz)).mp h
      obtain ⟨d, hd⟩ : ∃ d, VC.classOf (termEntry es y).2.2 d = some K' := by
        cases hl : M.leftOf (W y z) c with
        | none => rw [hl] at h₁; exact absurd h₁ (by simp)
        | some d => rw [hl, Option.bind_some] at h₁; exact ⟨d, h₁⟩
      refine ⟨hz, _, List.mem_map.mpr ⟨K', List.mem_finRange K', rfl⟩, fun j hj => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rw [hrelE y hy]
        exact ⟨hoky, hly, hz, h₁⟩
      · rw [hrelE x hx]
        exact ⟨hokx K' (VC.lift_eq _ d K' hd), hlx, hz, h₂⟩
    · rintro ⟨hz, pc, hpc, hall⟩
      obtain ⟨K', -, rfl⟩ := List.mem_map.mp hpc
      have h₁ := hall _ List.mem_cons_self
      have h₂ := hall _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hrelE y hy] at h₁
      rw [hrelE x hx] at h₂
      refine ⟨⟨h₂.2.1, h₁.2.1⟩, hz, ?_⟩
      rw [hlaws.wCat u hu x y hn z hz]
      exact (VC.append_iff _ _ _ _ c K (hlaws.closedCat u hu x y hn c hok z hz)
        (hlaws.congrCat u hu x y hn c hok z hz)).mpr ⟨K', h₁.2.2.2, h₂.2.2.2⟩

/-- **The relation of the fold at the index of a key of an entry is the table of the entry** (Section 12):
under the shape and the laws of the term, for a fold with the definitions of the term at `B`, whose relations at the
fibres of the readings, placed first, are those of the fibres and at the word tables of the first `nP` nodes are the
tables of their keys at the keys satisfying their condition. -/
theorem termDefs_rel (hB : (fibreDefs id rds).length ≤ B) (hL0 : L0 + nP * tabWidth VC nH nG ≤ B)
    (hshape : TermShape rds es nP) (hlaws : TermLaws VC ok rds slotVal pairVal es P rd D llift okT left W mem lab lineN)
    (hgs : ∀ m, m ∈ gs) (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal)
    {pre : FoldDefs r}
    (hpre : ∀ j (hj : j < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length),
      ∃ h' : B + j < pre.length, pre[B + j] = (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es)[j])
    (hrel0 : ∀ j < (fibreDefs id rds).length,
      FoldRel D (fun _ _ => False) lab pre j = FoldRel D (fun _ _ => False) lab (fibreDefs id rds) j)
    (hrelT : ∀ i < nP, ∀ b l m c K, FoldRel D (fun _ _ => False) lab pre (tabIdx VC eH eG L0 i b l m c K) =
      fun z => okT i b l m c = true ∧ wordTab VC P rd D llift i b l (left m) c K z) :
    ∀ u < es.length, ∀ c K,
      FoldRel D (fun _ _ => False) lab pre (termIdx VC B u c K) = termTab VC ok es D W lineN u c K := by
  have H := termDefs_denotesAt_pre VC eH eG L0 B ok rds gs slotVal pairVal es nP D lab hB hL0 hshape hpre
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
      intro hu c K
      have hj : ((finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)) : ℕ) < termWidth VC :=
        (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)).isLt
      have hx : u * termWidth VC + (finProdFinEquiv (c, K) : Fin (M.blocks * VC.classes)) <
          (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length := by
        rw [length_termDefs]
        have h' : (u + 1) * termWidth VC ≤ es.length * termWidth VC := Nat.mul_le_mul_right _ hu
        rw [Nat.succ_mul] at h'
        omega
      funext z
      apply propext
      have hun := H.union _ hx (termDefs_fibre VC eH eG L0 B ok rds gs slotVal pairVal es _ hx) z
      rw [getElem_termDefs VC eH eG L0 B ok rds gs slotVal pairVal es hu c K hx, ← Nat.add_assoc] at hun
      change FoldRel D (fun _ _ => False) lab pre (termIdx VC B u c K) z ↔ _ at hun
      rw [hun]
      exact (termDef_union VC eH eG L0 B ok rds gs slotVal pairVal es nP P rd D llift okT left W mem lab lineN hshape
        hlaws hgs hslotVal hpairVal hrel0 hrelT hu (fun x hx c K => ih x hx (lt_trans hx hu) c K) c K z).symm

open SymPlGH in
/-- **The relations of the fold at the definitions of a term are preserved** (the proof of Lemma 14.36) when the tables
of the entries are, at the keys satisfying the condition with line nodes below. -/
theorem termDefs_rel_preserved {pre : FoldDefs r} {op : Fin q → Fin q → Fin q → Fin q}
    (hrel : ∀ u < es.length, ∀ c K,
      FoldRel D (fun _ _ => False) lab pre (termIdx VC B u c K) = termTab VC ok es D W lineN u c K)
    (hpres : ∀ u < es.length, ∀ c K, ok (termEntry es u).2.1 c = true → TermLine es lineN u →
      PreservesRelation op fun z => D z ∧ (M.leftOf (W u z) c).bind (VC.classOf (termEntry es u).2.2) = some K) :
    ∀ j < (termDefs VC eH eG L0 B ok rds gs slotVal pairVal es).length,
      PreservesRelation op (FoldRel D (fun _ _ => False) lab pre (B + j)) := by
  intro j hj
  rw [length_termDefs] at hj
  obtain ⟨u, c, K, hu, rfl⟩ := exists_termKey_of_lt VC hj
  rw [← Nat.add_assoc]
  change PreservesRelation op (FoldRel D (fun _ _ => False) lab pre (termIdx VC B u c K))
  rw [hrel u hu c K]
  intro z₁ z₂ z₃ h₁ h₂ h₃
  exact ⟨h₁.1, h₁.2.1, hpres u hu c K h₁.1 h₁.2.1 _ _ _ ⟨h₁.2.2.1, h₁.2.2.2⟩ ⟨h₂.2.2.1, h₂.2.2.2⟩
    ⟨h₃.2.2.1, h₃.2.2.2⟩⟩

end Sem

/-! ## The term of one node of the program -/

section Single

variable {T : LiftedLetters R n H} {M : MoritaLines R laws} (VC : WordClasses T M) {G : Type} {nH nG : ℕ}
  (eH : H ≃ Fin nH) (eG : G ≃ Fin nG) (L0 B : ℕ) (ok : H → Fin M.blocks → Bool) {r : ℕ}
  (rds : List (ℕ × List (Fin r))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r) (nP : ℕ) {N q : ℕ}
  (P : DecoProgram) (rd : (Fin N → Fin q) → DecoReading R) (D : (Fin N → Fin q) → Prop) (llift : ℕ → Bool → H → H)
  (okT : ℕ → Bool → H → G → Fin M.blocks → Bool) (left : G → R.Perms) (mem : ℕ → (Fin N → Fin q) → G)
  (lab : ℕ → (Fin N → Fin q) → Fin r) (lineN : ℕ → Prop)
  (i k : ℕ) (b : Bool) (l : H)

/-- The selected word of the term of one node of the program. -/
def singleWord (_ : ℕ) (z : Fin N → Fin q) : SelWord R := DecoSel.den P (rd z) (.ref i (left (mem k z)) b)

end Single

end SymPlGH.Evaluation.Odd.Record
