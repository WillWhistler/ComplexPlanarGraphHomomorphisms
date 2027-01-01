module

public import SymPlGH.Even.Direct.KeySLP

/-!
# Pairs of nodes of the straight-line program of the keys

Lemma 14.34.

A word of keys is kept by two nodes: one reading the word and one reading it pointwise in the other orientation
(`PairOK`). Then the concatenation, a subword, the reversal (the reversed dual order of the other node), the empty word
and the two sources are pairs again, a word read in the other orientation is the pair exchanged (`pairFlip`), and a
word repeated `n` times is written by doubling from the leading bit of `n` (`pairRep`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.OrbitKeys

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct SymPlGH.Record.Direct.KeyRuns

/-! ## Keys read in the other orientation -/

/-- Flipping keys with the flag `false` leaves them unchanged. -/
@[simp] theorem flipKeys_false (l : List (ℕ × Bool)) : flipKeys false l = l := by
  simp [flipKeys]

/-- Flipping keys commutes with concatenation. -/
theorem flipKeys_append (b : Bool) (l l' : List (ℕ × Bool)) :
    flipKeys b (l ++ l') = flipKeys b l ++ flipKeys b l' := by
  simp [flipKeys]

/-- Flipping keys twice flips by the exclusive or. -/
theorem flipKeys_flipKeys (b c : Bool) (l : List (ℕ × Bool)) : flipKeys b (flipKeys c l) = flipKeys (xor b c) l := by
  simp only [flipKeys, List.map_map, Function.comp_def]
  refine List.map_congr_left fun k _ => ?_
  cases b <;> cases c <;> cases k.2 <;> rfl

/-- Flipping keys commutes with taking a prefix. -/
theorem flipKeys_take (b : Bool) (n : ℕ) (l : List (ℕ × Bool)) : flipKeys b (l.take n) = (flipKeys b l).take n := by
  simp [flipKeys, List.map_take]

/-- Flipping keys commutes with dropping a prefix. -/
theorem flipKeys_drop (b : Bool) (n : ℕ) (l : List (ℕ × Bool)) : flipKeys b (l.drop n) = (flipKeys b l).drop n := by
  simp [flipKeys, List.map_drop]

/-- Flipping keys commutes with reversal. -/
theorem flipKeys_reverse (b : Bool) (l : List (ℕ × Bool)) : flipKeys b l.reverse = (flipKeys b l).reverse := by
  simp [flipKeys, List.map_reverse]

/-- Dualizing keys is flipping and reversing them. -/
theorem dualKeys_eq (l : List (ℕ × Bool)) : dualKeys l = (flipKeys true l).reverse := by
  simp only [dualKeys, flipKeys]
  congr 1

/-! ## The key words of the nodes -/

/-- **The key word of a node** of a list of nodes over the sources `P` and `Rk` (`[]` off the list). -/
def kw (P Rk : List (ℕ × Bool)) (ns : List KNode) (i : ℕ) : List (ℕ × Bool) := (slpReadsOf P Rk ns).getD i []

variable {P Rk : List (ℕ × Bool)}

/-- The key word of an old node is unchanged by appending nodes. -/
theorem kw_append (ns more : List KNode) {i : ℕ} (hi : i < ns.length) :
    kw P Rk (ns ++ more) i = kw P Rk ns i := by
  obtain ⟨m, hm⟩ := slpReadsOf_prefix P Rk ns more
  unfold kw
  rw [hm, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hi)]

/-- The key word of an appended node is its read. -/
theorem kw_snoc (ns : List KNode) (n : KNode) :
    kw P Rk (ns ++ [n]) ns.length = readKNode P Rk (slpReadsOf P Rk ns) n := by
  unfold kw
  rw [slpReadsOf_append_singleton, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  simp

/-- The word of an earlier node read by a node. -/
theorem getD_slpReadsOf (ns : List KNode) (u : ℕ) : (slpReadsOf P Rk ns).getD u [] = kw P Rk ns u := rfl

/-- **A pair of nodes for a word of keys**: the first reads the word, the second reads it pointwise in the other
orientation. -/
def PairOK (P Rk : List (ℕ × Bool)) (ns : List KNode) (x : ℕ × ℕ) (X : List (ℕ × Bool)) : Prop :=
  x.1 < ns.length ∧ x.2 < ns.length ∧ kw P Rk ns x.1 = X ∧ kw P Rk ns x.2 = flipKeys true X

/-- An admissible pair stays admissible after appending nodes. -/
theorem PairOK.append {ns : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (h : PairOK P Rk ns x X)
    (more : List KNode) : PairOK P Rk (ns ++ more) x X :=
  ⟨by have := h.1; simp; omega, by have := h.2.1; simp; omega, by rw [kw_append _ _ h.1, h.2.2.1],
    by rw [kw_append _ _ h.2.1, h.2.2.2]⟩

/-- A pair read in the other orientation when flagged: the two nodes exchanged. -/
def pairFlip (b : Bool) (x : ℕ × ℕ) : ℕ × ℕ := if b then (x.2, x.1) else x

/-- Flipping an admissible pair flips its keys. -/
theorem PairOK.flip {ns : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (h : PairOK P Rk ns x X) (b : Bool) :
    PairOK P Rk ns (pairFlip b x) (flipKeys b X) := by
  cases b
  · simpa [pairFlip] using h
  · refine ⟨h.2.1, h.1, h.2.2.2, ?_⟩
    simp only [pairFlip, ↓reduceIte]
    rw [h.2.2.1, flipKeys_flipKeys]
    simp

/-- **Two nodes pushed**, and their pair. -/
def push2 (ns : List KNode) (a b : KNode) : List KNode × (ℕ × ℕ) := (ns ++ [a, b], (ns.length, ns.length + 1))

/-- Pushing a pair extends the node list. -/
theorem push2_ext (ns : List KNode) (a b : KNode) : ∃ e, (push2 ns a b).1 = ns ++ e := ⟨[a, b], rfl⟩

/-- The words of two pushed nodes. -/
theorem kw_push2 (ns : List KNode) (a b : KNode) :
    kw P Rk (push2 ns a b).1 (push2 ns a b).2.1 = readKNode P Rk (slpReadsOf P Rk ns) a ∧
      kw P Rk (push2 ns a b).1 (push2 ns a b).2.2 = readKNode P Rk (slpReadsOf P Rk (ns ++ [a])) b := by
  have e : ns ++ [a, b] = (ns ++ [a]) ++ [b] := by simp
  refine ⟨?_, ?_⟩
  · simp only [push2]
    rw [e, kw_append _ _ (by simp), kw_snoc]
  · simp only [push2]
    rw [e, show ns.length + 1 = (ns ++ [a]).length by simp, kw_snoc]

/-- The word of an earlier node is kept after one more node. -/
theorem kw_snoc_old (ns : List KNode) (a : KNode) {u : ℕ} (hu : u < ns.length) :
    (slpReadsOf P Rk (ns ++ [a])).getD u [] = kw P Rk ns u := by
  rw [getD_slpReadsOf, kw_append _ _ hu]

/-! ## The operations on pairs -/

/-- **The concatenation of two pairs.** -/
def pairCat (ns : List KNode) (x y : ℕ × ℕ) : List KNode × (ℕ × ℕ) := push2 ns (.cat x.1 y.1) (.cat x.2 y.2)

/-- The concatenation of two admissible pairs reads the concatenated keys. -/
theorem pairCat_ok {ns : List KNode} {x y : ℕ × ℕ} {X Y : List (ℕ × Bool)} (hx : PairOK P Rk ns x X)
    (hy : PairOK P Rk ns y Y) : PairOK P Rk (pairCat ns x y).1 (pairCat ns x y).2 (X ++ Y) := by
  obtain ⟨k1, k2⟩ := kw_push2 (P := P) (Rk := Rk) ns (.cat x.1 y.1) (.cat x.2 y.2)
  refine ⟨by simp [pairCat, push2], by simp [pairCat, push2], ?_, ?_⟩
  · rw [pairCat, k1]
    simp only [readKNode, getD_slpReadsOf, hx.2.2.1, hy.2.2.1]
  · rw [pairCat, k2]
    simp only [readKNode, kw_snoc_old _ _ hx.2.1, kw_snoc_old _ _ hy.2.1, hx.2.2.2, hy.2.2.2, flipKeys_append]

/-- **A subword of a pair**: the letters `k ≤ i < k + n`. -/
def pairSub (ns : List KNode) (x : ℕ × ℕ) (k n : ℕ) : List KNode × (ℕ × ℕ) := push2 ns (.sub x.1 k n) (.sub x.2 k n)

/-- The sub pair of an admissible pair reads the slice of its keys. -/
theorem pairSub_ok {ns : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (hx : PairOK P Rk ns x X) (k n : ℕ) :
    PairOK P Rk (pairSub ns x k n).1 (pairSub ns x k n).2 ((X.drop k).take n) := by
  obtain ⟨k1, k2⟩ := kw_push2 (P := P) (Rk := Rk) ns (.sub x.1 k n) (.sub x.2 k n)
  refine ⟨by simp [pairSub, push2], by simp [pairSub, push2], ?_, ?_⟩
  · rw [pairSub, k1]
    simp only [readKNode, getD_slpReadsOf, hx.2.2.1]
  · rw [pairSub, k2]
    simp only [readKNode, kw_snoc_old _ _ hx.2.1, hx.2.2.2, flipKeys_take, flipKeys_drop]

/-- **The reversal of a pair**: the reversed dual order of each node of the other. -/
def pairRev (ns : List KNode) (x : ℕ × ℕ) : List KNode × (ℕ × ℕ) := push2 ns (.dual x.2) (.dual x.1)

/-- The dual pair of an admissible pair reads the reversed keys. -/
theorem pairRev_ok {ns : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (hx : PairOK P Rk ns x X) :
    PairOK P Rk (pairRev ns x).1 (pairRev ns x).2 X.reverse := by
  obtain ⟨k1, k2⟩ := kw_push2 (P := P) (Rk := Rk) ns (.dual x.2) (.dual x.1)
  refine ⟨by simp [pairRev, push2], by simp [pairRev, push2], ?_, ?_⟩
  · rw [pairRev, k1]
    simp only [readKNode, getD_slpReadsOf, hx.2.2.2, dualKeys_eq, flipKeys_flipKeys]
    simp
  · rw [pairRev, k2]
    simp only [readKNode, kw_snoc_old _ _ hx.1, hx.2.2.1, dualKeys_eq, flipKeys_reverse]

/-- **The empty pair.** -/
def pairEmpty (ns : List KNode) : List KNode × (ℕ × ℕ) := push2 ns .empty .empty

/-- The empty pair reads no keys. -/
theorem pairEmpty_ok (ns : List KNode) : PairOK P Rk (pairEmpty ns).1 (pairEmpty ns).2 [] := by
  obtain ⟨k1, k2⟩ := kw_push2 (P := P) (Rk := Rk) ns .empty .empty
  refine ⟨by simp [pairEmpty, push2], by simp [pairEmpty, push2], ?_, ?_⟩
  · rw [pairEmpty, k1]
    rfl
  · rw [pairEmpty, k2]
    rfl

/-- **The sources**: the port places and the copies of first letters, each with the other orientation. -/
def sourceNodes : List KNode := [.ports false, .ports true, .reps false, .reps true]

/-- The source pair reads the ports. -/
theorem ports_ok : PairOK P Rk sourceNodes (0, 1) P := by
  refine ⟨by simp [sourceNodes], by simp [sourceNodes], ?_, ?_⟩ <;> simp [kw, sourceNodes, slpReadsOf, readKNode]

/-- The representative pair reads the representatives. -/
theorem reps_ok : PairOK P Rk sourceNodes (2, 3) Rk := by
  refine ⟨by simp [sourceNodes], by simp [sourceNodes], ?_, ?_⟩ <;> simp [kw, sourceNodes, slpReadsOf, readKNode]

/-! ## A pair repeated by doubling -/

/-- One binary digit of the repetition: the word doubled, and one more copy for the digit `1`. -/
def repBit (x : ℕ × ℕ) (st : List KNode × (ℕ × ℕ)) (b : Bool) : List KNode × (ℕ × ℕ) :=
  if b then pairCat (pairCat st.1 st.2 st.2).1 (pairCat st.1 st.2 st.2).2 x else pairCat st.1 st.2 st.2

/-- **A pair repeated `n` times**, by doubling from the leading bit of `n`. -/
def pairRep (ns : List KNode) (x : ℕ × ℕ) (n : ℕ) : List KNode × (ℕ × ℕ) :=
  n.bits.reverse.foldl (repBit x) (pairEmpty ns)

/-- One repetition bit keeps the pair reading the repeated keys. -/
theorem repBit_ok {x : ℕ × ℕ} {X : List (ℕ × Bool)} {st : List KNode × (ℕ × ℕ)} {m : ℕ}
    (hx : PairOK P Rk st.1 x X) (hst : PairOK P Rk st.1 st.2 (List.replicate m X).flatten) (b : Bool) :
    PairOK P Rk (repBit x st b).1 (repBit x st b).2
      (List.replicate (2 * m + if b then 1 else 0) X).flatten ∧
      ∃ e, (repBit x st b).1 = st.1 ++ e := by
  have hd := pairCat_ok hst hst
  have hrep : (List.replicate (2 * m) X).flatten = (List.replicate m X).flatten ++ (List.replicate m X).flatten := by
    rw [two_mul, List.replicate_add, List.flatten_append]
  cases b
  · refine ⟨by simpa [repBit, hrep] using hd, ⟨_, rfl⟩⟩
  · have hx' := hx.append [KNode.cat st.2.1 st.2.1, KNode.cat st.2.2 st.2.2]
    have hc := pairCat_ok hd hx'
    refine ⟨?_, ⟨[KNode.cat st.2.1 st.2.1, KNode.cat st.2.2 st.2.2, KNode.cat st.1.length x.1,
      KNode.cat (st.1.length + 1) x.2], by simp [repBit, pairCat, push2]⟩⟩
    simp only [repBit, ↓reduceIte]
    rw [show 2 * m + 1 = 2 * m + 1 from rfl, List.replicate_succ', List.flatten_append, List.flatten_singleton, hrep]
    exact hc

/-- Folding the repetition bits keeps the pair reading the repeated keys. -/
theorem foldl_repBit_ok {x : ℕ × ℕ} {X : List (ℕ × Bool)} :
    ∀ (bs : List Bool) (st : List KNode × (ℕ × ℕ)) (m : ℕ), PairOK P Rk st.1 x X →
      PairOK P Rk st.1 st.2 (List.replicate m X).flatten →
      PairOK P Rk (bs.foldl (repBit x) st).1 (bs.foldl (repBit x) st).2
        (List.replicate (bs.foldl (fun m b => 2 * m + if b then 1 else 0) m) X).flatten ∧
        ∃ e, (bs.foldl (repBit x) st).1 = st.1 ++ e
  | [], st, m, _, hst => ⟨hst, [], by simp⟩
  | b :: bs, st, m, hx, hst => by
      obtain ⟨h1, e1, he1⟩ := repBit_ok hx hst b
      have hx' : PairOK P Rk (repBit x st b).1 x X := by rw [he1]; exact hx.append e1
      obtain ⟨h2, e2, he2⟩ := foldl_repBit_ok bs (repBit x st b) _ hx' h1
      exact ⟨h2, e1 ++ e2, by rw [List.foldl_cons, he2, he1, List.append_assoc]⟩

/-- The binary digits read from the leading one give the number back. -/
theorem foldl_bits_reverse (n : ℕ) : n.bits.reverse.foldl (fun m b => 2 * m + if b then 1 else 0) 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n h ih =>
      rw [Nat.bits_append_bit _ _ h, List.reverse_cons, List.foldl_append, ih]
      cases b <;> simp [Nat.bit]

/-- **A pair repeated `n` times reads the word repeated `n` times.** -/
theorem pairRep_ok {ns : List KNode} {x : ℕ × ℕ} {X : List (ℕ × Bool)} (hx : PairOK P Rk ns x X) (n : ℕ) :
    PairOK P Rk (pairRep ns x n).1 (pairRep ns x n).2 (List.replicate n X).flatten ∧
      ∃ e, (pairRep ns x n).1 = ns ++ e := by
  have h0 := pairEmpty_ok (P := P) (Rk := Rk) ns
  have hx0 : PairOK P Rk (pairEmpty ns).1 x X := hx.append _
  obtain ⟨h1, e, he⟩ := foldl_repBit_ok n.bits.reverse (pairEmpty ns) 0 hx0 (by simpa using h0)
  rw [foldl_bits_reverse] at h1
  exact ⟨h1, [KNode.empty, KNode.empty] ++ e, by rw [pairRep, he]; simp [pairEmpty, push2]⟩

end SymPlGH.Record.Direct.OrbitKeys
