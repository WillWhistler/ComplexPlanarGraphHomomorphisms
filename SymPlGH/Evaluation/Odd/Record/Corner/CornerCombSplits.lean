module

public import SymPlGH.Evaluation.Odd.Record.Corner.CornerComb

/-!
# The compressed corner algebras along a comb: the layout of the keys and the splits of the extra keys

Lemma 15.24 (a moving list of one letter splits the receiver and passes the letter across its
children in sequence; the parent corner and word are included in their child products, the restricted
passage is used, then the child actions; the schemes of a join).

The keys of a node of a comb are its static keys, the identity, its candidate keys, its passage keys (`piList`), the
products of its flagged members with the passage keys (`derList`) and, at a letter, the line-inserted copies of the
identity, of the actions of its members and of its passage keys (`lineList`). The index functions of `CornerComb`
read these lists (`getD_node_one`, `getD_node_pi`, `getD_node_der`, `getD_line_one`, `getD_line_act`,
`getD_line_pi`).

`combSchemes_splits`: **the schemes `combSchemes` split the extra keys of a join** `K = A B` of a comb (`SchemeSplits`)
when the candidate keys split into the products of the left child and the actions of the letter, and the passage keys
of the node into those of the left child and of the letter (the receiver split).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

/-! ## Lists of keys -/

section Lists

/-- The values of `finRange n` are `range n`. -/
theorem map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

/-- The entry of a concatenation of blocks of one length. -/
theorem getD_flatMap_uniform {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (hf : ∀ a, (f a).length = k)
    (i j : ℕ) (hi : i < l.length) (hj : j < k) (x : β) :
    (l.flatMap f).getD (i * k + j) x = (f l[i]).getD j x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by rw [hf]; exact hj)]
      rfl
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      rw [List.getD_append_right _ _ _ _ (by rw [hf]; nlinarith), hf,
        show (i + 1) * k + j - k = i * k + j by rw [Nat.succ_mul]; omega, ih i hi']
      rfl

/-- A list flattened with blocks of length `k` has length `|l| k`. -/
theorem length_flatMap_uniform {α β : Type} (l : List α) (f : α → List β) (k : ℕ) (hf : ∀ a, (f a).length = k) :
    (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons, Nat.succ_mul]; omega

variable {M : Type} [Zero M] {p d : ℕ}

/-- **The passage keys of a node**: `Π a k' k` at `(a d + k') d + k`. -/
def piList (Pi : Fin p → Fin d → Fin d → M) : List M :=
  (List.finRange p).flatMap fun a => (List.finRange d).flatMap fun k' => (List.finRange d).map fun k => Pi a k' k

omit [Zero M] in
/-- The projection list has `nPi d p` entries. -/
theorem length_piList (Pi : Fin p → Fin d → Fin d → M) : (piList Pi).length = nPi d p := by
  unfold piList nPi
  rw [length_flatMap_uniform _ _ (d * d) fun a => by
    rw [length_flatMap_uniform _ _ d fun k' => by simp]; simp, List.length_finRange, Nat.mul_assoc]

/-- The projection list has `Pi a k' k` at position `a d d + k' d + k`. -/
theorem getD_piList (Pi : Fin p → Fin d → Fin d → M) (a : Fin p) (k' k : Fin d) :
    (piList Pi).getD (a * d * d + k' * d + k) 0 = Pi a k' k := by
  unfold piList
  rw [show (a : ℕ) * d * d + k' * d + k = a * (d * d) + (k' * d + k) by ring]
  rw [getD_flatMap_uniform _ _ (d * d) (fun a => by rw [length_flatMap_uniform _ _ d fun k' => by simp]; simp)
      a (k' * d + k) (by simp) (by nlinarith [k'.isLt, k.isLt]),
    getD_flatMap_uniform _ _ d (fun k' => by simp) k' k (by simp) k.isLt]
  simp

/-- **The products of the flagged members with the passage keys**: `D e a k' g` at `e (p d d) + (a d + k') d + g`. -/
def derList {n : ℕ} (Dr : Fin n → Fin p → Fin d → Fin d → M) : List M :=
  (List.finRange n).flatMap fun e => piList (Dr e)

omit [Zero M] in
/-- The derived list has `n · nPi d p` entries. -/
theorem length_derList {n : ℕ} (Dr : Fin n → Fin p → Fin d → Fin d → M) : (derList Dr).length = n * nPi d p := by
  unfold derList
  rw [length_flatMap_uniform _ _ (nPi d p) fun e => length_piList _, List.length_finRange]

/-- The entries of the derived list. -/
theorem getD_derList {n : ℕ} (Dr : Fin n → Fin p → Fin d → Fin d → M) (e : Fin n) (a : Fin p) (k' g : Fin d) :
    (derList Dr).getD (e * nPi d p + (a * d * d + k' * d + g)) 0 = Dr e a k' g := by
  have hlt : (a : ℕ) * d * d + k' * d + g < nPi d p := by
    unfold nPi
    have h1 : (k' : ℕ) * d + g < d * d := by nlinarith [k'.isLt, g.isLt]
    have h2 : ((a : ℕ) + 1) * (d * d) ≤ p * (d * d) := Nat.mul_le_mul_right _ a.isLt
    calc (a : ℕ) * d * d + k' * d + g = a * (d * d) + (k' * d + g) := by ring
      _ < a * (d * d) + d * d := by omega
      _ = (a + 1) * (d * d) := by ring
      _ ≤ p * (d * d) := h2
      _ = p * d * d := by ring
  unfold derList
  rw [getD_flatMap_uniform _ _ (nPi d p) (fun e => length_piList _) e _ (by simp) hlt]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  exact getD_piList _ a k' g

/-- **The line-inserted keys of a letter**: the copies `L1 s s'` of the identity at `s c + s'`, then the copies
`LA s s' k'` of the actions of the members at `(s c + s') d + k'`, then the copies `LP s s' a k'' k'` of the passage
keys at `(s c + s') (p d d) + (a d + k'') d + k'`. -/
def lineList {c : ℕ} (L1 : Fin c → Fin c → M) (LA : Fin c → Fin c → Fin d → M)
    (LP : Fin c → Fin c → Fin p → Fin d → Fin d → M) : List M :=
  ((List.finRange c).flatMap fun s => (List.finRange c).map fun s' => L1 s s') ++
    (((List.finRange c).flatMap fun s => (List.finRange c).flatMap fun s' => (List.finRange d).map fun k' =>
      LA s s' k') ++
    ((List.finRange c).flatMap fun s => (List.finRange c).flatMap fun s' => piList (LP s s')))

/-- The unit entries of the line list. -/
theorem getD_lineList_one {c : ℕ} (L1 : Fin c → Fin c → M) (LA : Fin c → Fin c → Fin d → M)
    (LP : Fin c → Fin c → Fin p → Fin d → Fin d → M) (s s' : Fin c) :
    (lineList L1 LA LP).getD (s * c + s') 0 = L1 s s' := by
  have hlen : ((List.finRange c).flatMap fun s => (List.finRange c).map fun s' => L1 s s').length = c * c := by
    rw [length_flatMap_uniform _ _ c fun s => by simp, List.length_finRange]
  have hlt : (s : ℕ) * c + s' < c * c := by nlinarith [s.isLt, s'.isLt]
  unfold lineList
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hlt),
    getD_flatMap_uniform _ _ c (fun s => by simp) s s' (by simp) s'.isLt]
  simp

/-- The action entries of the line list. -/
theorem getD_lineList_act {c : ℕ} (L1 : Fin c → Fin c → M) (LA : Fin c → Fin c → Fin d → M)
    (LP : Fin c → Fin c → Fin p → Fin d → Fin d → M) (s s' : Fin c) (k' : Fin d) :
    (lineList L1 LA LP).getD (c * c + ((s * c + s') * d + k')) 0 = LA s s' k' := by
  have hlen1 : ((List.finRange c).flatMap fun s => (List.finRange c).map fun s' => L1 s s').length = c * c := by
    rw [length_flatMap_uniform _ _ c fun s => by simp, List.length_finRange]
  have hlen2 : ((List.finRange c).flatMap fun s => (List.finRange c).flatMap fun s' =>
      (List.finRange d).map fun k' => LA s s' k').length = c * (c * d) := by
    rw [length_flatMap_uniform _ _ (c * d) fun s => by
      rw [length_flatMap_uniform _ _ d fun s' => by simp]; simp, List.length_finRange]
  have hsc : (s : ℕ) * c + s' < c * c := by nlinarith [s.isLt, s'.isLt]
  have hlt : ((s : ℕ) * c + s') * d + k' < c * (c * d) := by
    have h1 : (((s : ℕ) * c + s') + 1) * d ≤ (c * c) * d := Nat.mul_le_mul_right _ hsc
    have h2 : ((s : ℕ) * c + s') * d + k' < (((s : ℕ) * c + s') + 1) * d := by
      rw [Nat.succ_mul]; exact Nat.add_lt_add_left k'.isLt _
    calc ((s : ℕ) * c + s') * d + k' < (((s : ℕ) * c + s') + 1) * d := h2
      _ ≤ c * c * d := h1
      _ = c * (c * d) := by ring
  unfold lineList
  rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ (by rw [hlen2]; exact hlt)]
  rw [show ((s : ℕ) * c + s') * d + k' = s * (c * d) + (s' * d + k') by ring,
    getD_flatMap_uniform _ _ (c * d) (fun s => by rw [length_flatMap_uniform _ _ d fun s' => by simp]; simp) s
      (s' * d + k') (by simp) (by nlinarith [s'.isLt, k'.isLt]),
    getD_flatMap_uniform _ _ d (fun s' => by simp) s' k' (by simp) k'.isLt]
  simp

/-- The projection entries of the line list. -/
theorem getD_lineList_pi {c : ℕ} (L1 : Fin c → Fin c → M) (LA : Fin c → Fin c → Fin d → M)
    (LP : Fin c → Fin c → Fin p → Fin d → Fin d → M) (s s' : Fin c) (a : Fin p) (k'' k' : Fin d) :
    (lineList L1 LA LP).getD (c * c + c * c * d + ((s * c + s') * nPi d p + ((a * d + k'') * d + k'))) 0 =
      LP s s' a k'' k' := by
  have hlen1 : ((List.finRange c).flatMap fun s => (List.finRange c).map fun s' => L1 s s').length = c * c := by
    rw [length_flatMap_uniform _ _ c fun s => by simp, List.length_finRange]
  have hlen2 : ((List.finRange c).flatMap fun s => (List.finRange c).flatMap fun s' =>
      (List.finRange d).map fun k' => LA s s' k').length = c * c * d := by
    rw [length_flatMap_uniform _ _ (c * d) fun s => by
      rw [length_flatMap_uniform _ _ d fun s' => by simp]; simp, List.length_finRange, Nat.mul_assoc]
  have hpi : ((a : ℕ) * d + k'') * d + k' < nPi d p := by
    have := getD_piList (M := ℕ) (fun _ _ _ => 1) a k'' k'
    have hlt : (a : ℕ) * d * d + k'' * d + k' < nPi d p := by
      unfold nPi
      have h1 : (k'' : ℕ) * d + k' < d * d := by nlinarith [k''.isLt, k'.isLt]
      have h2 : ((a : ℕ) + 1) * (d * d) ≤ p * (d * d) := Nat.mul_le_mul_right _ a.isLt
      calc (a : ℕ) * d * d + k'' * d + k' = a * (d * d) + (k'' * d + k') := by ring
        _ < a * (d * d) + d * d := by omega
        _ = (a + 1) * (d * d) := by ring
        _ ≤ p * (d * d) := h2
        _ = p * d * d := by ring
    calc ((a : ℕ) * d + k'') * d + k' = a * d * d + k'' * d + k' := by ring
      _ < nPi d p := hlt
  unfold lineList
  rw [List.getD_append_right _ _ _ _ (by rw [hlen1]; omega), hlen1,
    List.getD_append_right _ _ _ _ (by rw [hlen2]; omega), hlen2,
    show c * c + c * c * d + ((s * c + s') * nPi d p + ((a * d + k'') * d + k')) - c * c - c * c * d =
      s * (c * nPi d p) + (s' * nPi d p + ((a * d + k'') * d + k')) by
        rw [Nat.sub_sub, Nat.add_sub_cancel_left]; ring,
    getD_flatMap_uniform _ _ (c * nPi d p) (fun s => by
      rw [length_flatMap_uniform _ _ (nPi d p) fun s' => length_piList _]; simp) s _ (by simp)
      (by
        have h1 : ((s' : ℕ) + 1) * nPi d p ≤ c * nPi d p := Nat.mul_le_mul_right _ s'.isLt
        rw [Nat.succ_mul] at h1
        omega),
    getD_flatMap_uniform _ _ (nPi d p) (fun s' => length_piList _) s' _ (by simp) hpi]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  rw [show ((a : ℕ) * d + k'') * d + k' = a * d * d + k'' * d + k' by ring]
  exact getD_piList _ a k'' k'

variable [One M]

/-- **The keys of a node**: its static keys, the identity, its candidate keys, its passage keys, the products of its
flagged members with the passage keys, and its line-inserted keys (at a letter; empty otherwise). -/
def nodeList {n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M) (Dr : Fin n → Fin p → Fin d → Fin d → M)
    (Ls : List M) : List M :=
  S ++ (1 :: (C ++ piList Pi)) ++ derList Dr ++ Ls

/-- The unit entries of the node list. -/
theorem getD_nodeList_one {n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) :
    (nodeList S C Pi Dr Ls).getD S.length 0 = 1 := by
  unfold nodeList
  rw [List.getD_append _ _ _ _ (by simp), List.getD_append _ _ _ _ (by simp), List.getD_append_right _ _ _ _ le_rfl,
    Nat.sub_self]
  rfl

/-- The projection entries of the node list. -/
theorem getD_nodeList_pi {n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) (a : Fin p) (k' k : Fin d) :
    (nodeList S C Pi Dr Ls).getD (piIdx d S.length C.length a k' k) 0 = Pi a k' k := by
  have hpi : (a : ℕ) * d * d + k' * d + k < nPi d p := by
    unfold nPi
    have h1 : (k' : ℕ) * d + k < d * d := by nlinarith [k'.isLt, k.isLt]
    have h2 : ((a : ℕ) + 1) * (d * d) ≤ p * (d * d) := Nat.mul_le_mul_right _ a.isLt
    calc (a : ℕ) * d * d + k' * d + k = a * (d * d) + (k' * d + k) := by ring
      _ < a * (d * d) + d * d := by omega
      _ = (a + 1) * (d * d) := by ring
      _ ≤ p * (d * d) := h2
      _ = p * d * d := by ring
  have hidx : piIdx d S.length C.length a k' k = S.length + ((C.length + (a * d * d + k' * d + k)) + 1) := by
    unfold piIdx; ring
  unfold nodeList
  rw [hidx, List.getD_append _ _ _ _ (by simp [length_piList]; omega),
    List.getD_append _ _ _ _ (by simp [length_piList]; omega), List.getD_append_right _ _ _ _ (by omega),
    Nat.add_sub_cancel_left, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  exact getD_piList _ a k' k

/-- The derived entries of the node list. -/
theorem getD_nodeList_der {n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) (e : Fin n) (a : Fin p) (k' g : Fin d) :
    (nodeList S C Pi Dr Ls).getD (derIdx d p S.length C.length e a k' g) 0 = Dr e a k' g := by
  have hpi : (a : ℕ) * d * d + k' * d + g < nPi d p := by
    unfold nPi
    have h1 : (k' : ℕ) * d + g < d * d := by nlinarith [k'.isLt, g.isLt]
    have h2 : ((a : ℕ) + 1) * (d * d) ≤ p * (d * d) := Nat.mul_le_mul_right _ a.isLt
    calc (a : ℕ) * d * d + k' * d + g = a * (d * d) + (k' * d + g) := by ring
      _ < a * (d * d) + d * d := by omega
      _ = (a + 1) * (d * d) := by ring
      _ ≤ p * (d * d) := h2
      _ = p * d * d := by ring
  have hder : (e : ℕ) * nPi d p + (a * d * d + k' * d + g) < n * nPi d p := by
    have h1 : ((e : ℕ) + 1) * nPi d p ≤ n * nPi d p := Nat.mul_le_mul_right _ e.isLt
    rw [Nat.succ_mul] at h1
    omega
  have hidx : derIdx d p S.length C.length e a k' g =
      (S.length + (1 + (C.length + nPi d p))) + (e * nPi d p + (a * d * d + k' * d + g)) := by
    unfold derIdx; ring
  have hlen : (S ++ (1 :: (C ++ piList Pi))).length = S.length + (1 + (C.length + nPi d p)) := by
    simp [length_piList]; omega
  unfold nodeList
  rw [hidx, List.getD_append _ _ _ _ (by rw [List.length_append, hlen, length_derList]; omega),
    List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  exact getD_derList _ e a k' g

/-- The line entries of the node list. -/
theorem getD_nodeList_line {n : ℕ} (S C : List M) (Pi : Fin p → Fin d → Fin d → M)
    (Dr : Fin n → Fin p → Fin d → Fin d → M) (Ls : List M) (j : ℕ) :
    (nodeList S C Pi Dr Ls).getD (lineBase d p S.length C.length n + j) 0 = Ls.getD j 0 := by
  have hlen : (S ++ (1 :: (C ++ piList Pi)) ++ derList Dr).length = lineBase d p S.length C.length n := by
    simp [length_piList, length_derList, lineBase]; ring
  unfold nodeList
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]

end Lists

/-- Lists related pointwise blockwise stay related after flattening. -/
theorem forall₂_flatMap_same {α X Y : Type} {Rel : X → Y → Prop} (l : List α) (f : α → List X) (g : α → List Y)
    (h : ∀ a ∈ l, List.Forall₂ Rel (f a) (g a)) : List.Forall₂ Rel (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact List.rel_append (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

/-- If `f a` and `g a` are related for every `a ∈ l`, the mapped lists are related pointwise. -/
theorem forall₂_map_same {α X Y : Type} {Rel : X → Y → Prop} (l : List α) (f : α → X) (g : α → Y)
    (h : ∀ a ∈ l, Rel (f a) (g a)) : List.Forall₂ Rel (l.map f) (l.map g) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

end CombExt

/-! ## The splits of the extra keys -/

namespace VerificationData
open VerShared (linePair_chainOn)
open VerShared (chainOn)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

local notation "c₀" => Fintype.card R.Reg

end VerificationData

end SymPlGH.Evaluation.Odd.Record
