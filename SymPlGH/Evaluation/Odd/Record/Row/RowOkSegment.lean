module

public import SymPlGH.Evaluation.Odd.Record.Row.RowTransportFibres

/-!
# The segment of the fibres of the directions passing the read table at the transports of a text

Lemma 12.9, with the quotient lemma (Lemma 12.4).

At every transport token of a text and every key of a column and a slot, the fibres of the directions of the bent strip
passing the test of the read table (`okItems`) are placed one token after the other (`okSegKeys`, the keys of the
tokens and the columns and slots): the fibre of the value `v` at the key `i` of the token at `m` is the
`(m K + i) nP + v`-th after the base (`okSegIdx_eq`), its relation is the part of the domain where the direction takes
the value and the value passes the test (`foldRel_okSeg`), and the segment has the facts of the fold (`preFacts_okSeg`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs FoldRel)

section Segment

variable {n q r : ℕ} {ι : Type}

/-- **The keys of the segment**: for every token, in order, the pairs of the token and its keys. -/
def okSegKeys (toks : List ℕ) (keys : List ι) : List (ℕ × ι) :=
  toks.flatMap fun t => keys.map fun k => (t, k)

/-- The OK segment keys have one entry per token and key. -/
theorem length_okSegKeys (toks : List ℕ) (keys : List ι) :
    (okSegKeys toks keys).length = toks.length * keys.length := by
  induction toks with
  | nil => simp [okSegKeys]
  | cons t toks ih =>
      simp only [okSegKeys, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
      rw [ih, Nat.succ_mul]
      omega

/-- The index `m * keys + i` is below `toks * keys`. -/
theorem okSeg_bound (toks : List ℕ) (keys : List ι) {m i : ℕ} (hm : m < toks.length) (hi : i < keys.length) :
    m * keys.length + i < toks.length * keys.length :=
  calc m * keys.length + i < m * keys.length + keys.length := Nat.add_lt_add_left hi _
    _ = (m + 1) * keys.length := (Nat.succ_mul m keys.length).symm
    _ ≤ toks.length * keys.length := Nat.mul_le_mul_right _ hm

/-- The key at `m K + i` of the segment is the pair of the token at `m` and the key at `i`. -/
theorem getElem?_okSegKeys (toks : List ℕ) (keys : List ι) {m i : ℕ} (hm : m < toks.length)
    (hi : i < keys.length) :
    (okSegKeys toks keys)[m * keys.length + i]? = some (toks[m], keys[i]) := by
  induction toks generalizing m with
  | nil => exact absurd hm (Nat.not_lt_zero _)
  | cons t toks ih =>
      cases m with
      | zero =>
          simp only [okSegKeys, List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
          rw [List.getElem?_append_left (by rw [List.length_map]; exact hi)]
          simp [hi]
      | succ m =>
          have hm' : m < toks.length := Nat.lt_of_succ_lt_succ hm
          have e : (m + 1) * keys.length + i = (keys.map fun k => (t, k)).length + (m * keys.length + i) := by
            rw [List.length_map, Nat.succ_mul]
            omega
          simp only [okSegKeys, List.flatMap_cons]
          rw [e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
          exact ih hm'

/-- The OK segment key at `m * keys + i` is the pair of the `m`-th token and the `i`-th key. -/
theorem getElem_okSegKeys (toks : List ℕ) (keys : List ι) {m i : ℕ} (hm : m < toks.length)
    (hi : i < keys.length) (h : m * keys.length + i < (okSegKeys toks keys).length) :
    (okSegKeys toks keys)[m * keys.length + i] = (toks[m], keys[i]) := by
  have e := getElem?_okSegKeys toks keys hm hi
  rw [List.getElem?_eq_getElem h] at e
  exact Option.some.inj e

variable (toks : List ℕ) (keys : List ι) (jB ℓ : ℕ → ι → ℕ) (nP : ℕ) (enc : Fin (nP + 1) → Fin r)
  (okv : ℕ → ι → Fin nP → Bool)

/-- **The items of the segment**: the items of the fibres of the directions passing the test at the keys of the
segment, the support, the label and the test of a key read at its token. -/
abbrev okSegItems : List (ℕ × ℕ × List (Fin r)) :=
  okItems (okSegKeys toks keys) (fun p => jB p.1 p.2) (fun p => ℓ p.1 p.2) nP enc (fun p => okv p.1 p.2)

/-- **The fibre of the value `v` at the key at `i` of the token at `m`** is the `(m K + i) nP + v`-th after the base. -/
theorem okSegIdx_eq (b : ℕ) {m i : ℕ} (hm : m < toks.length) (hi : i < keys.length) (v : Fin nP) :
    okIdx (okSegKeys toks keys) (fun p => jB p.1 p.2) (fun p => ℓ p.1 p.2) nP enc (fun p => okv p.1 p.2) b
        (m * keys.length + i) v = b + (m * keys.length + i) * nP + v := by
  refine okIdx_eq _ _ _ nP enc _ b ?_ v
  rw [length_okSegKeys]
  exact (okSeg_bound toks keys hm hi).le

variable (op : Fin q → Fin q → Fin q → Fin q) (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r)
  (dir : ℕ → ι → (Fin n → Fin q) → Fin (nP + 1))

/-- **The segment has the facts of the fold** (Section 12) when at every token and key the label is the direction
read through the injective code on its support, the support is preserved and the direction is a congruence of it. -/
theorem preFacts_okSeg (pre : FoldDefs r) (b : ℕ) (hb : ∀ t ∈ toks, ∀ k ∈ keys, jB t k < b)
    (henc : Function.Injective enc)
    (hlab : ∀ t ∈ toks, ∀ k ∈ keys, ∀ z, dom z → dir t k z ≠ Fin.last _ → lab (ℓ t k) z = enc (dir t k z))
    (hsupp : ∀ t ∈ toks, ∀ k ∈ keys, ∀ z,
      FoldRel dom (fun _ _ => False) lab pre (jB t k) z ↔ dom z ∧ dir t k z ≠ Fin.last _)
    (hpres : ∀ t ∈ toks, ∀ k ∈ keys, PreservesRelation op (fun z => dom z ∧ dir t k z ≠ Fin.last _))
    (hcong : ∀ t ∈ toks, ∀ k ∈ keys, LabelCongruence op (fun z => dom z ∧ dir t k z ≠ Fin.last _) (dir t k)) :
    PreFacts op dom lab pre b (labelFibreDefs (okSegItems toks keys jB ℓ nP enc okv)) := by
  have hmem : ∀ p ∈ okSegKeys toks keys, p.1 ∈ toks ∧ p.2 ∈ keys := by
    intro p hp
    obtain ⟨t, ht, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    exact ⟨ht, hk⟩
  exact preFacts_okFibres _ _ _ nP enc _ op dom lab (fun p => dir p.1 p.2) pre b
    (fun p hp => hb _ (hmem p hp).1 _ (hmem p hp).2) henc
    (fun p hp => hlab _ (hmem p hp).1 _ (hmem p hp).2) (fun p hp => hsupp _ (hmem p hp).1 _ (hmem p hp).2)
    (fun p hp => hpres _ (hmem p hp).1 _ (hmem p hp).2) (fun p hp => hcong _ (hmem p hp).1 _ (hmem p hp).2)

variable (base : ℕ → (Fin n → Fin q) → Prop)

/-- **The relation of the fibre of a value at a key of a token of the segment**: the part of the domain where the
direction of the key at the token takes the value and the value passes the test. -/
theorem foldRel_okSeg (pre₀ rest : FoldDefs r) {m i : ℕ} (hm : m < toks.length) (hi : i < keys.length)
    (v : Fin nP) (hb : jB toks[m] keys[i] < pre₀.length) (henc : Function.Injective enc)
    (hlab : ∀ z, dom z → dir toks[m] keys[i] z ≠ Fin.last _ →
      lab (ℓ toks[m] keys[i]) z = enc (dir toks[m] keys[i] z))
    (hsupp : ∀ z, FoldRel dom base lab (pre₀ ++ (labelFibreDefs (okSegItems toks keys jB ℓ nP enc okv) ++ rest))
      (jB toks[m] keys[i]) z ↔ dom z ∧ dir toks[m] keys[i] z ≠ Fin.last _) (z : Fin n → Fin q) :
    FoldRel dom base lab (pre₀ ++ (labelFibreDefs (okSegItems toks keys jB ℓ nP enc okv) ++ rest))
        (pre₀.length + (m * keys.length + i) * nP + v) z ↔
      dom z ∧ dir toks[m] keys[i] z = v.castSucc ∧ okv toks[m] keys[i] v = true := by
  have hlt : m * keys.length + i < (okSegKeys toks keys).length := by
    rw [length_okSegKeys]
    exact okSeg_bound toks keys hm hi
  have hk := getElem_okSegKeys toks keys hm hi hlt
  rw [← okSegIdx_eq toks keys jB ℓ nP enc okv _ hm hi v]
  have e := foldRel_okIdx (okSegKeys toks keys) (fun p => jB p.1 p.2) (fun p => ℓ p.1 p.2) nP enc
    (fun p => okv p.1 p.2) dom lab (fun p => dir p.1 p.2) base pre₀ rest hlt v (by rw [hk]; exact hb) henc
    (by rw [hk]; exact hlab) (by rw [hk]; exact hsupp) z
  rw [hk] at e
  exact e

end Segment

end SymPlGH.Evaluation.Odd.Record
