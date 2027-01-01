module

public import SymPlGH.Even.Direct.TrackElimRep

/-!
# The sizes of the states of the tracking elimination

Lemmas 14.34 and 14.37, and the sizes of the prefixes. A tracked node on tokens is bounded by three
numbers: a bound `M` on all
its numbers, a bound `A` on the number of tokens of each of its group terms and a bound `E` on the number of tokens of
each of its member reads (`NodeOK`). Its encoded size is linear in the number of entries of its lists, with the factor
`(A + 1) (E + 1) (size M + 1)` (`rnodesBits_size_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Complexity SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (PB RB TB)

namespace CutGraph

/-! ## Bounds on the data of a node -/

/-- A group term with at most `A` tokens, all of whose numbers are at most `M`. -/
def AccOK (M A : ℕ) (P : AccTerm) : Prop := P.tokens.length ≤ A ∧ ∀ t ∈ P.tokens, t.1 ≤ M ∧ t.2 ≤ M

/-- An end whose code has numbers at most `M`. -/
def EndOK (M : ℕ) (e : CEnd) : Prop := e.code.1 ≤ M ∧ e.code.2.1 ≤ M ∧ e.code.2.2.1 ≤ M ∧ e.code.2.2.2 ≤ M

/-- A key whose numbers are at most `M` and whose terms are bounded by `M` and `A`. -/
def KeyOK (M A : ℕ) (k : ℕ × KeyOrigin) : Prop :=
  k.1 ≤ M ∧ k.2.code.1 ≤ M ∧ k.2.code.2.1.1 ≤ M ∧ k.2.code.2.2.2.1.1 ≤ M ∧ AccOK M A k.2.code.2.2.1 ∧
    AccOK M A k.2.code.2.2.2.2

/-- A member read with at most `E` tokens, whose ends and terms are bounded by `M` and `A`. -/
def ReadOK (M A E : ℕ) (m : MemberRead) : Prop :=
  m.tokens.length ≤ E ∧ ∀ o ∈ m.tokens, ∀ eg ∈ o, EndOK M eg.1 ∧ AccOK M A eg.2

/-- A carried entry bounded by `M`, `A` and `E`. -/
def EntOK (M A E : ℕ) (c : MemberRead × (ℕ × ℕ × Bool) × ℕ) : Prop :=
  ReadOK M A E c.1 ∧ c.2.1.1 ≤ M ∧ c.2.1.2.1 ≤ M ∧ c.2.2 ≤ M

/-- **A tracked node bounded by `M`, `A` and `E`**: its numbers are at most `M`, its group terms have at most `A`
tokens and its member reads at most `E` tokens. -/
structure NodeOK (M A E : ℕ) (x : RNode) : Prop where
  row : ∀ q ∈ x.1, q.1 ≤ M
  tok : ∀ t ∈ x.2.1, CompileProg.TokOK (natBitEncoding.size M) t
  pre : ∀ P ∈ x.2.2.1, AccOK M A P
  key : ∀ k ∈ x.2.2.2.1, KeyOK M A k
  ent : ∀ c ∈ x.2.2.2.2.1, EntOK M A E c
  off : ∀ o ∈ x.2.2.2.2.2, o.1 ≤ M ∧ o.2 ≤ M

/-- The number of entries of the lists of a node. -/
def nodeCount (x : RNode) : ℕ :=
  x.1.length + x.2.1.length + x.2.2.1.length + x.2.2.2.1.length + x.2.2.2.2.1.length + x.2.2.2.2.2.length

/-- The number of entries of the lists of the nodes of a state, with the number of nodes. -/
def stateCount (s : List RNode) : ℕ := (s.map nodeCount).sum + s.length

/-! ## Weakening -/

section Mono

variable {M M' A A' E E' : ℕ}

/-- The accumulator bound is monotone in its bounds. -/
theorem AccOK.mono (hM : M ≤ M') (hA : A ≤ A') {P : AccTerm} (h : AccOK M A P) : AccOK M' A' P :=
  ⟨h.1.trans hA, fun t ht => ⟨(h.2 t ht).1.trans hM, (h.2 t ht).2.trans hM⟩⟩

/-- The end bound is monotone in its bound. -/
theorem EndOK.mono (hM : M ≤ M') {e : CEnd} (h : EndOK M e) : EndOK M' e :=
  ⟨h.1.trans hM, h.2.1.trans hM, h.2.2.1.trans hM, h.2.2.2.trans hM⟩

/-- The key bound is monotone in its bounds. -/
theorem KeyOK.mono (hM : M ≤ M') (hA : A ≤ A') {k : ℕ × KeyOrigin} (h : KeyOK M A k) : KeyOK M' A' k :=
  ⟨h.1.trans hM, h.2.1.trans hM, h.2.2.1.trans hM, h.2.2.2.1.trans hM, h.2.2.2.2.1.mono hM hA,
    h.2.2.2.2.2.mono hM hA⟩

/-- The member read bound is monotone in its bounds. -/
theorem ReadOK.mono (hM : M ≤ M') (hA : A ≤ A') (hE : E ≤ E') {m : MemberRead} (h : ReadOK M A E m) :
    ReadOK M' A' E' m :=
  ⟨h.1.trans hE, fun o ho eg heg => ⟨(h.2 o ho eg heg).1.mono hM, (h.2 o ho eg heg).2.mono hM hA⟩⟩

/-- The carried entry bound is monotone in its bounds. -/
theorem EntOK.mono (hM : M ≤ M') (hA : A ≤ A') (hE : E ≤ E') {c : MemberRead × (ℕ × ℕ × Bool) × ℕ}
    (h : EntOK M A E c) : EntOK M' A' E' c :=
  ⟨h.1.mono hM hA hE, h.2.1.trans hM, h.2.2.1.trans hM, h.2.2.2.trans hM⟩

/-- The token bound is monotone in its bound. -/
theorem tokOK_mono {m m' : ℕ} (hm : m ≤ m') {t : CToken} (h : CompileProg.TokOK m t) : CompileProg.TokOK m' t :=
  ⟨h.1.trans hm, h.2.1.trans hm, h.2.2.1.trans hm, h.2.2.2.trans hm⟩

/-- The node bound is monotone in its bounds. -/
theorem NodeOK.mono (hM : M ≤ M') (hA : A ≤ A') (hE : E ≤ E') {x : RNode} (h : NodeOK M A E x) :
    NodeOK M' A' E' x where
  row q hq := (h.row q hq).trans hM
  tok t ht := tokOK_mono (natBitEncoding_size_mono hM) (h.tok t ht)
  pre P hP := (h.pre P hP).mono hM hA
  key k hk := (h.key k hk).mono hM hA
  ent c hc := (h.ent c hc).mono hM hA hE
  off o ho := ⟨(h.off o ho).1.trans hM, (h.off o ho).2.trans hM⟩

end Mono

/-! ## Encoded sizes -/

section Sizes

variable {M A E : ℕ}

/-- The bit size is monotone. -/
theorem nsize_le {v : ℕ} (h : v ≤ M) : natBitEncoding.size v ≤ natBitEncoding.size M :=
  natBitEncoding_size_mono h

/-- The factor of the sizes of the entries of a node. -/
def unitW (M A E : ℕ) : ℕ := (A + 1) * (E + 1) * (natBitEncoding.size M + 1)

/-- The unit width bounds `(A + 1)` times the bit size of `M` plus one. -/
theorem le_unitW_A : (A + 1) * (natBitEncoding.size M + 1) ≤ unitW M A E := by
  unfold unitW
  calc (A + 1) * (natBitEncoding.size M + 1) = (A + 1) * 1 * (natBitEncoding.size M + 1) := by ring
    _ ≤ (A + 1) * (E + 1) * (natBitEncoding.size M + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

/-- The unit width bounds the bit size of `M` plus one. -/
theorem le_unitW_s : natBitEncoding.size M + 1 ≤ unitW M A E :=
  le_trans (Nat.le_mul_of_pos_left _ (by omega)) le_unitW_A

/-- The unit width is positive. -/
theorem one_le_unitW : 1 ≤ unitW M A E := le_trans (by omega) (le_unitW_s (M := M) (A := A) (E := E))

/-- An accumulator term bounded by `M` and `A` has bit size at most `2 * (A * (3 * size M + 2) +
    1)`, where `size` is the bit size of a number. -/
theorem size_accTerm_le {P : AccTerm} (h : AccOK M A P) :
    accTermBits.size P ≤ 2 * (A * (3 * natBitEncoding.size M + 2) + 1) := by
  rw [accTermBits_size]
  have hl := listBitEncoding_size_le accTokBits P.tokens (3 * natBitEncoding.size M + 1) fun t ht => by
    rw [prodBitEncoding_size]
    have h1 := nsize_le (h.2 t ht).1
    have h2 := nsize_le (h.2 t ht).2
    omega
  have hA : P.tokens.length * (3 * natBitEncoding.size M + 1 + 1) ≤ A * (3 * natBitEncoding.size M + 2) :=
    Nat.mul_le_mul h.1 (by omega)
  omega

/-- The accumulator size bound `2 * (A * (3 * size M + 2) + 1)` is at most six unit widths. -/
theorem accBound_le : 2 * (A * (3 * natBitEncoding.size M + 2) + 1) ≤ 6 * unitW M A E := by
  have h1 : A * (3 * natBitEncoding.size M + 2) + 1 ≤ 3 * ((A + 1) * (natBitEncoding.size M + 1)) := by
    nlinarith
  have h2 := le_unitW_A (M := M) (A := A) (E := E)
  omega

/-- The bit size of a bounded accumulator term is at most six unit widths. -/
theorem size_accTerm_le' {P : AccTerm} (h : AccOK M A P) : accTermBits.size P ≤ 6 * unitW M A E :=
  (size_accTerm_le h).trans accBound_le

/-- A port whose name is at most `M` has bit size at most `2 * size M + 2`. -/
theorem size_port_le {q : ℕ × Bool} (h : q.1 ≤ M) : PB.size q ≤ 2 * natBitEncoding.size M + 2 := by
  rw [prodBitEncoding_size, boolBitEncoding_size]
  have := nsize_le h
  omega

/-- An end bounded by `M` has bit size at most `7 * size M + 3`. -/
theorem size_end_le {e : CEnd} (h : EndOK M e) : cEndBits.size e ≤ 7 * natBitEncoding.size M + 3 := by
  have he : cEndBits.size e = cEndCodeBits.size e.code := rfl
  rw [he]
  simp only [prodBitEncoding_size]
  have := nsize_le h.1
  have := nsize_le h.2.1
  have := nsize_le h.2.2.1
  have := nsize_le h.2.2.2
  omega

/-- The bit size of a bounded key is at most one hundred unit widths. -/
theorem size_key_le {k : ℕ × KeyOrigin} (h : KeyOK M A k) : keyBits.size k ≤ 100 * unitW M A E := by
  have ha := size_accTerm_le' (E := E) h.2.2.2.2.1
  have hb := size_accTerm_le' (E := E) h.2.2.2.2.2
  have hm := le_unitW_s (M := M) (A := A) (E := E)
  have hk : keyOriginBits.size k.2 = keyCodeBits.size k.2.code := rfl
  rw [prodBitEncoding_size, hk]
  simp only [prodBitEncoding_size, boolBitEncoding_size]
  have := nsize_le h.1
  have := nsize_le h.2.1
  have := nsize_le h.2.2.1
  have := nsize_le h.2.2.2.1
  omega

/-- A read token whose ends and terms are bounded by `M` and `A` has bit size at most `20 * ((A +
    1) * (size M + 1))`. -/
theorem size_readTok_le {o : Option (CEnd × AccTerm)} (h : ∀ eg ∈ o, EndOK M eg.1 ∧ AccOK M A eg.2) :
    readTokBits.size o ≤ 20 * ((A + 1) * (natBitEncoding.size M + 1)) := by
  have hx : 1 ≤ (A + 1) * (natBitEncoding.size M + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hs : natBitEncoding.size M + 1 ≤ (A + 1) * (natBitEncoding.size M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  cases o with
  | none => rw [optionBitEncoding_size_none]; omega
  | some eg =>
    have hge := h eg rfl
    rw [optionBitEncoding_size_some, prodBitEncoding_size]
    have := size_end_le hge.1
    have := size_accTerm_le hge.2
    have h3 : A * (3 * natBitEncoding.size M + 2) + 1 ≤ 3 * ((A + 1) * (natBitEncoding.size M + 1)) := by
      nlinarith
    omega

/-- The bit size of a bounded member read is at most forty-two unit widths. -/
theorem size_read_le {m : MemberRead} (h : ReadOK M A E m) : memberReadBits.size m ≤ 42 * unitW M A E := by
  have hl := listBitEncoding_size_le readTokBits m.tokens _ fun o ho => size_readTok_le (h.2 o ho)
  have hx : 1 ≤ (A + 1) * (natBitEncoding.size M + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e1 : unitW M A E = E * ((A + 1) * (natBitEncoding.size M + 1)) + (A + 1) * (natBitEncoding.size M + 1) := by
    unfold unitW; ring
  have hm : memberReadBits.size m = (listBitEncoding readTokBits).size m.tokens := rfl
  rw [hm, e1]
  generalize (A + 1) * (natBitEncoding.size M + 1) = X at hl hx ⊢
  have hE : m.tokens.length * (20 * X + 1) ≤ E * (20 * X + 1) := Nat.mul_le_mul_right _ h.1
  have e2 : E * (20 * X + 1) = 20 * (E * X) + E := by ring
  have hEX : E ≤ E * X := Nat.le_mul_of_pos_right _ hx
  rw [e2] at hE
  generalize m.tokens.length * (20 * X + 1) = Y at hl hE
  generalize E * X = Z at hE hEX ⊢
  omega

/-- The bit size of a bounded carried entry is at most one hundred unit widths. -/
theorem size_ent_le {c : MemberRead × (ℕ × ℕ × Bool) × ℕ} (h : EntOK M A E c) :
    carriedBits.size c ≤ 100 * unitW M A E := by
  have hr := size_read_le h.1
  have hm := le_unitW_s (M := M) (A := A) (E := E)
  rw [prodBitEncoding_size, prodBitEncoding_size]
  simp only [prodBitEncoding_size, boolBitEncoding_size]
  have := nsize_le h.2.1
  have := nsize_le h.2.2.1
  have := nsize_le h.2.2.2
  omega

/-- If every element of a list has bit size at most `b` and `b + 1 ≤ U`, the list has bit size at
    most `2 * (U * l.length) + 2`. -/
theorem size_list_le {α : Type} (e : BitEncoding α) (l : List α) (b : ℕ) (hb : ∀ a ∈ l, e.size a ≤ b)
    (U : ℕ) (hU : b + 1 ≤ U) : (listBitEncoding e).size l ≤ 2 * (U * l.length) + 2 := by
  have := listBitEncoding_size_le e l b hb
  have h2 : l.length * (b + 1) ≤ U * l.length := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hU
  omega

/-- **The size of a tracked node** is linear in the number of entries of its lists. -/
theorem size_rnode_le {x : RNode} (h : NodeOK M A E x) :
    rnodeBits.size x ≤ 500 * unitW M A E * (nodeCount x + 1) := by
  have hs := one_le_unitW (M := M) (A := A) (E := E)
  have hm := le_unitW_s (M := M) (A := A) (E := E)
  have h1 : RB.size x.1 ≤ 2 * (101 * unitW M A E * x.1.length) + 2 :=
    size_list_le PB x.1 _ (fun q hq => size_port_le (h.row q hq)) (101 * unitW M A E) (by omega)
  have h2 : TB.size x.2.1 ≤ 2 * (101 * unitW M A E * x.2.1.length) + 2 :=
    size_list_le ctokenBits x.2.1 _ (fun t ht => CompileProg.tokSize_le (h.tok t ht)) (101 * unitW M A E) (by omega)
  have h3 := size_list_le accTermBits x.2.2.1 _ (fun P hP => size_accTerm_le' (E := E) (h.pre P hP))
    (101 * unitW M A E) (by omega)
  have h4 := size_list_le keyBits x.2.2.2.1 _ (fun k hk => size_key_le (E := E) (h.key k hk))
    (101 * unitW M A E) (by omega)
  have h5 := size_list_le carriedBits x.2.2.2.2.1 _ (fun c hc => size_ent_le (h.ent c hc))
    (101 * unitW M A E) (by omega)
  have h6 := size_list_le (prodBitEncoding natBitEncoding natBitEncoding) x.2.2.2.2.2
    (3 * natBitEncoding.size M + 1) (fun o ho => by
      rw [prodBitEncoding_size]
      have := nsize_le (h.off o ho).1
      have := nsize_le (h.off o ho).2
      omega) (101 * unitW M A E) (by omega)
  rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size,
    prodBitEncoding_size]
  have e : 101 * unitW M A E * x.1.length + 101 * unitW M A E * x.2.1.length +
      101 * unitW M A E * x.2.2.1.length + 101 * unitW M A E * x.2.2.2.1.length +
      101 * unitW M A E * x.2.2.2.2.1.length + 101 * unitW M A E * x.2.2.2.2.2.length =
      101 * (unitW M A E * nodeCount x) := by
    unfold nodeCount; ring
  have e2 : 500 * unitW M A E * (nodeCount x + 1) = 500 * (unitW M A E * nodeCount x) + 500 * unitW M A E := by
    ring
  rw [e2]
  generalize 101 * unitW M A E * x.1.length = a1 at h1 e
  generalize 101 * unitW M A E * x.2.1.length = a2 at h2 e
  generalize 101 * unitW M A E * x.2.2.1.length = a3 at h3 e
  generalize 101 * unitW M A E * x.2.2.2.1.length = a4 at h4 e
  generalize 101 * unitW M A E * x.2.2.2.2.1.length = a5 at h5 e
  generalize 101 * unitW M A E * x.2.2.2.2.2.length = a6 at h6 e
  generalize unitW M A E * nodeCount x = w at e ⊢
  omega

/-- **The size of a state of the tracking elimination**: linear in the number of entries of its lists. -/
theorem rnodesBits_size_le {s : List RNode} (h : ∀ x ∈ s, NodeOK M A E x) :
    (listBitEncoding rnodeBits).size s ≤ 1002 * unitW M A E * (stateCount s + 1) := by
  have hs := one_le_unitW (M := M) (A := A) (E := E)
  induction s with
  | nil => simp only [listBitEncoding_size, listEncodingTokenCount, stateCount, List.map_nil, List.sum_nil,
      List.length_nil]; omega
  | cons x l ih =>
    have hx := size_rnode_le (h x List.mem_cons_self)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    rw [listBitEncoding_size] at hl ⊢
    simp only [listEncodingTokenCount]
    have e1 : stateCount (x :: l) = nodeCount x + stateCount l + 1 := by
      simp only [stateCount, List.map_cons, List.sum_cons, List.length_cons]; ring
    rw [e1]
    have e2 : 1002 * unitW M A E * (nodeCount x + stateCount l + 1 + 1) =
        1002 * (unitW M A E * nodeCount x) + 1002 * unitW M A E + 1002 * unitW M A E * (stateCount l + 1) := by
      ring
    have e3 : 500 * unitW M A E * (nodeCount x + 1) = 500 * (unitW M A E * nodeCount x) + 500 * unitW M A E := by
      ring
    rw [e2]
    rw [e3] at hx
    generalize unitW M A E * nodeCount x = w at hx ⊢
    generalize 1002 * unitW M A E * (stateCount l + 1) = c at hl ⊢
    omega

end Sizes

/-! ## The terms written by the moves -/

section Terms

/-- The tags of the tokens of an accumulator term are at most four. -/
theorem AccTerm.tag_le_four : ∀ (P : AccTerm), ∀ t ∈ P.tokens, t.1 ≤ 4
  | .var _, t, h => by simp [AccTerm.tokens] at h; subst h; simp
  | .frame _, t, h => by simp [AccTerm.tokens] at h; subst h; simp
  | .one, t, h => by simp [AccTerm.tokens] at h; subst h; simp
  | .mul a b, t, h => by
      simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | rfl
      · exact AccTerm.tag_le_four a t h
      · exact AccTerm.tag_le_four b t h
      · simp
  | .inv a, t, h => by
      simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact AccTerm.tag_le_four a t h
      · simp

/-- The tokens of a shifted accumulator term are its tokens with shifted variable tags. -/
theorem AccTerm.tokens_shift (k : ℕ) : ∀ P : AccTerm,
    (AccTerm.shift k P).tokens = P.tokens.map fun t => (t.1, if t.1 = 0 then t.2 + k else t.2)
  | .var _ => rfl
  | .frame _ => rfl
  | .one => rfl
  | .mul a b => by
      simp only [AccTerm.shift, AccTerm.tokens, AccTerm.tokens_shift k a, AccTerm.tokens_shift k b, List.map_append]
      rfl
  | .inv a => by
      simp only [AccTerm.shift, AccTerm.tokens, AccTerm.tokens_shift k a, List.map_append]
      rfl

variable {M A E : ℕ}

/-- Shifting a bounded accumulator term gives a bounded term with a raised bound. -/
theorem accOK_shift {P : AccTerm} (h : AccOK M A P) (k : ℕ) : AccOK (M + k) A (AccTerm.shift k P) := by
  refine ⟨by rw [AccTerm.tokens_shift, List.length_map]; exact h.1, fun t ht => ?_⟩
  rw [AccTerm.tokens_shift] at ht
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  have := h.2 u hu
  constructor
  · simp only; omega
  · simp only; split_ifs <;> omega

/-- The unit accumulator term is bounded. -/
theorem accOK_one (h9 : 9 ≤ M) (hA : 1 ≤ A) : AccOK M A .one :=
  ⟨by simp [AccTerm.tokens]; omega, fun t ht => by simp [AccTerm.tokens] at ht; subst ht; simp; omega⟩

/-- Reading a list of bounded accumulator terms with default gives a bounded term. -/
theorem accOK_getD (h9 : 9 ≤ M) (hA : 1 ≤ A) {l : List AccTerm} (h : ∀ P ∈ l, AccOK M A P) (i : ℕ) :
    AccOK M A (l.getD i .one) := by
  rw [List.getD_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => exact accOK_one h9 hA
  | some P => exact h P (List.mem_of_getElem? hl)

/-- The head with default of a list of bounded accumulator terms is bounded. -/
theorem accOK_headD (h9 : 9 ≤ M) (hA : 1 ≤ A) {l : List AccTerm} (h : ∀ P ∈ l, AccOK M A P) :
    AccOK M A (l.headD .one) := by
  cases l with
  | nil => exact accOK_one h9 hA
  | cons P l => exact h P List.mem_cons_self

/-- The head of the list without its first entry is its entry at one. -/
theorem headD_drop_one (l : List AccTerm) : (l.drop 1).headD .one = l.getD 1 .one := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> rfl

/-- The product of the inverse of a term with a term. -/
theorem accOK_mulInv {R P : AccTerm} {M₁ A₁ A₂ : ℕ} (h4 : 4 ≤ M₁) (hR : AccOK M₁ A₁ R) (hP : AccOK M₁ A₂ P) :
    AccOK M₁ (A₁ + A₂ + 2) (.mul (.inv R) P) := by
  have hR1 := hR.1
  have hP1 := hP.1
  refine ⟨by simp only [AccTerm.tokens, List.length_append, List.length_singleton]; omega, fun t ht => ?_⟩
  simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at ht
  rcases ht with ((h | rfl) | h) | rfl
  · exact hR.2 t h
  · exact ⟨h4, Nat.zero_le _⟩
  · exact hP.2 t h
  · exact ⟨by omega, Nat.zero_le _⟩

/-- **The invariant of the stack pass of the top label** after `k` tokens. -/
def RootInv (k : ℕ) (s : List AccTerm × ℕ) : Prop :=
  (s.1.map fun P => P.tokens.length).sum ≤ 3 * k ∧ (∀ P ∈ s.1, ∀ t ∈ P.tokens, t.1 ≤ 4 ∧ t.2 ≤ k) ∧ s.2 ≤ k

/-- The token lengths of the first two terms with default and the rest are bounded by the total. -/
theorem sum_headD_tail (st : List AccTerm) :
    (st.headD .one).tokens.length + (st.tail.headD .one).tokens.length +
      (st.tail.tail.map fun P => P.tokens.length).sum ≤ (st.map fun P => P.tokens.length).sum + 2 := by
  rcases st with _ | ⟨a, _ | ⟨b, l⟩⟩
  · simp [AccTerm.tokens]
  · simp [AccTerm.tokens]
  · simp only [List.headD_cons, List.tail_cons, List.map_cons, List.sum_cons]
    omega

/-- A token of the head with default is the unit token or a token of a term of the stack. -/
theorem mem_headD_tokens {st : List AccTerm} {t : ℕ × ℕ} (h : t ∈ (st.headD .one).tokens) :
    t = (2, 0) ∨ ∃ P ∈ st, t ∈ P.tokens := by
  cases st with
  | nil => left; simpa [AccTerm.tokens] using h
  | cons P l => right; exact ⟨P, List.mem_cons_self, h⟩

/-- A token of the second term with default is the unit token or a token of a term of the stack. -/
theorem mem_tail_headD_tokens {st : List AccTerm} {t : ℕ × ℕ} (h : t ∈ (st.tail.headD .one).tokens) :
    t = (2, 0) ∨ ∃ P ∈ st, t ∈ P.tokens := by
  rcases st with _ | ⟨a, _ | ⟨b, l⟩⟩
  · left; simpa [AccTerm.tokens] using h
  · left; simpa [AccTerm.tokens] using h
  · right; exact ⟨b, by simp, h⟩

/-- One root step keeps the root invariant with one more step. -/
theorem rootInv_step {k : ℕ} {s : List AccTerm × ℕ} (h : RootInv k s) (t : CToken) :
    RootInv (k + 1) (rootStep s t) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hmem : ∀ u ∈ (s.1.headD .one).tokens ++ (s.1.tail.headD .one).tokens ++ [(3, 0)], u.1 ≤ 4 ∧ u.2 ≤ k + 1 := by
    intro u hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with (hu | hu) | rfl
    · rcases mem_headD_tokens hu with rfl | ⟨P, hP, hu⟩
      · simp
      · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
    · rcases mem_tail_headD_tokens hu with rfl | ⟨P, hP, hu⟩
      · simp
      · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
    · simp
  have hold : ∀ P ∈ s.1.tail.tail, ∀ u ∈ P.tokens, u.1 ≤ 4 ∧ u.2 ≤ k + 1 := fun P hP u hu =>
    have hP' : P ∈ s.1 := List.mem_of_mem_tail (List.mem_of_mem_tail hP)
    ⟨(h2 P hP' u hu).1, (h2 P hP' u hu).2.trans (by omega)⟩
  have hs := sum_headD_tail s.1
  unfold rootStep
  split_ifs with t0 t1 t7 t8 t9
  · refine ⟨by simp [AccTerm.tokens]; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp; omega
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
  · refine ⟨by simp [AccTerm.tokens]; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩
  · exact ⟨by simp only at h1 ⊢; omega, fun P hP u hu => ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩,
      by simp; omega⟩
  · refine ⟨?_, fun P hP u hu => ?_, by simp; omega⟩
    · simp only [List.map_cons, List.sum_cons, AccTerm.tokens, List.length_append, List.length_singleton]
      omega
    · rcases List.mem_cons.mp hP with rfl | hP
      · exact hmem u (by simpa [AccTerm.tokens] using hu)
      · exact hold P hP u hu
  · refine ⟨?_, fun P hP u hu => ?_, by simp; omega⟩
    · simp only [List.map_cons, List.sum_cons, AccTerm.tokens, List.length_append, List.length_singleton]
      omega
    · rcases List.mem_cons.mp hP with rfl | hP
      · simp only [AccTerm.tokens, List.mem_append, List.mem_singleton] at hu
        exact hmem u (by simp only [List.mem_append, List.mem_singleton]; tauto)
      · exact hold P hP u hu
  · refine ⟨by simp [AccTerm.tokens]; omega, fun P hP u hu => ?_, by simp; omega⟩
    rcases List.mem_cons.mp hP with rfl | hP
    · simp [AccTerm.tokens] at hu; subst hu; simp
    · exact ⟨(h2 P hP u hu).1, (h2 P hP u hu).2.trans (by omega)⟩

/-- Folding the root step keeps the root invariant. -/
theorem rootInv_foldl : ∀ (ts : List CToken) (k : ℕ) (s : List AccTerm × ℕ), RootInv k s →
    RootInv (k + ts.length) (ts.foldl rootStep s)
  | [], k, s, h => h
  | t :: ts, k, s, h => by
      rw [List.foldl_cons, List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
      exact rootInv_foldl ts (k + 1) _ (rootInv_step h t)

/-- **The top label read off a token list is short**: at most three tokens per token and one more, with variables at
most the number of tokens. -/
theorem rootTermT_bound (ts : List CToken) :
    (rootTermT ts).tokens.length ≤ 3 * ts.length + 1 ∧ ∀ t ∈ (rootTermT ts).tokens, t.1 ≤ 4 ∧ t.2 ≤ ts.length := by
  have h := rootInv_foldl ts 0 ([], 0) ⟨by simp, by simp, le_rfl⟩
  rw [Nat.zero_add] at h
  obtain ⟨h1, h2, -⟩ := h
  unfold rootTermT
  generalize (ts.foldl rootStep ([], 0)).1 = st at h1 h2
  cases st with
  | nil => simp [AccTerm.tokens]
  | cons P l =>
    simp only [List.map_cons, List.sum_cons] at h1
    exact ⟨by simp only [List.headD_cons]; omega, fun t ht => h2 P List.mem_cons_self t ht⟩

variable {M A E : ℕ}

/-- The root term of a token list is bounded. -/
theorem accOK_rootTermT {ts : List CToken} (h4 : 4 ≤ M) (hT : ts.length ≤ M) :
    AccOK M (3 * ts.length + 1) (rootTermT ts) :=
  ⟨(rootTermT_bound ts).1, fun t ht => ⟨((rootTermT_bound ts).2 t ht).1.trans h4,
    ((rootTermT_bound ts).2 t ht).2.trans hT⟩⟩

/-- Shifting a bounded key gives a bounded key with a raised bound. -/
theorem keyOK_shift {T : ℕ} {k : ℕ × KeyOrigin} (h : KeyOK M A k) {a v : ℕ} (ha : a ≤ T) (hv : v ≤ T) :
    KeyOK (M + T) A (k.1 + a, k.2.shift v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp only; omega, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [KeyOrigin.code_shift]
  · omega
  · omega
  · omega
  · exact (accOK_shift h5 v).mono (by omega) le_rfl
  · exact (accOK_shift h6 v).mono (by omega) le_rfl

/-- Shifting a bounded member read gives a bounded read with a raised bound. -/
theorem readOK_shift {m : MemberRead} (h : ReadOK M A E m) (v : ℕ) : ReadOK (M + v) A E (m.shift v) := by
  refine ⟨by rw [MemberRead.tokens_shift, List.length_map]; exact h.1, fun o ho eg heg => ?_⟩
  rw [MemberRead.tokens_shift] at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  cases o' with
  | none => simp at heg
  | some eg' =>
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at heg
    subst heg
    have := h.2 _ ho' eg' rfl
    exact ⟨this.1.mono (by omega), accOK_shift this.2 v⟩

end Terms

/-! ## The moves keep the bounds -/

section MoveBounds

open SymPlGH.Record.Direct.CompileProg (TokOK MoveOK rotNodeT_ok capNodeT_ok length_rotNodeT length_capNodeT)

variable {M A E T : ℕ}

/-- Moves are bounded for bounded base and addresses. -/
theorem moveOK_of {e0 : ℕ} {addr : ℕ → ℕ} (h9 : 9 ≤ M) (he0 : e0 ≤ M) (ha : ∀ e, addr e ≤ M) :
    MoveOK (natBitEncoding.size M) e0 addr :=
  ⟨nsize_le h9, nsize_le he0, fun e => nsize_le (ha e)⟩

/-- The word count of tokens is at most their number. -/
theorem wordCountT_le (ts : List CToken) : wordCountT ts ≤ ts.length := List.length_filter_le _ _

/-- The variable count of tokens is at most their number. -/
theorem varCountT_le (ts : List CToken) : varCountT ts ≤ ts.length := List.length_filter_le _ _

/-- Reindexing a bounded key keeps it bounded under raised bounds. -/
theorem KeyOK.reindex {k : ℕ × KeyOrigin} (h : KeyOK M A k) {n M' A' : ℕ} (hn : n ≤ M') (hM : M ≤ M')
    (hA : A ≤ A') : KeyOK M' A' (n, k.2) :=
  ⟨hn, h.2.1.trans hM, h.2.2.1.trans hM, h.2.2.2.1.trans hM, h.2.2.2.2.1.mono hM hA, h.2.2.2.2.2.mono hM hA⟩

/-- **One tracked rotation on tokens** raises the bound on numbers by the number of tokens and three, the bound on
the terms by three times the number of tokens and four. -/
theorem nodeOK_rotNodeR {e0 : ℕ} {addr : ℕ → ℕ} {q : ℕ × Bool} {row : List (ℕ × Bool)} {x : KtRep}
    (h9 : 9 ≤ M) (he0 : e0 ≤ M) (ha : ∀ e, addr e ≤ M) (hA : 1 ≤ A) (hT : x.1.length ≤ T)
    (h : NodeOK M A E (q :: row, x)) :
    NodeOK (M + T + 3) (A + 3 * T + 4) E (row ++ [q], rotNodeR e0 addr q row x) := by
  have hH : AccOK M A (x.2.1.headD .one) := accOK_headD h9 hA h.pre
  have hR : AccOK (M + T + 3) (3 * T + 1) (rootTermT x.1) :=
    (accOK_rootTermT (M := M + T + 3) (by omega) (by omega)).mono le_rfl (by omega)
  have hP' : AccOK (M + T + 3) (A + 3 * T + 4) (AccTerm.mul (.inv (rootTermT x.1)) (x.2.1.headD .one)) :=
    (accOK_mulInv (by omega) hR (hH.mono (by omega) le_rfl)).mono le_rfl (by omega)
  have hone : AccOK (M + T + 3) (A + 3 * T + 4) .one := accOK_one (by omega) (by omega)
  have hq : q.1 ≤ M := h.row q List.mem_cons_self
  refine ⟨fun r hr => ?_, fun t ht => ?_, fun P hP => ?_, fun k hk => ?_, fun c hc => ?_, fun o ho => ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · have := h.row r (List.mem_cons_of_mem q hr); omega
    · omega
  · exact tokOK_mono (nsize_le (by omega)) (rotNodeT_ok (moveOK_of h9 he0 ha) q row h.tok t ht)
  · simp only [rotNodeR, List.mem_append, List.mem_singleton] at hP
    rcases hP with hP | rfl
    · exact (h.pre P (List.mem_of_mem_tail hP)).mono (by omega) (by omega)
    · exact hP'
  · simp only [rotNodeR, List.mem_append, List.mem_singleton, List.mem_map] at hk
    rcases hk with (rfl | ⟨k', hk', rfl⟩) | rfl
    · exact ⟨Nat.zero_le _, by simp only [KeyOrigin.code]; omega, by simp only [KeyOrigin.code]; omega,
        by simp only [KeyOrigin.code]; omega, hP', hone⟩
    · exact (h.key k' hk').reindex (by have := (h.key k' hk').1; omega) (by omega) (by omega)
    · have := wordCountT_le x.1
      exact ⟨by simp only; omega, by simp only [KeyOrigin.code]; omega, by simp only [KeyOrigin.code]; omega,
        by simp only [KeyOrigin.code]; omega, hH.mono (by omega) (by omega), hone⟩
  · exact (h.ent c hc).mono (by omega) (by omega) le_rfl
  · exact ⟨(h.off o ho).1.trans (by omega), (h.off o ho).2.trans (by omega)⟩

/-- Rotating a node adds at most `2 * row.length + 15` to its node count. -/
theorem nodeCount_rotNodeR (e0 : ℕ) (addr : ℕ → ℕ) (q : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) :
    nodeCount (row ++ [q], rotNodeR e0 addr q row x) ≤ nodeCount (q :: row, x) + 2 * row.length + 15 := by
  simp only [nodeCount, rotNodeR, length_rotNodeT, List.length_append, List.length_cons,
    List.length_map, List.length_nil, List.length_tail]
  omega

variable (e0 : ℕ) (addr : ℕ → ℕ) in
/-- Iterated rotation keeps the length and members of the row and bounds the node. -/
theorem rotKR_props : ∀ (k : ℕ) (x : RNode), (rotKR e0 addr k x).1.length = x.1.length ∧
    (∀ q ∈ (rotKR e0 addr k x).1, q ∈ x.1) ∧
    (rotKR e0 addr k x).2.1.length ≤ x.2.1.length + k * (2 * x.1.length + 12) ∧
    nodeCount (rotKR e0 addr k x) ≤ nodeCount x + k * (2 * x.1.length + 15)
  | 0, x => by simp [rotKR]
  | k + 1, ([], c) => by simp [rotKR]
  | k + 1, (q :: row, c) => by
    obtain ⟨h1, h2, h3, h4⟩ := rotKR_props k (row ++ [q], rotNodeR e0 addr q row c)
    rw [rotKR]
    have hn := nodeCount_rotNodeR e0 addr q row c
    have hl : (row ++ [q], rotNodeR e0 addr q row c).1.length = row.length + 1 := by simp
    have ht : (row ++ [q], rotNodeR e0 addr q row c).2.1.length = c.1.length + 2 * row.length + 12 := by
      simp [rotNodeR, length_rotNodeT]
    rw [hl] at h1 h3 h4
    rw [ht] at h3
    have e1 : (k + 1) * (2 * (q :: row, c).1.length + 12) =
        k * (2 * (row.length + 1) + 12) + (2 * row.length + 14) := by
      simp only [List.length_cons]; ring
    have e2 : (k + 1) * (2 * (q :: row, c).1.length + 15) =
        k * (2 * (row.length + 1) + 15) + (2 * row.length + 17) := by
      simp only [List.length_cons]; ring
    refine ⟨by simp [h1], fun r hr => ?_, ?_, ?_⟩
    · have := h2 r hr
      simp only [List.mem_append, List.mem_singleton] at this
      rcases this with h | rfl
      · exact List.mem_cons_of_mem q h
      · exact List.mem_cons_self
    · rw [e1]
      simp only at h3 ⊢
      omega
    · rw [e2]
      omega

/-- **`k` tracked rotations on tokens** keep the bounds, raised `k` times as for one rotation. -/
theorem nodeOK_rotKR {e0 : ℕ} {addr : ℕ → ℕ} {E T : ℕ} : ∀ (k : ℕ) {M A : ℕ} (x : RNode), 9 ≤ M → e0 ≤ M →
    (∀ e, addr e ≤ M) → 1 ≤ A → x.2.1.length + k * (2 * x.1.length + 12) ≤ T → NodeOK M A E x →
      NodeOK (M + k * (T + 3)) (A + k * (3 * T + 4)) E (rotKR e0 addr k x)
  | 0, M, A, x, _, _, _, _, _, h => by simpa [rotKR] using h
  | k + 1, M, A, ([], c), _, _, _, _, _, h => by
      rw [rotKR]
      exact h.mono (by omega) (by omega) le_rfl
  | k + 1, M, A, (q :: row, c), h9, he0, ha, hA, hT, h => by
      rw [rotKR]
      have hT' : c.1.length ≤ T := by
        simp only [List.length_cons] at hT
        have : 0 ≤ (k + 1) * (2 * (row.length + 1) + 12) := Nat.zero_le _
        omega
      have h1 := nodeOK_rotNodeR (T := T) h9 he0 ha hA hT' h
      have h2 := @nodeOK_rotKR e0 addr E T k (M + T + 3) (A + 3 * T + 4) (row ++ [q], rotNodeR e0 addr q row c)
        (by omega) (by omega) (fun e => le_trans (ha e) (by omega : M ≤ M + T + 3)) (by omega) (by
          simp only [rotNodeR, length_rotNodeT, List.length_append, List.length_singleton]
          simp only [List.length_cons] at hT
          have e1 : (k + 1) * (2 * (row.length + 1) + 12) =
              k * (2 * (row.length + 1) + 12) + (2 * row.length + 14) := by
            ring
          omega) h1
      have e1 : M + T + 3 + k * (T + 3) = M + (k + 1) * (T + 3) := by ring
      have e2 : A + 3 * T + 4 + k * (3 * T + 4) = A + (k + 1) * (3 * T + 4) := by ring
      rw [e1, e2] at h2
      exact h2

/-- The tensor token is bounded. -/
theorem tokOK_tensTok (h9 : 9 ≤ M) : TokOK (natBitEncoding.size M) tensTok :=
  ⟨nsize_le h9, by simp, by simp, by simp⟩

/-- **The tracked tensor product on tokens** raises the bound on numbers by the number of tokens of the first
factor. -/
theorem nodeOK_tensorR {rx ry : List (ℕ × Bool)} {x y : KtRep} (h9 : 9 ≤ M) (hT : x.1.length ≤ T)
    (hx : NodeOK M A E (rx, x)) (hy : NodeOK M A E (ry, y)) : NodeOK (M + T) A E (rx ++ ry, tensorR x y) := by
  have hv := (varCountT_le x.1).trans hT
  have hw := (wordCountT_le x.1).trans hT
  refine ⟨fun r hr => ?_, fun t ht => ?_, fun P hP => ?_, fun k hk => ?_, fun c hc => ?_, fun o ho => ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · exact (hx.row r hr).trans (by omega)
    · exact (hy.row r hr).trans (by omega)
  · simp only [tensorR, List.mem_append, List.mem_singleton] at ht
    rcases ht with (ht | ht) | rfl
    · exact tokOK_mono (nsize_le (by omega)) (hx.tok t ht)
    · exact tokOK_mono (nsize_le (by omega)) (hy.tok t ht)
    · exact tokOK_mono (nsize_le (by omega)) (tokOK_tensTok h9)
  · simp only [tensorR, List.mem_append, List.mem_map] at hP
    rcases hP with hP | ⟨P', hP', rfl⟩
    · exact (hx.pre P hP).mono (by omega) le_rfl
    · exact (accOK_shift (hy.pre P' hP') _).mono (by omega) le_rfl
  · simp only [tensorR, List.mem_append, List.mem_map] at hk
    rcases hk with hk | ⟨k', hk', rfl⟩
    · exact (hx.key k hk).mono (by omega) le_rfl
    · exact keyOK_shift (hy.key k' hk') hw hv
  · simp only [tensorR, List.mem_append, List.mem_map] at hc
    rcases hc with hc | ⟨c', hc', rfl⟩
    · exact (hx.ent c hc).mono (by omega) le_rfl le_rfl
    · have := hy.ent c' hc'
      exact ⟨(readOK_shift this.1 _).mono (by omega) le_rfl le_rfl, this.2.1.trans (by omega),
        this.2.2.1.trans (by omega), by simp only; have := this.2.2.2; omega⟩
  · simp only [tensorR, List.mem_append, List.mem_map] at ho
    rcases ho with ho | ⟨o', ho', rfl⟩
    · exact ⟨(hx.off o ho).1.trans (by omega), (hx.off o ho).2.trans (by omega)⟩
    · exact ⟨(hy.off o' ho').1.trans (by omega), by simp only; have := (hy.off o' ho').2; omega⟩

/-- The node count of a tensor is the sum of the node counts plus one. -/
theorem nodeCount_tensorR (rx ry : List (ℕ × Bool)) (x y : KtRep) :
    nodeCount (rx ++ ry, tensorR x y) = nodeCount (rx, x) + nodeCount (ry, y) + 1 := by
  simp only [nodeCount, tensorR, List.length_append, List.length_map, List.length_singleton]
  omega

/-- The read runs of the tables have numbers at most `M`. -/
def RunsOK (M : ℕ) (tt : TrackTables) : Prop :=
  ∀ r ∈ tt.runs, ∀ c ∈ r.2.2, c.2.2.1.1 ≤ M ∧ c.2.2.1.2.1 ≤ M ∧ EndOK M c.2.2.2

/-- The entries of the runs are bounded. -/
theorem runsOf_entry {tt : TrackTables} (h1 : 1 ≤ M) (h : RunsOK M tt) (q : ℕ × Bool) (j : ℕ) :
    (tt.runLetter q j).1 ≤ M ∧ (tt.runLetter q j).2.1 ≤ M ∧ EndOK M (tt.runEnd q j) := by
  have key : ∀ c ∈ (tt.runsOf q).2, c.2.2.1.1 ≤ M ∧ c.2.2.1.2.1 ≤ M ∧ EndOK M c.2.2.2 := by
    intro c hc
    unfold TrackTables.runsOf at hc
    cases hl : tt.runs.lookup q with
    | none => rw [hl] at hc; simp at hc
    | some r =>
      rw [hl, Option.getD_some] at hc
      obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.mp hl
      exact h (q, r) (by rw [hsplit]; simp) c hc
  unfold TrackTables.runLetter TrackTables.runEnd TrackTables.runEntryD TrackTables.runEntry
  cases hg : (tt.runsOf q).2.lookup j with
  | none =>
    simp only [Option.getD_none]
    exact ⟨Nat.zero_le _, Nat.zero_le _, by simp [EndOK, CEnd.code]; omega⟩
  | some c =>
    simp only [Option.getD_some]
    obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.mp hg
    exact key (j, c) (by rw [hsplit]; simp)

/-- Reading an entry of a bounded node gives a bounded carried entry. -/
theorem entOK_readEntryR {tt : TrackTables} {p' : ℕ × Bool} {x : KtRep} {i : ℕ}
    {c : MemberRead × (ℕ × ℕ × Bool) × ℕ} (h9 : 9 ≤ M) (hA : 1 ≤ A) (hruns : RunsOK M tt)
    (hpre : ∀ P ∈ x.2.1, AccOK M A P) (hent : ∀ c ∈ x.2.2.2.1, EntOK M A E c) (h : readEntryR tt p' x i = some c) :
    EntOK M A (E + 3) c := by
  have hH : AccOK M A (x.2.1.headD .one) := accOK_headD h9 hA hpre
  have hH1 : AccOK M A ((x.2.1.drop 1).headD .one) := by rw [headD_drop_one]; exact accOK_getD h9 hA hpre 1
  have eF := runsOf_entry (by omega) hruns (p'.1, !p'.2) i
  have eP := runsOf_entry (by omega) hruns p' (tt.runCount p' - 1 - i)
  have hread : ∀ (t : MemberRead × (ℕ × ℕ × Bool) × ℕ) (e₁ e₂ : CEnd) (g₁ g₂ : AccTerm), EntOK M A E t →
      EndOK M e₁ → EndOK M e₂ → AccOK M A g₁ → AccOK M A g₂ →
      ReadOK M A (E + 3) (.ratio t.1 (.at e₁ g₁) (.at e₂ g₂)) := by
    intro t e₁ e₂ g₁ g₂ htE he₁ he₂ hg₁ hg₂
    refine ⟨by simp only [MemberRead.tokens, List.length_append, List.length_singleton]; have := htE.1.1; omega,
      fun o ho eg heg => ?_⟩
    simp only [MemberRead.tokens, List.mem_append, List.mem_singleton] at ho
    rcases ho with ((ho | rfl) | rfl) | rfl
    · exact (htE.1.2 o ho eg heg)
    · simp only [Option.mem_def, Option.some.injEq] at heg; subst heg; exact ⟨he₁, hg₁⟩
    · simp only [Option.mem_def, Option.some.injEq] at heg; subst heg; exact ⟨he₂, hg₂⟩
    · simp at heg
  unfold readEntryR at h
  simp only at h
  cases hen : tt.runEnters (p'.1, !p'.2) i with
  | true =>
    simp only [hen, ↓reduceIte] at h
    split_ifs at h with hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have htE := hent t (List.mem_of_find?_eq_some ht)
    exact ⟨hread t _ _ _ _ htE eF.2.2 eP.2.2 hH hH1, eP.1, eP.2.1, htE.2.2.2⟩
  | false =>
    simp only [hen, Bool.false_eq_true, ↓reduceIte] at h
    split_ifs at h with hr
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have htE := hent t (List.mem_of_find?_eq_some ht)
    exact ⟨hread t _ _ _ _ htE eP.2.2 eF.2.2 hH1 hH, eF.1, eF.2.1, htE.2.2.2⟩

/-- **The tracked cap on tokens** keeps the bounds and adds three tokens to the bound on member reads. -/
theorem nodeOK_capNodeR {tt : TrackTables} {p' : ℕ × Bool} {row row₀ : List (ℕ × Bool)} {x : KtRep}
    (h9 : 9 ≤ M) (he0 : tt.e0 ≤ M) (ha : ∀ e, tt.addrOf e ≤ M) (hruns : RunsOK M tt) (hA : 1 ≤ A)
    (hT : x.1.length ≤ M) (hp' : p'.1 ≤ M) (hrow : ∀ q ∈ row, q.1 ≤ M) (h : NodeOK M A E (row₀, x)) :
    NodeOK M A (E + 3) (row, capNodeR tt p' row x) := by
  have hH : AccOK M A (x.2.1.headD .one) := accOK_headD h9 hA h.pre
  have hH1 : AccOK M A ((x.2.1.drop 1).headD .one) := by rw [headD_drop_one]; exact accOK_getD h9 hA h.pre 1
  refine ⟨hrow, fun t ht => ?_, fun P hP => ?_, fun k hk => ?_, fun c hc => ?_, h.off⟩
  · exact capNodeT_ok (moveOK_of h9 he0 ha) p' row h.tok t ht
  · exact h.pre P (List.mem_of_mem_drop hP)
  · simp only [capNodeR, List.mem_append, List.mem_singleton] at hk
    rcases hk with hk | rfl
    · exact h.key k hk
    · have := wordCountT_le x.1
      exact ⟨by simp only; omega, by simp only [KeyOrigin.code]; omega, by simp only [KeyOrigin.code]; omega,
        by simp only [KeyOrigin.code]; omega, hH, hH1⟩
  · simp only [capNodeR, List.mem_append, List.mem_filterMap] at hc
    rcases hc with hc | ⟨i, -, hi⟩
    · exact (h.ent c hc).mono le_rfl le_rfl (by omega)
    · exact entOK_readEntryR h9 hA hruns h.pre h.ent hi

/-- A bound on the node count after capping. -/
theorem nodeCount_capNodeR (tt : TrackTables) (p' : ℕ × Bool) (row : List (ℕ × Bool)) (x : KtRep) :
    nodeCount (row, capNodeR tt p' row x) ≤
      row.length + x.1.length + 2 * row.length + 4 + x.2.1.length + (x.2.2.1.length + 1) +
        (x.2.2.2.1.length + (tt.runReads (p'.1, !p'.2)).length) + x.2.2.2.2.length := by
  simp only [nodeCount, capNodeR, length_capNodeT, List.length_append, List.length_singleton, List.length_drop]
  have := List.length_filterMap_le (readEntryR tt p' x) (tt.runReads (p'.1, !p'.2))
  omega

end MoveBounds

/-! ## One step of the elimination keeps the bounds -/

section StepBounds

/-- The number of ports of the rows of a state. -/
def portsOf (s : List RNode) : ℕ := (s.map fun x => x.1.length).sum

/-- **The growth of a step**: the entries written by at most three rotations by at most `P + 1` ports, a tensor
product and a cap, with at most `L` read entries. -/
def stepG (P L : ℕ) : ℕ := 3 * (P + 1) * (2 * P + 15) + 2 * P + 8 + L

/-- The token count is at most the node count. -/
theorem tok_le_nodeCount (x : RNode) : x.2.1.length ≤ nodeCount x := by unfold nodeCount; omega

/-- The row length is at most the node count. -/
theorem row_le_nodeCount (x : RNode) : x.1.length ≤ nodeCount x := by unfold nodeCount; omega

variable {M A E P L : ℕ} {tt : TrackTables}

/-- The index of an element in a row is at most its length. -/
theorem idxOf_le_length {row : List (ℕ × Bool)} {q : ℕ × Bool} : row.idxOf q ≤ row.length := List.idxOf_le_length

/-- **The tracked fusion on tokens** keeps the bounds of a step. -/
theorem fuseR_bound {e : ℕ} {b : Bool} {x y : RNode} (h9 : 9 ≤ M) (he0 : tt.e0 ≤ M) (ha : ∀ e, tt.addrOf e ≤ M)
    (hruns : RunsOK M tt) (hL : ∀ q, (tt.runReads q).length ≤ L) (hA : 1 ≤ A) (he : e ≤ M)
    (hP : x.1.length + y.1.length ≤ P)
    {T' : ℕ} (hT : nodeCount x + nodeCount y + stepG P L ≤ T') (hx : NodeOK M A E x) (hy : NodeOK M A E y) :
    NodeOK (M + 3 * (P + 1) * (T' + 3) + T') (A + 3 * (P + 1) * (3 * T' + 4)) (E + 3) (fuseR tt e b x y) ∧
      nodeCount (fuseR tt e b x y) + 1 ≤ nodeCount x + nodeCount y + stepG P L ∧
      (fuseR tt e b x y).1.length ≤ x.1.length + y.1.length ∧
      ∀ q ∈ (fuseR tt e b x y).1, q ∈ x.1 ∨ q ∈ y.1 := by
  have hxt := tok_le_nodeCount x
  have hyt := tok_le_nodeCount y
  have hG : 3 * (P + 1) * (2 * P + 15) + 2 * P + 8 + L ≤ stepG P L := le_rfl
  have hkx' : x.1.idxOf (e, b) + 1 ≤ P + 1 := by have := @idxOf_le_length x.1 (e, b); omega
  have hky' : y.1.idxOf (e, !b) ≤ P + 1 := by have := @idxOf_le_length y.1 (e, !b); omega
  obtain ⟨xl, xm, xt, xc⟩ := rotKR_props tt.e0 tt.addrOf (x.1.idxOf (e, b) + 1) x
  obtain ⟨yl, ym, yt, yc⟩ := rotKR_props tt.e0 tt.addrOf (y.1.idxOf (e, !b)) y
  have e3 : 3 * (P + 1) * (2 * P + 15) = (P + 1) * (2 * P + 15) + (P + 1) * (2 * P + 15) + (P + 1) * (2 * P + 15) := by
    ring
  have hkxL : (x.1.idxOf (e, b) + 1) * (2 * x.1.length + 12) ≤ (P + 1) * (2 * P + 15) :=
    Nat.mul_le_mul hkx' (by omega)
  have hkyL : y.1.idxOf (e, !b) * (2 * y.1.length + 12) ≤ (P + 1) * (2 * P + 15) := Nat.mul_le_mul hky' (by omega)
  have hkxC : (x.1.idxOf (e, b) + 1) * (2 * x.1.length + 15) ≤ (P + 1) * (2 * P + 15) :=
    Nat.mul_le_mul hkx' (by omega)
  have hkyC : y.1.idxOf (e, !b) * (2 * y.1.length + 15) ≤ (P + 1) * (2 * P + 15) := Nat.mul_le_mul hky' (by omega)
  have hx' := nodeOK_rotKR (E := E) (T := T') (x.1.idxOf (e, b) + 1) x h9 he0 ha hA (by omega) hx
  have hy' := nodeOK_rotKR (E := E) (T := T') (y.1.idxOf (e, !b)) y h9 he0 ha hA (by omega) hy
  have hM1x := Nat.mul_le_mul_right (T' + 3) hkx'
  have hM1y := Nat.mul_le_mul_right (T' + 3) hky'
  have hA1x := Nat.mul_le_mul_right (3 * T' + 4) hkx'
  have hA1y := Nat.mul_le_mul_right (3 * T' + 4) hky'
  simp only [fuseR]
  generalize x.1.idxOf (e, b) + 1 = kx at *
  generalize y.1.idxOf (e, !b) = ky at *
  generalize rotKR tt.e0 tt.addrOf kx x = x' at *
  generalize rotKR tt.e0 tt.addrOf ky y = y' at *
  have hxt' : x'.2.1.length ≤ T' := by omega
  have hten := nodeOK_tensorR (T := T') (h9.trans (by omega : M ≤ M + (P + 1) * (T' + 3))) hxt'
    (hx'.mono (by omega : M + kx * (T' + 3) ≤ M + (P + 1) * (T' + 3))
      (by omega : A + kx * (3 * T' + 4) ≤ A + (P + 1) * (3 * T' + 4)) le_rfl)
    (hy'.mono (by omega : M + ky * (T' + 3) ≤ M + (P + 1) * (T' + 3))
      (by omega : A + ky * (3 * T' + 4) ≤ A + (P + 1) * (3 * T' + 4)) le_rfl)
  have htokT : (tensorR x'.2 y'.2).1.length = x'.2.1.length + y'.2.1.length + 1 := by
    simp only [tensorR, List.length_append, List.length_singleton]
  have htn := nodeCount_tensorR x'.1 y'.1 x'.2 y'.2
  have hkt' : x'.1.length - 1 ≤ P := by omega
  have hrowt : (x'.1 ++ y'.1).length ≤ P := by simp only [List.length_append]; omega
  have hktL : (x'.1.length - 1) * (2 * (x'.1 ++ y'.1).length + 12) ≤ (P + 1) * (2 * P + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hktC : (x'.1.length - 1) * (2 * (x'.1 ++ y'.1).length + 15) ≤ (P + 1) * (2 * P + 15) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨tl, tm, tt', tc⟩ := rotKR_props tt.e0 tt.addrOf (x'.1.length - 1) (x'.1 ++ y'.1, tensorR x'.2 y'.2)
  have ht := nodeOK_rotKR (e0 := tt.e0) (addr := tt.addrOf) (E := E) (T := T') (x'.1.length - 1)
    (x'.1 ++ y'.1, tensorR x'.2 y'.2) (M := M + (P + 1) * (T' + 3) + T') (A := A + (P + 1) * (3 * T' + 4))
    (by omega) (he0.trans (by omega)) (fun e => le_trans (ha e) (by omega : M ≤ M + (P + 1) * (T' + 3) + T'))
    (by omega)
    (by simp only; rw [htokT]; omega) hten
  have hMt := Nat.mul_le_mul_right (T' + 3) hkt'
  have hAt := Nat.mul_le_mul_right (3 * T' + 4) hkt'
  have e4 : 3 * (P + 1) * (T' + 3) = (P + 1) * (T' + 3) + (P + 1) * (T' + 3) + (P + 1) * (T' + 3) := by ring
  have e5 : (P + 1) * (T' + 3) = P * (T' + 3) + (T' + 3) := by ring
  have e6 : 3 * (P + 1) * (3 * T' + 4) = (P + 1) * (3 * T' + 4) + (P + 1) * (3 * T' + 4) + (P + 1) * (3 * T' + 4) := by
    ring
  have e7 : (P + 1) * (3 * T' + 4) = P * (3 * T' + 4) + (3 * T' + 4) := by ring
  generalize x'.1.length - 1 = kt at *
  generalize rotKR tt.e0 tt.addrOf kt (x'.1 ++ y'.1, tensorR x'.2 y'.2) = t at *
  have hrows : ∀ q ∈ t.1.drop 2, q ∈ x.1 ∨ q ∈ y.1 := by
    intro q hq
    have := tm q (List.mem_of_mem_drop hq)
    rcases List.mem_append.mp this with h | h
    · exact Or.inl (xm q h)
    · exact Or.inr (ym q h)
  have htok_t : t.2.1.length ≤ T' := by
    simp only at tt'
    rw [htokT] at tt'
    omega
  have hcap := nodeOK_capNodeR (tt := tt) (p' := (e, !b)) (row := t.1.drop 2)
    (h9.trans (by omega : M ≤ M + (P + 1) * (T' + 3) + T' + kt * (T' + 3)))
    (he0.trans (by omega)) (fun e' => (ha e').trans (by omega)) (fun r hr c hc => by
      have := hruns r hr c hc
      exact ⟨this.1.trans (by omega), this.2.1.trans (by omega), this.2.2.mono (by omega)⟩) (by omega)
    (htok_t.trans (by omega)) (he.trans (by omega)) (fun q hq => by
      rcases hrows q hq with h | h
      · exact (hx.row q h).trans (by omega)
      · exact (hy.row q h).trans (by omega)) ht
  have hcn := nodeCount_capNodeR tt (e, !b) (t.1.drop 2) t.2
  have htl : t.1.length = x'.1.length + y'.1.length := by rw [tl]; simp
  refine ⟨hcap.mono (by omega) (by omega) le_rfl, ?_, ?_, hrows⟩
  · have hrc := hL (e, b)
    have hd : (t.1.drop 2).length ≤ t.1.length := by simp
    unfold nodeCount at hcn tc htn xc yc ⊢
    simp only [List.length_append, Bool.not_not] at hcn tc htn xc yc hktC ⊢
    omega
  · simp only [List.length_drop]
    omega

/-- **The tracked cap of a loop on tokens** keeps the bounds of a step. -/
theorem capLoopR_bound {e : ℕ} {b : Bool} {x : RNode} (h9 : 9 ≤ M) (he0 : tt.e0 ≤ M) (ha : ∀ e, tt.addrOf e ≤ M)
    (hruns : RunsOK M tt) (hL : ∀ q, (tt.runReads q).length ≤ L) (hA : 1 ≤ A) (he : e ≤ M) (hP : x.1.length ≤ P)
    {T' : ℕ} (hT : nodeCount x + stepG P L ≤ T') (hx : NodeOK M A E x) :
    NodeOK (M + 3 * (P + 1) * (T' + 3) + T') (A + 3 * (P + 1) * (3 * T' + 4)) (E + 3) (capLoopR tt e b x) ∧
      nodeCount (capLoopR tt e b x) + 1 ≤ nodeCount x + stepG P L ∧
      (capLoopR tt e b x).1.length ≤ x.1.length ∧ ∀ q ∈ (capLoopR tt e b x).1, q ∈ x.1 := by
  have hxt := tok_le_nodeCount x
  have hk' : x.1.idxOf (e, b) ≤ P + 1 := by have := @idxOf_le_length x.1 (e, b); omega
  obtain ⟨xl, xm, xt, xc⟩ := rotKR_props tt.e0 tt.addrOf (x.1.idxOf (e, b)) x
  have hkL : x.1.idxOf (e, b) * (2 * x.1.length + 12) ≤ (P + 1) * (2 * P + 15) := Nat.mul_le_mul hk' (by omega)
  have hkC : x.1.idxOf (e, b) * (2 * x.1.length + 15) ≤ (P + 1) * (2 * P + 15) := Nat.mul_le_mul hk' (by omega)
  have e3 : 3 * (P + 1) * (2 * P + 15) = (P + 1) * (2 * P + 15) + (P + 1) * (2 * P + 15) + (P + 1) * (2 * P + 15) := by
    ring
  have hG : 3 * (P + 1) * (2 * P + 15) + 2 * P + 8 + L ≤ stepG P L := le_rfl
  have hx' := nodeOK_rotKR (E := E) (T := T') (x.1.idxOf (e, b)) x h9 he0 ha hA (by omega) hx
  have hM1 := Nat.mul_le_mul_right (T' + 3) hk'
  have hA1 := Nat.mul_le_mul_right (3 * T' + 4) hk'
  have e4 : 3 * (P + 1) * (T' + 3) = (P + 1) * (T' + 3) + (P + 1) * (T' + 3) + (P + 1) * (T' + 3) := by ring
  have e6 : 3 * (P + 1) * (3 * T' + 4) = (P + 1) * (3 * T' + 4) + (P + 1) * (3 * T' + 4) + (P + 1) * (3 * T' + 4) := by
    ring
  simp only [capLoopR]
  generalize x.1.idxOf (e, b) = k at *
  generalize rotKR tt.e0 tt.addrOf k x = x' at *
  have hcap := nodeOK_capNodeR (tt := tt) (p' := (e, !b)) (row := x'.1.drop 2)
    (h9.trans (by omega : M ≤ M + k * (T' + 3) + T')) (he0.trans (by omega)) (fun e' => (ha e').trans (by omega))
    (fun r hr c hc => by
      have := hruns r hr c hc
      exact ⟨this.1.trans (by omega), this.2.1.trans (by omega), this.2.2.mono (by omega)⟩) (by omega)
    (by omega) (he.trans (by omega)) (fun q hq => (hx.row q (xm q (List.mem_of_mem_drop hq))).trans (by omega))
    (hx'.mono (by omega : M + k * (T' + 3) ≤ M + k * (T' + 3) + T') le_rfl le_rfl)
  have hcn := nodeCount_capNodeR tt (e, !b) (x'.1.drop 2) x'.2
  refine ⟨hcap.mono (by omega) (by omega) le_rfl, ?_, by simp only [List.length_drop]; omega,
    fun q hq => xm q (List.mem_of_mem_drop hq)⟩
  have hrc := hL (e, b)
  have hd : (x'.1.drop 2).length ≤ x'.1.length := by simp
  unfold nodeCount at hcn xc ⊢
  simp only [Bool.not_not] at hcn xc ⊢
  omega

/-- The state count of a cons is the node count plus the state count plus one. -/
theorem stateCount_cons (x : RNode) (l : List RNode) : stateCount (x :: l) = nodeCount x + stateCount l + 1 := by
  simp only [stateCount, List.map_cons, List.sum_cons, List.length_cons]; ring

/-- The state count is invariant under permutation. -/
theorem stateCount_perm {s t : List RNode} (h : s.Perm t) : stateCount s = stateCount t := by
  unfold stateCount; rw [(h.map nodeCount).sum_eq, h.length_eq]

/-- The port count of a cons is the row length plus the port count. -/
theorem portsOf_cons (x : RNode) (l : List RNode) : portsOf (x :: l) = x.1.length + portsOf l := by
  simp [portsOf]

/-- The port count is invariant under permutation. -/
theorem portsOf_perm {s t : List RNode} (h : s.Perm t) : portsOf s = portsOf t := by
  unfold portsOf; rw [(h.map _).sum_eq]

/-- The context of a step has numbers at most `M` and at most `L` read entries at every cap. -/
def CtxOK (M L : ℕ) (tt : TrackTables) : Prop :=
  tt.e0 ≤ M ∧ (∀ e, tt.addrOf e ≤ M) ∧ RunsOK M tt ∧ ∀ q, (tt.runReads q).length ≤ L

/-- The context bound is monotone in its bound. -/
theorem CtxOK.mono {M M' L : ℕ} (hM : M ≤ M') {tt : TrackTables} (h : CtxOK M L tt) : CtxOK M' L tt :=
  ⟨h.1.trans hM, fun e => (h.2.1 e).trans hM, fun r hr c hc => ⟨(h.2.2.1 r hr c hc).1.trans hM,
    (h.2.2.1 r hr c hc).2.1.trans hM, (h.2.2.1 r hr c hc).2.2.mono hM⟩, h.2.2.2⟩

/-- **One tracked step on tokens keeps the bounds**, raised as for the moves of a step. -/
theorem elimStepR_bound {s : List RNode} (h9 : 9 ≤ M) (hc : CtxOK M L tt) (hA : 1 ≤ A)
    (hs : ∀ x ∈ s, NodeOK M A E x) (hP : portsOf s ≤ P) {T' : ℕ} (hT : stateCount s + stepG P L ≤ T') :
    (∀ x ∈ elimStepR tt s, NodeOK (M + 3 * (P + 1) * (T' + 3) + T') (A + 3 * (P + 1) * (3 * T' + 4)) (E + 3) x) ∧
      stateCount (elimStepR tt s) ≤ stateCount s + stepG P L ∧ portsOf (elimStepR tt s) ≤ portsOf s := by
  obtain ⟨he0, ha, hruns, hL⟩ := hc
  have hmono : ∀ x, NodeOK M A E x →
      NodeOK (M + 3 * (P + 1) * (T' + 3) + T') (A + 3 * (P + 1) * (3 * T' + 4)) (E + 3) x :=
    fun x hx => hx.mono (by omega) (by omega) (by omega)
  unfold elimStepR
  cases hf : fuseSplit s with
  | some r =>
    obtain ⟨q, x, y, rest⟩ := r
    obtain ⟨hperm, hq, -⟩ := fuseSplit_spec hf
    have hx := hs x (hperm.symm.subset List.mem_cons_self)
    have hy := hs y (hperm.symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))
    have hsc := stateCount_perm hperm
    have hps := portsOf_perm hperm
    rw [stateCount_cons, stateCount_cons] at hsc
    rw [portsOf_cons, portsOf_cons] at hps
    obtain ⟨h1, h2, h3, -⟩ := fuseR_bound (P := P) (L := L) (b := q.2) h9 he0 ha hruns hL hA (hx.row q hq)
      (by omega) (T' := T') (by omega) hx hy
    refine ⟨fun z hz => ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact h1
      · exact hmono z (hs z (hperm.symm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))))
    · rw [stateCount_cons]; omega
    · rw [portsOf_cons]; omega
  | none =>
    simp only
    cases hc : capSplit s with
    | some r =>
      obtain ⟨q, x, rest⟩ := r
      obtain ⟨hperm, hq, -⟩ := capSplit_spec hc
      have hx := hs x (hperm.symm.subset List.mem_cons_self)
      have hsc := stateCount_perm hperm
      have hps := portsOf_perm hperm
      rw [stateCount_cons] at hsc
      rw [portsOf_cons] at hps
      obtain ⟨h1, h2, h3, -⟩ := capLoopR_bound (P := P) (L := L) (b := q.2) h9 he0 ha hruns hL hA (hx.row q hq)
        (by omega) (T' := T') (by omega) hx
      refine ⟨fun z hz => ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact h1
        · exact hmono z (hs z (hperm.symm.subset (List.mem_cons_of_mem _ hz)))
      · rw [stateCount_cons]; omega
      · rw [portsOf_cons]; omega
    | none =>
      simp only
      exact ⟨fun z hz => hmono z (hs z hz), by omega, le_rfl⟩

/-- **The steps of the elimination keep the bounds**: after the steps of a list of contexts, the bound on numbers
has grown by `D` per step, the bound on terms by `DA` per step, the bound on member reads by three per step. -/
theorem foldl_elimStepR_bound {P L TJ : ℕ} : ∀ (cs : List TrackTables) (s : List RNode) (M A E : ℕ),
    9 ≤ M → 1 ≤ A → (∀ c ∈ cs, CtxOK M L c) → (∀ x ∈ s, NodeOK M A E x) → portsOf s ≤ P →
    stateCount s + (cs.length + 1) * stepG P L ≤ TJ →
    (∀ x ∈ cs.foldl (fun s c => elimStepR c s) s, NodeOK (M + cs.length * (3 * (P + 1) * (TJ + 3) + TJ))
      (A + cs.length * (3 * (P + 1) * (3 * TJ + 4))) (E + 3 * cs.length) x) ∧
    stateCount (cs.foldl (fun s c => elimStepR c s) s) ≤ stateCount s + cs.length * stepG P L ∧
    portsOf (cs.foldl (fun s c => elimStepR c s) s) ≤ P
  | [], s, M, A, E, _, _, _, hs, hP, _ =>
      ⟨fun x hx => (hs x hx).mono (by simp) (by simp) (by simp), by simp, hP⟩
  | c :: cs, s, M, A, E, h9, hA, hc, hs, hP, hT => by
      rw [List.foldl_cons]
      have hc0 := hc c List.mem_cons_self
      have hT' : stateCount s + stepG P L ≤ TJ := by
        simp only [List.length_cons] at hT
        have : stepG P L ≤ (cs.length + 1 + 1) * stepG P L := Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨h1, h2, h3⟩ := elimStepR_bound (E := E) (P := P) (T' := TJ) h9 hc0 hA hs hP hT'
      have ih := @foldl_elimStepR_bound P L TJ cs (elimStepR c s) (M + (3 * (P + 1) * (TJ + 3) + TJ))
        (A + 3 * (P + 1) * (3 * TJ + 4)) (E + 3) (by omega) (by omega)
        (fun c' hc' => (hc c' (List.mem_cons_of_mem c hc')).mono (by omega))
        (fun x hx => (h1 x hx).mono (by omega) le_rfl le_rfl) (by omega) (by
          simp only [List.length_cons] at hT
          have e1 : (cs.length + 1 + 1) * stepG P L = (cs.length + 1) * stepG P L + stepG P L := by ring
          omega)
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨fun x hx => ?_, ?_, i3⟩
      · have := i1 x hx
        refine this.mono ?_ ?_ ?_
        · simp only [List.length_cons]; ring_nf; omega
        · simp only [List.length_cons]; ring_nf; omega
        · simp only [List.length_cons]; omega
      · simp only [List.length_cons]
        have e1 : (cs.length + 1) * stepG P L = cs.length * stepG P L + stepG P L := by ring
        omega

end StepBounds

/-! ## The bounds of an input from its size -/

section OfSize

open SymPlGH.Record.Direct.CompileProg (TokOK lt_two_pow_of_size sum_le_listSize)

variable {n : ℕ}

/-- A value of bit size at most `n` is at most `2 ^ n`. -/
theorem le_pow_of_size {v : ℕ} (h : natBitEncoding.size v ≤ n) : v ≤ 2 ^ n := (lt_two_pow_of_size h).le

/-- The bit size of `2 ^ n` is at least `n`. -/
theorem size_pow_ge : n ≤ natBitEncoding.size (2 ^ n) := by
  rw [natBitEncoding_size_eq_natSize, Nat.size_pow]; omega

/-- The size of the first component is at most the size of the pair. -/
theorem prod_fst_size_le {α β : Type} (e₁ : BitEncoding α) (e₂ : BitEncoding β) (a : α × β) :
    e₁.size a.1 ≤ (prodBitEncoding e₁ e₂).size a := by rw [prodBitEncoding_size]; omega

/-- The size of the second component is at most the size of the pair. -/
theorem prod_snd_size_le {α β : Type} (e₁ : BitEncoding α) (e₂ : BitEncoding β) (a : α × β) :
    e₂.size a.2 ≤ (prodBitEncoding e₁ e₂).size a := by rw [prodBitEncoding_size]; omega

/-- An accumulator term of bit size at most `n` is bounded by `2 ^ n` and `n`. -/
theorem accOK_of_size {P : AccTerm} (h : accTermBits.size P ≤ n) : AccOK (2 ^ n) n P := by
  rw [accTermBits_size] at h
  refine ⟨(length_le_listBitEncodingSize _ _).trans h, fun t ht => ?_⟩
  have := (elementSize_le_listBitEncodingSize accTokBits ht).trans h
  exact ⟨le_pow_of_size ((prod_fst_size_le _ _ t).trans this), le_pow_of_size ((prod_snd_size_le _ _ t).trans this)⟩

/-- An end of bit size at most `n` is bounded by `2 ^ n`. -/
theorem endOK_of_size {e : CEnd} (h : cEndBits.size e ≤ n) : EndOK (2 ^ n) e := by
  have he : cEndBits.size e = cEndCodeBits.size e.code := rfl
  rw [he] at h
  simp only [prodBitEncoding_size] at h
  exact ⟨le_pow_of_size (by omega), le_pow_of_size (by omega), le_pow_of_size (by omega), le_pow_of_size (by omega)⟩

/-- A key of bit size at most `n` is bounded by `2 ^ n` and `n`. -/
theorem keyOK_of_size {k : ℕ × KeyOrigin} (h : keyBits.size k ≤ n) : KeyOK (2 ^ n) n k := by
  have hk : keyOriginBits.size k.2 = keyCodeBits.size k.2.code := rfl
  rw [prodBitEncoding_size, hk] at h
  have h1 : natBitEncoding.size k.1 ≤ n := by omega
  have h2 : keyCodeBits.size k.2.code ≤ n := by omega
  simp only [prodBitEncoding_size, boolBitEncoding_size] at h2
  exact ⟨le_pow_of_size h1, le_pow_of_size (by omega), le_pow_of_size (by omega), le_pow_of_size (by omega),
    accOK_of_size (by omega), accOK_of_size (by omega)⟩

/-- A member read of bit size at most `n` is bounded by `2 ^ n` and `n`. -/
theorem readOK_of_size {m : MemberRead} (h : memberReadBits.size m ≤ n) : ReadOK (2 ^ n) n n m := by
  have hm : memberReadBits.size m = (listBitEncoding readTokBits).size m.tokens := rfl
  rw [hm] at h
  refine ⟨(length_le_listBitEncodingSize _ _).trans h, fun o ho eg heg => ?_⟩
  have := (elementSize_le_listBitEncodingSize readTokBits ho).trans h
  cases o with
  | none => simp at heg
  | some eg' =>
    simp only [Option.mem_def, Option.some.injEq] at heg
    subst heg
    rw [optionBitEncoding_size_some, prodBitEncoding_size] at this
    exact ⟨endOK_of_size (by omega), (accOK_of_size (by omega)).mono le_rfl le_rfl⟩

/-- A carried entry of bit size at most `n` is bounded by `2 ^ n` and `n`. -/
theorem entOK_of_size {c : MemberRead × (ℕ × ℕ × Bool) × ℕ} (h : carriedBits.size c ≤ n) : EntOK (2 ^ n) n n c := by
  rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size] at h
  exact ⟨readOK_of_size (by omega), le_pow_of_size (by omega), le_pow_of_size (by omega), le_pow_of_size (by omega)⟩

/-- **The bounds of a tracked node from its size.** -/
theorem nodeOK_of_size {x : RNode} (h : rnodeBits.size x ≤ n) : NodeOK (2 ^ n) n n x := by
  rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size,
    prodBitEncoding_size] at h
  refine ⟨fun q hq => ?_, fun t ht => ?_, fun P hP => ?_, fun k hk => ?_, fun c hc => ?_, fun o ho => ?_⟩
  · have := elementSize_le_listBitEncodingSize PB hq
    have h2 : RB.size x.1 = (listBitEncoding PB).size x.1 := rfl
    have h3 : PB.size q = (prodBitEncoding natBitEncoding boolBitEncoding).size q := rfl
    exact le_pow_of_size ((prod_fst_size_le natBitEncoding boolBitEncoding q).trans (by omega))
  · have := elementSize_le_listBitEncodingSize ctokenBits ht
    have h2 : TB.size x.2.1 = (listBitEncoding ctokenBits).size x.2.1 := rfl
    have ht' : ctokenBits.size t ≤ n := by omega
    obtain ⟨a, b, ⟨c, d⟩, ⟨e, f⟩⟩ := t
    simp only [prodBitEncoding_size, boolBitEncoding_size] at ht'
    have hp := size_pow_ge (n := n)
    exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  · exact accOK_of_size ((elementSize_le_listBitEncodingSize accTermBits hP).trans (by omega))
  · exact keyOK_of_size ((elementSize_le_listBitEncodingSize keyBits hk).trans (by omega))
  · exact entOK_of_size ((elementSize_le_listBitEncodingSize carriedBits hc).trans (by omega))
  · have := elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding natBitEncoding) ho
    rw [prodBitEncoding_size] at this
    exact ⟨le_pow_of_size (by omega), le_pow_of_size (by omega)⟩

/-- The node count is at most the bit size of the node. -/
theorem nodeCount_le_size (x : RNode) : nodeCount x ≤ rnodeBits.size x := by
  have h1 := length_le_listBitEncodingSize PB x.1
  have h2 := length_le_listBitEncodingSize ctokenBits x.2.1
  have h3 := length_le_listBitEncodingSize accTermBits x.2.2.1
  have h4 := length_le_listBitEncodingSize keyBits x.2.2.2.1
  have h5 := length_le_listBitEncodingSize carriedBits x.2.2.2.2.1
  have h6 := length_le_listBitEncodingSize (prodBitEncoding natBitEncoding natBitEncoding) x.2.2.2.2.2
  have e1 : RB.size x.1 = (listBitEncoding PB).size x.1 := rfl
  have e2 : TB.size x.2.1 = (listBitEncoding ctokenBits).size x.2.1 := rfl
  unfold nodeCount
  rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size,
    prodBitEncoding_size]
  omega

/-- The state count is at most the bit size of the state. -/
theorem stateCount_le_size (s : List RNode) : stateCount s ≤ (listBitEncoding rnodeBits).size s :=
  sum_le_listSize rnodeBits nodeCount nodeCount_le_size s

/-- The port count is at most the state count. -/
theorem portsOf_le_stateCount (s : List RNode) : portsOf s ≤ stateCount s := by
  unfold portsOf stateCount
  have : ∀ l : List RNode, (l.map fun x => x.1.length).sum ≤ (l.map nodeCount).sum := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := row_le_nodeCount x
      omega
  have := this s
  omega

/-- **The bounds of a context from its size.** -/
theorem ctxOK_of_size {tt : TrackTables} (h : trackTablesBits.size tt ≤ n) : CtxOK (2 ^ n) n tt := by
  have ht : trackTablesBits.size tt = trackTupleBits.size tt.toTuple := rfl
  rw [ht, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size] at h
  simp only [TrackTables.toTuple] at h
  have hruns : ∀ r ∈ tt.runs, trackRunsBits.size r.2 ≤ n := fun r hr => by
    have := elementSize_le_listBitEncodingSize (prodBitEncoding PB trackRunsBits) hr
    rw [prodBitEncoding_size] at this
    omega
  refine ⟨le_pow_of_size (by omega), fun e => ?_, fun r hr c hc => ?_, fun q => ?_⟩
  · show (tt.addr.lookup e).getD 0 ≤ 2 ^ n
    cases hl : tt.addr.lookup e with
    | none => simp
    | some v =>
      obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.mp hl
      have hmem : (e, v) ∈ tt.addr := by rw [hsplit]; simp
      have := elementSize_le_listBitEncodingSize (prodBitEncoding natBitEncoding natBitEncoding) hmem
      rw [prodBitEncoding_size] at this
      simp only at this
      have e1 : CompileProg.tableB.size tt.addr =
          (listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)).size tt.addr := rfl
      exact le_pow_of_size (by simp only [Option.getD_some]; omega)
  · have h1 := hruns r hr
    rw [prodBitEncoding_size] at h1
    have := elementSize_le_listBitEncodingSize
      (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding (prodBitEncoding cellBits cEndBits))) hc
    rw [prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size, prodBitEncoding_size,
      prodBitEncoding_size] at this
    exact ⟨le_pow_of_size (by omega), le_pow_of_size (by omega), endOK_of_size (by omega)⟩
  · unfold TrackTables.runReads TrackTables.runsOf
    cases hl : tt.runs.lookup q with
    | none => simp
    | some r =>
      obtain ⟨l₁, l₂, hsplit, -⟩ := List.lookup_eq_some_iff.mp hl
      have hmem : (q, r) ∈ tt.runs := by rw [hsplit]; simp
      have h1 := hruns _ hmem
      rw [prodBitEncoding_size] at h1
      simp only at h1
      have := length_le_listBitEncodingSize
        (prodBitEncoding natBitEncoding (prodBitEncoding boolBitEncoding (prodBitEncoding cellBits cEndBits))) r.2
      simp only [Option.getD_some, List.length_map]
      omega

end OfSize

/-! ## The prefix bound of the elimination -/

section ElimFold

open SymPlGH.Complexity.TM2ThreadedListFold (IntermediateStateSizeBound stateAfter inputEncoding)

/-- The bit size of `2 ^ n + Y` is at most `n + Y + 1`. -/
theorem size_pow_add_le (n Y : ℕ) : natBitEncoding.size (2 ^ n + Y) ≤ n + Y + 1 := by
  rw [natBitEncoding_size_eq_natSize]
  apply Nat.size_le.mpr
  have h1 : Y < 2 ^ Y := Nat.lt_two_pow_self
  have h2 : 2 ^ n ≤ 2 ^ (n + Y) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ Y ≤ 2 ^ (n + Y) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 2 ^ (n + Y + 1) = 2 ^ (n + Y) + 2 ^ (n + Y) := by rw [pow_succ]; ring
  omega

/-- The constant of the prefix bound of the tracked elimination. -/
def elimKtConstant : ℕ := 1002 * 527 * 5 * 249 * 58

/-- For `k ≤ 5`, the power `(n + 1) ^ k` is at most `(n + 1) ^ 5`. -/
theorem pow_le_pow5 (n k : ℕ) (hk : k ≤ 5) : (n + 1) ^ k ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (by omega) hk

/-- An arithmetic bound used for the size of the tracking elimination. -/
theorem elimKt_arith (n J : ℕ) (hJ : J ≤ n) :
    1002 * unitW (2 ^ n + 9 + J * (3 * (n + 1) * ((n + (n + 1) * stepG n n) + 3) + (n + (n + 1) * stepG n n)))
      (n + 1 + J * (3 * (n + 1) * (3 * (n + (n + 1) * stepG n n) + 4))) (n + 3 * J) * (n + J * stepG n n + 1) ≤
    elimKtConstant * (n + 1) ^ 20 := by
  have p1 := pow_le_pow5 n 1 (by omega)
  have p2 := pow_le_pow5 n 2 (by omega)
  have p3 := pow_le_pow5 n 3 (by omega)
  have p4 := pow_le_pow5 n 4 (by omega)
  rw [pow_one] at p1
  have hG : stepG n n ≤ 56 * (n + 1) ^ 2 := by unfold stepG; nlinarith
  generalize stepG n n = G at *
  have hTJ : n + (n + 1) * G ≤ 57 * (n + 1) ^ 3 := by
    have h1 : (n + 1) * G ≤ (n + 1) * (56 * (n + 1) ^ 2) := Nat.mul_le_mul_left _ hG
    have h2 : (n + 1) * (56 * (n + 1) ^ 2) = 56 * (n + 1) ^ 3 := by ring
    have h3 : n + 1 ≤ (n + 1) ^ 3 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  generalize n + (n + 1) * G = TJ at *
  have hD : 3 * (n + 1) * (TJ + 3) + TJ ≤ 237 * (n + 1) ^ 4 := by
    have h1 : 3 * (n + 1) * (TJ + 3) ≤ 3 * (n + 1) * (57 * (n + 1) ^ 3 + 3) := Nat.mul_le_mul_left _ (by omega)
    have h2 : 3 * (n + 1) * (57 * (n + 1) ^ 3 + 3) = 171 * (n + 1) ^ 4 + 9 * (n + 1) := by ring
    have h3 : (n + 1) ^ 3 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : n + 1 ≤ (n + 1) ^ 4 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hDA : 3 * (n + 1) * (3 * TJ + 4) ≤ 525 * (n + 1) ^ 4 := by
    have h1 : 3 * (n + 1) * (3 * TJ + 4) ≤ 3 * (n + 1) * (3 * (57 * (n + 1) ^ 3) + 4) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : 3 * (n + 1) * (3 * (57 * (n + 1) ^ 3) + 4) = 513 * (n + 1) ^ 4 + 12 * (n + 1) := by ring
    have h4 : n + 1 ≤ (n + 1) ^ 4 := by
      calc n + 1 = (n + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  generalize 3 * (n + 1) * (TJ + 3) + TJ = D at *
  generalize 3 * (n + 1) * (3 * TJ + 4) = DA at *
  have h5 : (n + 1) * (n + 1) ^ 4 = (n + 1) ^ 5 := by ring
  have hJD : J * D ≤ 237 * (n + 1) ^ 5 := by
    have := Nat.mul_le_mul (show J ≤ n + 1 by omega) hD
    nlinarith
  have hJDA : J * DA ≤ 525 * (n + 1) ^ 5 := by
    have := Nat.mul_le_mul (show J ≤ n + 1 by omega) hDA
    nlinarith
  have hJG : J * G ≤ 56 * (n + 1) ^ 3 := by
    have := Nat.mul_le_mul (show J ≤ n + 1 by omega) hG
    have h6 : (n + 1) * (56 * (n + 1) ^ 2) = 56 * (n + 1) ^ 3 := by ring
    omega
  have e20 : (n + 1) ^ 20 = (n + 1) ^ 5 * (n + 1) ^ 5 * (n + 1) ^ 5 * (n + 1) ^ 5 := by ring
  rw [e20]
  generalize (n + 1) ^ 5 = X at *
  have fA : n + 1 + J * DA + 1 ≤ 527 * X := by omega
  have fE : n + 3 * J + 1 ≤ 5 * X := by omega
  have fM : natBitEncoding.size (2 ^ n + 9 + J * D) + 1 ≤ 249 * X := by
    have := size_pow_add_le n (9 + J * D)
    rw [Nat.add_assoc]
    omega
  have fS : n + J * G + 1 ≤ 58 * X := by omega
  unfold unitW elimKtConstant
  have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul fA fE) fM) fS
  calc 1002 * ((n + 1 + J * DA + 1) * (n + 3 * J + 1) * (natBitEncoding.size (2 ^ n + 9 + J * D) + 1)) *
        (n + J * G + 1)
      = 1002 * ((n + 1 + J * DA + 1) * (n + 3 * J + 1) * (natBitEncoding.size (2 ^ n + 9 + J * D) + 1) *
        (n + J * G + 1)) := by ring
    _ ≤ 1002 * (527 * X * (5 * X) * (249 * X) * (58 * X)) := Nat.mul_le_mul_left _ hprod
    _ = 1002 * 527 * 5 * 249 * 58 * (X * X * X * X) := by ring

/-- **The prefix bound of the tracked elimination**: after any prefix of the contexts of the steps, the encoded state
is at most `elimKtConstant · (s + 1) ^ 20`, `s` the size of the input of the fold. -/
theorem elimKt_prefixBound :
    IntermediateStateSizeBound (listBitEncoding rnodeBits) trackTablesBits (fun x => elimStepR x.2 x.1)
      (monomialMajorant elimKtConstant 20) := by
  intro s entries consumed remaining hsplit
  have hin : (inputEncoding (listBitEncoding rnodeBits) trackTablesBits).size (s, entries) =
      2 * (listBitEncoding rnodeBits).size s + 1 + (listBitEncoding trackTablesBits).size entries :=
    prodBitEncoding_size _ _ _
  generalize (inputEncoding (listBitEncoding rnodeBits) trackTablesBits).size (s, entries) = n at hin ⊢
  rw [monomialMajorant_eval]
  have hmem : ∀ c ∈ consumed, c ∈ entries := fun c hc => by rw [hsplit]; exact List.mem_append_left _ hc
  have hJ : consumed.length ≤ n := by
    have := length_le_listBitEncodingSize trackTablesBits entries
    have : consumed.length ≤ entries.length := by rw [hsplit]; simp
    omega
  have hc : ∀ c ∈ consumed, CtxOK (2 ^ n + 9) n c := fun c hc =>
    (ctxOK_of_size ((elementSize_le_listBitEncodingSize trackTablesBits (hmem c hc)).trans (by omega))).mono
      (by omega)
  have hnode : ∀ x ∈ s, NodeOK (2 ^ n + 9) (n + 1) n x := fun x hx =>
    (nodeOK_of_size ((elementSize_le_listBitEncodingSize rnodeBits hx).trans (by omega))).mono (by omega) (by omega)
      le_rfl
  have hsc : stateCount s ≤ n := (stateCount_le_size s).trans (by omega)
  have hP : portsOf s ≤ n := (portsOf_le_stateCount s).trans hsc
  have hstate : stateAfter (fun x => elimStepR x.2 x.1) s consumed =
      consumed.foldl (fun s c => elimStepR c s) s := rfl
  rw [hstate]
  obtain ⟨h1, h2, -⟩ := foldl_elimStepR_bound (P := n) (L := n) (TJ := n + (n + 1) * stepG n n) consumed s
    (2 ^ n + 9) (n + 1) n (Nat.le_add_left 9 _) (Nat.le_add_left 1 n) hc hnode hP (by
      have := Nat.mul_le_mul_right (stepG n n) (show consumed.length + 1 ≤ n + 1 by omega)
      omega)
  have hsize := rnodesBits_size_le h1
  have hS : stateCount (consumed.foldl (fun s c => elimStepR c s) s) + 1 ≤ n + consumed.length * stepG n n + 1 := by
    omega
  calc (listBitEncoding rnodeBits).size (consumed.foldl (fun s c => elimStepR c s) s)
      ≤ 1002 * unitW (2 ^ n + 9 + consumed.length * (3 * (n + 1) * ((n + (n + 1) * stepG n n) + 3) +
          (n + (n + 1) * stepG n n))) (n + 1 + consumed.length * (3 * (n + 1) * (3 * (n + (n + 1) * stepG n n) + 4)))
          (n + 3 * consumed.length) * (stateCount (consumed.foldl (fun s c => elimStepR c s) s) + 1) := hsize
    _ ≤ 1002 * unitW (2 ^ n + 9 + consumed.length * (3 * (n + 1) * ((n + (n + 1) * stepG n n) + 3) +
          (n + (n + 1) * stepG n n))) (n + 1 + consumed.length * (3 * (n + 1) * (3 * (n + (n + 1) * stepG n n) + 4)))
          (n + 3 * consumed.length) * (n + consumed.length * stepG n n + 1) := Nat.mul_le_mul_left _ hS
    _ ≤ elimKtConstant * (n + 1) ^ 20 := elimKt_arith n consumed.length hJ

end ElimFold

end CutGraph

end SymPlGH.Record.Direct
