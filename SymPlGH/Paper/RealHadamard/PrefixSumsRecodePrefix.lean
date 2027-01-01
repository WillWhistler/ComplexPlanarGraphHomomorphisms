module

public import SymPlGH.Paper.RealHadamard.PrefixSumsRecode
public import SymPlGH.Paper.RealHadamard.PrefixSumsReadingValue
public import SymPlGH.Paper.RealHadamard.PrefixSumsIsingValue

/-!
# Prefixes of a recoded word

For Lemma 49.4: the four stages. A node of the reading tree of the recoded word
(`recodeWord`) lies in one of the three stages.

* In the word stage the node pins bit `ν` at the vertex `orderW[p]` exactly when it reaches
  position `ν N + p`, as `isingPin` reads it (`prefix_wordPart_iff`).
* In the label stage all word bits are read, and the rest of the node is a prefix of the label
  digits (`prefix_recode_label`).
* In the index stage all words and labels are read, and the rest of the node is a prefix of the
  index digits (`prefix_recode_index`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

variable {e : ℕ}

/-- The word bits of a recoded word: axis by axis, each axis in the order `orderW`. -/
def wordPart (orderW : List ℕ) (wv : ℕ → Fin e → Bool) : List Bool :=
  (List.finRange e).flatMap fun ν => orderW.map fun v => wv v ν

/-- The label digits of a recoded word, in the order `orderC`. -/
def labelPart (bC : ℕ) (orderC : List ℕ) (lv : ℕ → ℕ) : List Bool :=
  orderC.flatMap fun v => digits bC (lv v)

/-- The index digits of a recoded word, in vertex order. -/
def indexPart (N bI : ℕ) (iv : ℕ → ℕ) : List Bool :=
  (List.range N).flatMap fun v => digits bI (iv v)

theorem recodeWord_eq (N bC bI : ℕ) (orderW orderC : List ℕ) (wv : ℕ → Fin e → Bool) (lv iv : ℕ → ℕ) :
    recodeWord N bC bI orderW orderC wv lv iv =
      wordPart orderW wv ++ labelPart bC orderC lv ++ indexPart N bI iv := rfl

theorem length_wordPart {N : ℕ} {orderW : List ℕ} (hW : orderW.length = N) (wv : ℕ → Fin e → Bool) :
    (wordPart orderW wv).length = e * N := by
  unfold wordPart
  rw [length_flatMap_const _ _ (b := N) (fun ν => by simp [hW])]
  simp

theorem length_labelPart {N bC : ℕ} {orderC : List ℕ} (hC : orderC.length = N) (lv : ℕ → ℕ) :
    (labelPart bC orderC lv).length = N * bC := by
  unfold labelPart
  rw [length_flatMap_const _ _ (fun v => length_digits bC (lv v)), hC]

theorem length_indexPart (N bI : ℕ) (iv : ℕ → ℕ) : (indexPart N bI iv).length = N * bI := by
  unfold indexPart
  rw [length_flatMap_const _ _ (fun v => length_digits bI (iv v)), List.length_range]

/-- The entry of the word bits at position `ν N + p`. -/
theorem getElem_wordPart {N : ℕ} {orderW : List ℕ} (hW : orderW.length = N) (wv : ℕ → Fin e → Bool)
    (ν : Fin e) (p : ℕ) (hp : p < N) (h : ν.val * N + p < (wordPart orderW wv).length) :
    (wordPart orderW wv)[ν.val * N + p] = wv (orderW[p]'(by omega)) ν := by
  have hc := chunkOf_flatMap (fun ν : Fin e => orderW.map fun v => wv v ν) (b := N)
    (fun ν => by simp [hW]) (List.finRange e) ν.val (by simp)
  have h2 : ((List.finRange e).flatMap fun ν => orderW.map fun v => wv v ν)[ν.val * N + p]'h =
      (chunkOf N ((List.finRange e).flatMap fun ν => orderW.map fun v => wv v ν) ν.val)[p]'(by
        rw [hc]; simp [hW, hp]) := by
    unfold chunkOf
    rw [List.getElem_take, List.getElem_drop]
    rfl
  unfold wordPart
  rw [h2]
  simp only [hc, List.getElem_finRange, List.getElem_map]
  rfl

/-- The position of a vertex in a reading order of the vertices below `N`. -/
theorem idxOf_lt_of_perm {N : ℕ} {order : List ℕ} (hp : order.Perm (List.range N)) {v : ℕ}
    (hv : v < N) : order.idxOf v < N := by
  have hmem : v ∈ order := hp.mem_iff.mpr (List.mem_range.mpr hv)
  have := List.idxOf_lt_length_of_mem hmem
  rwa [hp.length_eq, List.length_range] at this

theorem idxOf_getElem_of_perm {N : ℕ} {order : List ℕ} (hp : order.Perm (List.range N)) {p : ℕ}
    (hpN : p < order.length) : order.idxOf (order[p]'hpN) = p :=
  (hp.nodup_iff.mpr List.nodup_range).idxOf_getElem p hpN

theorem getElem_lt_of_perm {N : ℕ} {order : List ℕ} (hp : order.Perm (List.range N)) {p : ℕ}
    (hpN : p < order.length) : order[p]'hpN < N :=
  List.mem_range.mp (hp.mem_iff.mp (List.getElem_mem hpN))

/-- **A node of the word stage** pins bit `ν` at vertex `v` exactly when `isingPin` reads it: a
word of length at most `e N` is a prefix of the word bits of a colouring when the colouring agrees
with every pin it reads. -/
theorem prefix_wordPart_iff {N : ℕ} {orderW : List ℕ} (hW : orderW.Perm (List.range N))
    (wv : ℕ → Fin e → Bool) (u : List Bool) (hu : u.length ≤ e * N) :
    u <+: wordPart orderW wv ↔
      ∀ (v : Fin N) (ν : Fin e) (b : Bool), isingPin orderW N u v ν.val = some b → wv v.val ν = b := by
  have hlen : orderW.length = N := by rw [hW.length_eq, List.length_range]
  have hwl := length_wordPart hlen wv
  rw [List.prefix_iff_getElem]
  constructor
  · rintro ⟨_, h⟩ v ν b hb
    unfold isingPin at hb
    simp only at hb
    split_ifs at hb with hi
    · have hp := idxOf_lt_of_perm hW v.2
      have h1 := h _ hi
      rw [getElem_wordPart hlen wv ν _ hp (by omega), List.getElem_idxOf] at h1
      rw [← h1]
      exact Option.some_injective _ hb
  · intro h
    refine ⟨by omega, fun i hi => ?_⟩
    have hN : 0 < N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · exfalso
        rw [h0, mul_zero] at hu
        omega
      · exact h0
    obtain ⟨ν, p, hpN, rfl⟩ : ∃ ν p, p < N ∧ i = ν * N + p :=
      ⟨i / N, i % N, Nat.mod_lt _ hN, (Nat.div_add_mod' i N).symm⟩
    have hνe : ν < e := by
      by_contra hc
      have : e * N ≤ ν * N := Nat.mul_le_mul_right _ (by omega)
      omega
    have hpo : p < orderW.length := by omega
    have hv := getElem_lt_of_perm hW hpo
    have hpin := h ⟨orderW[p], hv⟩ ⟨ν, hνe⟩ (u[ν * N + p]'hi) (by
      unfold isingPin
      simp only
      rw [idxOf_getElem_of_perm hW hpo, dite_eq_left hi])
    have h3 : ν * N + N ≤ e * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hνe
    rw [getElem_wordPart hlen wv ⟨ν, hνe⟩ p hpN (by simp only; omega)]
    exact hpin.symm

/-- **A node of the label stage**: its first `e N` bits are the word bits, and the rest is a
prefix of the label digits. -/
theorem prefix_recode_label {N bC bI : ℕ} {orderW orderC : List ℕ} (hW : orderW.length = N)
    (wv : ℕ → Fin e → Bool) (lv iv : ℕ → ℕ) (u : List Bool) (hu1 : e * N ≤ u.length)
    (hu2 : u.length ≤ e * N + N * bC) (hC : orderC.length = N) :
    u <+: recodeWord N bC bI orderW orderC wv lv iv ↔
      u.take (e * N) = wordPart orderW wv ∧ u.drop (e * N) <+: labelPart bC orderC lv := by
  rw [recodeWord_eq, List.append_assoc, prefix_append_iff_of_length (by rw [length_wordPart hW]; exact hu1),
    length_wordPart hW, prefix_of_length_le_iff (by rw [List.length_drop, length_labelPart hC]; omega)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, List.prefix_iff_eq_take.mpr h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (List.prefix_iff_eq_take.mp h2).symm⟩

/-- **A node of the index stage**: its first `e N` bits are the word bits, the next `N bC` the
label digits, and the rest is a prefix of the index digits. -/
theorem prefix_recode_index {N bC bI : ℕ} {orderW orderC : List ℕ} (hW : orderW.length = N)
    (wv : ℕ → Fin e → Bool) (lv iv : ℕ → ℕ) (u : List Bool) (hu1 : e * N + N * bC ≤ u.length)
    (hC : orderC.length = N) :
    u <+: recodeWord N bC bI orderW orderC wv lv iv ↔
      u.take (e * N) = wordPart orderW wv ∧ (u.drop (e * N)).take (N * bC) = labelPart bC orderC lv ∧
        u.drop (e * N + N * bC) <+: indexPart N bI iv := by
  rw [recodeWord_eq, List.append_assoc, prefix_append_iff_of_length (by rw [length_wordPart hW]; omega),
    length_wordPart hW, prefix_append_iff_of_length (by rw [List.length_drop, length_labelPart hC]; omega),
    length_labelPart hC, List.drop_drop]

end SymPlGH.Paper.RealHadamard
