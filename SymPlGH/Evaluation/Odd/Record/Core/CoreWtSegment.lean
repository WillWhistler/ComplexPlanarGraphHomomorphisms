module

public import SymPlGH.Evaluation.Odd.Record.Row.RowPreDefs

/-!
# The segment of the word tables of the word subdivisions of the cores

Lemma 14.36 (the word table of a word subdivision is read on the diagonal of
the tuples, the readings of the far and the dual letter of every letter agreeing), Lemma 14.37, with the quotient lemma
of Lemma 12.4.

At every key of the segment (a word subdivision at a lift), with `m` letters, the segment has `mW + 1 + nt`
definitions, all unions of pieces naming earlier definitions (`refsDef`):

* at `k < m`, the agreement of the two readings of the letter `k`: the union over the values `j` of the intersection
  of the fibre of the value `j` of the far reading and that of the dual reading (`foldRel_coreWtEq`); when the
  fibres are those of two labels at the same values, it is the part of the domain where the labels agree
  (`foldRel_coreWtEq_labels`); the definitions at `m ≤ k < mW` are empty;
* at `mW`, the diagonal: the intersection of the agreements of the letters (`foldRel_coreWtDiag`);
* at `mW + 1 + t`, the word table at `t` on the diagonal: the intersection of the table and the diagonal
  (`foldRel_coreWtTab`).

The keys are placed one after the other (`coreWtDefs`, `getElem?_coreWtDefs`), and the segment has the facts of the
fold when the agreements and the tables are preserved (`preFacts_coreWtDefs`); the agreement of two labels that are the
codes, under an injective map, of two coordinates of the tuples is preserved (`preserves_eqCoords`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH SymPlGH.Core
open SymPlGH.Evaluation.Summation (FramePiece FoldDef FoldDefs FoldRel foldRel_eq foldDefRel_none DefRel
  FramePieceRel getD_foldRels_take)

section Defs

variable {r : ℕ}

/-- **A union of pieces naming earlier definitions only**, each piece the list of the definitions it intersects. -/
def refsDef (pcs : List (List ℕ)) : FoldDef r := (pcs.map fun js => (([] : List ℕ), js), none)

variable {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ)

/-- The number of the definitions of a key of the segment. -/
def coreWtWidth : ℕ := mW + 1 + nt

/-- **The definitions of a key** starting at `s`: the agreements of the letters, the diagonal and the word tables on
the diagonal. -/
def coreWtItem (a : κ) (s : ℕ) : FoldDefs r :=
  ((List.range mW).map fun k =>
      refsDef (if k < mOf a then (List.range cnt).map fun j => [bF a k + j, bG a k + j] else [])) ++
    (refsDef [(List.range (mOf a)).map (s + ·)] :: (List.range nt).map fun t => refsDef [[tab a t, s + mW]])

/-- **The segment**: the definitions of the keys one after the other, starting at `s`. -/
def coreWtDefs : List κ → ℕ → FoldDefs r
  | [], _ => []
  | a :: as, s => coreWtItem mW cnt nt mOf bF bG tab a s ++ coreWtDefs as (s + coreWtWidth mW nt)

/-- A word table item has the word table width. -/
theorem length_coreWtItem (a : κ) (s : ℕ) :
    (coreWtItem (r := r) mW cnt nt mOf bF bG tab a s).length = coreWtWidth mW nt := by
  simp only [coreWtItem, coreWtWidth, List.length_append, List.length_map, List.length_range, List.length_cons]
  omega

/-- The word table definitions have one item of the word table width per key. -/
theorem length_coreWtDefs : ∀ (keys : List κ) (s : ℕ),
    (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys s).length = keys.length * coreWtWidth mW nt
  | [], _ => by simp [coreWtDefs]
  | a :: as, s => by
      rw [coreWtDefs, List.length_append, length_coreWtItem, length_coreWtDefs as, List.length_cons, Nat.succ_mul]
      omega

/-- **The definition at `j` of the key at `i`** is the definition at `j` of its definitions. -/
theorem getElem?_coreWtDefs : ∀ (keys : List κ) (s : ℕ) {i j : ℕ} (hi : i < keys.length),
    j < coreWtWidth mW nt →
    (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys s)[i * coreWtWidth mW nt + j]? =
      (coreWtItem (r := r) mW cnt nt mOf bF bG tab keys[i] (s + i * coreWtWidth mW nt))[j]?
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: as, s, i, j, hi, hj => by
      cases i with
      | zero =>
          simp only [coreWtDefs, Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
          rw [List.getElem?_append_left (by rw [length_coreWtItem]; exact hj)]
      | succ i =>
          have hi' : i < as.length := Nat.lt_of_succ_lt_succ hi
          have e : (i + 1) * coreWtWidth mW nt + j =
              (coreWtItem (r := r) mW cnt nt mOf bF bG tab a s).length + (i * coreWtWidth mW nt + j) := by
            rw [length_coreWtItem, Nat.succ_mul]
            omega
          rw [coreWtDefs, e, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
            getElem?_coreWtDefs as _ hi' hj, List.getElem_cons_succ]
          congr 2
          rw [Nat.succ_mul]
          omega

/-- The entries of a word table item below `mW`. -/
theorem getElem?_coreWtItem_eq (a : κ) (s : ℕ) {k : ℕ} (hk : k < mW) :
    (coreWtItem (r := r) mW cnt nt mOf bF bG tab a s)[k]? =
      some (refsDef (if k < mOf a then (List.range cnt).map fun j => [bF a k + j, bG a k + j] else [])) := by
  rw [coreWtItem, List.getElem?_append_left (by simpa using hk)]
  simp [hk]

/-- The entry `mW` of a word table item is the reference definition of the positions `s, …, s + mOf
    a - 1`. -/
theorem getElem?_coreWtItem_diag (a : κ) (s : ℕ) :
    (coreWtItem (r := r) mW cnt nt mOf bF bG tab a s)[mW]? =
      some (refsDef [(List.range (mOf a)).map (s + ·)]) := by
  rw [coreWtItem, List.getElem?_append_right (by simp)]
  simp

/-- The entry `mW + 1 + t` of a word table item is the reference definition of the pair `tab a t`,
    `s + mW`. -/
theorem getElem?_coreWtItem_tab (a : κ) (s : ℕ) {t : ℕ} (ht : t < nt) :
    (coreWtItem (r := r) mW cnt nt mOf bF bG tab a s)[mW + 1 + t]? = some (refsDef [[tab a t, s + mW]]) := by
  rw [coreWtItem, List.getElem?_append_right (by simp; omega)]
  have e : mW + 1 + t - ((List.range mW).map fun k => refsDef (r := r)
      (if k < mOf a then (List.range cnt).map fun j => [bF a k + j, bG a k + j] else [])).length = t + 1 := by
    simp only [List.length_map, List.length_range]
    omega
  rw [e, List.getElem?_cons_succ]
  simp [ht]

end Defs

section Relations

variable {n q r : ℕ} (dom : (Fin n → Fin q) → Prop) (lab : ℕ → (Fin n → Fin q) → Fin r) (pre : FoldDefs r)

/-- **The relation of a union of pieces naming earlier definitions**: the tuples of the domain lying in all the
definitions of some piece. -/
theorem foldRel_refsDef {pcs : List (List ℕ)} {k : ℕ} (hk : pre[k]? = some (refsDef pcs))
    (hlt : ∀ js ∈ pcs, ∀ j ∈ js, j < k) (z : Fin n → Fin q) :
    FoldRel dom (fun _ _ => False) lab pre k z ↔
      dom z ∧ ∃ js ∈ pcs, ∀ j ∈ js, FoldRel dom (fun _ _ => False) lab pre j z := by
  have hk' : k < pre.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hk
    exact absurd hk (by simp)
  have he : pre[k] = refsDef pcs := by
    rw [List.getElem?_eq_getElem hk'] at hk
    exact Option.some.inj hk
  rw [foldRel_eq dom _ lab pre hk', he, refsDef, foldDefRel_none]
  unfold DefRel FramePieceRel
  constructor
  · rintro ⟨_, hpc, hd, -, hj⟩
    obtain ⟨js, hjs, rfl⟩ := List.mem_map.mp hpc
    refine ⟨hd, js, hjs, fun j hjm => ?_⟩
    rw [← getD_foldRels_take dom _ lab pre (Nat.le_of_lt hk') (hlt js hjs j hjm)]
    exact hj j hjm
  · rintro ⟨hd, js, hjs, hj⟩
    refine ⟨_, List.mem_map.mpr ⟨js, hjs, rfl⟩, hd, ⟨fun _ h => absurd h List.not_mem_nil, fun j hjm => ?_⟩⟩
    rw [getD_foldRels_take dom _ lab pre (Nat.le_of_lt hk') (hlt js hjs j hjm)]
    exact hj j hjm

variable {κ : Type} (mW cnt nt : ℕ) (mOf : κ → ℕ) (bF bG : κ → ℕ → ℕ) (tab : κ → ℕ → ℕ) (keys : List κ) (b : ℕ)

/-- The segment placed at `b` in `pre`. -/
def CoreWtPlaced : Prop :=
  ∀ j, j < (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b).length →
    pre[b + j]? = (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b)[j]?

variable {pre mW cnt nt mOf bF bG tab keys b}

/-- The placed word tables hold, at offset `i` times the width plus `j`, the entry `j` of the item
    of the `i`-th key. -/
theorem coreWt_getElem? (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) {i j : ℕ} (hi : i < keys.length)
    (hj : j < coreWtWidth mW nt) :
    pre[b + i * coreWtWidth mW nt + j]? =
      (coreWtItem (r := r) mW cnt nt mOf bF bG tab keys[i] (b + i * coreWtWidth mW nt))[j]? := by
  have hlt : i * coreWtWidth mW nt + j < (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b).length := by
    rw [length_coreWtDefs]
    calc i * coreWtWidth mW nt + j < i * coreWtWidth mW nt + coreWtWidth mW nt := Nat.add_lt_add_left hj _
      _ = (i + 1) * coreWtWidth mW nt := (Nat.succ_mul i _).symm
      _ ≤ keys.length * coreWtWidth mW nt := Nat.mul_le_mul_right _ hi
  rw [Nat.add_assoc, hpre _ hlt, getElem?_coreWtDefs mW cnt nt mOf bF bG tab keys b hi hj]

/-- **The agreement of the readings of a letter** of the key at `i`: the union over the values of the intersections of
the fibres of the value of the far and of the dual reading. -/
theorem foldRel_coreWtEq (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) {i k : ℕ} (hi : i < keys.length)
    (hk : k < mOf keys[i]) (hm : mOf keys[i] ≤ mW)
    (hb : ∀ j < cnt, bF keys[i] k + j < b ∧ bG keys[i] k + j < b) (z : Fin n → Fin q) :
    FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k) z ↔
      dom z ∧ ∃ j < cnt, FoldRel dom (fun _ _ => False) lab pre (bF keys[i] k + j) z ∧
        FoldRel dom (fun _ _ => False) lab pre (bG keys[i] k + j) z := by
  have hkW : k < mW := Nat.lt_of_lt_of_le hk hm
  have hj : k < coreWtWidth mW nt := by unfold coreWtWidth; omega
  have hd := coreWt_getElem? hpre hi hj
  rw [getElem?_coreWtItem_eq mW cnt nt mOf bF bG tab _ _ hkW] at hd
  simp only [hk, ↓reduceIte] at hd
  rw [foldRel_refsDef dom lab pre hd]
  · simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hd, _, ⟨j, hj, rfl⟩, hJ⟩
      exact ⟨hd, j, hj, hJ _ (by simp), hJ _ (by simp)⟩
    · rintro ⟨hd, j, hj, hF, hG⟩
      refine ⟨hd, _, ⟨j, hj, rfl⟩, fun x hx => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hF
      · exact hG
  · intro js hjs x hx
    simp only [List.mem_map, List.mem_range] at hjs
    obtain ⟨j, hj, rfl⟩ := hjs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    have := hb j hj
    rcases hx with rfl | rfl <;> omega

/-- **The agreement of the readings of a letter is the agreement of their labels**, when the fibres of the far and of
the dual reading are those of two labels at the same values, the far label taking one of the values on the domain. -/
theorem foldRel_coreWtEq_labels (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) {i k : ℕ}
    (hi : i < keys.length) (hk : k < mOf keys[i]) (hm : mOf keys[i] ≤ mW)
    (hb : ∀ j < cnt, bF keys[i] k + j < b ∧ bG keys[i] k + j < b)
    (F G : (Fin n → Fin q) → Fin r) (v : ℕ → Fin r)
    (hF : ∀ j < cnt, ∀ z, FoldRel dom (fun _ _ => False) lab pre (bF keys[i] k + j) z ↔ dom z ∧ F z = v j)
    (hG : ∀ j < cnt, ∀ z, FoldRel dom (fun _ _ => False) lab pre (bG keys[i] k + j) z ↔ dom z ∧ G z = v j)
    (hv : ∀ z, dom z → ∃ j < cnt, F z = v j) (z : Fin n → Fin q) :
    FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k) z ↔ dom z ∧ F z = G z := by
  rw [foldRel_coreWtEq dom lab hpre hi hk hm hb]
  constructor
  · rintro ⟨hd, j, hj, h₁, h₂⟩
    exact ⟨hd, ((hF j hj z).mp h₁).2.trans ((hG j hj z).mp h₂).2.symm⟩
  · rintro ⟨hd, he⟩
    obtain ⟨j, hj, hFj⟩ := hv z hd
    exact ⟨hd, j, hj, (hF j hj z).mpr ⟨hd, hFj⟩, (hG j hj z).mpr ⟨hd, he ▸ hFj⟩⟩

/-- **The diagonal of the key at `i`**: the intersection of the agreements of its letters. -/
theorem foldRel_coreWtDiag (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) {i : ℕ} (hi : i < keys.length)
    (hm : mOf keys[i] ≤ mW) (z : Fin n → Fin q) :
    FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + mW) z ↔
      dom z ∧ ∀ k < mOf keys[i], FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k) z := by
  have hj : mW < coreWtWidth mW nt := by unfold coreWtWidth; omega
  have hd := coreWt_getElem? hpre hi hj
  rw [getElem?_coreWtItem_diag] at hd
  rw [foldRel_refsDef dom lab pre hd]
  · simp only [List.mem_singleton, exists_eq_left, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨hd, hJ⟩
      exact ⟨hd, fun k hk => hJ _ ⟨k, hk, rfl⟩⟩
    · rintro ⟨hd, hK⟩
      exact ⟨hd, fun x ⟨k, hk, hx⟩ => hx ▸ hK k hk⟩
  · intro js hjs x hx
    simp only [List.mem_singleton] at hjs
    subst hjs
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    omega

/-- **The word table at `t` of the key at `i` on the diagonal**: the intersection of the table and the diagonal. -/
theorem foldRel_coreWtTab (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b) {i t : ℕ} (hi : i < keys.length)
    (ht : t < nt) (htab : tab keys[i] t < b) (z : Fin n → Fin q) :
    FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + (mW + 1 + t)) z ↔
      dom z ∧ FoldRel dom (fun _ _ => False) lab pre (tab keys[i] t) z ∧
        FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + mW) z := by
  have hj : mW + 1 + t < coreWtWidth mW nt := by unfold coreWtWidth; omega
  have hd := coreWt_getElem? hpre hi hj
  rw [getElem?_coreWtItem_tab mW cnt nt mOf bF bG tab _ _ ht] at hd
  rw [foldRel_refsDef dom lab pre hd]
  · simp only [exists_eq_left, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  · intro js hjs x hx
    simp only [List.mem_singleton] at hjs
    subst hjs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega

end Relations

section Facts

variable {n q r : ℕ} (op : Fin q → Fin q → Fin q → Fin q) {dom : (Fin n → Fin q) → Prop}
  {lab : ℕ → (Fin n → Fin q) → Fin r} {pre : FoldDefs r}
  {κ : Type} {mW cnt nt : ℕ} {mOf : κ → ℕ} {bF bG : κ → ℕ → ℕ} {tab : κ → ℕ → ℕ} {keys : List κ} {b : ℕ}

/-- **The definitions of the segment by key**: the definition at `j` is the definition at `j'` of the key at `i`, with
`j = i W + j'`. -/
theorem coreWtDefs_split {j : ℕ} (hj : j < (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b).length) :
    ∃ i, ∃ hi : i < keys.length, j % coreWtWidth mW nt < coreWtWidth mW nt ∧
      j = i * coreWtWidth mW nt + j % coreWtWidth mW nt ∧
      (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b)[j]? =
        (coreWtItem (r := r) mW cnt nt mOf bF bG tab keys[i] (b + i * coreWtWidth mW nt))[j %
          coreWtWidth mW nt]? := by
  have hw : 0 < coreWtWidth mW nt := by unfold coreWtWidth; omega
  rw [length_coreWtDefs] at hj
  have hi : j / coreWtWidth mW nt < keys.length := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact hj
  have hmod := Nat.mod_lt j hw
  have e : j = j / coreWtWidth mW nt * coreWtWidth mW nt + j % coreWtWidth mW nt := by
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod j _).symm
  refine ⟨j / coreWtWidth mW nt, hi, hmod, e, ?_⟩
  conv_lhs => rw [e]
  exact getElem?_coreWtDefs mW cnt nt mOf bF bG tab keys b hi hmod

/-- **The cases of a definition of a key**: an agreement of a letter, the diagonal, or a word table on it. -/
theorem coreWtItem_cases {j : ℕ} (hj : j < coreWtWidth mW nt) :
    j < mW ∨ j = mW ∨ ∃ t, t < nt ∧ j = mW + 1 + t := by
  unfold coreWtWidth at hj
  by_cases h₁ : j < mW
  · exact Or.inl h₁
  · by_cases h₂ : j = mW
    · exact Or.inr (Or.inl h₂)
    · exact Or.inr (Or.inr ⟨j - (mW + 1), by omega, by omega⟩)

/-- The empty union holds nowhere. -/
theorem foldRel_refsDef_nil {k : ℕ} (hk : pre[k]? = some (refsDef (r := r) [])) (z : Fin n → Fin q) :
    ¬ FoldRel dom (fun _ _ => False) lab pre k z := by
  rw [foldRel_refsDef dom lab pre hk (fun _ h => absurd h List.not_mem_nil)]
  rintro ⟨-, _, h, -⟩
  exact absurd h List.not_mem_nil

/-- **The segment has the facts of the fold** (Section 12): every piece names earlier definitions, the definitions
are unions, and their relations are preserved when the agreements of the letters and the tables are preserved. -/
theorem preFacts_coreWtDefs (hpre : CoreWtPlaced pre mW cnt nt mOf bF bG tab keys b)
    (hdom : PreservesRelation op dom) (hm : ∀ i (hi : i < keys.length), mOf keys[i] ≤ mW)
    (hb : ∀ i (hi : i < keys.length), ∀ k < mOf keys[i], ∀ j < cnt, bF keys[i] k + j < b ∧ bG keys[i] k + j < b)
    (htab : ∀ i (hi : i < keys.length), ∀ t < nt, tab keys[i] t < b)
    (hclEq : ∀ i (hi : i < keys.length), ∀ k < mOf keys[i],
      PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k)))
    (hclTab : ∀ i (hi : i < keys.length), ∀ t < nt,
      PreservesRelation op (FoldRel dom (fun _ _ => False) lab pre (tab keys[i] t))) :
    PreFacts op dom lab pre b (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b) := by
  have hdef : ∀ j (hj : j < (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b).length),
      ∃ pcs, (coreWtDefs (r := r) mW cnt nt mOf bF bG tab keys b)[j] = refsDef pcs ∧
        pre[b + j]? = some (refsDef pcs) ∧ ∀ js ∈ pcs, ∀ x ∈ js, x < b + j := by
    intro j hj
    obtain ⟨i, hi, hj', e, hget⟩ := coreWtDefs_split hj
    have hpj := hpre j hj
    rw [List.getElem?_eq_getElem hj] at hget hpj
    rcases coreWtItem_cases hj' with h | h | ⟨t, ht, h⟩
    · rw [getElem?_coreWtItem_eq mW cnt nt mOf bF bG tab _ _ h] at hget
      refine ⟨_, Option.some.inj hget, hpj.trans hget, fun js hjs x hx => ?_⟩
      by_cases hk : j % coreWtWidth mW nt < mOf keys[i]
      · simp only [hk, ↓reduceIte, List.mem_map, List.mem_range] at hjs
        obtain ⟨y, hy, rfl⟩ := hjs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have := hb i hi _ hk y hy
        rcases hx with rfl | rfl <;> omega
      · simp only [hk, ↓reduceIte] at hjs
        exact absurd hjs List.not_mem_nil
    · rw [h, getElem?_coreWtItem_diag] at hget
      refine ⟨_, Option.some.inj hget, hpj.trans hget, fun js hjs x hx => ?_⟩
      simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have := hm i hi
      omega
    · rw [h, getElem?_coreWtItem_tab mW cnt nt mOf bF bG tab _ _ ht] at hget
      refine ⟨_, Option.some.inj hget, hpj.trans hget, fun js hjs x hx => ?_⟩
      simp only [List.mem_singleton] at hjs
      subst hjs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      have := htab i hi t ht
      rcases hx with rfl | rfl <;> omega
  refine ⟨fun j hj pc hpc => ?_, fun j hj ref href => ?_, fun j hj _ => ?_, fun j hj ref href => ?_⟩
  · obtain ⟨pcs, he, -, hlt⟩ := hdef j hj
    rw [he] at hpc
    obtain ⟨js, hjs, rfl⟩ := List.mem_map.mp hpc
    exact ⟨rfl, hlt js hjs⟩
  · obtain ⟨pcs, he, -, -⟩ := hdef j hj
    rw [he] at href
    exact absurd href (by simp [refsDef])
  · obtain ⟨i, hi, hj', e, -⟩ := coreWtDefs_split hj
    rw [e, ← Nat.add_assoc]
    rcases coreWtItem_cases hj' with h | h | ⟨t, ht, h⟩
    · by_cases hk : j % coreWtWidth mW nt < mOf keys[i]
      · exact hclEq i hi _ hk
      · have hd := coreWt_getElem? (j := j % coreWtWidth mW nt) hpre hi hj'
        rw [getElem?_coreWtItem_eq mW cnt nt mOf bF bG tab _ _ h] at hd
        simp only [hk, ↓reduceIte] at hd
        intro a _ _ ha
        exact absurd ha (foldRel_refsDef_nil hd a)
    · rw [h]
      have e₂ : FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + mW) = fun z => dom z ∧
          ∀ k : Fin (mOf keys[i]), FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k) z := by
        funext z
        rw [propext (foldRel_coreWtDiag dom lab hpre hi (hm i hi) z)]
        exact propext ⟨fun ⟨hd, hk⟩ => ⟨hd, fun k => hk k k.isLt⟩, fun ⟨hd, hk⟩ => ⟨hd, fun k h => hk ⟨k, h⟩⟩⟩
      rw [e₂]
      exact PreservesRelation.inter hdom fun _ _ _ h₁ h₂ h₃ k => hclEq i hi k k.isLt _ _ _ (h₁ k) (h₂ k) (h₃ k)
    · rw [h]
      have e₂ : FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + (mW + 1 + t)) = fun z => dom z ∧
          FoldRel dom (fun _ _ => False) lab pre (tab keys[i] t) z ∧
            FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + mW) z := by
        funext z
        exact propext (foldRel_coreWtTab dom lab hpre hi ht (htab i hi t ht) z)
      have e₃ : FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + mW) = fun z => dom z ∧
          ∀ k : Fin (mOf keys[i]), FoldRel dom (fun _ _ => False) lab pre (b + i * coreWtWidth mW nt + k) z := by
        funext z
        rw [propext (foldRel_coreWtDiag dom lab hpre hi (hm i hi) z)]
        exact propext ⟨fun ⟨hd, hk⟩ => ⟨hd, fun k => hk k k.isLt⟩, fun ⟨hd, hk⟩ => ⟨hd, fun k h => hk ⟨k, h⟩⟩⟩
      rw [e₂, e₃]
      exact PreservesRelation.inter hdom (PreservesRelation.inter (hclTab i hi t ht)
        (PreservesRelation.inter hdom fun _ _ _ h₁ h₂ h₃ k => hclEq i hi k k.isLt _ _ _ (h₁ k) (h₂ k) (h₃ k)))
  · obtain ⟨pcs, he, -, -⟩ := hdef j hj
    rw [he] at href
    exact absurd href (by simp [refsDef])

end Facts

end SymPlGH.Evaluation.Odd.Record
