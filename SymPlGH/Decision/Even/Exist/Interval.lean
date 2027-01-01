module

public import SymPlGH.Decision.Even.CertCloseW
public import SymPlGH.Decision.Even.CertUZero
public import SymPlGH.Decision.Even.Exist.Native

/-!
# The interval calculation of an even certificate from a native class

Section 42 and Theorem 42.2 (every unmarked tree is native when read on its old ports, for two
trees the composition through `d^{0,a}` is again native, and consequently the output space is spanned by native
diagrams at the neutral left pair and passes the linear test of Theorem 41.3; the actual spans of the interval
calculation supply witnesses in the converse direction).

A reached type `t = (tag, kind, slots, i, j)` of the interval calculation reads as a map between words of
letters: from its physical parent leg (tags `0`, `2`) or from its slots (tags `1`, `3`) (`srcK`) to its name,
or to its two names around the mark leg (`tgtK`). The interval names of Section 42 are names: for a native class
`N` whose letter sizes are those of the certificate (`ESizes`), the space of a type is the space of native
matrices from its source word to its target word when its name codes are names (at most `nN`), and zero
otherwise (`WN`). When the tensors of the pieces and the blocks of the decompositions are native and the blocks
end at names (`IntervalLaws`), every rule value on list vectors of these spaces is a composite, Kronecker product
or identity of native matrices, zero as soon as one of its inputs is a type at a code that is not a name (`NEv`),
and the output of a rule is at names when its inputs are; so the spaces are closed under every rule of the
calculation (`closed_of_intervalLaws`). When moreover the native maps of the mark leg and the native effects on two mark
legs take equal values at the head and the tail tuples of the replica test of Theorem 41.3, the test identities
hold (`tests_of_intervalLaws`). By Schur's lemma at the names, the unmarked root readings at names other than
`R₀` vanish (`uzeroIds_of_intervalLaws`; Section 42 requires `U_i = 0` for `i ≠ 0`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even
open SymPlGH.Decision.Even.Cert

/-! ### The words of the reached types -/

/-- The letter of a slot code: `2k` is the kind `k`, `2o + 1` the remainder `o` (of code `o + 1`). -/
def slotL (c : ℕ) : ELtr := if c % 2 = 0 then .kind (c / 2) else .rem (c / 2 + 1)

/-- Slot letter `2k` is the kind `k`. -/
theorem slotL_kind (k : ℕ) : slotL (2 * k) = .kind k := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  simp only [slotL, h1, h2, ↓reduceIte]

/-- Slot letter `2o + 1` is the remainder `o + 1`. -/
theorem slotL_rem (o : ℕ) : slotL (2 * o + 1) = .rem (o + 1) := by
  have h1 : (2 * o + 1) % 2 = 1 := by omega
  have h2 : (2 * o + 1) / 2 = o := by omega
  simp only [slotL, h1, h2, one_ne_zero, ↓reduceIte]

/-- **The source word of a reached type**: its physical parent leg (tags `0`, `2`) or its slots (tags `1`,
`3`). -/
def srcK (t : Key) : List ELtr := if t.1 % 2 = 0 then [.kind t.2.1] else t.2.2.1.map slotL

/-- **The target word of a reached type**: its name (tags `0`, `1`) or its two names around the mark leg
(tags `2`, `3`). -/
def tgtK (lay : EvenLayout) (t : Key) : List ELtr :=
  if t.1 < 2 then [.rem t.2.2.2.1] else [.rem t.2.2.2.1, .kind lay.mk, .rem t.2.2.2.2]

/-- The name codes of a type are names (codes at most `nN`). -/
abbrev AtNames (nN : ℕ) (t : Key) : Prop := t.2.2.2.1 ≤ nN ∧ t.2.2.2.2 ≤ nN

section Words

variable {lay : EvenLayout} {k : ℕ} {l : List ℕ} {i j : ℕ}

/-- The source of a node key of tag zero is its kind. -/
@[simp] theorem srcK_tag0 : srcK (0, k, l, i, j) = [.kind k] := by simp [srcK]
/-- The source of a key of tag one is the letters of its slot list. -/
@[simp] theorem srcK_tag1 : srcK (1, k, l, i, j) = l.map slotL := by simp [srcK]
/-- The source of a key of tag two is its kind. -/
@[simp] theorem srcK_tag2 : srcK (2, k, l, i, j) = [.kind k] := by simp [srcK]
/-- The source of a key of tag three is the letters of its slot list. -/
@[simp] theorem srcK_tag3 : srcK (3, k, l, i, j) = l.map slotL := by simp [srcK]
/-- The target of a key of tag zero is its first remainder. -/
@[simp] theorem tgtK_tag0 : tgtK lay (0, k, l, i, j) = [.rem i] := by simp [tgtK]
/-- The target of a key of tag one is its first remainder. -/
@[simp] theorem tgtK_tag1 : tgtK lay (1, k, l, i, j) = [.rem i] := by simp [tgtK]
/-- The target of a key of tag two is the two remainders around the mark kind. -/
@[simp] theorem tgtK_tag2 : tgtK lay (2, k, l, i, j) = [.rem i, .kind lay.mk, .rem j] := by simp [tgtK]
/-- The target of a key of tag three is the two remainders around the mark kind. -/
@[simp] theorem tgtK_tag3 : tgtK lay (3, k, l, i, j) = [.rem i, .kind lay.mk, .rem j] := by simp [tgtK]

end Words

variable {s : Shape} {lay : EvenLayout} {sz : ELtr → ℕ}

/-- **The letter sizes of an even certificate**: the remainder codes by their dimensions (`1` for the code
`0`), the kinds by the layout. -/
structure ESizes (s : Shape) (lay : EvenLayout) (sz : ELtr → ℕ) : Prop where
  rem : ∀ c, sz (.rem c) = dimC s c
  kind : ∀ k, sz (.kind k) = lay.kd k

namespace ESizes

variable (h : ESizes s lay sz)
include h

/-- The size of the letter of a slot code is its slot size. -/
theorem slotL_sz (c : ℕ) : sz (slotL c) = slotSz s lay c := by
  unfold slotL slotSz
  split_ifs with hc
  · exact h.kind _
  · rw [h.rem]; simp [dimC]

/-- The size of the slot letters of a fill is the signature size. -/
theorem sig (l : List ℕ) : eszL sz (l.map slotL) = sigSz s lay l := by
  unfold eszL sigSz
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => h.slotL_sz c

/-- The size of the source letters of a key is its column count. -/
theorem src (t : Key) : eszL sz (srcK t) = colsK s lay t := by
  unfold srcK colsK
  split_ifs with ht
  · simp [h.kind]
  · exact h.sig _

/-- The size of the target letters of a key is its row count. -/
theorem tgt (t : Key) : eszL sz (tgtK lay t) = rowsK s lay t := by
  unfold tgtK rowsK
  split_ifs with ht
  · simp [h.rem]
  · simp [h.rem, h.kind, EvenLayout.P]

end ESizes

/-- **The spaces of the reached types**: the native matrices from the source word to the target word at types
whose name codes are names, zero at the others. -/
def WN (N : NClass sz) (lay : EvenLayout) (nN : ℕ) (t : Key) : Submodule ℂ FM :=
  if AtNames nN t then N.N (srcK t) (tgtK lay t) else ⊥

/-- The space of a key at the names lies in the native class of its source and target. -/
theorem wn_le_N {N : NClass sz} {nN : ℕ} (t : Key) : WN N lay nN t ≤ N.N (srcK t) (tgtK lay t) := by
  unfold WN
  split_ifs
  · exact le_rfl
  · exact bot_le

/-- Off the names the space of a key is zero. -/
theorem eq_zero_of_wn {N : NClass sz} {nN : ℕ} {t : Key} (ht : ¬ AtNames nN t) {F : FM} (hF : F ∈ WN N lay nN t) :
    F = 0 := by
  unfold WN at hF
  rw [ite_eq_right ht, Submodule.mem_bot] at hF
  exact hF

/-- Under the size facts, the width of every key is at most the box bound of its dimensions. -/
theorem wn_le_boxSub {N : NClass sz} {nN : ℕ} (h : ESizes s lay sz) (t : Key) :
    WN N lay nN t ≤ boxSub (rowsK s lay t) (colsK s lay t) := by
  intro F hF
  have hb := N.boxed (wn_le_N t hF)
  rw [h.src, h.tgt] at hb
  exact hb

/-! ### Native evaluations of token lists -/

/-- A flat product with a zero left factor is zero. -/
theorem fmul_zero_left' {r n c : ℕ} (G : FM) : fmul r n c 0 G = 0 := by
  funext i j; simp [fmul]

/-- A flat product with a zero right factor is zero. -/
theorem fmul_zero_right' {r n c : ℕ} (F : FM) : fmul r n c F 0 = 0 := by
  funext i j; simp [fmul]

/-- A flat Kronecker product with a zero left factor is zero. -/
theorem fkron_zero_left' {r₁ c₁ r₂ c₂ : ℕ} (G : FM) : fkron r₁ c₁ r₂ c₂ 0 G = 0 := by
  funext i j; simp [fkron]

/-- A flat Kronecker product with a zero right factor is zero. -/
theorem fkron_zero_right' {r₁ c₁ r₂ c₂ : ℕ} (F : FM) : fkron r₁ c₁ r₂ c₂ F 0 = 0 := by
  funext i j; simp [fkron]

section NEv

variable (N : NClass sz) (mat : ℕ → FM) (rows cols : ℕ → ℕ)

/-- **A token list evaluates to a native matrix** between two words, at their sizes, which vanishes when `z`
holds. -/
def NEv (z : Prop) (ts : List MTok) (X Y : List ELtr) : Prop :=
  ∃ F ∈ N.N X Y, Ev (fOps mat) rows cols ts (eszL sz Y, eszL sz X, F) ∧ (z → F = 0)

variable {N mat rows cols} {z z₁ z₂ : Prop} {ts a b : List MTok} {X Y Z X' Y' : List ELtr}

/-- A natural evaluation stays one under a stronger zero flag. -/
theorem NEv.mono (h : NEv N mat rows cols z ts X Y) {z' : Prop} (hz : z' → z) : NEv N mat rows cols z' ts X Y := by
  obtain ⟨F, hF, h, h0⟩ := h
  exact ⟨F, hF, h, fun h' => h0 (hz h')⟩

/-- Natural evaluations are closed under products. -/
theorem NEv.mul (ha : NEv N mat rows cols z₁ a Y Z) (hb : NEv N mat rows cols z₂ b X Y) :
    NEv N mat rows cols (z₁ ∨ z₂) (bin a b 2) X Z := by
  obtain ⟨F, hF, ha, hF0⟩ := ha
  obtain ⟨G, hG, hb, hG0⟩ := hb
  refine ⟨_, N.comp hG hF, Ev.mul ha hb rfl, fun hz => ?_⟩
  rcases hz with hz | hz
  · rw [hF0 hz]; exact fmul_zero_left' _
  · rw [hG0 hz]; exact fmul_zero_right' _

/-- Natural evaluations are closed under Kronecker products. -/
theorem NEv.kron (ha : NEv N mat rows cols z₁ a X Y) (hb : NEv N mat rows cols z₂ b X' Y') :
    NEv N mat rows cols (z₁ ∨ z₂) (bin a b 3) (X ++ X') (Y ++ Y') := by
  obtain ⟨F, hF, ha, hF0⟩ := ha
  obtain ⟨G, hG, hb, hG0⟩ := hb
  refine ⟨_, N.kron hF hG, (Ev.kron ha hb).congr ?_, fun hz => ?_⟩
  · rw [eszL_append, eszL_append]
    try rfl
  · rcases hz with hz | hz
    · rw [hF0 hz]; exact fkron_zero_left' _
    · rw [hG0 hz]; exact fkron_zero_right' _

/-- The identity token is a natural evaluation. -/
theorem NEv.id {n : ℕ} (X : List ELtr) (hn : n = eszL sz X) : NEv N mat rows cols False [(1, n, 0)] X X := by
  subst hn
  exact ⟨_, N.id X, ev_id _, False.elim⟩

/-- A slot whose matrix is natural, with matching sizes, is a natural evaluation. -/
theorem NEv.slot {k : ℕ} (hk : mat k ∈ N.N X Y) (hr : rows k = eszL sz Y) (hc : cols k = eszL sz X)
    (h0 : z → mat k = 0) : NEv N mat rows cols z (slotTok k) X Y :=
  ⟨_, hk, (ev_slot k).congr (by rw [hr, hc]; try rfl), h0⟩

/-- A native evaluation with the unit prepended to the source is one without it. -/
theorem NEv.of_src_cons_unit (h : NEv N mat rows cols z ts (.rem 0 :: X) Y) : NEv N mat rows cols z ts X Y := by
  obtain ⟨F, hF, h, h0⟩ := h
  exact ⟨F, N.mem_of_cons_unit_left hF, by rwa [N.eszL_cons_unit] at h, h0⟩

/-- Prepending the unit to the source keeps a native evaluation. -/
theorem NEv.src_cons_unit (h : NEv N mat rows cols z ts X Y) : NEv N mat rows cols z ts (.rem 0 :: X) Y := by
  obtain ⟨F, hF, h, h0⟩ := h
  exact ⟨F, N.mem_cons_unit_left hF, by rwa [N.eszL_cons_unit], h0⟩

/-- Appending the unit to the source keeps a native evaluation. -/
theorem NEv.src_append_unit (h : NEv N mat rows cols z ts X Y) : NEv N mat rows cols z ts (X ++ [.rem 0]) Y := by
  obtain ⟨F, hF, h, h0⟩ := h
  exact ⟨F, N.mem_append_unit_left hF, by rwa [N.eszL_append_unit], h0⟩

/-- Prepending the unit to the target keeps a native evaluation. -/
theorem NEv.tgt_cons_unit (h : NEv N mat rows cols z ts X Y) : NEv N mat rows cols z ts X (.rem 0 :: Y) := by
  obtain ⟨F, hF, h, h0⟩ := h
  exact ⟨F, N.mem_cons_unit_right hF, by rwa [N.eszL_cons_unit], h0⟩

end NEv

/-! ### The laws of the interval calculation -/

/-- The word of the parent of a piece: the parent kind, empty for a root corner. -/
def parW (p : ℕ) : List ELtr := if p = 0 then [] else [.kind (p - 1)]

/-- **The laws of the interval calculation of an even certificate** at its matrices `A`, a native class `N` and
the number `nN` of its names (Section 42 and Theorem 42.2): the letter sizes are those of the certificate, the layout
is well
formed, the blocks of the decompositions sit in old slots of the sizes of their words, end at names and are
native, the tensors of the pieces are native, Schur's lemma separates `R₀` from the other names, and the native
maps of the mark leg, and the native effects on two mark legs, take equal values at the head and the tail tuples
of the replica test of Theorem 41.3. -/
structure IntervalLaws (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (N : NClass sz) (nN : ℕ) : Prop where
  sizes : ESizes s lay sz
  ok : LayOK s lay
  replica : lay.q ^ 4 = lay.kd lay.mk
  blockIdx : ∀ c l, ∀ x ∈ s.eblk c l, x.2.2 < s.mats.length
  blockTgt : ∀ c l, ∀ x ∈ s.eblk c l, x.1 ≤ nN
  blockSize : ∀ c ≤ s.nrem, ∀ l < s.nrem, ∀ x ∈ s.eblk c l,
    s.rows x.2.2 = dimC s x.1 ∧ s.cols x.2.2 = dimC s c * dimC s (l + 1)
  blockN : ∀ c ≤ s.nrem, ∀ l < s.nrem, ∀ x ∈ s.eblk c l, s.mat A x.2.2 ∈ N.N [.rem c, .rem (l + 1)] [.rem x.1]
  piece : ∀ p ∈ lay.pieces, s.mat A (pslot p) ∈ N.N (parW p.1) (p.2.1.map slotL)
  unitName : ∀ i ≤ nN, i ≠ 0 → ∀ F ∈ N.N [.rem 0] [.rem i], F = 0
  headTail : ∀ F ∈ N.N [.kind lay.mk] [.kind lay.mk], ∀ a < lay.q, ∀ b < lay.q, ∀ c < lay.q, ∀ e < lay.q,
    F (Cert.headIdx lay.q b e) (Cert.headIdx lay.q a c) =
      F (Cert.tailIdx lay.q b e) (Cert.tailIdx lay.q a c)
  headTail₂ : ∀ G ∈ N.N [.kind lay.mk, .kind lay.mk] [], ∀ a < lay.q, ∀ b < lay.q, ∀ c < lay.q, ∀ e < lay.q,
    G 0 (Cert.headIdx lay.q a c * lay.P + Cert.headIdx lay.q b e) =
      G 0 (Cert.tailIdx lay.q a c * lay.P + Cert.tailIdx lay.q b e)

variable {A : ℕ → FM} {N : NClass sz} {nN : ℕ} {v : Key → ℕ → FM} {a : ℕ → ℕ → ℂ}

/-- The list vectors lie in the spaces of their types. -/
def VecsIn (N : NClass sz) (s : Shape) (lay : EvenLayout) (nN : ℕ) (v : Key → ℕ → FM) : Prop :=
  ∀ t ∈ keys s lay, ∀ m < nOf s lay t, v t m ∈ WN N lay nN t

/-- Native evaluation in the augmented shape at the filled assignment. -/
abbrev NEvA (N : NClass sz) (s : Shape) (lay : EvenLayout) (A : ℕ → FM) (v : Key → ℕ → FM)
    (a : ℕ → ℕ → ℂ) : Prop → List MTok → List ELtr → List ELtr → Prop :=
  NEv N ((evenAug s lay).mat (fillA s lay A v a)) (evenAug s lay).rows (evenAug s lay).cols

/-- An in-range lookup in a list gives a member of the list. -/
theorem getD_mem_of_lt {α : Type} {l : List α} {b : ℕ} (hb : b < l.length) (d : α) : l.getD b d ∈ l := by
  rw [List.getD_eq_getElem _ _ hb]; exact List.getElem_mem hb

/-- The names of a shape are the codes at most its number of remainders. -/
theorem mem_names {s : Shape} {i : ℕ} : i ∈ names s ↔ i ≤ s.nrem := by
  unfold names; rw [List.mem_range]; omega

section Eval

variable (hI : IntervalLaws s lay A N nN)
include hI

/-- A list slot of a reached type evaluates to its native list vector, zero at a type off the names. -/
theorem nev_listSlot {t : Key} (ht : t ∈ keys s lay) {w : ℕ} (hw : w ∈ listSlots s lay t)
    (hv : ∀ m < nOf s lay t, v t m ∈ WN N lay nN t) :
    NEvA N s lay A v a (¬ AtNames nN t) (slotTok w) (srcK t) (tgtK lay t) := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw
  have hm' := List.mem_range.1 hm
  have hmw := lt_of_lt_of_le hm' (nOf_le_wid ht)
  have hb : Boxed (rowsK s lay t) (colsK s lay t) (v t m) := wn_le_boxSub hI.sizes t (hv m hm')
  have hmat : (evenAug s lay).mat (fillA s lay A v a) (listSlot s lay t m) = v t m := by
    rw [Shape.mat, evenAug_rows_listSlot s lay ht hmw, evenAug_cols_listSlot s lay ht hmw, fill_list ht hm',
      fbox_of_boxed hb]
  refine NEv.slot ?_ ?_ ?_ ?_
  · rw [hmat]; exact wn_le_N t (hv m hm')
  · rw [evenAug_rows_listSlot s lay ht hmw, hI.sizes.tgt]
  · rw [evenAug_cols_listSlot s lay ht hmw, hI.sizes.src]
  · intro hz; rw [hmat]; exact eq_zero_of_wn hz (hv m hm')

omit hI in
/-- An old slot evaluates to its matrix. -/
theorem nev_old {k : ℕ} (hk : k < s.mats.length) {X Y : List ELtr} (hm : s.mat A k ∈ N.N X Y)
    (hr : s.rows k = eszL sz Y) (hc : s.cols k = eszL sz X) : NEvA N s lay A v a False (slotTok k) X Y := by
  refine NEv.slot ?_ ?_ ?_ False.elim
  · rw [Shape.mat, evenAug_rows_old s lay hk, evenAug_cols_old s lay hk, fill_old hk]
    exact hm
  · rw [evenAug_rows_old s lay hk, hr]
  · rw [evenAug_cols_old s lay hk, hc]

/-- A block of a decomposition evaluates to its native matrix. -/
theorem nev_block {c l : ℕ} (hc : c ≤ s.nrem) (hl : l < s.nrem) {x : ℕ × List ℕ × ℕ} (hx : x ∈ s.eblk c l) :
    NEvA N s lay A v a False (slotTok x.2.2) [.rem c, .rem (l + 1)] [.rem x.1] := by
  obtain ⟨hr, hcl⟩ := hI.blockSize c hc l hl x hx
  exact nev_old (hI.blockIdx _ _ x hx) (hI.blockN c hc l hl x hx) (by rw [hr]; simp [hI.sizes.rem])
    (by rw [hcl]; simp [hI.sizes.rem])

/-- The rows of the decompositions of the products of two codes evaluate to native matrices and end at names. -/
theorem nev_decToks {ci cj : ℕ} (hci : ci ≤ s.nrem) (hcj : cj ≤ s.nrem) :
    ∀ y ∈ decToks s ci cj, y.1 ≤ nN ∧ NEvA N s lay A v a False y.2 [.rem ci, .rem cj] [.rem y.1] := by
  intro y hy
  unfold decToks at hy
  by_cases h0 : ci = 0
  · subst h0
    rw [ite_eq_left rfl] at hy
    by_cases h1 : cj = 0
    · subst h1
      rw [ite_eq_left rfl, List.mem_singleton] at hy
      subst hy
      exact ⟨Nat.zero_le _, NEv.src_cons_unit (NEv.id [.rem 0] N.eszL_unit.symm)⟩
    · rw [ite_eq_right h1, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have hl : cj - 1 < s.nrem := by omega
      have e1 : cj - 1 + 1 = cj := by omega
      have h := nev_block hI (Nat.zero_le _) hl hx (v := v) (a := a)
      rw [e1] at h
      exact ⟨hI.blockTgt _ _ x hx, h⟩
  · rw [ite_eq_right h0] at hy
    have hl : ci - 1 < s.nrem := by omega
    have e1 : ci - 1 + 1 = ci := by omega
    by_cases h1 : cj = 0
    · subst h1
      rw [ite_eq_left rfl, List.mem_map] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h := nev_block hI (Nat.zero_le _) hl hx (v := v) (a := a)
      rw [e1] at h
      exact ⟨hI.blockTgt _ _ x hx, h.of_src_cons_unit.src_append_unit⟩
    · rw [ite_eq_right h1, List.mem_flatMap] at hy
      obtain ⟨x, hx, hy⟩ := hy
      rw [List.mem_map] at hy
      obtain ⟨y', hy', rfl⟩ := hy
      have hl' : cj - 1 < s.nrem := by omega
      have e2 : cj - 1 + 1 = cj := by omega
      have hx1 : x.1 ≤ s.nrem := hI.ok.targets _ _ x hx
      have hX := nev_block hI (Nat.zero_le _) hl hx (v := v) (a := a)
      rw [e1] at hX
      have hY := nev_block hI hx1 hl' hy' (v := v) (a := a)
      rw [e2] at hY
      have hid : NEvA N s lay A v a False [(1, dimC s cj, 0)] [.rem cj] [.rem cj] :=
        NEv.id [.rem cj] (by simp [hI.sizes.rem])
      exact ⟨hI.blockTgt _ _ y' hy', (NEv.mul hY (NEv.kron hX.of_src_cons_unit hid)).mono (fun h => h.elim)⟩

/-- The rows of the decomposition of an old letter evaluate to native matrices and end at names. -/
theorem nev_odecToks {o : ℕ} (ho : o < s.nrem) :
    ∀ y ∈ odecToks s o, y.1 ≤ nN ∧ y.1 ≤ s.nrem ∧ NEvA N s lay A v a False y.2 [.rem (o + 1)] [.rem y.1] := by
  intro y hy
  unfold odecToks at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact ⟨hI.blockTgt _ _ x hx, hI.ok.targets _ _ x hx, (nev_block hI (Nat.zero_le _) ho hx).of_src_cons_unit⟩

/-! ### The rule values -/

omit hI in
/-- Every unit identity evaluates natively. -/
theorem nev_idsUnit : ∀ x ∈ idsUnit, NEvA N s lay A v a (¬ AtNames nN x.2) x.1 (srcK x.2) (tgtK lay x.2) := by
  intro x hx
  rw [idsUnit, List.mem_singleton] at hx
  subst hx
  simp only [srcK_tag1, tgtK_tag1, List.map_nil]
  exact ⟨fid 1, N.unit', (ev_id 1).congr (by rw [N.eszL_unit]; try rfl),
    fun h => (h ⟨Nat.zero_le _, Nat.zero_le _⟩).elim⟩

variable (hv : VecsIn N s lay nN v)
include hv

/-- Every node identity evaluates natively. -/
theorem nev_idsNode : ∀ x ∈ idsNode s lay, NEvA N s lay A v a (¬ AtNames nN x.2) x.1 (srcK x.2) (tgtK lay x.2) := by
  intro x hx
  unfold idsNode at hx
  obtain ⟨p, hp, hx⟩ := List.mem_flatMap.1 hx
  by_cases hp1 : p.1 = 0
  · rw [ite_eq_left hp1] at hx; exact absurd hx List.not_mem_nil
  rw [ite_eq_right hp1] at hx
  obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
  have hP : NEvA N s lay A v a False (slotTok (pslot p)) [.kind (p.1 - 1)] (p.2.1.map slotL) := by
    have hpw := hI.piece p hp
    simp only [parW, hp1, ↓reduceIte] at hpw
    exact nev_old (hI.ok.slotIdx p hp) hpw (by rw [hI.ok.rows p hp, hI.sizes.sig])
      (by rw [hI.ok.cols p hp]; simp [parSz, hp1, hI.sizes.kind])
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have ht := mem_keys1 (s := s) (mem_fills_piece hp) hi
    have hW := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simp only [srcK_tag1, tgtK_tag1] at hW
    simp only [srcK_tag0, tgtK_tag0]
    refine (NEv.mul hW hP).mono fun h => Or.inl fun h' => h ?_
    exact h'
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have ht := mem_keys3 (s := s) (mem_fills_piece hp) hi hj
    have hW := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simp only [srcK_tag3, tgtK_tag3] at hW
    simp only [srcK_tag2, tgtK_tag2]
    refine (NEv.mul hW hP).mono fun h => Or.inl fun h' => h ?_
    exact h'

/-- Every old letter identity of a listed fill evaluates natively. -/
theorem nev_idsOld {o : ℕ} {l : List ℕ} (hl : (2 * o + 1) :: l ∈ lay.fills) :
    ∀ x ∈ idsOld s lay o l, NEvA N s lay A v a (¬ AtNames nN x.2) x.1 (srcK x.2) (tgtK lay x.2) := by
  intro x hx
  obtain ⟨hl', p, hp, hc⟩ := fills_cons hl
  have ho : o < s.nrem := by
    have := hI.ok.slots p hp _ hc
    unfold decSlot at this
    have h1 : (2 * o + 1) % 2 = 1 := by omega
    have h2 : (2 * o + 1) / 2 = o := by omega
    simp only [h1, h2, one_ne_zero, ↓reduceIte] at this
    by_contra hn
    exact this (by simp [hn])
  unfold idsOld at hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
  have hb' := List.mem_range.1 hb
  obtain ⟨-, hnb', hB⟩ := nev_odecToks hI ho _ (getD_mem_of_lt hb' (0, [])) (v := v) (a := a)
  rcases List.mem_append.1 hx with hx | hx
  · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    have hj' := mem_names.1 hj
    obtain ⟨hne, hD⟩ := nev_decToks hI hnb' hj' _ (getD_mem_of_lt (List.mem_range.1 he) (0, [])) (v := v) (a := a)
    have ht := mem_keys1 (s := s) hl' hj
    have hW := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simp only [srcK_tag1, tgtK_tag1] at hW
    simp only [srcK_tag1, tgtK_tag1, List.map_cons, slotL_rem]
    exact (NEv.mul hD (NEv.kron hB hW)).mono fun h => (h ⟨hne, Nat.zero_le _⟩).elim
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hne, hD⟩ := nev_decToks hI hnb' (mem_names.1 hi) _ (getD_mem_of_lt (List.mem_range.1 he) (0, []))
      (v := v) (a := a)
    have ht := mem_keys3 (s := s) hl' hi hj
    have hW := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simp only [srcK_tag3, tgtK_tag3] at hW
    have hid : NEvA N s lay A v a False [(1, lay.P * dimC s j, 0)] [.kind lay.mk, .rem j] [.kind lay.mk, .rem j] :=
      NEv.id _ (by simp [hI.sizes.rem, hI.sizes.kind, EvenLayout.P])
    simp only [srcK_tag3, tgtK_tag3, List.map_cons, slotL_rem]
    have k1 := NEv.kron hD hid
    have k2 := NEv.kron hB hW
    refine (NEv.mul k1 k2).mono ?_
    intro h
    exact Or.inr (Or.inr fun h' => h ⟨hne, h'.2⟩)

/-- Every child identity of a listed fill evaluates natively. -/
theorem nev_idsChild {k : ℕ} {l : List ℕ} (hl : (2 * k) :: l ∈ lay.fills) :
    ∀ x ∈ idsChild s lay k l, NEvA N s lay A v a (¬ AtNames nN x.2) x.1 (srcK x.2) (tgtK lay x.2) := by
  intro x hx
  obtain ⟨hl', p, hp, hc⟩ := fills_cons hl
  have hk : k < lay.kinds.length := by
    have := kind_of_slot hI.ok hp hc (by omega)
    rwa [show 2 * k / 2 = k by omega] at this
  have hlist0 : ∀ {i w}, i ∈ names s → w ∈ listSlots s lay (0, k, [], i, 0) →
      NEvA N s lay A v a (¬ AtNames nN ((0, k, [], i, 0) : Key)) (slotTok w) [.kind k] [.rem i] := by
    intro i w hi hw
    have ht := mem_keys0 (s := s) hk hi
    have h := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simpa only [srcK_tag0, tgtK_tag0] using h
  have hlist1 : ∀ {j w}, j ∈ names s → w ∈ listSlots s lay (1, 0, l, j, 0) →
      NEvA N s lay A v a (¬ AtNames nN ((1, 0, l, j, 0) : Key)) (slotTok w) (l.map slotL) [.rem j] := by
    intro j w hj hw
    have ht := mem_keys1 (s := s) hl' hj
    have h := nev_listSlot hI ht hw (hv _ ht) (a := a)
    simpa only [srcK_tag1, tgtK_tag1] using h
  simp only [idsChild, List.mem_append] at hx
  rcases hx with ((hx | hx) | hx) | hx
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₁, hw₁, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₂, hw₂, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hne, hD⟩ := nev_decToks hI (mem_names.1 hi) (mem_names.1 hj) _
      (getD_mem_of_lt (List.mem_range.1 he) (0, [])) (v := v) (a := a)
    simp only [srcK_tag1, tgtK_tag1, List.map_cons, slotL_kind]
    exact (NEv.mul hD (NEv.kron (hlist0 hi hw₁) (hlist1 hj hw₂))).mono fun h => (h ⟨hne, Nat.zero_le _⟩).elim
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨i', hi', hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₁, hw₁, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₂, hw₂, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hne, hD⟩ := nev_decToks hI (mem_names.1 hi) (mem_names.1 hi') _
      (getD_mem_of_lt (List.mem_range.1 he) (0, [])) (v := v) (a := a)
    have ht := mem_keys3 (s := s) hl' hi' hj
    have hW := nev_listSlot hI ht hw₂ (hv _ ht) (a := a)
    simp only [srcK_tag3, tgtK_tag3] at hW
    have hid : NEvA N s lay A v a False [(1, lay.P * dimC s j, 0)] [.kind lay.mk, .rem j] [.kind lay.mk, .rem j] :=
      NEv.id _ (by simp [hI.sizes.rem, hI.sizes.kind, EvenLayout.P])
    simp only [srcK_tag3, tgtK_tag3, List.map_cons, slotL_kind]
    have k1 := NEv.kron hD hid
    have k2 := NEv.kron (hlist0 hi hw₁) hW
    refine (NEv.mul k1 k2).mono ?_
    intro h
    exact Or.inr (Or.inr fun h' => h ⟨hne, h'.2⟩)
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨j', hj', hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₁, hw₁, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨w₂, hw₂, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hne, hD⟩ := nev_decToks hI (mem_names.1 hj) (mem_names.1 hj') _
      (getD_mem_of_lt (List.mem_range.1 he) (0, [])) (v := v) (a := a)
    have ht := mem_keys2 (s := s) hk hi hj
    have hV := nev_listSlot hI ht hw₁ (hv _ ht) (a := a)
    simp only [srcK_tag2, tgtK_tag2] at hV
    have hid : NEvA N s lay A v a False [(1, dimC s i * lay.P, 0)] [.rem i, .kind lay.mk] [.rem i, .kind lay.mk] :=
      NEv.id _ (by simp [hI.sizes.rem, hI.sizes.kind, EvenLayout.P])
    simp only [srcK_tag3, tgtK_tag3, List.map_cons, slotL_kind]
    have k1 := NEv.kron hid hD
    have k2 := NEv.kron hV (hlist1 hj' hw₂)
    refine (NEv.mul k1 k2).mono ?_
    intro h
    exact Or.inr (Or.inl fun h' => h ⟨h'.1, hne⟩)
  · split_ifs at hx with hkm
    · obtain ⟨j, hj, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      have hid : NEvA N s lay A v a False [(1, lay.P, 0)] [.kind lay.mk] [.kind lay.mk] :=
        NEv.id _ (by simp [hI.sizes.kind, EvenLayout.P])
      simp only [srcK_tag3, tgtK_tag3, List.map_cons, slotL_kind]
      subst hkm
      refine (NEv.kron hid (hlist1 hj hw)).tgt_cons_unit.mono fun h => Or.inr fun h' => h ?_
      exact ⟨Nat.zero_le _, h'.1⟩
    · exact absurd hx List.not_mem_nil

/-- Every leading identity evaluates natively. -/
theorem nev_preIds : ∀ x ∈ preIds s lay, NEvA N s lay A v a (¬ AtNames nN x.2) x.1 (srcK x.2) (tgtK lay x.2) := by
  intro x hx
  unfold preIds at hx
  rcases List.mem_append.1 hx with hx | hx
  · rcases List.mem_append.1 hx with hx | hx
    · exact nev_idsUnit x hx
    · exact nev_idsNode hI hv x hx
  · obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
    cases l with
    | nil => exact absurd hx List.not_mem_nil
    | cons c l =>
      rw [idsFill] at hx
      split_ifs at hx with hc
      · have e : c = 2 * (c / 2) := by omega
        rw [e] at hl
        exact nev_idsChild hI hv hl x hx
      · have e : c = 2 * (c / 2) + 1 := by omega
        rw [e] at hl
        exact nev_idsOld hI hv hl x hx

end Eval

/-! ### The closure, the tests and the unmarked root readings -/

/-- **The spaces of the reached types are closed under the rule values** (Section 42 and Theorem 42.2). -/
theorem closed_of_intervalLaws (hI : IntervalLaws s lay A N nN) (v : Key → ℕ → FM) (hv : VecsIn N s lay nN v) :
    ∀ x ∈ posIds s lay, ∃ F ∈ WN N lay nN x.2, mres (fOps ((evenAug s lay).mat (fillA s lay A v (fun _ _ => 0))))
      (evenAug s lay).rows (evenAug s lay).cols x.1 = some (rowsK s lay x.2, colsK s lay x.2, F) := by
  intro x hx
  obtain ⟨F, hF, he, h0⟩ := nev_preIds hI hv x (List.mem_of_mem_filter hx) (a := fun _ _ => 0)
  refine ⟨F, ?_, by rw [he.mres, hI.sizes.src, hI.sizes.tgt]⟩
  unfold WN
  split_ifs with hx'
  · exact hF
  · rw [h0 hx']; exact Submodule.zero_mem _

/-- Every listed quadruple has entries below `q`. -/
theorem quads_lt {x : ℕ × ℕ × ℕ × ℕ} (hx : x ∈ quads lay) :
    x.1 < lay.q ∧ x.2.1 < lay.q ∧ x.2.2.1 < lay.q ∧ x.2.2.2 < lay.q := by
  unfold quads at hx
  obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨b, hb, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  exact ⟨List.mem_range.1 ha, List.mem_range.1 hb, List.mem_range.1 hc, List.mem_range.1 he⟩

/-- Two flat matrices with equal entry `(0, 0)` box to the same `1 × 1` matrix. -/
theorem fbox_one_one {F G : FM} (h : F 0 0 = G 0 0) : fbox 1 1 F = fbox 1 1 G := by
  funext i j
  simp only [fbox]
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := ⟨by omega, by omega⟩
    exact h
  · rfl

/-- For `u, w < P`, `u P + w < P²`. -/
theorem pair_lt {u w P : ℕ} (hu : u < P) (hw : w < P) : u * P + w < P * P := by
  calc u * P + w < u * P + P := by omega
    _ = (u + 1) * P := by ring
    _ ≤ P * P := Nat.mul_le_mul_right _ hu

/-- Every head index of the replica lies below `P`. -/
theorem headIdx_lt' (hq : lay.q ^ 4 = lay.kd lay.mk) {x y : ℕ} (hx : x < lay.q) (hy : y < lay.q) :
    Cert.headIdx lay.q x y < lay.P :=
  headIdx_lt hq ⟨x, hx⟩ ⟨y, hy⟩

/-- Every tail index of the replica lies below `P`. -/
theorem tailIdx_lt' (hq : lay.q ^ 4 = lay.kd lay.mk) {x y : ℕ} (hx : x < lay.q) (hy : y < lay.q) :
    Cert.tailIdx lay.q x y < lay.P :=
  tailIdx_lt hq ⟨x, hx⟩ ⟨y, hy⟩

/-- **The test identities hold at native lists** (Theorems 41.3 and 42.2). -/
theorem tests_of_intervalLaws (hI : IntervalLaws s lay A N nN) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ)
    (hv : VecsIn N s lay nN v) : ∀ e ∈ testIds s lay, PairHolds (evenAug s lay) (fillA s lay A v a) e := by
  have hq := hI.replica
  have hU : ∀ {x}, x < lay.P → (evenAug s lay).rows (unitP s lay x) = lay.P ∧
      (evenAug s lay).cols (unitP s lay x) = 1 ∧
      (evenAug s lay).mat (fillA s lay A v a) (unitP s lay x) = unitCol lay.P x := by
    intro x hx
    have hr : (evenAug s lay).rows (unitP s lay x) = lay.P := by rw [Shape.rows, evenAug_getD_unitP s lay hx]
    have hc : (evenAug s lay).cols (unitP s lay x) = 1 := by rw [Shape.cols, evenAug_getD_unitP s lay hx]
    refine ⟨hr, hc, ?_⟩
    rw [Shape.mat, hr, hc, fill_unitP hx, fbox_of_boxed (boxed_unitCol _ _)]
  have hUU : ∀ {x}, x < lay.P * lay.P → (evenAug s lay).rows (unitPP s lay x) = lay.P * lay.P ∧
      (evenAug s lay).cols (unitPP s lay x) = 1 ∧
      (evenAug s lay).mat (fillA s lay A v a) (unitPP s lay x) = unitCol (lay.P * lay.P) x := by
    intro x hx
    have hr : (evenAug s lay).rows (unitPP s lay x) = lay.P * lay.P := by
      rw [Shape.rows, evenAug_getD_unitPP s lay hx]
    have hc : (evenAug s lay).cols (unitPP s lay x) = 1 := by rw [Shape.cols, evenAug_getD_unitPP s lay hx]
    refine ⟨hr, hc, ?_⟩
    rw [Shape.mat, hr, hc, fill_unitPP, fbox_of_boxed (boxed_unitCol _ _)]
  intro e he
  unfold testIds at he
  rcases List.mem_append.1 he with he | he
  · obtain ⟨S, hS, he⟩ := List.mem_flatMap.1 he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨ha, hb, hc, he'⟩ := quads_lt hx
    have ht := mem_keys2 (s := s) hI.ok.mkLt zero_mem_names zero_mem_names
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hS
    have hm' := List.mem_range.1 hm
    have hmw := lt_of_lt_of_le hm' (nOf_le_wid ht)
    have hVW := wn_le_N _ (hv _ ht m hm')
    have hb' : Boxed (rowsK s lay (2, lay.mk, [], 0, 0)) (colsK s lay (2, lay.mk, [], 0, 0)) (v (2, lay.mk, [], 0, 0) m) :=
      wn_le_boxSub hI.sizes _ (hv _ ht m hm')
    have hrS : (evenAug s lay).rows (listSlot s lay (2, lay.mk, [], 0, 0) m) = lay.P := by
      rw [evenAug_rows_listSlot s lay ht hmw]; simp [rowsK, dimC]
    have hcS : (evenAug s lay).cols (listSlot s lay (2, lay.mk, [], 0, 0) m) = lay.P := by
      rw [evenAug_cols_listSlot s lay ht hmw]; simp [colsK, EvenLayout.P]
    have hmS : (evenAug s lay).mat (fillA s lay A v a) (listSlot s lay (2, lay.mk, [], 0, 0) m) =
        v (2, lay.mk, [], 0, 0) m := by
      rw [Shape.mat, evenAug_rows_listSlot s lay ht hmw, evenAug_cols_listSlot s lay ht hmw, fill_list ht hm',
        fbox_of_boxed hb']
    have hN : v (2, lay.mk, [], 0, 0) m ∈ N.N [.kind lay.mk] [.kind lay.mk] := by
      have h1 : v (2, lay.mk, [], 0, 0) m ∈ N.N [.kind lay.mk] [.rem 0, .kind lay.mk, .rem 0] := by
        simpa only [srcK_tag2, tgtK_tag2] using hVW
      exact N.mem_of_append_unit_right (Y := [.kind lay.mk]) (N.mem_of_cons_unit_right h1)
    have hent : ∀ {y z}, y < lay.P → z < lay.P → mres (fOps ((evenAug s lay).mat (fillA s lay A v a)))
        (evenAug s lay).rows (evenAug s lay).cols (entryToks (unitP s lay y) (listSlot s lay (2, lay.mk, [], 0, 0) m)
          (unitP s lay z)) = some (1, 1, fmul 1 lay.P 1 (fmul 1 lay.P lay.P (fadj lay.P 1 (unitCol lay.P y))
            (v (2, lay.mk, [], 0, 0) m)) (unitCol lay.P z)) := by
      intro y z hy hz
      rw [mres_entryToks _ _ _ (by rw [(hU hy).1, hrS]) (hU hy).2.1 (by rw [(hU hz).1, hcS]) (hU hz).2.1,
        hrS, hcS, (hU hy).2.2, (hU hz).2.2, hmS]
    have h1 := hent (headIdx_lt' hq hb he') (headIdx_lt' hq ha hc)
    have h2 := hent (tailIdx_lt' hq hb he') (tailIdx_lt' hq ha hc)
    refine ⟨1, 1, _, _, h1, h2, fbox_one_one ?_⟩
    rw [entryToks_apply (headIdx_lt' hq hb he') (headIdx_lt' hq ha hc),
      entryToks_apply (tailIdx_lt' hq hb he') (tailIdx_lt' hq ha hc)]
    exact hI.headTail _ hN _ ha _ hb _ hc _ he'
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    obtain ⟨j, hj, he⟩ := List.mem_flatMap.1 he
    obtain ⟨d, hd, he⟩ := List.mem_flatMap.1 he
    split_ifs at he with hd0
    · obtain ⟨X, hX, he⟩ := List.mem_flatMap.1 he
      obtain ⟨Y, hY, he⟩ := List.mem_flatMap.1 he
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
      obtain ⟨ha, hb, hc, he'⟩ := quads_lt hx
      obtain ⟨-, hD⟩ := nev_decToks hI (mem_names.1 hi) (mem_names.1 hj) _
        (getD_mem_of_lt (List.mem_range.1 hd) (0, [])) (v := v) (a := a)
      rw [hd0] at hD
      have htX := mem_keys0 (s := s) hI.ok.mkLt hi
      have htY := mem_keys0 (s := s) hI.ok.mkLt hj
      have hXv := nev_listSlot hI htX hX (hv _ htX) (a := a)
      have hYv := nev_listSlot hI htY hY (hv _ htY) (a := a)
      simp only [srcK_tag0, tgtK_tag0] at hXv hYv
      obtain ⟨G, hG, hev, -⟩ := NEv.mul hD (NEv.kron hXv hYv)
      have hG' : G ∈ N.N [.kind lay.mk, .kind lay.mk] [] := N.mem_of_cons_unit_right hG
      have hsz : eszL sz ([ELtr.kind lay.mk] ++ [ELtr.kind lay.mk]) = lay.P * lay.P := by
        simp [hI.sizes.kind, EvenLayout.P]
      have hsz0 : eszL sz [ELtr.rem 0] = 1 := N.eszL_unit
      have hPP : ∀ {y}, y < lay.P * lay.P → mres (fOps ((evenAug s lay).mat (fillA s lay A v a)))
          (evenAug s lay).rows (evenAug s lay).cols
          (bin (bin ((decToks s i j).getD d (0, [])).2 (bin (slotTok X) (slotTok Y) 3) 2) (slotTok (unitPP s lay y)) 2) =
          some (1, 1, fmul 1 (lay.P * lay.P) 1 G (unitCol (lay.P * lay.P) y)) := by
        intro y hy
        have e := Ev.mul hev (ev_slot (o := fOps ((evenAug s lay).mat (fillA s lay A v a)))
          (rows := (evenAug s lay).rows) (cols := (evenAug s lay).cols) (unitPP s lay y))
          (by rw [(hUU hy).1, hsz])
        rw [e.mres]
        simp only [fOps, (hUU hy).2.1, (hUU hy).2.2, hsz, hsz0]
      have hH := pair_lt (headIdx_lt' hq ha hc) (headIdx_lt' hq hb he')
      have hT := pair_lt (tailIdx_lt' hq ha hc) (tailIdx_lt' hq hb he')
      refine ⟨1, 1, _, _, hPP hH, hPP hT, fbox_one_one ?_⟩
      rw [fmul_unitCol Nat.one_pos G hH, fmul_unitCol Nat.one_pos G hT]
      exact hI.headTail₂ G hG' _ ha _ hb _ hc _ he'
    · exact absurd he List.not_mem_nil

/-- **The unmarked root readings at names other than `R₀` vanish** (Section 42, `U_i = 0`): the identities `uzeroIds`
hold at native lists, by Schur's lemma at the names. -/
theorem uzeroIds_of_intervalLaws (hI : IntervalLaws s lay A N nN) (v : Key → ℕ → FM) (a : ℕ → ℕ → ℂ)
    (hv : VecsIn N s lay nN v) : ∀ e ∈ uzeroIds s lay, PairHolds (evenAug s lay) (fillA s lay A v a) e := by
  intro e he
  unfold uzeroIds at he
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.1 he
  split_ifs at he with hp1
  · obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 he
    split_ifs at he with hi0
    · exact absurd he List.not_mem_nil
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
      have ht := mem_keys1 (s := s) (mem_fills_piece hp) hi
      have hW := nev_listSlot hI ht hw (hv _ ht) (a := a)
      simp only [srcK_tag1, tgtK_tag1] at hW
      have hP : NEvA N s lay A v a False (slotTok (pslot p)) [] (p.2.1.map slotL) := by
        have hpw := hI.piece p hp
        simp only [parW, hp1, ↓reduceIte] at hpw
        exact nev_old (hI.ok.slotIdx p hp) hpw (by rw [hI.ok.rows p hp, hI.sizes.sig])
          (by rw [hI.ok.cols p hp]; simp [parSz, hp1])
      obtain ⟨F, hF, hev, hF0⟩ := NEv.mul hW hP
      have hzero : F = 0 := by
        by_cases hin : AtNames nN ((1, 0, p.2.1, i, 0) : Key)
        · exact hI.unitName i hin.1 hi0 F (N.mem_cons_unit_left hF)
        · exact hF0 (Or.inl hin)
      rw [hzero] at hev
      refine ⟨_, _, _, _, (Ev.add hev hev rfl rfl).mres, hev.mres, ?_⟩
      funext r c
      simp [fOps, fbox]
  · exact absurd he List.not_mem_nil

end SymPlGH.Decision.Even.Exist
