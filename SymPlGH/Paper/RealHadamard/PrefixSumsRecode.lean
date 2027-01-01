module

public import SymPlGH.Paper.RealHadamard.PrefixSumsPairing

/-!
# Recoding the original colours

For Lemma 49.4: the stage of the support, the words and the core labels. Every original colour `x` of
a shore has a grid word `w x`, a
core label `c x`, and a position among the colours with the same word and label (its index in
the original proportional class, the classes being the fibres of `(w, c)`).
The map `x ↦ (w x, c x, index)` is injective (`fibreElem_fibreIndex`), so a colouring is
determined by its words, labels and indices.

A colouring of a graph on `N` vertices is read in three stages: first the word bits, one axis at
a time, each axis in the order `orderW`; then the core labels, in the order `orderC`, each as
`bC` binary digits; then the indices, in vertex order, each as `bI` binary digits
(`recodeWord`). When both orders list every vertex, distinct colourings have distinct codes
(`recodeWord_injective`).
-/

@[expose] public section

namespace SymPlGH.Paper.RealHadamard

/-! ### Fibres and indices -/

section Fibre

variable {n : ℕ} {β : Type} [DecidableEq β] (f : Fin n → β)

/-- The colours with key `b`, in increasing order. -/
def fibreList (b : β) : List (Fin n) := (List.finRange n).filter fun y => f y = b

/-- The index of a colour among the colours with its key. -/
def fibreIndex (x : Fin n) : ℕ := (fibreList f (f x)).idxOf x

/-- The colour with key `b` and index `i`, if any. -/
def fibreElem (b : β) (i : ℕ) : Option (Fin n) := (fibreList f b)[i]?

theorem mem_fibreList {b : β} {x : Fin n} : x ∈ fibreList f b ↔ f x = b := by
  simp [fibreList]

theorem fibreList_nodup (b : β) : (fibreList f b).Nodup :=
  (List.nodup_finRange n).filter _

theorem fibreIndex_lt_length (x : Fin n) : fibreIndex f x < (fibreList f (f x)).length :=
  List.idxOf_lt_length_of_mem ((mem_fibreList f).mpr rfl)

theorem fibreIndex_lt (x : Fin n) : fibreIndex f x < n := by
  have h := fibreIndex_lt_length f x
  have : (fibreList f (f x)).length ≤ n := by
    unfold fibreList
    exact (List.length_filter_le _ _).trans (by simp)
  omega

/-- **The recoding is injective**: a colour is the element of its fibre at its index. -/
theorem fibreElem_fibreIndex (x : Fin n) : fibreElem f (f x) (fibreIndex f x) = some x :=
  List.getElem?_idxOf ((mem_fibreList f).mpr rfl)

theorem fibreElem_eq_some {b : β} {i : ℕ} {x : Fin n} :
    fibreElem f b i = some x ↔ f x = b ∧ fibreIndex f x = i := by
  constructor
  · intro h
    obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
    have hb : f x = b := (mem_fibreList f).mp (hx ▸ List.getElem_mem hi)
    refine ⟨hb, ?_⟩
    unfold fibreIndex
    rw [hb, ← hx]
    exact (fibreList_nodup f b).idxOf_getElem i hi
  · rintro ⟨rfl, rfl⟩
    exact fibreElem_fibreIndex f x

theorem eq_of_fibre {x y : Fin n} (h : f x = f y) (hi : fibreIndex f x = fibreIndex f y) : x =
    y := by
  have h1 := fibreElem_fibreIndex f x
  rw [h, hi, fibreElem_fibreIndex] at h1
  exact (Option.some_injective _ h1).symm

end Fibre

/-! ### The three stages -/

section Code

variable {e : ℕ}

/-- **The recoded word of a colouring.** `wv v`, `lv v`, `iv v` are the word, the core label and
the index of the colour of vertex `v`. The word bits come first, axis by axis, each axis in the
order `orderW`; then the labels in the order `orderC`, each as `bC` digits; then the indices in
vertex order, each as `bI` digits. -/
def recodeWord (N bC bI : ℕ) (orderW orderC : List ℕ) (wv : ℕ → Fin e → Bool) (lv iv : ℕ → ℕ) :
    List Bool :=
  ((List.finRange e).flatMap fun ν => orderW.map fun v => wv v ν) ++
    orderC.flatMap (fun v => digits bC (lv v)) ++
    (List.range N).flatMap fun v => digits bI (iv v)

theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) {b : ℕ}
    (hf : ∀ x, (f x).length = b) : (l.flatMap f).length = l.length * b := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, hf, Nat.succ_mul, add_comm]

theorem length_recodeWord (N bC bI : ℕ) {orderW orderC : List ℕ} (hW : orderW.length = N)
    (hC : orderC.length = N) (wv : ℕ → Fin e → Bool) (lv iv : ℕ → ℕ) :
    (recodeWord N bC bI orderW orderC wv lv iv).length = e * N + N * bC + N * bI := by
  unfold recodeWord
  rw [List.length_append, List.length_append, length_flatMap_const _ _ (b := N)
      (fun ν => by simp [hW]),
    length_flatMap_const _ _ (fun v => length_digits bC (lv v)),
    length_flatMap_const _ _ (fun v => length_digits bI (iv v))]
  simp [hC]

/-- When both orders list every vertex below `N`, the recoded word determines the word, the
label and the index of every vertex below `N`, provided the labels and indices have at most
`bC` and `bI` digits. -/
theorem recodeWord_inj {N bC bI : ℕ} {orderW orderC : List ℕ} (hW : ∀ v < N, v ∈ orderW)
    (hC : ∀ v < N, v ∈ orderC) {wv wv' : ℕ → Fin e → Bool} {lv lv' iv iv' : ℕ → ℕ}
    (hl : ∀ v < N, lv v < 2 ^ bC) (hl' : ∀ v < N, lv' v < 2 ^ bC)
    (hi : ∀ v < N, iv v < 2 ^ bI) (hi' : ∀ v < N, iv' v < 2 ^ bI)
    (h : recodeWord N bC bI orderW orderC wv lv iv = recodeWord N bC bI orderW orderC wv' lv' iv') :
    ∀ v < N, wv v = wv' v ∧ lv v = lv' v ∧ iv v = iv' v := by
  unfold recodeWord at h
  have hlen1 : ((List.finRange e).flatMap fun ν => orderW.map fun v => wv v ν).length =
      ((List.finRange e).flatMap fun ν => orderW.map fun v => wv' v ν).length := by
    rw [length_flatMap_const _ _ (fun ν => List.length_map _), length_flatMap_const _ _
      (fun ν => List.length_map _)]
  have hlen2 : (orderC.flatMap fun v => digits bC (lv v)).length =
      (orderC.flatMap fun v => digits bC (lv' v)).length := by
    rw [length_flatMap_const _ _ (fun v => length_digits bC (lv v)),
      length_flatMap_const _ _ (fun v => length_digits bC (lv' v))]
  obtain ⟨h12, h3⟩ := List.append_inj h (by
    rw [List.length_append, List.length_append, hlen1, hlen2])
  obtain ⟨h1, h2⟩ := List.append_inj h12 hlen1
  have e1 := flatMap_eq_of_length _ _ (fun ν => List.length_map (f := fun v => wv v ν)
      (as := orderW))
    (fun ν => List.length_map (f := fun v => wv' v ν) (as := orderW)) _ h1
  have e2 := flatMap_eq_of_length _ _ (fun v => length_digits bC (lv v))
    (fun v => length_digits bC (lv' v)) _ h2
  have e3 := flatMap_eq_of_length _ _ (fun v => length_digits bI (iv v))
    (fun v => length_digits bI (iv' v)) _ h3
  intro v hv
  refine ⟨funext fun ν => ?_, digits_injective (hl v hv) (hl' v hv) (e2 v (hC v hv)),
    digits_injective (hi v hv) (hi' v hv) (e3 v (List.mem_range.mpr hv))⟩
  have := e1 ν (List.mem_finRange ν)
  have hm := List.map_inj_left.mp this v (hW v hv)
  exact hm

end Code

/-! ### Two shores -/

section Shores

variable {e q l r : ℕ}

/-- A function on the flat vertices `Fin (nL + nR)` (left vertices first) extended by `d`. -/
def flatInfo {α : Type} {nL nR : ℕ} (f : Fin nL → α) (g : Fin nR → α) (d : α) (v : ℕ) : α :=
  if h : v < nL + nR then Fin.addCases (motive := fun _ => α) f g ⟨v, h⟩ else d

theorem flatInfo_left {α : Type} {nL nR : ℕ} (f : Fin nL → α) (g : Fin nR → α) (d : α)
    (i : Fin nL) : flatInfo f g d i.val = f i := by
  have h : i.val < nL + nR := by omega
  simp only [flatInfo, dite_eq_left h]
  exact Fin.addCases_left (motive := fun _ => α) (left := f) (right := g) i

theorem flatInfo_right {α : Type} {nL nR : ℕ} (f : Fin nL → α) (g : Fin nR → α) (d : α)
    (j : Fin nR) : flatInfo f g d (nL + j.val) = g j := by
  have h : nL + j.val < nL + nR := by omega
  simp only [flatInfo, dite_eq_left h]
  exact Fin.addCases_right (motive := fun _ => α) (left := f) (right := g) j

/-- The labels of the colours of one shore: a grid word and a core label for each colour. -/
structure ShoreLabels (n e q : ℕ) where
  word : Fin n → Fin e → Bool
  label : Fin n → Fin q

/-- The key of a colour: its word and its core label. -/
def ShoreLabels.key {n : ℕ} (S : ShoreLabels n e q) (x : Fin n) : (Fin e → Bool) × Fin q :=
  (S.word x, S.label x)

/-- The index of a colour in its fibre. -/
def ShoreLabels.index {n : ℕ} (S : ShoreLabels n e q) (x : Fin n) : ℕ := fibreIndex S.key x

theorem ShoreLabels.eq_of_eq {n : ℕ} (S : ShoreLabels n e q) {x y : Fin n}
    (hw : S.word x = S.word y)
    (hl : S.label x = S.label y) (hi : S.index x = S.index y) : x = y :=
  eq_of_fibre S.key (by simp [ShoreLabels.key, hw, hl]) hi

/-- **The recoded word of a two-sorted colouring** (`σL`, `σR` on `nL` left and `nR` right
vertices), with labels and indices of `q + 1` and `l + r + 1` digits. -/
def sortedCode (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    (orderW orderC : List ℕ)
    (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) : List Bool :=
  recodeWord (nL + nR) (q + 1) (l + r + 1) orderW orderC
    (flatInfo (fun i => SL.word (σL i)) (fun j => SR.word (σR j)) fun _ => false)
    (flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0)
    (flatInfo (fun i => SL.index (σL i)) (fun j => SR.index (σR j)) 0)

theorem length_sortedCode (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    {orderW orderC : List ℕ} (hW : orderW.length = nL + nR) (hC : orderC.length = nL + nR)
    (σL : Fin nL → Fin l) (σR : Fin nR → Fin r) :
    (sortedCode SL SR orderW orderC σL σR).length =
      e * (nL + nR) + (nL + nR) * (q + 1) + (nL + nR) * (l + r + 1) :=
  length_recodeWord _ _ _ hW hC _ _ _

theorem flatInfo_lt {nL nR b : ℕ} {f : Fin nL → ℕ} {g : Fin nR → ℕ} (hf : ∀ i, f i < b)
    (hg : ∀ j, g j < b) : ∀ v < nL + nR, flatInfo f g 0 v < b := by
  intro v hv
  simp only [flatInfo, dite_eq_left hv]
  induction (⟨v, hv⟩ : Fin (nL + nR)) using Fin.addCases with
  | left i => rw [Fin.addCases_left]; exact hf i
  | right j => rw [Fin.addCases_right]; exact hg j

/-- **Distinct colourings have distinct recoded words**, when both orders list every vertex. -/
theorem sortedCode_injective (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) {nL nR : ℕ}
    {orderW orderC : List ℕ} (hW : ∀ v < nL + nR, v ∈ orderW) (hC : ∀ v < nL + nR, v ∈ orderC)
    {σL σL' : Fin nL → Fin l} {σR σR' : Fin nR → Fin r}
    (h : sortedCode SL SR orderW orderC σL σR = sortedCode SL SR orderW orderC σL' σR') :
    σL = σL' ∧ σR = σR' := by
  have hq : ∀ (n : ℕ) (S : ShoreLabels n e q) (x : Fin n), (S.label x : ℕ) < 2 ^ (q + 1) :=
    fun n S x => lt_of_lt_of_le (S.label x).2 ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hI : ∀ (n : ℕ) (S : ShoreLabels n e q) (x : Fin n), n ≤ l + r → S.index x < 2 ^ (l + r + 1) :=
    fun n S x hn => lt_of_lt_of_le (fibreIndex_lt S.key x)
      ((hn.trans (Nat.lt_two_pow_self).le).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have key := recodeWord_inj hW hC (flatInfo_lt (fun i => hq _ SL _) (fun j => hq _ SR _))
    (flatInfo_lt (fun i => hq _ SL _) (fun j => hq _ SR _))
    (flatInfo_lt (fun i => hI _ SL _ (by omega)) (fun j => hI _ SR _ (by omega)))
    (flatInfo_lt (fun i => hI _ SL _ (by omega)) (fun j => hI _ SR _ (by omega))) h
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := key i.val (by omega)
    rw [flatInfo_left, flatInfo_left] at h1 h2 h3
    exact SL.eq_of_eq h1 (Fin.ext h2) h3
  · obtain ⟨h1, h2, h3⟩ := key (nL + j.val) (by omega)
    rw [flatInfo_right, flatInfo_right] at h1 h2 h3
    exact SR.eq_of_eq h1 (Fin.ext h2) h3

end Shores

end SymPlGH.Paper.RealHadamard
