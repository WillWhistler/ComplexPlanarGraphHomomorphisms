module

public import SymPlGH.Paper.RealHadamard.PrefixSumsRecodePrefix
public import SymPlGH.Paper.RealHadamard.PrefixSumsClassPins

/-!
# The prefix sums of the recoded colourings of a two-sorted input

For Lemma 49.4: the four stages. On a plane two-sorted input `g`, the colourings of the
original edge `A` are read through their recoded words (`sortedCode`). The prefix sum at a node
`u` of the reading tree is the sum of the weights of the colourings whose recoded word extends
`u` (`prefixValue`). In each stage it is a sum of the value of `A` with read restrictions:

* in the word stage, the restriction pins the word bits read by `u` (`prefixValue_word`);
* in the label stage, all word bits are pinned and the labels of the vertices read so far are
  fixed (`prefixValue_label`);
* in the index stage, all words and labels are fixed and the indices are restricted to the
  digits read so far (`prefixValue_index`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open PlanarCounting.Statement SymPlGH.TwoSorted SymPlGH.Paper.Formula
open scoped BigOperators

variable {F : ExactFieldPresentation} {l r e q : ℕ}

/-! ### The input -/

section Input

variable (g : PlaneInput)

/-- The left end of an edge of a two-sorted input. -/
def edgeLeft (ε : Fin g.val.edges.length) : Fin g.val.leftVertices :=
  ⟨(g.val.edges.get ε).1, ((Classical.choose g.property) ε).1⟩

/-- The right end of an edge of a two-sorted input. -/
def edgeRight (ε : Fin g.val.edges.length) : Fin g.val.rightVertices :=
  ⟨(g.val.edges.get ε).2, ((Classical.choose g.property) ε).2⟩

/-- The weight of a colouring: the product of the entries of `A` over the edges. -/
def sortedWeight (A : Fin l → Fin r → F.K) (σL : Fin g.val.leftVertices → Fin l)
    (σR : Fin g.val.rightVertices → Fin r) : F.K :=
  ∏ ε, A (σL (edgeLeft g ε)) (σR (edgeRight g ε))

/-- **The prefix sum** at a node `u` of the reading tree of the recoded colourings: the sum of
the weights of the colourings whose recoded word extends `u`. -/
def prefixValue (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (A : Fin l → Fin r → F.K)
    (orderW orderC : List ℕ) (u : List Bool) : F.K :=
  ∑ σL : Fin g.val.leftVertices → Fin l, ∑ σR : Fin g.val.rightVertices → Fin r,
    if u <+: sortedCode SL SR orderW orderC σL σR then sortedWeight g A σL σR else 0

end Input

/-! ### The word stage -/

theorem prefix_append_iff_prefix {u a c : List Bool} (h : u.length ≤ a.length) :
    u <+: a ++ c ↔ u <+: a := by
  rw [prefix_of_length_le_iff h, List.prefix_iff_eq_take]
  exact eq_comm

theorem ite_of_iff {α : Type*} {p p' : Prop} {hp : Decidable p} {hp' : Decidable p'} (h : p ↔ p')
    (a b : α) : @ite α p hp a b = @ite α p' hp' a b := by
  by_cases hq : p
  · rw [ite_eq_left hq, ite_eq_left (h.mp hq)]
  · rw [ite_eq_right hq, ite_eq_right (mt h.mpr hq)]

theorem forall_fin_add_iff {m n : ℕ} {P : Fin (m + n) → Prop} :
    (∀ v, P v) ↔ (∀ i, P (Fin.castAdd n i)) ∧ ∀ j, P (Fin.natAdd m j) :=
  ⟨fun h => ⟨fun i => h _, fun j => h _⟩, fun h v => by
    induction v using Fin.addCases with
    | left i => exact h.1 i
    | right j => exact h.2 j⟩

variable (g : PlaneInput) (SL : ShoreLabels l e q) (SR : ShoreLabels r e q) (A : Fin l → Fin r → F.K)

/-- The word bits of a colouring of the flat vertices. -/
abbrev flatWord (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r) :
    ℕ → Fin e → Bool :=
  flatInfo (fun i => SL.word (σL i)) (fun j => SR.word (σR j)) fun _ => false

/-- The left word pins read by a node of the word stage. -/
def leftBits (orderW : List ℕ) (u : List Bool) (a : Fin g.val.leftVertices) (ν : Fin e) : Option Bool :=
  isingPin orderW (g.val.leftVertices + g.val.rightVertices) u (Fin.castAdd _ a) ν.val

/-- The right word pins read by a node of the word stage. -/
def rightBits (orderW : List ℕ) (u : List Bool) (b : Fin g.val.rightVertices) (ν : Fin e) : Option Bool :=
  isingPin orderW (g.val.leftVertices + g.val.rightVertices) u (Fin.natAdd _ b) ν.val

/-- In the word stage, a node is a prefix of the word bits exactly when the colouring agrees with
the read pins on both shores. -/
theorem prefix_wordPart_sides {orderW : List ℕ}
    (hW : orderW.Perm (List.range (g.val.leftVertices + g.val.rightVertices))) (u : List Bool)
    (hu : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices))
    (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r) :
    u <+: wordPart orderW (flatWord g SL SR σL σR) ↔
      (∀ a, ReadAgrees SL.label SL.word (fun _ => True) (leftBits g orderW u a) (σL a)) ∧
        ∀ b, ReadAgrees SR.label SR.word (fun _ => True) (rightBits g orderW u b) (σR b) := by
  rw [prefix_wordPart_iff hW _ u hu, forall_fin_add_iff]
  unfold ReadAgrees leftBits rightBits
  simp only [true_and, Fin.val_castAdd, Fin.val_natAdd, flatInfo_left, flatInfo_right]

open Classical in
/-- **The word stage** (for Lemma 49.4, the word stage): the prefix sum is the value of `A`
over the colourings agreeing with the word bits read so far, labels and indices unread. -/
theorem prefixValue_word {orderW orderC : List ℕ}
    (hW : orderW.Perm (List.range (g.val.leftVertices + g.val.rightVertices)))
    (u : List Bool) (hu : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices)) :
    prefixValue g SL SR A orderW orderC u =
      restrictedSum (edgeLeft g) (edgeRight g) A
        (fun a x => ReadAgrees SL.label SL.word (fun _ => True) (leftBits g orderW u a) x)
        (fun b y => ReadAgrees SR.label SR.word (fun _ => True) (rightBits g orderW u b) y) := by
  have hlen : orderW.length = g.val.leftVertices + g.val.rightVertices := by
    rw [hW.length_eq, List.length_range]
  unfold prefixValue restrictedSum
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  refine ite_of_iff ?_ _ _
  unfold sortedCode
  rw [recodeWord_eq, List.append_assoc, prefix_append_iff_prefix (by rw [length_wordPart hlen]; exact hu)]
  exact prefix_wordPart_sides g SL SR hW u hu σL σR

/-! ### Blocks of digits -/

/-- What a node `u` says about block `i` of `b` digits: the block equals the `i`-th block of
`u` if `u` reads it entirely, begins with the rest of `u` if it is the block being read, and is
free otherwise. -/
def BlockOK (b : ℕ) (u : List Bool) (i : ℕ) (c : List Bool) : Prop :=
  if i < u.length / b then c = chunkOf b u i
  else if i = u.length / b then c.take (u.length % b) = u.drop (i * b) else True

instance (b : ℕ) (u : List Bool) (i : ℕ) (c : List Bool) : Decidable (BlockOK b u i c) := by
  unfold BlockOK; split_ifs <;> infer_instance

/-- **A node is a prefix of concatenated blocks** exactly when every block is as the node
says. -/
theorem prefix_blocks_iff {α : Type} (f : α → List Bool) {b : ℕ} (hb : 0 < b)
    (hf : ∀ x, (f x).length = b) (l : List α) (u : List Bool) (hu : u.length ≤ l.length * b) :
    u <+: l.flatMap f ↔ ∀ i (hi : i < l.length), BlockOK b u i (f (l[i]'hi)) := by
  by_cases hj : u.length / b < l.length
  · rw [prefix_flatMap_iff f hb hf l u hj]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      unfold BlockOK
      split_ifs with c1 c2
      · have := h1 i c1
        rwa [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at this
      · subst c2
        rwa [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq] at h2
    · intro h
      refine ⟨fun i hi => ?_, ?_⟩
      · have := h i (by omega)
        unfold BlockOK at this
        rw [ite_eq_left hi] at this
        rw [List.getElem?_eq_getElem (by omega), Option.map_some, this]
        rfl
      · have := h _ hj
        unfold BlockOK at this
        rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at this
        rw [List.getElem?_eq_getElem hj, Option.map_some, this]
  · have hj' : u.length / b = l.length := by
      by_contra hc
      have h2 : (l.length + 1) * b ≤ u.length := (Nat.le_div_iff_mul_le hb).1 (by omega)
      rw [Nat.succ_mul] at h2
      omega
    have hul : u.length = l.length * b := by
      have h1 := Nat.div_mul_le_self u.length b
      rw [hj'] at h1
      omega
    have hlen : (l.flatMap f).length = l.length * b := length_flatMap_const l f hf
    constructor
    · intro h i hi
      have heq := h.eq_of_length (by rw [hul, hlen])
      unfold BlockOK
      rw [ite_eq_left (by omega), heq, chunkOf_flatMap f hf l i hi]
    · intro h
      have : u = l.flatMap f := by
        refine eq_of_chunkOf l.length u _ hul hlen fun i hi => ?_
        have := h i hi
        unfold BlockOK at this
        rw [ite_eq_left (by omega)] at this
        rw [chunkOf_flatMap f hf l i hi, this]
      rw [this]

/-! ### The index stage -/

/-- The word bit of axis `ν` at vertex `v` read by a node whose word stage is complete. -/
def fullBit (orderW : List ℕ) (N : ℕ) (u : List Bool) (v : ℕ) (ν : Fin e) : Bool :=
  u.getD (ν.val * N + orderW.idxOf v) false

/-- What a node of the index stage says about a colour of vertex `v` with word `w`, label `c`
and index `i`: its word is the word read, its label digits are the block read at the position of
`v` in `orderC`, and its index digits are as the node says. -/
def IndexOK (orderW orderC : List ℕ) (N bC bI : ℕ) (u : List Bool) (v : ℕ) (w : Fin e → Bool)
    (c : ℕ) (i : ℕ) : Prop :=
  (∀ ν, w ν = fullBit orderW N u v ν) ∧
    digits bC c = chunkOf bC (u.drop (e * N)) (orderC.idxOf v) ∧
      BlockOK bI (u.drop (e * N + N * bC)) v (digits bI i)

instance (orderW orderC : List ℕ) (N bC bI : ℕ) (u : List Bool) (v : ℕ) (w : Fin e → Bool)
    (c i : ℕ) : Decidable (IndexOK orderW orderC N bC bI u v w c i) := by
  unfold IndexOK; infer_instance

/-- Two equal-length lists agree when every entry does. -/
theorem take_eq_wordPart_iff {N : ℕ} {orderW : List ℕ} (hW : orderW.Perm (List.range N))
    (wv : ℕ → Fin e → Bool) (u : List Bool) (hu : e * N ≤ u.length) :
    u.take (e * N) = wordPart orderW wv ↔ ∀ v < N, ∀ ν, wv v ν = fullBit orderW N u v ν := by
  have hlen : orderW.length = N := by rw [hW.length_eq, List.length_range]
  have h1 : (u.take (e * N)).length ≤ e * N := List.length_take_le _ _
  have hl2 : (u.take (e * N)).length = (wordPart orderW wv).length := by
    rw [List.length_take, length_wordPart hlen]; omega
  rw [show u.take (e * N) = wordPart orderW wv ↔ u.take (e * N) <+: wordPart orderW wv from
    ⟨fun h => h ▸ List.prefix_refl _, fun h => h.eq_of_length hl2⟩, prefix_wordPart_iff hW wv _ h1]
  constructor
  · intro h v hv ν
    have hp := idxOf_lt_of_perm hW hv
    have h3 : ν.val * N + orderW.idxOf v < e * N := by
      have : ν.val * N + N ≤ e * N := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ν.2
      omega
    refine h ⟨v, hv⟩ ν _ ?_
    unfold isingPin fullBit
    simp only
    rw [dite_eq_left (by rw [List.length_take]; omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some, List.getElem_take]
  · intro h v ν b hb
    unfold isingPin at hb
    simp only at hb
    split_ifs at hb with hi
    rw [h v.val v.2 ν]
    unfold fullBit
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take] at hi; omega),
      Option.getD_some]
    rw [← Option.some_injective _ hb, List.getElem_take]

theorem take_eq_labelPart_iff {N bC : ℕ} {orderC : List ℕ} (hC : orderC.Perm (List.range N))
    (lv : ℕ → ℕ) (x : List Bool) (hx : N * bC ≤ x.length) :
    x.take (N * bC) = labelPart bC orderC lv ↔
      ∀ v < N, digits bC (lv v) = chunkOf bC x (orderC.idxOf v) := by
  have hlen : orderC.length = N := by rw [hC.length_eq, List.length_range]
  have hck : ∀ p < N, chunkOf bC (x.take (N * bC)) p = chunkOf bC x p := fun p hp =>
    chunkOf_of_prefix (List.take_prefix _ _) (by
      rw [List.length_take, min_eq_left hx]; exact Nat.mul_le_mul_right _ hp)
  have hcl : ∀ p (hp : p < orderC.length), chunkOf bC (labelPart bC orderC lv) p =
      digits bC (lv (orderC[p]'hp)) := fun p hp =>
    chunkOf_flatMap (fun v => digits bC (lv v)) (fun v => length_digits bC (lv v)) orderC p hp
  constructor
  · intro h v hv
    have hp := idxOf_lt_of_perm hC hv
    have h1 := hcl (orderC.idxOf v) (by omega)
    rw [← h, hck _ hp, List.getElem_idxOf] at h1
    exact h1.symm
  · intro h
    refine eq_of_chunkOf N _ _ (by rw [List.length_take, min_eq_left hx])
      (length_labelPart hlen lv) fun p hp => ?_
    rw [hck p hp, hcl p (by omega), h _ (getElem_lt_of_perm hC (by omega)),
      idxOf_getElem_of_perm hC (by omega)]

open Classical in
/-- **The index stage** (for Lemma 49.4, the index stage): once all word bits and labels are
read, the prefix sum is the value of `A` over the colourings whose words and labels are those
read and whose indices agree with the index digits read so far. -/
theorem prefixValue_index {orderW orderC : List ℕ}
    (hW : orderW.Perm (List.range (g.val.leftVertices + g.val.rightVertices)))
    (hC : orderC.Perm (List.range (g.val.leftVertices + g.val.rightVertices))) (u : List Bool)
    (hu1 : e * (g.val.leftVertices + g.val.rightVertices) + (g.val.leftVertices + g.val.rightVertices) * (q + 1)
      ≤ u.length)
    (hu2 : u.length ≤ e * (g.val.leftVertices + g.val.rightVertices) +
      (g.val.leftVertices + g.val.rightVertices) * (q + 1) +
        (g.val.leftVertices + g.val.rightVertices) * (l + r + 1)) :
    prefixValue g SL SR A orderW orderC u =
      restrictedSum (edgeLeft g) (edgeRight g) A
        (fun a x => IndexOK orderW orderC (g.val.leftVertices + g.val.rightVertices) (q + 1) (l + r + 1) u
          (Fin.castAdd g.val.rightVertices a).val (SL.word x) (SL.label x) (SL.index x))
        (fun b y => IndexOK orderW orderC (g.val.leftVertices + g.val.rightVertices) (q + 1) (l + r + 1) u
          (Fin.natAdd g.val.leftVertices b).val (SR.word y) (SR.label y) (SR.index y)) := by
  set N := g.val.leftVertices + g.val.rightVertices with hN
  have hlenW : orderW.length = N := by rw [hW.length_eq, List.length_range]
  have hlenC : orderC.length = N := by rw [hC.length_eq, List.length_range]
  unfold prefixValue restrictedSum
  refine Finset.sum_congr rfl fun σL _ => Finset.sum_congr rfl fun σR _ => ?_
  refine ite_of_iff ?_ _ _
  unfold sortedCode
  rw [prefix_recode_index hlenW _ _ _ u hu1 hlenC, take_eq_wordPart_iff hW _ u (by omega),
    take_eq_labelPart_iff hC _ _ (by rw [List.length_drop]; omega),
    indexPart, prefix_blocks_iff _ (by omega : 0 < l + r + 1) (fun v => length_digits _ _) _ _
      (by rw [List.length_drop, List.length_range]; omega)]
  simp only [List.length_range, List.getElem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun a => ?_, fun b => ?_⟩
    · have hv : (Fin.castAdd g.val.rightVertices a).val < N := (Fin.castAdd _ a).2
      refine ⟨fun ν => ?_, ?_, ?_⟩
      · have := h1 _ hv ν
        rwa [Fin.val_castAdd, flatInfo_left] at this
      · have := h2 _ hv
        rwa [Fin.val_castAdd, flatInfo_left] at this
      · have := h3 _ hv
        rwa [Fin.val_castAdd, flatInfo_left] at this
    · have hv : (Fin.natAdd g.val.leftVertices b).val < N := (Fin.natAdd _ b).2
      refine ⟨fun ν => ?_, ?_, ?_⟩
      · have := h1 _ hv ν
        rwa [Fin.val_natAdd, flatInfo_right] at this
      · have := h2 _ hv
        rwa [Fin.val_natAdd, flatInfo_right] at this
      · have := h3 _ hv
        rwa [Fin.val_natAdd, flatInfo_right] at this
  · rintro ⟨hL, hR⟩
    have key : ∀ v (hv : v < N), IndexOK orderW orderC N (q + 1) (l + r + 1) u v
        (flatInfo (fun i => SL.word (σL i)) (fun j => SR.word (σR j)) (fun _ => false) v)
        (flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0 v)
        (flatInfo (fun i => SL.index (σL i)) (fun j => SR.index (σR j)) 0 v) := by
      intro v hv
      obtain ⟨w, rfl⟩ : ∃ w : Fin N, w.val = v := ⟨⟨v, hv⟩, rfl⟩
      induction w using Fin.addCases with
      | left a =>
        rw [Fin.val_castAdd, flatInfo_left, flatInfo_left, flatInfo_left]
        exact hL a
      | right b =>
        rw [Fin.val_natAdd, flatInfo_right, flatInfo_right, flatInfo_right]
        exact hR b
    exact ⟨fun v hv ν => (key v hv).1 ν, fun v hv => (key v hv).2.1, fun v hv => (key v hv).2.2⟩

/-! ### The label stage -/

/-- The label digits read by a node of the label stage are valid: every complete block is the
code of a class below `q`. -/
def LabelsValid (bC q : ℕ) (x : List Bool) : Prop :=
  ∀ i < x.length / bC, digits bC (bitsValue (chunkOf bC x i)) = chunkOf bC x i ∧
    bitsValue (chunkOf bC x i) < q

/-- The class read at vertex `v` by the label digits `x` (blocks of `bC` digits in the order
`orderC`), with the class `d` at the vertex being read. -/
def labelPin (orderC : List ℕ) (bC : ℕ) (x : List Bool) (d : Fin q) (v : ℕ) : Option (Fin q) :=
  if orderC.idxOf v < x.length / bC then
    (if h : bitsValue (chunkOf bC x (orderC.idxOf v)) < q then some ⟨_, h⟩ else none)
  else if orderC.idxOf v = x.length / bC then some d else none

theorem sum_ite_exists_unique {ι M : Type} [Fintype ι] [AddCommMonoid M] (P : Prop) [Decidable P]
    (R : ι → Prop) [DecidablePred R] (hP : P ↔ ∃ d, R d) (huniq : ∀ d d', R d → R d' → d = d')
    (w : M) : (if P then w else 0) = ∑ d, if R d then w else 0 := by
  by_cases h : P
  · obtain ⟨d, hd⟩ := hP.mp h
    rw [ite_eq_left h, Finset.sum_eq_single d (fun d' _ hne => ite_eq_right fun hd' =>
      hne (huniq _ _ hd' hd)) (by simp), ite_eq_left hd]
  · rw [ite_eq_right h]
    exact (Finset.sum_eq_zero fun d _ => ite_eq_right fun hd => h (hP.mpr ⟨d, hd⟩)).symm

open Classical in
/-- **The label stage** (for Lemma 49.4, the label stage): once all word bits are read, a node
reading `j` complete labels and part of the next one (`j < N`) gives the sum, over the classes
`d` of the next vertex compatible with the digits read, of the value of `A` over the colourings
whose words are those read and whose labels are those read, with `d` at the next vertex. If a
complete block is not the code of a class, the prefix sum is zero. -/
theorem prefixValue_label {orderW orderC : List ℕ}
    (hW : orderW.Perm (List.range (g.val.leftVertices + g.val.rightVertices)))
    (hC : orderC.Perm (List.range (g.val.leftVertices + g.val.rightVertices))) (u : List Bool)
    (hu1 : e * (g.val.leftVertices + g.val.rightVertices) ≤ u.length)
    (hj : (u.drop (e * (g.val.leftVertices + g.val.rightVertices))).length / (q + 1) <
      g.val.leftVertices + g.val.rightVertices) :
    prefixValue g SL SR A orderW orderC u =
      if LabelsValid (q + 1) q (u.drop (e * (g.val.leftVertices + g.val.rightVertices))) then
        ∑ d : Fin q,
          if (digits (q + 1) d.val).take ((u.drop (e * (g.val.leftVertices + g.val.rightVertices))).length %
              (q + 1)) = (u.drop (e * (g.val.leftVertices + g.val.rightVertices))).drop
                ((u.drop (e * (g.val.leftVertices + g.val.rightVertices))).length / (q + 1) * (q + 1)) then
            restrictedSum (edgeLeft g) (edgeRight g) A
              (fun a x => ReadAgrees SL.label SL.word
                (ClassRestrict (labelPin orderC (q + 1) (u.drop (e * (g.val.leftVertices + g.val.rightVertices)))
                  d (Fin.castAdd g.val.rightVertices a).val))
                (fun ν => some (fullBit orderW (g.val.leftVertices + g.val.rightVertices) u
                  (Fin.castAdd g.val.rightVertices a).val ν)) x)
              (fun b y => ReadAgrees SR.label SR.word
                (ClassRestrict (labelPin orderC (q + 1) (u.drop (e * (g.val.leftVertices + g.val.rightVertices)))
                  d (Fin.natAdd g.val.leftVertices b).val))
                (fun ν => some (fullBit orderW (g.val.leftVertices + g.val.rightVertices) u
                  (Fin.natAdd g.val.leftVertices b).val ν)) y)
          else 0
      else 0 := by
  set N := g.val.leftVertices + g.val.rightVertices with hN
  set x := u.drop (e * N) with hx
  set j := x.length / (q + 1) with hjdef
  have hlenW : orderW.length = N := by rw [hW.length_eq, List.length_range]
  have hlenC : orderC.length = N := by rw [hC.length_eq, List.length_range]
  have hxl : x.length ≤ N * (q + 1) := by
    have h1 := Nat.div_add_mod' x.length (q + 1)
    have h2 := Nat.mod_lt x.length (by omega : 0 < q + 1)
    have h3 : (j + 1) * (q + 1) ≤ N * (q + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at h3
    rw [← hjdef] at h1
    omega
  have hu2 : u.length ≤ e * N + N * (q + 1) := by
    have : x.length = u.length - e * N := List.length_drop
    omega
  -- the condition of a colouring in terms of its flat words and labels
  have hcond : ∀ (σL : Fin g.val.leftVertices → Fin l) (σR : Fin g.val.rightVertices → Fin r),
      u <+: sortedCode SL SR orderW orderC σL σR ↔
        (∀ v < N, ∀ ν, flatWord g SL SR σL σR v ν = fullBit orderW N u v ν) ∧
          ∀ v < N, BlockOK (q + 1) x (orderC.idxOf v)
            (digits (q + 1) (flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0 v)) := by
    intro σL σR
    unfold sortedCode
    rw [prefix_recode_label hlenW _ _ _ u hu1 hu2 hlenC, take_eq_wordPart_iff hW _ u hu1,
      labelPart, prefix_blocks_iff _ (by omega : 0 < q + 1) (fun v => length_digits _ _) _ _
        (by rw [hlenC]; exact hxl)]
    refine and_congr Iff.rfl ⟨fun h v hv => ?_, fun h p hp => ?_⟩
    · have hp := idxOf_lt_of_perm hC hv
      have := h (orderC.idxOf v) (by omega)
      rwa [List.getElem_idxOf] at this
    · have := h _ (getElem_lt_of_perm hC hp)
      rwa [idxOf_getElem_of_perm hC hp] at this
  have hpush : ∀ (P : Prop) [Decidable P] (f : (Fin g.val.leftVertices → Fin l) →
      (Fin g.val.rightVertices → Fin r) → F.K),
      (if P then ∑ σL, ∑ σR, f σL σR else 0) = ∑ σL, ∑ σR, if P then f σL σR else 0 := by
    intro P _ f
    split_ifs <;> simp
  split_ifs with hval
  · unfold prefixValue
    simp only [restrictedSum, hpush]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σL _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σR _ => ?_
    simp only [← ite_and]
    -- the flat label of a vertex
    let lab : ℕ → ℕ := flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0
    have hlabq : ∀ v < N, lab v < q := flatInfo_lt (fun i => (SL.label (σL i)).2) (fun j => (SR.label (σR j)).2)
    -- the restriction of a vertex, flat form
    let Rv : Fin q → ℕ → Prop := fun d v =>
      (∀ ν, flatWord g SL SR σL σR v ν = fullBit orderW N u v ν) ∧
        ∀ c₀, labelPin orderC (q + 1) x d v = some c₀ → lab v = c₀.val
    have hsides : ∀ d : Fin q,
        ((∀ a : Fin g.val.leftVertices, ReadAgrees SL.label SL.word
            (ClassRestrict (labelPin orderC (q + 1) x d (Fin.castAdd g.val.rightVertices a).val))
            (fun ν => some (fullBit orderW N u (Fin.castAdd g.val.rightVertices a).val ν)) (σL a)) ∧
          ∀ b : Fin g.val.rightVertices, ReadAgrees SR.label SR.word
            (ClassRestrict (labelPin orderC (q + 1) x d (Fin.natAdd g.val.leftVertices b).val))
            (fun ν => some (fullBit orderW N u (Fin.natAdd g.val.leftVertices b).val ν)) (σR b)) ↔
          ∀ v < N, Rv d v := by
      intro d
      have hcl : ∀ (o : Option (Fin q)) (c : Fin q), ClassRestrict o c ↔
          ∀ c₀, o = some c₀ → (c : ℕ) = c₀.val := fun o c =>
        ⟨fun h c₀ hc => congrArg Fin.val (h c₀ hc), fun h c₀ hc => Fin.ext (h c₀ hc)⟩
      have hra : ∀ {n : ℕ} (S : ShoreLabels n e q) (o : Option (Fin q)) (bits : Fin e → Bool) (y : Fin n),
          ReadAgrees S.label S.word (ClassRestrict o) (fun ν => some (bits ν)) y ↔
            (∀ ν, S.word y ν = bits ν) ∧ ∀ c₀, o = some c₀ → (S.label y : ℕ) = c₀.val := by
        intro n S o bits y
        unfold ReadAgrees
        rw [hcl, and_comm]
        refine and_congr ⟨fun h ν => (h ν _ rfl), fun h ν b hb => ?_⟩ Iff.rfl
        rw [h ν]
        exact Option.some_injective _ hb
      constructor
      · rintro ⟨hL, hR⟩ v hv
        obtain ⟨w, rfl⟩ : ∃ w : Fin N, w.val = v := ⟨⟨v, hv⟩, rfl⟩
        induction w using Fin.addCases with
        | left a =>
          have := (hra SL _ _ (σL a)).mp (hL a)
          simp only [Rv, lab, flatWord, Fin.val_castAdd, flatInfo_left] at this ⊢
          exact this
        | right b =>
          have := (hra SR _ _ (σR b)).mp (hR b)
          simp only [Rv, lab, flatWord, Fin.val_natAdd, flatInfo_right] at this ⊢
          exact this
      · intro h
        refine ⟨fun a => (hra SL _ _ (σL a)).mpr ?_, fun b => (hra SR _ _ (σR b)).mpr ?_⟩
        · have := h _ (Fin.castAdd g.val.rightVertices a).2
          simp only [Rv, lab, flatWord, Fin.val_castAdd, flatInfo_left] at this ⊢
          exact this
        · have := h _ (Fin.natAdd g.val.leftVertices b).2
          simp only [Rv, lab, flatWord, Fin.val_natAdd, flatInfo_right] at this ⊢
          exact this
    rw [hN] at hsides
    simp only [hsides]
    -- the vertex being read
    have hjo : j < orderC.length := by omega
    set vj := orderC[j]'hjo with hvj
    have hvjN : vj < N := getElem_lt_of_perm hC hjo
    have hidxj : orderC.idxOf vj = j := idxOf_getElem_of_perm hC hjo
    -- what a valid block says about a label
    have hread : ∀ v < N, orderC.idxOf v < j → ∀ c < q,
        (digits (q + 1) c = chunkOf (q + 1) x (orderC.idxOf v) ↔
          c = bitsValue (chunkOf (q + 1) x (orderC.idxOf v))) := by
      intro v hv hp c hc
      have hcq : c < 2 ^ (q + 1) := lt_of_lt_of_le hc ((Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [digits_eq_iff hcq]
      exact ⟨fun h => h.1, fun h => ⟨h, (hval _ hp).1⟩⟩
    have hpin_lt : ∀ (d : Fin q) v (hp : orderC.idxOf v < j), labelPin orderC (q + 1) x d v =
        some ⟨bitsValue (chunkOf (q + 1) x (orderC.idxOf v)), (hval _ hp).2⟩ := by
      intro d v hp
      unfold labelPin
      rw [ite_eq_left hp, dite_eq_left (hval _ hp).2]
    have hpin_eq : ∀ (d : Fin q) v, orderC.idxOf v = j → labelPin orderC (q + 1) x d v = some d := by
      intro d v hp
      unfold labelPin
      rw [ite_eq_right (by omega), ite_eq_left hp]
    have hpin_gt : ∀ (d : Fin q) v, j < orderC.idxOf v → labelPin orderC (q + 1) x d v = none := by
      intro d v hp
      unfold labelPin
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    apply sum_ite_exists_unique
    · rw [hcond]
      constructor
      · rintro ⟨hw, hb⟩
        refine ⟨⟨lab vj, hlabq vj hvjN⟩, ?_, fun v hv => ⟨hw v hv, fun c₀ hc => ?_⟩⟩
        · have := hb vj hvjN
          unfold BlockOK at this
          rw [hidxj, ite_eq_right (lt_irrefl _), ite_eq_left rfl] at this
          exact this
        · rcases lt_trichotomy (orderC.idxOf v) j with hp | hp | hp
          · rw [hpin_lt _ v hp, Option.some.injEq] at hc
            subst hc
            have := hb v hv
            unfold BlockOK at this
            rw [ite_eq_left hp] at this
            exact (hread v hv hp _ (hlabq v hv)).mp this
          · rw [hpin_eq _ v hp, Option.some.injEq] at hc
            subst hc
            have hvv : v = vj := by
              rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem
                (hC.mem_iff.mpr (List.mem_range.mpr hv)))]
              simp only [hp, hvj]
            rw [hvv]
          · rw [hpin_gt _ v hp] at hc
            exact absurd hc (by simp)
      · rintro ⟨d, hQ, hR⟩
        refine ⟨fun v hv => (hR v hv).1, fun v hv => ?_⟩
        unfold BlockOK
        rcases lt_trichotomy (orderC.idxOf v) j with hp | hp | hp
        · rw [ite_eq_left hp]
          have := (hR v hv).2 _ (hpin_lt d v hp)
          exact (hread v hv hp _ (hlabq v hv)).mpr this
        · rw [ite_eq_right (by omega), ite_eq_left hp]
          have := (hR v hv).2 _ (hpin_eq d v hp)
          simp only [lab] at this
          rw [this, hp]
          exact hQ
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          trivial
    · rintro d d' ⟨-, h1⟩ ⟨-, h2⟩
      have e1 := (h1 vj hvjN).2 _ (hpin_eq d vj hidxj)
      have e2 := (h2 vj hvjN).2 _ (hpin_eq d' vj hidxj)
      exact Fin.ext (e1.symm.trans e2)
  · unfold prefixValue
    refine Finset.sum_eq_zero fun σL _ => Finset.sum_eq_zero fun σR _ => ite_eq_right fun h => ?_
    exfalso
    apply hval
    intro i hi
    have hb := ((hcond σL σR).mp h).2
    have hiN : i < orderC.length := by omega
    have hv := getElem_lt_of_perm hC hiN
    have := hb _ hv
    unfold BlockOK at this
    rw [idxOf_getElem_of_perm hC hiN, ite_eq_left hi] at this
    rw [← this, bitsValue_digits]
    have hlq : flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0
        (orderC[i]'hiN) < q :=
      flatInfo_lt (fun i => (SL.label (σL i)).2) (fun j => (SR.label (σR j)).2) _ hv
    have hlq2 : flatInfo (fun i => (SL.label (σL i) : ℕ)) (fun j => (SR.label (σR j) : ℕ)) 0
        (orderC[i]'hiN) < 2 ^ (q + 1) := lt_of_lt_of_le hlq ((Nat.lt_two_pow_self).le.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [Nat.mod_eq_of_lt hlq2]
    exact ⟨rfl, hlq⟩

end SymPlGH.Paper.RealHadamard
