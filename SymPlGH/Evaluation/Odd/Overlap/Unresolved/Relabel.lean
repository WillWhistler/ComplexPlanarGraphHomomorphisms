module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.RefinementOverlap
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Factorization
public import SymPlGH.Evaluation.Odd.Overlap.Programs.ZeroTestDoubling

/-!
# Relabelling positions and reordering blocks of an overlap

The proof of Theorem 15.22: interchanging whole homogeneous components costs `(-1)^{pq}` for
component parities `p, q`; ordering both lists by cycles with the same graded site permutation on the
two sides, which cancels in the overlap, leaves only the signs of interchanging homogeneous pair vectors.

* `Koszul.kz_flatMap_perm`: reordering blocks with pairwise distinct positions changes the Koszul
  exponent of the positions by the Koszul exponent of the block parities.
* `overlapValue_eq_sum_lists`: the overlap as a sum over the lists of basis indices of the word.
* `overlapValue_relabel`: a common relabelling of the positions does not change the overlap.
* `overlapValue_reorder`: reordering the blocks of both lists multiplies the overlap by the sign of
  the reorderings of the homogeneous block parities.
* `overlapValue_append`: the overlap of a concatenation of two words, with blocks inside each, is the
  product of the two overlaps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace Koszul

/-- For disjoint position lists, the two cross terms of the Koszul sign add up to the product of
    the total parities. -/
theorem crossR_add_crossR (q : ℕ → ZMod 2) (l₁ l₂ : List ℕ) (disj : ∀ u ∈ l₁, u ∉ l₂) :
    crossR q l₁ l₂ + crossR q l₂ l₁ = (l₁.map q).sum * (l₂.map q).sum := by
  unfold crossR
  induction l₁ with
  | nil => simp
  | cons x l ih =>
    have hx : x ∉ l₂ := disj x (by simp)
    have ih' := ih fun u hu => disj u (List.mem_cons_of_mem _ hu)
    have key : (l₂.map fun y => if y < x then q x * q y else 0).sum +
        (l₂.map fun y => if x < y then q y * q x else 0).sum = q x * (l₂.map q).sum := by
      rw [← List.sum_map_add, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro y hy
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · simp [h, Nat.lt_asymm h]
      · simp [h, Nat.lt_asymm h, mul_comm]
    simp only [List.map_cons, List.sum_cons]
    rw [List.sum_map_add]
    linear_combination ih' + key

/-- **Reordering blocks**: for blocks `g i` with pairwise distinct positions, listed in two orders
`l` and `l'` of distinct indices, the Koszul exponents of the positions differ by those of the block
parities. -/
theorem kz_flatMap_perm (q : ℕ → ZMod 2) (g : ℕ → List ℕ) {l l' : List ℕ} (p : l.Perm l')
    (nd : l.Nodup) (disj : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ u ∈ g i, u ∉ g j) :
    kz q (l.flatMap g) + kz (fun i => ((g i).map q).sum) l =
      kz q (l'.flatMap g) + kz (fun i => ((g i).map q).sum) l' := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    have nd' := (List.nodup_cons.mp nd).2
    simp only [List.flatMap_cons, kz_append, kz]
    have ih' := ih nd' fun i hi j hj hij => disj i (List.mem_cons_of_mem _ hi) j
      (List.mem_cons_of_mem _ hj) hij
    have e1 : crossR q (g x) (List.flatMap g _) = crossR q (g x) (List.flatMap g _) :=
      crossR_perm q (List.Perm.refl _) (p.flatMap_right g)
    have e2 : (List.map (fun y => if y < x then ((g x).map q).sum * ((g y).map q).sum else 0) _).sum =
        (List.map (fun y => if y < x then ((g x).map q).sum * ((g y).map q).sum else 0) _).sum :=
      (p.map _).sum_eq
    rw [e1, e2]
    linear_combination ih'
  | swap x y l =>
    have hxy : y ≠ x := by
      intro h; subst h; simp at nd
    simp only [List.flatMap_cons, kz_append, kz, List.map_cons, List.sum_cons]
    have dyx : ∀ u ∈ g y, u ∉ g x := disj y (by simp) x (by simp) hxy
    have hc := crossR_add_crossR q (g y) (g x) dyx
    simp only [crossR_cons_right]
    have hb : (if x < y then ((g y).map q).sum * ((g x).map q).sum else 0) +
        (if y < x then ((g x).map q).sum * ((g y).map q).sum else 0) =
          ((g y).map q).sum * ((g x).map q).sum := by
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · simp [h, Nat.lt_asymm h, mul_comm]
      · simp [h, Nat.lt_asymm h]
    have h2 : (2 : ZMod 2) = 0 := rfl
    linear_combination hc - hb + ((if x < y then ((g y).map q).sum * ((g x).map q).sum else 0) -
      crossR q (g x) (g y)) * h2
  | trans p₁ p₂ ih₁ ih₂ =>
    rw [ih₁ nd disj]
    exact ih₂ (p₁.nodup_iff.mp nd) fun i hi j hj hij =>
      disj i (p₁.symm.subset hi) j (p₁.symm.subset hj) hij

end Koszul

open Koszul

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The parity at a position of the basis index read from a list of basis indices of a word. -/
def parL (u : List (Fin S.types)) (y : List ℕ) (p : ℕ) : ZMod 2 :=
  if h : p < u.length then S.parity u[p] (y.getD p 0) else 0

/-- The coordinate of a product state at a list of basis indices of the word. -/
def productValueL (spinors : SpinorList L S) (u : List (Fin S.types))
    (bl : List (Block spinors.size)) (y : List ℕ) : L.K :=
  signOf L (kz (parL u y) (positions bl)) *
    (bl.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod

/-- The list of basis indices of an assignment. -/
def lettersOf {u : List (Fin S.types)} (x : Assignment u) : List ℕ := List.ofFn fun i => (x i).val

/-- The entry at `p` of the letters of an assignment is the letter of the assignment at `p`. -/
theorem getD_lettersOf {u : List (Fin S.types)} (x : Assignment u) (p : ℕ) :
    (lettersOf x).getD p 0 = letterAt x p := by
  unfold lettersOf letterAt
  by_cases h : p < u.length
  · simp [h, List.getD_eq_getElem?_getD]
  · simp [h, List.getD_eq_getElem?_getD]

/-- The product value of an assignment is the list form of the product value on its letters. -/
theorem productValue_eq_L (spinors : SpinorList L S) {u : List (Fin S.types)}
    (bl : List (Block spinors.size)) (x : Assignment u) :
    productValue spinors bl x = productValueL spinors u bl (lettersOf x) := by
  unfold productValue productValueL
  rw [koszulExponent_eq_kz]
  have hpar : parityAt x = parL u (lettersOf x) := by
    funext p
    unfold parityAt parL
    by_cases h : p < u.length
    · simp only [h, ↓reduceDIte]
      rw [getD_lettersOf]
      simp [letterAt, h]
    · simp [h]
  rw [hpar]
  congr 1
  congr 1
  apply List.map_congr_left
  intro β _
  congr 1
  apply List.map_congr_left
  intro p _
  rw [getD_lettersOf]

/-- The letters of an assignment are valid. -/
theorem lettersOf_mem {u : List (Fin S.types)} (x : Assignment u) :
    lettersOf x ∈ Factor.validLists u := by
  rw [Factor.mem_validLists]
  refine ⟨by simp [lettersOf], fun j hj ht => ?_⟩
  simp [lettersOf]

/-- Sums over assignments are sums over the valid lists of basis indices. -/
theorem sum_assignment_eq {K : Type} [AddCommMonoid K] (u : List (Fin S.types)) (F : List ℕ → K) :
    ∑ x : Assignment u, F (lettersOf x) = ∑ y ∈ Factor.validLists u, F y := by
  classical
  refine Finset.sum_bij' (fun x _ => lettersOf x)
    (fun y hy => fun i => ⟨y.getD i 0, by
      have hm := (Factor.mem_validLists u y).mp hy
      have hi : i.val < y.length := by rw [hm.1]; exact i.isLt
      rw [List.getD_eq_getElem _ _ hi]
      exact hm.2 i hi i.isLt⟩)
    (fun x _ => lettersOf_mem x) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro x _
    funext i
    apply Fin.ext
    simp only
    rw [getD_lettersOf]
    simp [letterAt, i.isLt]
  · intro y hy
    have hm := (Factor.mem_validLists u y).mp hy
    apply List.ext_getElem
    · simp [lettersOf, hm.1]
    · intro i h1 h2
      simp [lettersOf, List.getElem?_eq_getElem h2]

/-- **The overlap as a sum over lists of basis indices.** -/
theorem overlapValue_eq_sum_lists (spinors : SpinorList L S) (conj : L.K →+* L.K)
    (raw : RawProductPair S spinors.size) :
    overlapValue spinors conj raw = ∑ y ∈ Factor.validLists raw.1,
      conj (productValueL spinors raw.1 raw.2.2 y) * productValueL spinors raw.1 raw.2.1 y := by
  unfold overlapValue
  simp only [productValue_eq_L]
  exact sum_assignment_eq raw.1 fun y =>
    conj (productValueL spinors raw.1 raw.2.2 y) * productValueL spinors raw.1 raw.2.1 y

/-- The Koszul sign of a relation depends only on the parities at the listed positions. -/
theorem Koszul.kzR_congr (r : ℕ → ℕ → Prop) [DecidableRel r] {q q' : ℕ → ZMod 2} {l : List ℕ}
    (h : ∀ x ∈ l, q x = q' x) : kzR r q l = kzR r q' l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [kzR]
    rw [ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    congr 2
    apply List.map_congr_left
    intro y hy
    rw [h x (by simp), h y (List.mem_cons_of_mem _ hy)]

section Relabel

variable (order : List ℕ)

/-- The word relabelled by `order` (the old positions in their new order). -/
def relabelWord (u : List (Fin S.types)) : List (Fin S.types) := order.filterMap fun p => u[p]?

/-- The blocks relabelled: an old position `p` becomes `order.idxOf p`. -/
def relabelBlocks {m : ℕ} (bl : List (Block m)) : List (Block m) :=
  bl.map fun β => (β.1, β.2.map order.idxOf)

/-- The relabelled pair. -/
def relabelRaw {m : ℕ} (raw : RawProductPair S m) : RawProductPair S m :=
  (relabelWord order raw.1, (relabelBlocks order raw.2.1, relabelBlocks order raw.2.2))

/-- The relabelled list of basis indices. -/
def relabelLetters (y : List ℕ) : List ℕ := order.map fun p => y.getD p 0

variable {order} {u : List (Fin S.types)}

/-- Entries of the filter map of positions in range. -/
theorem filterMap_getElem? : ∀ (l : List ℕ), (∀ p ∈ l, p < u.length) → ∀ i : ℕ,
    (l.filterMap fun p => u[p]?)[i]? = l[i]?.bind fun p => u[p]?
  | [], _, i => by simp
  | p :: l, h, i => by
    have hp : p < u.length := h p (by simp)
    rw [List.filterMap_cons, List.getElem?_eq_getElem hp]
    cases i with
    | zero => simp [List.getElem?_eq_getElem hp]
    | succ i =>
      simp only [List.getElem?_cons_succ]
      exact filterMap_getElem? l (fun q hq => h q (List.mem_cons_of_mem _ hq)) i

/-- The filter map of positions in range keeps the length. -/
theorem length_filterMap_getElem? : ∀ (l : List ℕ), (∀ p ∈ l, p < u.length) →
    (l.filterMap fun p => u[p]?).length = l.length
  | [], _ => rfl
  | p :: l, h => by
    have hp : p < u.length := h p (by simp)
    rw [List.filterMap_cons, List.getElem?_eq_getElem hp]
    simp only [List.length_cons]
    rw [length_filterMap_getElem? l fun q hq => h q (List.mem_cons_of_mem _ hq)]

variable (hord : order.Perm (List.range u.length))
include hord

/-- A position lies in the order exactly when it is below the length. -/
theorem mem_order {p : ℕ} : p ∈ order ↔ p < u.length := by rw [hord.mem_iff, List.mem_range]

/-- The entry at `i` of the relabelled word is the letter of the word at `order[i]`. -/
theorem relabelWord_getElem? (i : ℕ) :
    (relabelWord order u)[i]? = order[i]?.bind fun p => u[p]? :=
  filterMap_getElem? order (fun _ hp => (mem_order hord).mp hp) i

/-- Relabelling keeps the length of the word. -/
theorem length_relabelWord : (relabelWord order u).length = u.length := by
  unfold relabelWord
  rw [length_filterMap_getElem? order fun _ hp => (mem_order hord).mp hp, hord.length_eq,
    List.length_range]

/-- The index of a position in the order is below the length. -/
theorem idxOf_lt {p : ℕ} (hp : p < u.length) : order.idxOf p < u.length := by
  have := List.idxOf_lt_length_of_mem ((mem_order hord).mpr hp)
  rwa [hord.length_eq, List.length_range] at this

/-- The order at the index of `p` is `p`. -/
theorem getElem_idxOf {p : ℕ} (hp : p < u.length) :
    order[order.idxOf p]'(by rw [hord.length_eq, List.length_range]; exact idxOf_lt hord hp) = p :=
  List.getElem_idxOf _

/-- The relabelled word at the index of `p` is the site at `p`. -/
theorem relabelWord_idxOf {p : ℕ} (hp : p < u.length) :
    (relabelWord order u)[order.idxOf p]? = u[p]? := by
  have hi : order.idxOf p < order.length := by
    rw [hord.length_eq, List.length_range]; exact idxOf_lt hord hp
  rw [relabelWord_getElem? hord, List.getElem?_eq_getElem hi, getElem_idxOf hord hp]
  simp

/-- The relabelled letters at the index of `p` are the letter at `p`. -/
theorem relabelLetters_getD {y : List ℕ} {p : ℕ} (hp : p < u.length) :
    (relabelLetters order y).getD (order.idxOf p) 0 = y.getD p 0 := by
  have hi : order.idxOf p < order.length := by
    rw [hord.length_eq, List.length_range]; exact idxOf_lt hord hp
  unfold relabelLetters
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [getElem_idxOf hord hp]

/-- Relabelling keeps the letter parities. -/
theorem parL_relabel (y : List ℕ) {p : ℕ} (hp : p < u.length) :
    parL (relabelWord order u) (relabelLetters order y) (order.idxOf p) = parL u y p := by
  have hi := idxOf_lt hord hp
  have hi' : order.idxOf p < (relabelWord order u).length := by rw [length_relabelWord hord]; exact hi
  have hw : (relabelWord order u)[order.idxOf p] = u[p] := by
    have := relabelWord_idxOf hord hp
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hp] at this
    exact Option.some.inj this
  simp only [parL, hi', hp, ↓reduceDIte, hw, relabelLetters_getD hord hp]

/-- The common change of Koszul exponent under the relabelling. -/
def relabelDelta (order : List ℕ) (u : List (Fin S.types)) (y : List ℕ) : ZMod 2 :=
  pairSum (disagree order.idxOf) (parL u y) (List.range u.length)

/-- Relabelling the positions and the blocks multiplies the product value by the Koszul sign of the
    relabelling. -/
theorem productValueL_relabel (spinors : SpinorList L S) (bl : List (Block spinors.size))
    (cover : BlocksCover spinors u bl) (y : List ℕ) :
    productValueL spinors (relabelWord order u) (relabelBlocks order bl) (relabelLetters order y) =
      signOf L (relabelDelta order u y) * productValueL spinors u bl y := by
  have hlt : ∀ p ∈ positions bl, p < u.length := fun p hp => (cover.2 p).mp hp
  unfold productValueL
  have hpos : positions (relabelBlocks order bl) = (positions bl).map order.idxOf := by
    simp [positions, relabelBlocks, List.map_flatMap, List.flatMap_map]
  rw [hpos, kz_map]
  have hk : kzR (fun a b => order.idxOf a < order.idxOf b)
      (parL (relabelWord order u) (relabelLetters order y) ∘ order.idxOf) (positions bl) =
      kzR (fun a b => order.idxOf a < order.idxOf b) (parL u y) (positions bl) :=
    kzR_congr _ fun p hp => parL_relabel hord y (hlt p hp)
  have hsum := kzR_add_kzR (fun a b => order.idxOf a < order.idxOf b) (· < ·) (parL u y) (positions bl)
  have hperm : (positions bl).Perm (List.range u.length) := by
    rw [List.perm_ext_iff_of_nodup cover.1.1 List.nodup_range]
    intro p; rw [cover.2 p, List.mem_range]
  have hsymm : ∀ x ∈ positions bl, ∀ z ∈ positions bl, disagree order.idxOf x z ↔ disagree order.idxOf z x := by
    intro x hx z hz
    by_cases hxz : x = z
    · subst hxz; rfl
    · have hne : order.idxOf x ≠ order.idxOf z := by
        intro h
        apply hxz
        rw [← getElem_idxOf hord (hlt x hx), ← getElem_idxOf hord (hlt z hz)]
        simp only [h]
      unfold disagree
      rcases Nat.lt_or_gt_of_ne hne with h | h <;> rcases Nat.lt_or_gt_of_ne hxz with h' | h' <;>
        simp [h, h', Nat.lt_asymm h, Nat.lt_asymm h']
  have hD : pairSum (fun x z => decide (order.idxOf z < order.idxOf x) ≠ decide (z < x)) (parL u y)
      (positions bl) = relabelDelta order u y := by
    change pairSum (disagree order.idxOf) (parL u y) (positions bl) = _
    rw [pairSum_perm _ _ hperm hsymm]
    rfl
  rw [hD] at hsum
  rw [hk]
  have hcoef : (relabelBlocks order bl).map (fun β => spinors.coeff β.1
      (β.2.map fun p => (relabelLetters order y).getD p 0)) =
      bl.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0) := by
    simp only [relabelBlocks, List.map_map]
    apply List.map_congr_left
    intro β hβ
    simp only [Function.comp_apply, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact relabelLetters_getD hord (hlt p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩))
  rw [hcoef]
  have key : ∀ a b : ZMod 2, a = (a + b) + b := by decide
  have hk2 : kzR (fun a b => order.idxOf a < order.idxOf b) (parL u y) (positions bl) =
      relabelDelta order u y + kz (parL u y) (positions bl) := by
    rw [kz_eq_kzR, ← hsum]
    exact key _ _
  rw [hk2, Doubling.signOf_add, mul_assoc]

/-- The letter of a relabelled word at `i` is the letter of the word at `order[i]`. -/
theorem relabelWord_getElem {i : ℕ} (hi : i < (relabelWord order u).length)
    (hi' : i < order.length) (hp : order[i] < u.length) :
    (relabelWord order u)[i] = u[order[i]] := by
  have := relabelWord_getElem? hord i
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] at this
  simp only [Option.bind_some, List.getElem?_eq_getElem hp] at this
  exact Option.some.inj this

/-- Relabelled valid letters are valid for the relabelled word. -/
theorem relabelLetters_mem {y : List ℕ} (hy : y ∈ Factor.validLists u) :
    relabelLetters order y ∈ Factor.validLists (relabelWord order u) := by
  have hm := (Factor.mem_validLists u y).mp hy
  have hlen : order.length = u.length := by rw [hord.length_eq, List.length_range]
  rw [Factor.mem_validLists]
  refine ⟨by simp [relabelLetters, length_relabelWord hord, hlen], fun j hj ht => ?_⟩
  have hj' : j < order.length := by simpa [relabelLetters] using hj
  have hp : order[j] < u.length := (mem_order hord).mp (List.getElem_mem hj')
  simp only [relabelLetters, List.getElem_map]
  rw [relabelWord_getElem hord ht hj' hp, List.getD_eq_getElem _ _ (by rw [hm.1]; exact hp)]
  exact hm.2 _ (by rw [hm.1]; exact hp) hp

/-- The inverse relabelling of lists of basis indices. -/
def unrelabelLetters (order : List ℕ) (n : ℕ) (y : List ℕ) : List ℕ :=
  (List.range n).map fun p => y.getD (order.idxOf p) 0

/-- Unrelabelling valid letters gives valid letters. -/
theorem unrelabelLetters_mem {y : List ℕ} (hy : y ∈ Factor.validLists (relabelWord order u)) :
    unrelabelLetters order u.length y ∈ Factor.validLists u := by
  have hm := (Factor.mem_validLists _ y).mp hy
  rw [Factor.mem_validLists]
  refine ⟨by simp [unrelabelLetters], fun j hj ht => ?_⟩
  simp only [unrelabelLetters, List.getElem_map, List.getElem_range]
  have hi := idxOf_lt hord ht
  have hi' : order.idxOf j < (relabelWord order u).length := by rw [length_relabelWord hord]; exact hi
  have hio : order.idxOf j < order.length := by rw [hord.length_eq, List.length_range]; exact hi
  rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact hi')]
  have := hm.2 _ (by rw [hm.1]; exact hi') hi'
  have hw : (relabelWord order u)[order.idxOf j] = u[j] := by
    have h2 := relabelWord_idxOf hord ht
    rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem ht] at h2
    exact Option.some.inj h2
  rwa [hw] at this

/-- **A common relabelling of the positions does not change the overlap.** -/
theorem overlapValue_relabel (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {A B : List (Block spinors.size)} (hv : OverlapValid spinors (u, A, B)) :
    overlapValue spinors conj (relabelRaw order (u, A, B)) = overlapValue spinors conj (u, A, B) := by
  classical
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists]
  simp only [relabelRaw]
  have hlen : order.length = u.length := by rw [hord.length_eq, List.length_range]
  symm
  refine Finset.sum_bij' (fun y _ => relabelLetters order y)
    (fun y' _ => unrelabelLetters order u.length y')
    (fun y hy => relabelLetters_mem hord hy) (fun y' hy' => unrelabelLetters_mem hord hy') ?_ ?_ ?_
  · intro y hy
    have hm := (Factor.mem_validLists u y).mp hy
    apply List.ext_getElem
    · simp [unrelabelLetters, hm.1]
    · intro p h1 h2
      have hp : p < u.length := by simpa [unrelabelLetters] using h1
      simp only [unrelabelLetters, List.getElem_map, List.getElem_range]
      rw [relabelLetters_getD hord hp, List.getD_eq_getElem _ _ h2]
  · intro y' hy'
    have hm := (Factor.mem_validLists _ y').mp hy'
    apply List.ext_getElem
    · simp [relabelLetters, hm.1, length_relabelWord hord, hlen]
    · intro i h1 h2
      have hi : i < order.length := by simpa [relabelLetters] using h1
      have hp : order[i] < u.length := (mem_order hord).mp (List.getElem_mem hi)
      simp only [relabelLetters, List.getElem_map, unrelabelLetters]
      rw [List.getD_eq_getElem _ _ (by simpa using hp)]
      simp only [List.getElem_map, List.getElem_range]
      rw [(hord.nodup_iff.mpr List.nodup_range).idxOf_getElem, List.getD_eq_getElem _ _ h2]
  · intro y hy
    rw [productValueL_relabel hord spinors B hv.2 y, productValueL_relabel hord spinors A hv.1 y,
      map_mul]
    have hs : conj (signOf L (relabelDelta order u y)) = signOf L (relabelDelta order u y) := by
      unfold signOf; split_ifs <;> simp
    rw [hs]
    have hss : signOf L (relabelDelta order u y) * signOf L (relabelDelta order u y) = 1 := by
      unfold signOf; split_ifs <;> simp
    calc conj (productValueL spinors u B y) * productValueL spinors u A y
        = (signOf L (relabelDelta order u y) * signOf L (relabelDelta order u y)) *
            (conj (productValueL spinors u B y) * productValueL spinors u A y) := by rw [hss, one_mul]
      _ = _ := by ring

end Relabel

section Reorder

/-- The block list reordered by a list of indices. -/
def reorderBlocks {m : ℕ} (perm : List ℕ) (bl : List (Block m)) : List (Block m) :=
  perm.filterMap fun i => bl[i]?

/-- The positions of the block of index `i`. -/
def blockPositions {m : ℕ} (bl : List (Block m)) (i : ℕ) : List ℕ := ((bl[i]?).map Prod.snd).getD []

/-- The Koszul exponent of a reordering of the blocks, for a table of spinor parities. -/
def reorderExponent {m : ℕ} (par : Fin m → ZMod 2) (bl : List (Block m)) (perm : List ℕ) : ZMod 2 :=
  kz (fun i => ((bl[i]?).map fun β => par β.1).getD 0) perm

/-- A table of parities of the spinors: every nonzero coordinate has the parity of its spinor. -/
def ParityTable (spinors : SpinorList L S) (par : Fin spinors.size → ZMod 2) : Prop :=
  ∀ k ℓ, ℓ ∈ Factor.validLists (spinors.sites k) → spinors.coeff k ℓ ≠ 0 →
    (letterParities S (spinors.sites k) ℓ).sum = par k

/-- The positions of the blocks, listed block by block, are the positions of the block list. -/
theorem flatMap_blockPositions {m : ℕ} (bl : List (Block m)) :
    (List.range bl.length).flatMap (blockPositions bl) = positions bl := by
  have h : (List.range bl.length).map (blockPositions bl) = bl.map Prod.snd := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [blockPositions, List.getElem?_eq_getElem (by simpa using h1 : i < bl.length)]
  unfold positions
  simp only [List.flatMap, h]

/-- Reading a list at all its positions recovers the list. -/
theorem filterMap_range_getElem? {α : Type} : ∀ l : List α, (List.range l.length).filterMap (l[·]?) = l
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons]
    simp only [List.getElem?_cons_zero, List.filterMap_map]
    congr 1
    have : ((fun i => (a :: l)[i]?) ∘ Nat.succ) = fun i => l[i]? := by
      funext i; simp
    rw [this, filterMap_range_getElem? l]

/-- The letters at fitting positions are valid for the fitted sites. -/
theorem letters_mem_fits {u : List (Fin S.types)} {y : List ℕ} (hy : y ∈ Factor.validLists u)
    {ps : List ℕ} {types : List (Fin S.types)} (h : ps.map (fun p => u[p]?) = types.map some) :
    ps.map (fun p => y.getD p 0) ∈ Factor.validLists types := by
  have hm := (Factor.mem_validLists u y).mp hy
  have hlen : ps.length = types.length := by simpa using congrArg List.length h
  rw [Factor.mem_validLists]
  refine ⟨by simp [hlen], fun j hj ht => ?_⟩
  have hj' : j < ps.length := by simpa using hj
  have e := congrArg (fun l => l[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj', List.getElem?_eq_getElem ht,
    Option.map_some, Option.some.injEq] at e
  obtain ⟨hq, he⟩ := List.getElem?_eq_some_iff.mp e
  simp only [List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by rw [hm.1]; exact hq), ← he]
  exact hm.2 _ (by rw [hm.1]; exact hq) hq

/-- The sum of the letter parities at fitting positions. -/
theorem parL_sum_fits {u : List (Fin S.types)} (y : List ℕ) :
    ∀ (ps : List ℕ) (types : List (Fin S.types)), ps.map (fun p => u[p]?) = types.map some →
      (ps.map (parL u y)).sum = (letterParities S types (ps.map fun p => y.getD p 0)).sum
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p :: ps, t :: types, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hp, hps⟩ := h
    obtain ⟨lt, rfl⟩ : ∃ lt : p < u.length, u[p] = t := by
      rw [List.getElem?_eq_some_iff] at hp
      exact ⟨hp.1, hp.2⟩
    simp only [List.map_cons, List.sum_cons, letterParities, List.zipWith_cons_cons]
    rw [parL_sum_fits y ps types hps]
    simp [parL, lt, letterParities]

/-- **Reordering the blocks of a product state** multiplies its coordinate, wherever it is
nonzero, by the sign of the reordering of the spinor parities. -/
theorem productValueL_reorder (spinors : SpinorList L S) {u : List (Fin S.types)}
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    (bl : List (Block spinors.size)) (fit : BlocksFit spinors u bl) {perm : List ℕ}
    (hperm : perm.Perm (List.range bl.length)) (y : List ℕ) (hy : y ∈ Factor.validLists u) :
    productValueL spinors u (reorderBlocks perm bl) y =
      signOf L (reorderExponent par bl perm) * productValueL spinors u bl y := by
  classical
  set n := bl.length
  set g := blockPositions bl
  have hlt : ∀ i ∈ perm, i < n := fun i hi => List.mem_range.mp (hperm.subset hi)
  have hfm : ∀ l : List ℕ, (∀ i ∈ l, i < n) →
      positions (reorderBlocks l bl) = l.flatMap g := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      have hi := hl i (by simp)
      simp only [reorderBlocks, List.filterMap_cons, List.getElem?_eq_getElem hi, positions,
        List.flatMap_cons] at ih ⊢
      rw [ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp [g, blockPositions, List.getElem?_eq_getElem hi]
  have hbl : reorderBlocks (List.range n) bl = bl := by
    exact filterMap_range_getElem? bl
  have hperm' : (reorderBlocks perm bl).Perm bl := by
    have := hperm.filterMap fun i => bl[i]?
    rwa [← reorderBlocks, ← reorderBlocks, hbl] at this
  unfold productValueL
  rw [(hperm'.map _).prod_eq]
  by_cases hz : (bl.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod = 0
  · rw [hz]; ring
  · have hnz : ∀ β ∈ bl, spinors.coeff β.1 (β.2.map fun p => y.getD p 0) ≠ 0 := by
      intro β hβ h0
      exact hz (List.prod_eq_zero (List.mem_map.mpr ⟨β, hβ, h0⟩))
    have hnd : (List.range n).Nodup := List.nodup_range
    have hdisj : ∀ i ∈ List.range n, ∀ j ∈ List.range n, i ≠ j → ∀ u' ∈ g i, u' ∉ g j := by
      have nd := fit.1
      rw [← flatMap_blockPositions] at nd
      obtain ⟨-, pw⟩ := List.nodup_flatMap.mp nd
      intro i hi j hj hij u' hu hu'
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      have pw' := List.pairwise_iff_getElem.mp pw
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have := pw' i j (by simpa using hi') (by simpa using hj') h
        simp only [List.getElem_range] at this
        exact this hu hu'
      · have := pw' j i (by simpa using hj') (by simpa using hi') h
        simp only [List.getElem_range] at this
        exact this hu' hu
    have key := kz_flatMap_perm (parL u y) g hperm.symm hnd hdisj
    have hsorted : kz (fun i => ((g i).map (parL u y)).sum) (List.range n) = 0 :=
      kz_eq_zero_of_sorted _ (List.pairwise_lt_range)
    rw [hsorted, add_zero] at key
    have hpi : ∀ i ∈ perm, ((g i).map (parL u y)).sum =
        ((bl[i]?).map fun β => par β.1).getD 0 := by
      intro i hi
      have hi' := hlt i hi
      have hβ : bl[i] ∈ bl := List.getElem_mem hi'
      simp only [g, blockPositions, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some]
      rw [parL_sum_fits y _ _ (fit.2 _ hβ)]
      apply hpar
      · exact letters_mem_fits hy (fit.2 _ hβ)
      · exact hnz _ hβ
    rw [hfm perm hlt, ← flatMap_blockPositions, key, Koszul.kz_congr hpi, Doubling.signOf_add]
    unfold reorderExponent
    have hsq : ∀ e : ZMod 2, signOf L e ^ 2 = 1 := by intro e; unfold signOf; split_ifs <;> simp
    linear_combination (-(signOf L (kz (parL u y) (List.flatMap g perm)) *
      (bl.map fun β => spinors.coeff β.1 (β.2.map fun p => y.getD p 0)).prod)) *
        hsq (kz (fun i => ((bl[i]?).map fun β => par β.1).getD 0) perm)

/-- Signs are fixed by the conjugation. -/
theorem signOf_conj (conj : L.K →+* L.K) (e : ZMod 2) : conj (signOf L e) = signOf L e := by
  unfold signOf; split_ifs <;> simp

/-- **Reordering the blocks of both lists** multiplies the overlap by the sign of the two
reorderings of the spinor parities. -/
theorem overlapValue_reorder (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {par : Fin spinors.size → ZMod 2} (hpar : ParityTable spinors par)
    {u : List (Fin S.types)} {A B : List (Block spinors.size)} (hv : OverlapValid spinors (u, A, B))
    {permA permB : List ℕ} (hA : permA.Perm (List.range A.length))
    (hB : permB.Perm (List.range B.length)) :
    overlapValue spinors conj (u, reorderBlocks permA A, reorderBlocks permB B) =
      signOf L (reorderExponent par A permA + reorderExponent par B permB) *
        overlapValue spinors conj (u, A, B) := by
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp only
  rw [productValueL_reorder spinors hpar A hv.1.1 hA y hy,
    productValueL_reorder spinors hpar B hv.2.1 hB y hy, map_mul, signOf_conj, Doubling.signOf_add]
  ring

end Reorder

section Append

/-- Blocks shifted by `k` positions. -/
def shiftBlocks {m : ℕ} (k : ℕ) (bl : List (Block m)) : List (Block m) :=
  bl.map fun β => (β.1, β.2.map (· + k))

/-- Shifting blocks shifts their positions. -/
theorem positions_shiftBlocks {m : ℕ} (k : ℕ) (bl : List (Block m)) :
    positions (shiftBlocks k bl) = (positions bl).map (· + k) := by
  simp [positions, shiftBlocks, List.map_flatMap, List.flatMap_map]

/-- Concatenations of valid assignments are valid. -/
theorem validLists_append_mem {u₁ u₂ : List (Fin S.types)} {y₁ y₂ : List ℕ}
    (h₁ : y₁ ∈ Factor.validLists u₁) (h₂ : y₂ ∈ Factor.validLists u₂) :
    y₁ ++ y₂ ∈ Factor.validLists (u₁ ++ u₂) := by
  have m₁ := (Factor.mem_validLists u₁ y₁).mp h₁
  have m₂ := (Factor.mem_validLists u₂ y₂).mp h₂
  rw [Factor.mem_validLists]
  refine ⟨by simp [m₁.1, m₂.1], fun j hj ht => ?_⟩
  by_cases hj1 : j < y₁.length
  · rw [List.getElem_append_left hj1, List.getElem_append_left (by rw [← m₁.1]; exact hj1)]
    exact m₁.2 j hj1 _
  · rw [List.getElem_append_right (by omega), List.getElem_append_right (by rw [← m₁.1]; omega)]
    have : j - y₁.length = j - u₁.length := by rw [m₁.1]
    simp only [this]
    exact m₂.2 _ (by simp at hj; rw [m₂.1]; omega) (by simp at ht; omega)

/-- The two parts of a valid letter list of a concatenated word are valid for the two words. -/
theorem validLists_take_mem {u₁ u₂ : List (Fin S.types)} {y : List ℕ}
    (h : y ∈ Factor.validLists (u₁ ++ u₂)) :
    y.take u₁.length ∈ Factor.validLists u₁ ∧ y.drop u₁.length ∈ Factor.validLists u₂ := by
  have m := (Factor.mem_validLists _ y).mp h
  have hl : y.length = u₁.length + u₂.length := by rw [m.1]; simp
  constructor
  · rw [Factor.mem_validLists]
    refine ⟨by simp [hl], fun j hj ht => ?_⟩
    rw [List.getElem_take]
    have := m.2 j (by simp at hj; omega) (by simp; omega)
    rwa [List.getElem_append_left ht] at this
  · rw [Factor.mem_validLists]
    refine ⟨by simp [hl], fun j hj ht => ?_⟩
    rw [List.getElem_drop]
    have := m.2 (u₁.length + j) (by omega) (by simp; omega)
    have e : (u₁ ++ u₂)[u₁.length + j]'(by simp; omega) = u₂[j] := by
      simp [List.getElem_append_right]
    rw [e] at this
    exact this

/-- A sum over assignments of a concatenation is a double sum. -/
theorem sum_validLists_append {K : Type} [AddCommMonoid K] (u₁ u₂ : List (Fin S.types))
    (F : List ℕ → K) :
    ∑ y ∈ Factor.validLists (u₁ ++ u₂), F y =
      ∑ y₁ ∈ Factor.validLists u₁, ∑ y₂ ∈ Factor.validLists u₂, F (y₁ ++ y₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij' (fun p _ => p.1 ++ p.2) (fun y _ => (y.take u₁.length, y.drop u₁.length))
    (fun p hp => validLists_append_mem (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
    (fun y hy => Finset.mem_product.mpr (validLists_take_mem hy)) ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    have m₁ := (Factor.mem_validLists _ _).mp (Finset.mem_product.mp hp).1
    simp [← m₁.1]
  · intro y _
    simp

/-- The parity at a position of the first part of a concatenation is the parity in the first part. -/
theorem parL_append_left {u₁ u₂ : List (Fin S.types)} {y₁ y₂ : List ℕ} (h : y₁.length = u₁.length)
    {p : ℕ} (hp : p < u₁.length) : parL (u₁ ++ u₂) (y₁ ++ y₂) p = parL u₁ y₁ p := by
  have hp' : p < (u₁ ++ u₂).length := by simp; omega
  simp only [parL, hp, hp', ↓reduceDIte, List.getElem_append_left hp]
  rw [List.getD_append _ _ _ _ (by omega)]

/-- The parity at a shifted position of the second part of a concatenation is the parity in the
    second part. -/
theorem parL_append_right {u₁ u₂ : List (Fin S.types)} {y₁ y₂ : List ℕ} (h : y₁.length = u₁.length)
    (p : ℕ) : parL (u₁ ++ u₂) (y₁ ++ y₂) (p + u₁.length) = parL u₂ y₂ p := by
  by_cases hp : p < u₂.length
  · have hp' : p + u₁.length < (u₁ ++ u₂).length := by simp; omega
    simp only [parL, hp, hp', ↓reduceDIte]
    rw [List.getElem_append_right (by omega), List.getD_append_right _ _ _ _ (by omega)]
    simp [h]
  · have hp' : ¬ p + u₁.length < (u₁ ++ u₂).length := by simp; omega
    unfold parL
    simp only [hp', hp, ↓reduceDIte]

/-- Shifting the positions by `k` shifts the parity function in the Koszul sign. -/
theorem kz_map_add (q : ℕ → ZMod 2) (k : ℕ) (l : List ℕ) :
    kz q (l.map (· + k)) = kz (fun p => q (p + k)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, kz, ih, List.map_map]
    congr 2
    apply List.map_congr_left
    intro y _
    simp

/-- The product value on a concatenated word, with the second block list shifted, is the product of
    the two product values. -/
theorem productValueL_append (spinors : SpinorList L S) {u₁ u₂ : List (Fin S.types)}
    {A₁ A₂ : List (Block spinors.size)} (c₁ : BlocksCover spinors u₁ A₁) {y₁ y₂ : List ℕ} (hl : y₁.length = u₁.length) :
    productValueL spinors (u₁ ++ u₂) (A₁ ++ shiftBlocks u₁.length A₂) (y₁ ++ y₂) =
      productValueL spinors u₁ A₁ y₁ * productValueL spinors u₂ A₂ y₂ := by
  have h₁ : ∀ p ∈ positions A₁, p < u₁.length := fun p hp => (c₁.2 p).mp hp
  unfold productValueL
  have hpos : positions (A₁ ++ shiftBlocks u₁.length A₂) =
      positions A₁ ++ (positions A₂).map (· + u₁.length) := by
    rw [← positions_shiftBlocks]; simp [positions]
  rw [hpos, kz_append, kz_map_add]
  have hc : crossR (parL (u₁ ++ u₂) (y₁ ++ y₂)) (positions A₁) ((positions A₂).map (· + u₁.length)) = 0 := by
    unfold crossR
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro z' hz'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hy
    have := h₁ x hx
    have hn : ¬ p + u₁.length < x := by omega
    simp [hn]
  rw [hc, add_zero, Koszul.kz_congr fun p hp => parL_append_left hl (h₁ p hp),
    Koszul.kz_congr (l := positions A₂) fun p _ => parL_append_right hl p, Doubling.signOf_add]
  have hcoef : (A₁ ++ shiftBlocks u₁.length A₂).map (fun β => spinors.coeff β.1
      (β.2.map fun p => (y₁ ++ y₂).getD p 0)) =
      A₁.map (fun β => spinors.coeff β.1 (β.2.map fun p => y₁.getD p 0)) ++
        A₂.map (fun β => spinors.coeff β.1 (β.2.map fun p => y₂.getD p 0)) := by
    rw [List.map_append]
    congr 1
    · apply List.map_congr_left
      intro β hβ
      congr 1
      apply List.map_congr_left
      intro p hp
      have := h₁ p (List.mem_flatMap.mpr ⟨β, hβ, hp⟩)
      rw [List.getD_append _ _ _ _ (by omega)]
    · simp only [shiftBlocks, List.map_map]
      apply List.map_congr_left
      intro β _
      simp only [Function.comp_apply, List.map_map]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp [hl]
  rw [hcoef, List.prod_append]
  ring

/-- **Concatenation**: the overlap on a concatenated word, with the blocks of each list inside
the two parts and those of the second part after those of the first, is the product of the
overlaps. -/
theorem overlapValue_append (spinors : SpinorList L S) (conj : L.K →+* L.K)
    {u₁ u₂ : List (Fin S.types)} {A₁ B₁ A₂ B₂ : List (Block spinors.size)}
    (hv₁ : OverlapValid spinors (u₁, A₁, B₁)) :
    overlapValue spinors conj
        (u₁ ++ u₂, A₁ ++ shiftBlocks u₁.length A₂, B₁ ++ shiftBlocks u₁.length B₂) =
      overlapValue spinors conj (u₁, A₁, B₁) * overlapValue spinors conj (u₂, A₂, B₂) := by
  rw [overlapValue_eq_sum_lists, overlapValue_eq_sum_lists, overlapValue_eq_sum_lists,
    sum_validLists_append, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro y₁ hy₁
  apply Finset.sum_congr rfl
  intro y₂ _
  have hl := ((Factor.mem_validLists u₁ y₁).mp hy₁).1
  simp only
  rw [productValueL_append spinors hv₁.1 hl, productValueL_append spinors hv₁.2 hl, map_mul]
  ring

end Append

end SymPlGH.Evaluation.Odd.Overlap
