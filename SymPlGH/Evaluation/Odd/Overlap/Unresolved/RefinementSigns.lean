module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.KoszulLists
public import SymPlGH.Util.SharedFacts

/-!
# Koszul exponents under the refinement of positions into factor groups

See Section 15.

A position `p` of a word is refined into the group `p w, …, p w + w - 1` of `w` factor positions
(`expand`). For a parity `P` of factor positions, the parity of the group is `groupPar w P p`. For a
block occupying the positions `ps` of the word and a list `L` of local factor positions (a
permutation of `0, …, w |ps| - 1`), read on the word through `φ(l) = (expand w ps)[l]`:

* `kz_map_expand`: `kz P (L.map φ) = kz (P ∘ φ) L + kz (groupPar w P) ps` (the inversions between
  different groups are those of the sites of the block);
* `crossR_expand`: the cross terms of two such blocks on disjoint sites are the cross terms of the
  group parities of their sites.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Koszul

open scoped BigOperators

/-- The factor positions of a list of positions, each position `p` giving `p w, …, p w + w - 1`. -/
def expand (w : ℕ) (ps : List ℕ) : List ℕ := ps.flatMap fun p => (List.range w).map fun f => p * w + f

/-- The parity of the group of factor positions of `p`. -/
def groupPar (w : ℕ) (P : ℕ → ZMod 2) (p : ℕ) : ZMod 2 := ((List.range w).map fun f => P (p * w + f)).sum

/-- The Koszul exponent for a relation in place of the order of positions. -/
def kzR (r : ℕ → ℕ → Prop) [DecidableRel r] (q : ℕ → ZMod 2) : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => if r y x then q x * q y else 0).sum + kzR r q l

/-- The sum of `q x q y` over the pairs of a list satisfying `D`. -/
def pairSum (D : ℕ → ℕ → Prop) [DecidableRel D] (q : ℕ → ZMod 2) : List ℕ → ZMod 2
  | [] => 0
  | x :: l => (l.map fun y => if D x y then q x * q y else 0).sum + pairSum D q l

/-- The Koszul exponent of a mapped list, as a relative Koszul exponent. -/
theorem kz_map (q : ℕ → ZMod 2) (φ : ℕ → ℕ) (l : List ℕ) :
    kz q (l.map φ) = kzR (fun a b => φ a < φ b) (q ∘ φ) l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [kz, kzR, ih, List.map_map, Function.comp_def]

/-- The Koszul exponent is the relative Koszul exponent for `<`. -/
theorem kz_eq_kzR (q : ℕ → ZMod 2) (l : List ℕ) : kz q l = kzR (· < ·) q l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [kz, kzR, ih]

private theorem bit_xor (a b : Prop) [Decidable a] [Decidable b] (c : ZMod 2) :
    ((if a then c else 0) + if b then c else 0) = if (decide a ≠ decide b) then c else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]
  have : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, this, zero_mul]

/-- Two relations differ, on a list, by the pairs where they disagree. -/
theorem kzR_add_kzR (r₁ r₂ : ℕ → ℕ → Prop) [DecidableRel r₁] [DecidableRel r₂] (q : ℕ → ZMod 2)
    (l : List ℕ) :
    kzR r₁ q l + kzR r₂ q l = pairSum (fun x y => decide (r₁ y x) ≠ decide (r₂ y x)) q l := by
  induction l with
  | nil => simp [kzR, pairSum]
  | cons x l ih =>
    simp only [kzR, pairSum]
    rw [← ih]
    have : (l.map fun y => if r₁ y x then q x * q y else 0).sum +
        (l.map fun y => if r₂ y x then q x * q y else 0).sum =
        (l.map fun y => if (decide (r₁ y x) ≠ decide (r₂ y x)) then q x * q y else 0).sum := by
      rw [← List.sum_map_add]
      congr 1
      apply List.map_congr_left
      intro y _
      exact bit_xor _ _ _
    rw [← this]
    ring

/-- `pairSum` does not depend on the order of the list when `D` is symmetric on its elements. -/
theorem pairSum_perm (D : ℕ → ℕ → Prop) [DecidableRel D] (q : ℕ → ZMod 2) {l l' : List ℕ}
    (p : l.Perm l') (symm : ∀ x ∈ l, ∀ y ∈ l, D x y ↔ D y x) :
    pairSum D q l = pairSum D q l' := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [pairSum]
    rw [ih fun a ha b hb => symm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
    rw [(p.map _).sum_eq]
  | swap x y l =>
    simp only [pairSum, List.map_cons, List.sum_cons]
    have hxy : (if D y x then q y * q x else 0) = if D x y then q x * q y else 0 := by
      have := symm y (by simp) x (by simp)
      by_cases h : D x y
      · have h' : D y x := this.mpr h
        simp only [h, h', ↓reduceIte, mul_comm]
      · have h' : ¬ D y x := fun h' => h (this.mp h')
        simp only [h, h', ↓reduceIte]
    rw [hxy]
    ring
  | trans p₁ p₂ ih₁ ih₂ =>
    rw [ih₁ symm, ih₂ fun a ha b hb => symm a (p₁.symm.subset ha) b (p₁.symm.subset hb)]

/-- The pair sum of a concatenation is the two pair sums plus the cross term. -/
theorem pairSum_append (D : ℕ → ℕ → Prop) [DecidableRel D] (q : ℕ → ZMod 2) (l₁ l₂ : List ℕ) :
    pairSum D q (l₁ ++ l₂) = pairSum D q l₁ + pairSum D q l₂ +
      (l₁.map fun x => (l₂.map fun y => if D x y then q x * q y else 0).sum).sum := by
  induction l₁ with
  | nil => simp [pairSum]
  | cons x l ih =>
    simp only [List.cons_append, pairSum, List.map_append, List.sum_append, ih, List.map_cons,
      List.sum_cons]
    ring

/-- The cross exponent is invariant under permutations of both lists. -/
theorem crossR_perm (q : ℕ → ZMod 2) {l₁ l₁' l₂ l₂' : List ℕ} (h₁ : l₁.Perm l₁') (h₂ : l₂.Perm l₂') :
    crossR q l₁ l₂ = crossR q l₁' l₂' := by
  unfold crossR
  rw [(h₁.map _).sum_eq]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (h₂.map _).sum_eq

/-- Expanding `p :: ps` lists the factor positions of `p` first. -/
theorem expand_cons (w p : ℕ) (ps : List ℕ) :
    expand w (p :: ps) = (List.range w).map (fun f => p * w + f) ++ expand w ps := rfl

/-- Expansion commutes with concatenation. -/
theorem expand_append (w : ℕ) (ps qs : List ℕ) : expand w (ps ++ qs) = expand w ps ++ expand w qs := by
  simp [expand, List.flatMap_append]

/-- Expansion multiplies the length by `w`. -/
theorem length_expand (w : ℕ) (ps : List ℕ) : (expand w ps).length = w * ps.length := by
  induction ps with
  | nil => simp [expand]
  | cons p ps ih =>
    rw [expand_cons, List.length_append, ih]
    simp [Nat.mul_succ, Nat.add_comm]

/-- The cross terms of the groups of two positions. -/
theorem crossR_groups (w : ℕ) (P : ℕ → ZMod 2) (p q : ℕ) (hpq : p ≠ q) :
    crossR P ((List.range w).map fun f => p * w + f) ((List.range w).map fun f => q * w + f) =
      if q < p then groupPar w P p * groupPar w P q else 0 := by
  unfold crossR groupPar
  simp only [List.map_map, Function.comp_def]
  rcases Nat.lt_or_gt_of_ne hpq with h | h
  · have hq : ¬ q < p := by omega
    simp only [hq, ↓reduceIte]
    apply List.sum_eq_zero
    intro z hz
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
    apply List.sum_eq_zero
    intro z' hz'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hz'
    rw [List.mem_range] at hf hg
    have hlt : ¬ q * w + g < p * w + f := by
      have : p * w + w ≤ q * w := by nlinarith
      omega
    simp only [hlt, ↓reduceIte]
  · simp only [h, ↓reduceIte]
    have inner : ∀ f ∈ List.range w,
        ((List.range w).map fun g => if q * w + g < p * w + f then P (p * w + f) * P (q * w + g)
          else 0).sum = P (p * w + f) * ((List.range w).map fun g => P (q * w + g)).sum := by
      intro f hf
      rw [← List.sum_map_mul_left]
      apply congrArg
      apply List.map_congr_left
      intro g hg
      rw [List.mem_range] at hf hg
      have hlt : q * w + g < p * w + f := by
        have : q * w + w ≤ p * w := by nlinarith
        omega
      simp only [hlt, ↓reduceIte]
    rw [List.map_congr_left inner, List.sum_map_mul_right]

/-- The cross term is additive in its first list. -/
theorem crossR_cons_left (q : ℕ → ZMod 2) (l₁ l₁' l₂ : List ℕ) :
    crossR q (l₁ ++ l₁') l₂ = crossR q l₁ l₂ + crossR q l₁' l₂ := by
  simp [crossR, List.map_append, List.sum_append]

/-- The cross exponent is additive in its second list. -/
theorem crossR_cons_right (q : ℕ → ZMod 2) (l₁ l₂ l₂' : List ℕ) :
    crossR q l₁ (l₂ ++ l₂') = crossR q l₁ l₂ + crossR q l₁ l₂' := by
  simp only [crossR, List.map_append, List.sum_append, ← List.sum_map_add]

/-- **Cross terms of two refined blocks on disjoint sites.** -/
theorem crossR_expand (w : ℕ) (P : ℕ → ZMod 2) (ps qs : List ℕ) (disj : ∀ p ∈ ps, p ∉ qs) :
    crossR P (expand w ps) (expand w qs) = crossR (groupPar w P) ps qs := by
  induction ps with
  | nil => simp [expand, crossR]
  | cons p ps ih =>
    rw [expand_cons, crossR_cons_left, ih fun a ha => disj a (List.mem_cons_of_mem _ ha)]
    have hp : p ∉ qs := disj p (by simp)
    have : crossR P ((List.range w).map fun f => p * w + f) (expand w qs) =
        crossR (groupPar w P) [p] qs := by
      clear ih disj
      induction qs with
      | nil => simp [expand, crossR, Function.comp_def]
      | cons q qs ih =>
        rw [expand_cons, crossR_cons_right, ih (fun h => hp (List.mem_cons_of_mem _ h)),
          crossR_groups w P p q (fun h => hp (h ▸ by simp))]
        simp only [crossR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [this]
    simp [crossR]

/-- The range of `w · m` is the expansion of the range of `m`. -/
theorem range_mul_eq_expand (w : ℕ) : ∀ m : ℕ, List.range (w * m) = expand w (List.range' 0 m)
  | 0 => by simp [expand]
  | m + 1 => by
    rw [Nat.mul_succ, List.range_add, range_mul_eq_expand w m, List.range'_concat, expand_append]
    simp [expand, Nat.mul_comm, Nat.add_comm]

/-- The entry of the expansion of `ps` at `g · w + f` is `ps[g] · w + f`. -/
theorem getD_expand (w : ℕ) (ps : List ℕ) {g f : ℕ} (hg : g < ps.length) (hf : f < w) :
    (expand w ps).getD (g * w + f) 0 = ps[g] * w + f := by
  induction ps generalizing g with
  | nil => simp at hg
  | cons p ps ih =>
    rw [expand_cons]
    cases g with
    | zero =>
      rw [List.getD_eq_getElem _ _ (by simp; omega)]
      simp [List.getElem_append_left, hf]
    | succ g =>
      have hlen : ((List.range w).map fun f => p * w + f).length = w := by simp
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; nlinarith)]
      have : (g + 1) * w + f - ((List.range w).map fun f => p * w + f).length = g * w + f := by
        rw [hlen, Nat.succ_mul]; omega
      rw [this, ih (by simpa using hg)]
      simp

/-- The disagreement of the factor order on the word with the local order. -/
def disagree (φ : ℕ → ℕ) (x y : ℕ) : Prop := decide (φ y < φ x) ≠ decide (y < x)

instance (φ : ℕ → ℕ) : DecidableRel (disagree φ) := fun _ _ => by unfold disagree; infer_instance

/-- The pairs of local factor positions on which the two orders disagree, over the groups `s, …,
s + n - 1`, give the inversions of the corresponding sites. -/
theorem pairSum_disagree_range' (w : ℕ) (hw : 0 < w) (P : ℕ → ZMod 2) (ps : List ℕ) (nd : ps.Nodup) :
    ∀ (s n : ℕ), s + n ≤ ps.length →
      pairSum (disagree fun l => (expand w ps).getD l 0) (P ∘ fun l => (expand w ps).getD l 0)
          (expand w (List.range' s n)) =
        kz (groupPar w P) ((List.range' s n).map fun g => ps.getD g 0)
  | s, 0, _ => by simp [expand, pairSum, kz]
  | s, n + 1, hle => by
    set φ := fun l => (expand w ps).getD l 0
    rw [List.range'_succ, expand_cons, pairSum_append, pairSum_disagree_range' w hw P ps nd (s + 1) n
      (by omega)]
    have hs : s < ps.length := by omega
    have hgroup : pairSum (disagree φ) (P ∘ φ) ((List.range w).map fun f => s * w + f) = 0 := by
      have : ∀ (l : List ℕ), (∀ f ∈ l, f < w) →
          pairSum (disagree φ) (P ∘ φ) (l.map fun f => s * w + f) = 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons f l ih =>
          simp only [List.map_cons, pairSum]
          rw [ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))]
          rw [add_zero, List.map_map]
          apply List.sum_eq_zero
          intro z hz
          obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hz
          have hfd : φ (s * w + f) = ps[s] * w + f := getD_expand w ps hs (hl f (by simp))
          have hfd' : φ (s * w + f') = ps[s] * w + f' :=
            getD_expand w ps hs (hl f' (List.mem_cons_of_mem _ hf'))
          have : ¬ disagree φ (s * w + f) (s * w + f') := by
            unfold disagree
            rw [hfd, hfd']
            simp
          simp only [Function.comp_apply, this, ↓reduceIte]
      exact this _ (fun f hf => List.mem_range.mp hf)
    rw [hgroup]
    simp only [List.map_cons, kz]
    have hcross : ((List.map (fun f => s * w + f) (List.range w)).map fun x =>
        ((expand w (List.range' (s + 1) n)).map fun y =>
          if disagree φ x y then (P ∘ φ) x * (P ∘ φ) y else 0).sum).sum =
        (((List.range' (s + 1) n).map fun g => ps.getD g 0).map fun y =>
          if y < ps.getD s 0 then groupPar w P (ps.getD s 0) * groupPar w P y else 0).sum := by
      have gen : ∀ gs : List ℕ, (∀ g ∈ gs, s < g ∧ g < ps.length) →
          ((List.map (fun f => s * w + f) (List.range w)).map fun x =>
            ((expand w gs).map fun y =>
              if disagree φ x y then (P ∘ φ) x * (P ∘ φ) y else 0).sum).sum =
          ((gs.map fun g => ps.getD g 0).map fun y =>
            if y < ps.getD s 0 then groupPar w P (ps.getD s 0) * groupPar w P y else 0).sum := by
        intro gs hgs
        induction gs with
        | nil => simp [expand, Function.comp_def]
        | cons g gs ih =>
          obtain ⟨hsg, hg⟩ := hgs g (by simp)
          have hne : ps[g] ≠ ps[s] := fun h => by
            have := (List.Nodup.getElem_inj_iff nd).mp h
            omega
          have ih' := ih (fun a ha => hgs a (List.mem_cons_of_mem _ ha))
          simp only [expand_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          rw [List.sum_map_add, ih']
          congr 1
          simp only [List.map_map, Function.comp_def, List.getD_eq_getElem _ _ hg,
            List.getD_eq_getElem _ _ hs]
          by_cases hlt : ps[g] < ps[s]
          · simp only [hlt, ↓reduceIte, groupPar]
            rw [← List.sum_map_mul_right]
            apply congrArg
            apply List.map_congr_left
            intro f hf
            rw [← List.sum_map_mul_left]
            apply congrArg
            apply List.map_congr_left
            intro f' hf'
            rw [List.mem_range] at hf hf'
            have e1 : φ (s * w + f) = ps[s] * w + f := getD_expand w ps hs hf
            have e2 : φ (g * w + f') = ps[g] * w + f' := getD_expand w ps hg hf'
            have hd : disagree φ (s * w + f) (g * w + f') := by
              unfold disagree
              rw [e1, e2]
              have h1 : ps[g] * w + f' < ps[s] * w + f := by
                have : ps[g] * w + w ≤ ps[s] * w := by nlinarith
                omega
              have h2 : ¬ g * w + f' < s * w + f := by
                have : s * w + w ≤ g * w := by nlinarith
                omega
              simp [h1, h2]
            simp only [hd, ↓reduceIte, e1, e2]
          · simp only [hlt, ↓reduceIte]
            apply List.sum_eq_zero
            intro z hz
            obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz
            apply List.sum_eq_zero
            intro z' hz'
            obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hz'
            rw [List.mem_range] at hf hf'
            have e1 : φ (s * w + f) = ps[s] * w + f := getD_expand w ps hs hf
            have e2 : φ (g * w + f') = ps[g] * w + f' := getD_expand w ps hg hf'
            have hgt : ps[s] < ps[g] := by omega
            have hd : ¬ disagree φ (s * w + f) (g * w + f') := by
              unfold disagree
              rw [e1, e2]
              have h1 : ¬ ps[g] * w + f' < ps[s] * w + f := by
                have : ps[s] * w + w ≤ ps[g] * w := by nlinarith
                omega
              have h2 : ¬ g * w + f' < s * w + f := by
                have : s * w + w ≤ g * w := by nlinarith
                omega
              simp [h1, h2]
            simp only [hd, ↓reduceIte]
      exact gen _ (fun g hg => by
        rw [List.mem_range'] at hg
        omega)
    rw [hcross]
    ring

/-- Reading an expanded duplicate-free position list is injective. -/
theorem expand_getD_injective (w : ℕ) (hw : 0 < w) (ps : List ℕ) (nd : ps.Nodup) {x y : ℕ}
    (hx : x < w * ps.length) (hy : y < w * ps.length)
    (h : (expand w ps).getD x 0 = (expand w ps).getD y 0) : x = y := by
  have hxg : x / w < ps.length := by
    rw [Nat.div_lt_iff_lt_mul hw]; linarith [Nat.mul_comm w ps.length]
  have hyg : y / w < ps.length := by
    rw [Nat.div_lt_iff_lt_mul hw]; linarith [Nat.mul_comm w ps.length]
  have ex := Nat.div_add_mod' x w
  have ey := Nat.div_add_mod' y w
  have h1 := getD_expand w ps hxg (Nat.mod_lt x hw)
  have h2 := getD_expand w ps hyg (Nat.mod_lt y hw)
  rw [ex] at h1; rw [ey] at h2
  rw [h1, h2] at h
  have hm : x % w = y % w := by
    have := congrArg (· % w) h
    simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.mod_lt _ hw)] using this
  have hd : ps[x / w] = ps[y / w] := by
    have : (ps[x / w] * w + x % w) / w = (ps[y / w] * w + y % w) / w := by rw [h]
    rwa [Nat.add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw),
      Nat.add_comm (ps[y / w] * w), Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (Nat.mod_lt _ hw),
      zero_add, zero_add] at this
  have hg : x / w = y / w := (List.Nodup.getElem_inj_iff nd).mp hd
  rw [← ex, ← ey, hg, hm]

/-- Reading a list at all its positions recovers it. -/
theorem map_getD_range' (ps : List ℕ) : (List.range' 0 ps.length).map (fun g => ps.getD g 0) = ps := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getElem?_eq_getElem h2]

/-- The Koszul sign of expanded positions is the sign within groups plus the grouped sign. -/
theorem kz_map_expand_pos (w : ℕ) (hw : 0 < w) (P : ℕ → ZMod 2) (ps : List ℕ) (nd : ps.Nodup)
    (L : List ℕ) (hL : L.Perm (List.range (w * ps.length))) :
    kz P (L.map fun l => (expand w ps).getD l 0) =
      kz (P ∘ fun l => (expand w ps).getD l 0) L + kz (groupPar w P) ps := by
  set φ := fun l => (expand w ps).getD l 0
  have h3 := kzR_add_kzR (fun a b => φ a < φ b) (· < ·) (P ∘ φ) L
  have hsymm : ∀ x ∈ L, ∀ y ∈ L, disagree φ x y ↔ disagree φ y x := by
    intro x hx y hy
    have hx' := List.mem_range.mp (hL.subset hx)
    have hy' := List.mem_range.mp (hL.subset hy)
    by_cases hxy : x = y
    · subst hxy; rfl
    · have hφ : φ x ≠ φ y := fun h => hxy (expand_getD_injective w hw ps nd hx' hy' h)
      unfold disagree
      rcases Nat.lt_or_gt_of_ne hφ with h | h <;> rcases Nat.lt_or_gt_of_ne hxy with h' | h' <;>
        simp [h, h', Nat.lt_asymm h, Nat.lt_asymm h']
  have hD : pairSum (fun x y => decide (φ y < φ x) ≠ decide (y < x)) (P ∘ φ) L =
      kz (groupPar w P) ps := by
    change pairSum (disagree φ) (P ∘ φ) L = _
    rw [pairSum_perm (disagree φ) (P ∘ φ) hL hsymm, range_mul_eq_expand,
      pairSum_disagree_range' w hw P ps nd 0 ps.length (by omega), map_getD_range']
  rw [kz_map, kz_eq_kzR (P ∘ φ) L]
  rw [hD] at h3
  have key : ∀ a b : ZMod 2, a = b + (a + b) := by decide
  rw [← h3]
  exact key _ _

/-- The Koszul sign with zero parities vanishes. -/
theorem kz_const_zero (l : List ℕ) : kz (fun _ => 0) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [kz, ih]

/-- **Refined Koszul exponent of a block.** -/
theorem kz_map_expand (w : ℕ) (P : ℕ → ZMod 2) (ps : List ℕ) (nd : ps.Nodup)
    (L : List ℕ) (hL : L.Perm (List.range (w * ps.length))) :
    kz P (L.map fun l => (expand w ps).getD l 0) =
      kz (P ∘ fun l => (expand w ps).getD l 0) L + kz (groupPar w P) ps := by
  rcases Nat.eq_zero_or_pos w with h0 | hw
  · subst h0
    have hL0 : L = [] := by simpa using hL
    subst hL0
    have : groupPar 0 P = fun _ => 0 := by funext p; simp [groupPar]
    rw [this, kz_const_zero]
    simp [kz]
  · exact kz_map_expand_pos w hw P ps nd L hL

/-- Reading a list at every index of its range returns it. -/
alias map_getD_range := SymPlGH.Shared.map_getD_range

/-- Reading the expansion along a permutation of its range gives a permutation of the expansion. -/
theorem perm_map_expand (w : ℕ) (ps L : List ℕ) (hL : L.Perm (List.range (w * ps.length))) :
    (L.map fun l => (expand w ps).getD l 0).Perm (expand w ps) := by
  have := hL.map fun l => (expand w ps).getD l 0
  rwa [← length_expand, map_getD_range] at this

/-- **The refined Koszul exponent of a block list**: the Koszul exponent of the refined positions is
that of the group parities on the positions of the word plus the local exponents of the blocks. -/
theorem kz_refined (w : ℕ) (P : ℕ → ZMod 2) :
    ∀ bs : List (List ℕ × List ℕ), (∀ b ∈ bs, b.2.Perm (List.range (w * b.1.length))) →
      (bs.flatMap Prod.fst).Nodup →
      kz P (bs.flatMap fun b => b.2.map fun l => (expand w b.1).getD l 0) =
        kz (groupPar w P) (bs.flatMap Prod.fst) +
          (bs.map fun b => kz (P ∘ fun l => (expand w b.1).getD l 0) b.2).sum
  | [], _, _ => by simp [kz]
  | b :: bs, hperm, nd => by
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    have nd' : (b.1 ++ bs.flatMap Prod.fst).Nodup := by simpa using nd
    have ndb : b.1.Nodup := (List.nodup_append.mp nd').1
    have ndr : (bs.flatMap Prod.fst).Nodup := (List.nodup_append.mp nd').2.1
    have disj : ∀ p ∈ b.1, p ∉ bs.flatMap Prod.fst := fun p hp hq =>
      (List.nodup_append.mp nd').2.2 p hp p hq rfl
    rw [kz_append, kz_append, kz_refined w P bs (fun c hc => hperm c (List.mem_cons_of_mem _ hc)) ndr,
      kz_map_expand w P b.1 ndb b.2 (hperm b (by simp))]
    have hrest : (bs.flatMap fun b => b.2.map fun l => (expand w b.1).getD l 0).Perm
        (expand w (bs.flatMap Prod.fst)) := by
      clear kz_refined nd nd' ndr disj
      induction bs with
      | nil => simp [expand]
      | cons c cs ih =>
        simp only [List.flatMap_cons]
        rw [expand_append]
        exact (perm_map_expand w c.1 c.2 (hperm c (by simp))).append
          (ih fun d hd => hperm d (by
            rcases List.mem_cons.mp hd with h | h
            · exact h ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
    rw [crossR_perm P (perm_map_expand w b.1 b.2 (hperm b (by simp))) hrest,
      crossR_expand w P b.1 _ disj]
    ring

end Koszul

end SymPlGH.Evaluation.Odd.Overlap
