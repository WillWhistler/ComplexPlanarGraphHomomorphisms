module

public import SymPlGH.Decision.Loops.Nbound
public import SymPlGH.Decision.Loops.Factors

/-!
# The cyclic factors of a loop group (Section 44)

Section 44: Smith reduction with transformation matrices supplies the cyclic factors of
the grading, a based edge word for each factor generator and the normal string for every based word.
Trivial factors are dropped, and inverse representatives are used for the negative letters of infinite
factors.

The count map of a spanning tree on the non-tree edges of the component (`vecC`) identifies the loop group at `b`
with `ℤ^E / L` (`SpanTree.trivial_iff`); `exists_factors` gives its cyclic factors with bounded generators, and a
vector is realized by the product of returns (`gw`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} {b : Fin g.nv}

namespace SpanTree

variable (T : SpanTree g b)

open Classical in
/-- The coordinate edges: the non-tree edges of the component. -/
noncomputable def CE : Finset (Fin g.nv × g.Pos) := Finset.univ.filter fun e => ¬ T.IsTree e ∧ e.1 ∈ T.R

/-- The enumeration of the coordinate edges. -/
noncomputable def eC : {e // e ∈ T.CE} ≃ Fin T.CE.card := T.CE.equivFin

/-- The count vector on the coordinate edges. -/
noncomputable def vecC (w : List g.Letter) : Fin T.CE.card → ℤ := fun j => T.cnt w (T.eC.symm j).1

/-- The count vector is additive over appends. -/
theorem vecC_append (u v : List g.Letter) : T.vecC (u ++ v) = T.vecC u + T.vecC v := by
  funext j; simp [vecC, cnt_append]

/-- The count vector of the inverse word is the negative. -/
theorem vecC_inv (w : List g.Letter) : T.vecC (g.inv w) = -T.vecC w := by
  funext j; simp [vecC, cnt_inv]

/-- A letter counts on at most one coordinate edge, with sign `±1`. -/
theorem sum_abs_vecC_single_le (a : g.Letter) : ∑ j, |T.vecC [a] j| ≤ 1 := by
  classical
  have h1 : ∀ j, |T.vecC [a] j| ≤ if edgeOf a = (T.eC.symm j).1 then 1 else 0 := by
    intro j
    simp only [vecC, cnt, cntE, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs
    · simp
    · simp
    · unfold sgn; split_ifs <;> simp
    · simp
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (Finset.univ.filter fun j => edgeOf a = (T.eC.symm j).1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    simp only [Finset.mem_filter] at hx hy
    exact T.eC.symm.injective (Subtype.ext (hx.2.symm.trans hy.2))
  exact_mod_cast hc

/-- **The count vector of a word has absolute sum at most its length.** -/
theorem sum_abs_vecC_le : ∀ w : List g.Letter, ∑ j, |T.vecC w j| ≤ w.length
  | [] => by simp [vecC, cnt_nil]
  | a :: w => by
    have e : T.vecC (a :: w) = T.vecC [a] + T.vecC w := T.vecC_append [a] w
    rw [e]
    calc ∑ j, |(T.vecC [a] + T.vecC w) j| ≤ ∑ j, (|T.vecC [a] j| + |T.vecC w j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = ∑ j, |T.vecC [a] j| + ∑ j, |T.vecC w j| := Finset.sum_add_distrib
      _ ≤ 1 + w.length := add_le_add (T.sum_abs_vecC_single_le a) (sum_abs_vecC_le w)
      _ = ((a :: w).length : ℤ) := by simp [add_comm]

/-- The letters of a path from a vertex of the component lie on edges of the component. -/
theorem fst_mem : ∀ {s y : Fin g.nv} {w : List g.Letter}, g.Path s y w → s ∈ T.R → ∀ a ∈ w, a.1 ∈ T.R := by
  intro s y w h hs a ha
  have h1 := T.src_mem h hs a ha
  obtain ⟨x, c, sg⟩ := a
  cases sg
  · have := T.closed _ h1
    simpa [tgt] using this
  · simpa [src] using h1

/-- Counts vanish off the coordinate edges. -/
theorem cnt_off {w : List g.Letter} (hw : ∀ a ∈ w, a.1 ∈ T.R) {e : Fin g.nv × g.Pos} (he : e ∉ T.CE) :
    T.cnt w e = 0 := by
  classical
  unfold cnt
  split_ifs with ht
  · rfl
  · have hR : e.1 ∉ T.R := fun h => he (by simp [CE, ht, h])
    unfold cntE
    rw [List.map_congr_left (g := fun _ => (0 : ℤ)) (fun a ha => ?_)]
    · simp
    · have : edgeOf a ≠ e := fun h' => hR (h' ▸ hw a ha)
      simp [this]

/-- The row of a relator vanishes at edges outside the chosen set. -/
theorem row_off (r : List g.Letter) {e : Fin g.nv × g.Pos} (he : e ∉ T.CE) : T.row r e = 0 := by
  classical
  unfold row
  split_ifs with h
  · obtain ⟨x, hx, hp⟩ := h
    exact T.cnt_off (T.fst_mem hp hx) he
  · rfl

/-- The rows on the coordinate edges. -/
noncomputable def RC (i : Fin g.rels.dedup.length) (j : Fin T.CE.card) : ℤ :=
  T.row (g.rels.dedup.get i) (T.eC.symm j).1

/-- Summing over the enumeration of the chosen edges is summing over the chosen edges. -/
theorem sum_CE (f : Fin g.nv × g.Pos → ℤ) : ∑ j, f (T.eC.symm j).1 = ∑ e ∈ T.CE, f e := by
  rw [← Finset.sum_coe_sort T.CE]
  exact Equiv.sum_comp T.eC.symm (fun x => f x.1)

/-- **Membership in the row lattice on the coordinate edges.** -/
theorem InL_iff {w : List g.Letter} (hw : ∀ a ∈ w, a.1 ∈ T.R) :
    T.InL (T.cnt w) ↔ ∃ c : Fin g.rels.dedup.length → ℤ, ∀ j, T.vecC w j = ∑ i, c i * T.RC i j := by
  constructor
  · rintro ⟨c, hc⟩; exact ⟨c, fun j => hc _⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, fun e => ?_⟩
    by_cases he : e ∈ T.CE
    · have := hc (T.eC ⟨e, he⟩)
      simpa [vecC, RC] using this
    · rw [T.cnt_off hw he]
      symm; exact Finset.sum_eq_zero fun i _ => by rw [T.row_off _ he, mul_zero]

/-- The letter of a coordinate edge with a sign. -/
def letterOf (e : Fin g.nv × g.Pos) (s : Bool) : g.Letter := (e.1, e.2, s)

/-- The letter of a chosen edge starts in the reached set. -/
theorem src_letterOf {e : Fin g.nv × g.Pos} (he : e.1 ∈ T.R) (s : Bool) : g.src (letterOf e s) ∈ T.R := by
  cases s
  · have := T.closed (e.1, e.2, true) (by simpa [src] using he)
    simpa [src, tgt, letterOf] using this
  · simpa [src, letterOf] using he

/-- **The loop of a vector**: the product of returns of the coordinate edges with the prescribed exponents. -/
noncomputable def gw (v : Fin T.CE.card → ℤ) : List g.Letter :=
  (List.finRange T.CE.card).flatMap fun j => rep (v j).natAbs (T.ret (letterOf (T.eC.symm j).1 (decide (0 < v j))))

/-- The source of every non-tree edge lies in the tree vertices. -/
theorem mem_r (j : Fin T.CE.card) : (T.eC.symm j).1.1 ∈ T.R := by
  classical
  have := (T.eC.symm j).2
  simp only [CE, Finset.mem_filter] at this
  exact this.2.2

/-- No listed non-tree edge is a tree edge. -/
theorem not_tree (j : Fin T.CE.card) : ¬ T.IsTree (T.eC.symm j).1 := by
  classical
  have := (T.eC.symm j).2
  simp only [CE, Finset.mem_filter] at this
  exact this.2.1

/-- The word of every count vector is a loop at the base. -/
theorem path_gw (v : Fin T.CE.card → ℤ) : g.Path b b (T.gw v) :=
  path_flatMap _ _ fun j _ => path_rep (T.path_ret (T.src_letterOf (T.mem_r j) _)) _

/-- The word of a count vector has length at most its absolute sum times `2 nv`. -/
theorem length_gw (v : Fin T.CE.card → ℤ) : (T.gw v).length ≤ (∑ j, |v j|).toNat * (2 * g.nv) := by
  have h := length_flatMap_le (List.finRange T.CE.card)
    (fun j => rep (v j).natAbs (T.ret (letterOf (T.eC.symm j).1 (decide (0 < v j)))))
    (fun j => (v j).natAbs * (2 * g.nv)) (fun j _ => by
      rw [length_rep]; exact Nat.mul_le_mul_left _ (T.length_ret (T.src_letterOf (T.mem_r j) _)))
  refine h.trans (le_of_eq ?_)
  rw [← Fin.sum_univ_def, ← Finset.sum_mul]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
  have : (∑ j, |v j|) = ((∑ j, (v j).natAbs : ℕ) : ℤ) := by push_cast; simp
  rw [this, Int.toNat_natCast]

/-- The count of the letter of a chosen edge is the signed indicator of that edge. -/
theorem cnt_letterOf (j : Fin T.CE.card) (s : Bool) (e : Fin g.nv × g.Pos) :
    T.cnt [letterOf (T.eC.symm j).1 s] e = if e = (T.eC.symm j).1 then (if s then 1 else -1) else 0 := by
  classical
  by_cases he : e = (T.eC.symm j).1
  · subst he
    unfold cnt
    simp only [T.not_tree j, ite_false, ite_true]
    cases s <;> simp [cntE, edgeOf, letterOf, sgn]
  · have hne : edgeOf (letterOf (T.eC.symm j).1 s) ≠ e := fun h => he (by rw [← h]; rfl)
    unfold cnt
    simp only [he, ite_false]
    split_ifs <;> simp [cntE, hne]

/-- The count vector of the word of a vector is the vector. -/
theorem vecC_gw (v : Fin T.CE.card → ℤ) : T.vecC (T.gw v) = v := by
  funext j'
  simp only [vecC, gw]
  rw [cnt_flatMap, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single j' (fun j _ hj => ?_) (by simp)]
  · rw [cnt_rep, T.cnt_ret (T.src_letterOf (T.mem_r j') _), cnt_letterOf]
    simp only [ite_true]
    rcases lt_trichotomy 0 (v j') with h | h | h
    · simp [h, abs_of_pos h]
    · simp [← h]
    · simp [not_lt.2 h.le, abs_of_neg h]
  · rw [cnt_rep, T.cnt_ret (T.src_letterOf (T.mem_r j) _), cnt_letterOf]
    have : (T.eC.symm j').1 ≠ (T.eC.symm j).1 := fun h => hj (T.eC.symm.injective (Subtype.ext h.symm))
    simp [this]

end SpanTree

/-- The bound on the orders of the cyclic factors. -/
def facBound (k ℓ : ℕ) : ℕ := max ℓ 1 ^ (k ^ 2)

/-- The bound on the lengths of the generator loops. -/
def genBound (k ℓ : ℕ) : ℕ := genB (k ^ 2) (max ℓ 1) * (2 * k)

/-- The bound on the normal coordinates of a based word, per letter. -/
def normBound (k ℓ : ℕ) : ℕ := max ℓ 1 ^ (k ^ 2) + cfB (k ^ 2) (max ℓ 1)

/-- The generator bound is monotone. -/
theorem genB_mono {n n' ℓ : ℕ} (hℓ : 1 ≤ ℓ) (h : n ≤ n') : genB n ℓ ≤ genB n' ℓ := by
  unfold genB
  have p : ℓ ^ n ≤ ℓ ^ n' := Nat.pow_le_pow_right hℓ h
  have a1 := Nat.mul_le_mul h (le_refl ℓ)
  have a2 := Nat.mul_le_mul h p
  have a3 : ℓ ^ n + n * (n * ℓ ^ n) * ℓ ≤ ℓ ^ n' + n' * (n' * ℓ ^ n') * ℓ :=
    Nat.add_le_add p (Nat.mul_le_mul (Nat.mul_le_mul h (Nat.mul_le_mul h p)) le_rfl)
  have a4 := Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul h a3) 1)
  omega

/-- Quantifying over `Fin p` through a cast is quantifying over `Fin q`. -/
theorem forall_cast_iff {p q : ℕ} (h : p = q) (P : Fin q → Prop) : (∀ i : Fin p, P (Fin.cast h i)) ↔ ∀ j, P j :=
  ⟨fun H j => by simpa using H (Fin.cast h.symm j), fun H i => H _⟩

/-- **The cyclic factors of the loop group at `b`, with their normal map on counts** (Section 44): orders, generator
loops of bounded length, and the normal exponent vectors, which characterize trivial loops and bound their
derivations; no factor is trivial (trivial factors are dropped), the normal coordinates of a word are bounded
linearly in
its length (the normal string of a based word of bounded length is bounded), and the normal vector of a word is a
map of the counts of a spanning tree, additive and zero on the row lattice modulo the orders. -/
theorem exists_loopFactors_grade (hc : g.Checks) (b : Fin g.nv) {k ℓ : ℕ} (hk : g.nv ≤ k)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ genBound k ℓ) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ Nbound k ℓ w.length, g.StepIn b b M w []) ∧
      (∀ f ∈ fac, f ≠ 1) ∧
      (∀ w i, |normal w i| ≤ (normBound k ℓ : ℤ) * (w.length + 1)) ∧
      ∃ (T : SpanTree g b) (gm : (Fin g.nv × g.Pos → ℤ) → Fin fac.length → ℤ),
        (∀ w, normal w = gm (T.cnt w)) ∧ (∀ v, T.InL v → ∀ i, gm v i % (fac.get i : ℤ) = 0) ∧
        ∀ v v' i, (gm (fun e => v e + v' e) i - (gm v i + gm v' i)) % (fac.get i : ℤ) = 0 := by
  classical
  obtain ⟨T⟩ := exists_spanTree b
  set ℓ' := max ℓ 1
  have hℓ1 : 1 ≤ ℓ' := le_max_right ℓ 1
  have hrow : ∀ i, ∑ j, |T.RC i j| ≤ (ℓ' : ℤ) := by
    intro i
    simp only [SpanTree.RC]
    rw [T.sum_CE (fun e => |T.row (g.rels.dedup.get i) e|)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_
    refine (T.sum_abs_row _).trans ?_
    have := hℓ _ (List.mem_dedup.1 (List.get_mem g.rels.dedup i))
    exact_mod_cast this.trans (le_max_left ℓ 1)
  obtain ⟨s, a, G, φ, hs, ha, hG, hker, hadd, hsub, hgen, hφb⟩ := exists_factors T.RC hℓ1 hrow
  have hlen : (List.ofFn a).length = s := List.length_ofFn
  have hCE : T.CE.card ≤ k ^ 2 := by
    have h1 : T.CE.card ≤ Fintype.card (Fin g.nv × g.Pos) := Finset.card_le_univ _
    rw [card_edge] at h1
    have h2 := Nat.mul_le_mul hk ((card_pos_le hc).trans hk)
    rw [sq]; omega
  have hget : ∀ i : Fin (List.ofFn a).length, (List.ofFn a).get i = a (Fin.cast hlen i) := fun i => by
    rw [List.get_ofFn]
  refine ⟨List.ofFn a, List.ofFn fun i => T.gw (G i), fun w i => φ (T.vecC w) (Fin.cast hlen i),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 9
  · -- the normal coordinates are bounded
    intro w i
    have h1 := hφb (T.vecC w) (Fin.cast hlen i)
    have h2 := T.sum_abs_vecC_le w
    have hP : (ℓ' : ℤ) ^ T.CE.card ≤ (ℓ' : ℤ) ^ (k ^ 2) := by
      exact_mod_cast Nat.pow_le_pow_right hℓ1 hCE
    have hC : (cfB T.CE.card ℓ' : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := by exact_mod_cast cfB_mono hℓ1 hCE
    have hC0 : (0 : ℤ) ≤ (cfB (k ^ 2) ℓ' : ℤ) := Nat.cast_nonneg _
    have hsum : 0 ≤ ∑ j, |T.vecC w j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hw : (0 : ℤ) ≤ w.length := Nat.cast_nonneg _
    have hnb : (normBound k ℓ : ℤ) = (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) := by
      have e : normBound k ℓ = ℓ' ^ (k ^ 2) + cfB (k ^ 2) ℓ' := rfl
      rw [e]; push_cast; ring
    have hP0 : (0 : ℤ) ≤ (ℓ' : ℤ) ^ (k ^ 2) := by positivity
    calc |φ (T.vecC w) (Fin.cast hlen i)|
        ≤ (ℓ' : ℤ) ^ T.CE.card + (cfB T.CE.card ℓ' : ℤ) * ∑ j, |T.vecC w j| := h1
      _ ≤ (ℓ' : ℤ) ^ (k ^ 2) + (cfB (k ^ 2) ℓ' : ℤ) * w.length :=
          add_le_add hP (mul_le_mul hC h2 hsum hC0)
      _ ≤ (normBound k ℓ : ℤ) * (w.length + 1) := by
          rw [hnb]; nlinarith
  · -- the normal map on the counts of the spanning tree
    refine ⟨T, fun v i => φ (fun j => v (T.eC.symm j).1) (Fin.cast hlen i), fun w => rfl, ?_, ?_⟩
    · intro v hv i
      obtain ⟨c, hcv⟩ := hv
      have hmem : ∃ c' : Fin g.rels.dedup.length → ℤ, ∀ j,
          (fun j => v (T.eC.symm j).1) j = ∑ i', c' i' * T.RC i' j := ⟨c, fun j => hcv _⟩
      rw [hget]
      exact (hker _).2 hmem (Fin.cast hlen i)
    · intro v v' i
      rw [hget]
      exact hadd _ _ _
  · rw [hlen]; exact hs.trans hCE
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).2.trans (Nat.pow_le_pow_right hℓ1 hCE)
  · simp
  · intro v hv
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hv
    refine ⟨T.path_gw _, (T.length_gw _).trans ?_⟩
    have h1 : (∑ j, |G i j|).toNat ≤ genB T.CE.card ℓ' := by
      have := hG i; omega
    calc (∑ j, |G i j|).toNat * (2 * g.nv) ≤ genB T.CE.card ℓ' * (2 * g.nv) := Nat.mul_le_mul_right _ h1
      _ ≤ genB (k ^ 2) ℓ' * (2 * k) := Nat.mul_le_mul (genB_mono hℓ1 hCE) (by omega)
  · intro i
    have hi : i.1 < (List.ofFn fun i => T.gw (G i)).length := by simpa [hlen] using (Fin.cast hlen i).2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]
    funext i'
    have : (⟨i.1, by simpa using hi⟩ : Fin s) = Fin.cast hlen i := rfl
    rw [this]
    dsimp only
    rw [T.vecC_gw, hgen]
    simp only [Pi.single_apply, Fin.cast_inj]
  · intro w w' hw hw' i
    rw [hget]
    dsimp only
    rw [T.vecC_append]
    exact hadd _ _ _
  · intro w w' hw hw'
    have hww : g.Path b b (w ++ g.inv w') := Path.append hw (Path.inv hw')
    rw [T.trivial_iff hc hww, T.InL_iff (T.fst_mem hww T.b_mem), T.vecC_append, T.vecC_inv, ← sub_eq_add_neg,
      ← hker]
    simp only [hget]
    rw [forall_cast_iff hlen (fun j => (φ (T.vecC w) j - φ (T.vecC w') j) % (a j : ℤ) = 0)]
    refine forall_congr' fun j => ?_
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (hsub (T.vecC w) (T.vecC w') j)]
  · intro w hw h
    have h' : ∀ j, φ (T.vecC w) j % (a j : ℤ) = 0 := by
      intro j
      have := h (Fin.cast hlen.symm j)
      simpa [hget] using this
    have hin := (T.InL_iff (T.fst_mem hw T.b_mem)).2 ((hker _).1 h')
    obtain ⟨M, hM, hst⟩ := SpanTree.StepLe.nbound T hc hk hℓ hw hin
    exact ⟨M, hM, hst⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (ha i).1

/-- **The cyclic factors of the loop group at `b`** (Section 44): orders, generator loops of bounded length, and the
normal exponent vectors, which characterize trivial loops and bound their derivations; no factor is trivial (trivial
factors are dropped), and the normal coordinates of a word are bounded linearly in its length (the normal string of a
based word of bounded length is bounded). -/
theorem exists_loopFactors (hc : g.Checks) (b : Fin g.nv) {k ℓ : ℕ} (hk : g.nv ≤ k)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ genBound k ℓ) ∧
      (∀ i : Fin fac.length, normal (gens.getD i []) = Pi.single i 1) ∧
      (∀ w w', g.Path b b w → g.Path b b w' → ∀ i,
        (normal (w ++ w') i - (normal w i + normal w' i)) % (fac.get i : ℤ) = 0) ∧
      (∀ w w', g.Path b b w → g.Path b b w' →
        ((∀ i, (normal w i - normal w' i) % (fac.get i : ℤ) = 0) ↔ ∃ N, g.StepIn b b N (w ++ g.inv w') [])) ∧
      (∀ w, g.Path b b w → (∀ i, normal w i % (fac.get i : ℤ) = 0) →
        ∃ M ≤ Nbound k ℓ w.length, g.StepIn b b M w []) ∧
      (∀ f ∈ fac, f ≠ 1) ∧
      (∀ w i, |normal w i| ≤ (normBound k ℓ : ℤ) * (w.length + 1)) := by
  obtain ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := exists_loopFactors_grade hc b hk hℓ
  exact ⟨fac, gens, normal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end LoopGraph

end SymPlGH.Decision.Loops
