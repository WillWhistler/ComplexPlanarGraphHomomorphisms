module

public import SymPlGH.Decision.Loops.LoopFactors
public import SymPlGH.Paper.LoopGenerators.ShortFactors

/-!
# Generating loops of the loop group with at most `2k (k² + k² c)` arrows

The bound `n_arr = 2 n_num (n_num² + n_num² c)` of Step 4 of the proof of Theorem 44.4, with `k = n_num` vertices and
the cutoff `c`.

For a loop graph with at most `k` vertices and relations of length at most `c`, the loop group at a base vertex is
a product of cyclic factors whose generating loops have at most `2k (k² + k² c)` arrows (`exists_loopFactors_short`),
with the orders, the normal coordinates and all other properties of `exists_loopFactors_grade`. The generators come
from `exists_factors_short` on the count vectors of a spanning tree: there are at most `k²` coordinate edges, so a
generator has absolute sum at most `k² + k² c`, and each unit of it is a loop through the spanning tree of at most
`2k` arrows. The bound is at most `genBound` (`genLoopShort_le_genBound`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Loops

namespace LoopGraph

variable {g : LoopGraph} {b : Fin g.nv}

/-- The bound `2k (k² + k² c)` on the arrows of a generating loop, at the relation length `c = max ℓ 1`. -/
def genLoopShort (k ℓ : ℕ) : ℕ := 2 * k * (k ^ 2 + k ^ 2 * max ℓ 1)

theorem genShort_mono {n n' ℓ : ℕ} (h : n ≤ n') : genShort n ℓ ≤ genShort n' ℓ := by
  unfold genShort
  have := Nat.mul_le_mul_right ℓ h
  omega

theorem genLoopShort_eq (k ℓ : ℕ) : genLoopShort k ℓ = genShort (k ^ 2) (max ℓ 1) * (2 * k) := by
  unfold genLoopShort genShort; ring

/-- The bound on the arrows of a generating loop is at most `genBound`. -/
theorem genLoopShort_le_genBound (k ℓ : ℕ) : genLoopShort k ℓ ≤ genBound k ℓ := by
  rw [genLoopShort_eq]
  exact Nat.mul_le_mul_right _ (genShort_le_genB (le_max_right ℓ 1))

/-- **The cyclic factors of the loop group at `b`, with generating loops of at most `2k (k² + k² c)` arrows**: at
most `k²` cyclic factors of orders at most `facBound k ℓ`, none trivial, with a based generating loop of at most
`genLoopShort k ℓ` arrows for each, and normal coordinates that are additive modulo the orders, characterize equal
loops, bound the derivations of trivial loops, are bounded linearly in the length, and are a map of the counts of a
spanning tree. -/
theorem exists_loopFactors_short (hc : g.Checks) (b : Fin g.nv) {k ℓ : ℕ} (hk : g.nv ≤ k)
    (hℓ : ∀ r ∈ g.rels, r.length ≤ ℓ) :
    ∃ (fac : List ℕ) (gens : List (List g.Letter)) (normal : List g.Letter → Fin fac.length → ℤ),
      fac.length ≤ k ^ 2 ∧ (∀ f ∈ fac, f ≤ facBound k ℓ) ∧ gens.length = fac.length ∧
      (∀ v ∈ gens, g.Path b b v ∧ v.length ≤ genLoopShort k ℓ) ∧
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
  obtain ⟨s, a, G, φ, hs, ha, hG, hker, hadd, hsub, hgen, hφb⟩ := exists_factors_short T.RC hℓ1 hrow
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
    have h1 : (∑ j, |G i j|).toNat ≤ genShort T.CE.card ℓ' := by
      have := hG i; omega
    calc (∑ j, |G i j|).toNat * (2 * g.nv) ≤ genShort T.CE.card ℓ' * (2 * g.nv) := Nat.mul_le_mul_right _ h1
      _ ≤ genShort (k ^ 2) ℓ' * (2 * k) := Nat.mul_le_mul (genShort_mono hCE) (by omega)
      _ = genLoopShort k ℓ := (genLoopShort_eq k ℓ).symm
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

end LoopGraph

end SymPlGH.Decision.Loops
