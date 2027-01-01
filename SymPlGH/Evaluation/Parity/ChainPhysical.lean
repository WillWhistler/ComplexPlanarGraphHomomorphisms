module

public import SymPlGH.Evaluation.Parity.SortedClasses
public import SymPlGH.Evaluation.Parity.LoopPorts

/-!
# Physical values of ordinary graphs with multiplicities

Lemma 6.1: for the physical edge `c β_x β_y S(i(x), i(y))`
with every occurrence `e` taken `k_e` times, the phases collect at the
vertices to `β_x^{d(v)}` with `d` the weighted degree
(`prod_physical`), and with two vertices pinned the private physical
colours contract to the class moments `W_i(d)` (`pinnedSum_physical`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.TwoSorted
open scoped BigOperators Classical

/-- Each occurrence contributes its multiplicity at both ends. -/
def weightedDegree {VV EE : Type} [Fintype EE] [DecidableEq VV] (G : MultiGraph VV EE) (k : EE → ℕ) (v : VV) : ℕ :=
  (∑ e, if G.src e = v then k e else 0) + ∑ e, if G.dst e = v then k e else 0

/-- A product over edges of `f (s e) ^ k e` regroups as a product over vertices, each exponent
    summed over the edges of its fibre. -/
theorem prod_pow_fiber {VV EE K : Type} [Fintype VV] [Fintype EE] [CommMonoid K] [DecidableEq VV]
    (s : EE → VV) (k : EE → ℕ) (f : VV → K) :
    (∏ e, f (s e) ^ k e) = ∏ v, f v ^ (∑ e, if s e = v then k e else 0) := by
  simp only [← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Finset.prod_eq_single (s e)]
  · simp
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

variable {VV EE K : Type} [Fintype VV] [Fintype EE] [CommRing K] [DecidableEq VV] {q n : ℕ}

/-- **Phases collect at the vertices.** -/
theorem prod_physical (G : MultiGraph VV EE) (k : EE → ℕ) (c : K) (β : Fin q → K)
    (cls : Fin q → Fin n) (S : Fin n → Fin n → K) (col : VV → Fin q) :
    (∏ e, (c * β (col (G.src e)) * β (col (G.dst e)) * S (cls (col (G.src e))) (cls (col (G.dst e))))
        ^ k e) =
      c ^ (∑ e, k e) * (∏ v, β (col v) ^ weightedDegree G k v) *
        ∏ e, S (cls (col (G.src e))) (cls (col (G.dst e))) ^ k e := by
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [prod_pow_fiber G.src k (fun v => β (col v)), prod_pow_fiber G.dst k (fun v => β (col v))]
  simp only [weightedDegree, pow_add, Finset.prod_mul_distrib]
  ring

/-- **Pinned physical sums contract to class moments.** -/
theorem pinnedSum_physical {U : Type} [Fintype U] [DecidableEq U] (y : Fin 2 → Fin q) (β : Fin q → K)
    (cls : Fin q → Fin n) (d : Fin 2 ⊕ U → ℕ) (F : (Fin 2 ⊕ U → Fin n) → K) :
    (∑ col : Fin 2 ⊕ U → Fin q,
        if ∀ i, col (.inl i) = y i then (∏ v, β (col v) ^ d v) * F (fun v => cls (col v)) else 0) =
      (∏ i, β (y i) ^ d (.inl i)) *
        ∑ cc : U → Fin n, F (Sum.elim (fun i => cls (y i)) cc) *
          ∏ u, classMoment cls β (cc u) (d (.inr u)) := by
  have hsym : ∀ (f : Fin 2 → Fin q) (g : U → Fin q),
      (Equiv.sumArrowEquivProdArrow (Fin 2) U (Fin q)).symm (f, g) = Sum.elim f g := fun _ _ => rfl
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 2) U (Fin q)).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single y]
  · simp only [hsym, Sum.elim_inl]
    simp only [implies_true, ite_true]
    simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.mul_sum]
    have key := sum_class_fibres cls (fun u x => β x ^ d (.inr u))
      (fun cc => (∏ i, β (y i) ^ d (.inl i)) * F (Sum.elim (fun i => cls (y i)) cc))
    calc (∑ a : U → Fin q, (∏ i, β (y i) ^ d (.inl i)) * (∏ u, β (a u) ^ d (.inr u)) *
            F (fun v => cls (Sum.elim y a v)))
        = ∑ a : U → Fin q, (∏ i, β (y i) ^ d (.inl i)) *
            F (Sum.elim (fun i => cls (y i)) (fun u => cls (a u))) * ∏ u, β (a u) ^ d (.inr u) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have : (fun v => cls (Sum.elim y a v)) = Sum.elim (fun i => cls (y i)) (fun u => cls (a u)) := by
            funext v; rcases v <;> rfl
          rw [this]; ring
      _ = _ := by
          rw [key]
          refine Finset.sum_congr rfl fun cc _ => ?_
          simp only [classMoment]
          ring
  · intro p _ hp
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right]
    intro h
    exact hp (funext fun i => h i)
  · simp

section Loops

variable {W0 Y : Type} [Fintype W0] [Fintype Y] [DecidableEq W0] [DecidableEq Y] (Γ : MultiGraph ((Fin 2 ⊕ W0) ⊕ Y) EE)
  (b : EE → Bool) (N : ℕ) (T : W0 → ℕ)

/-- An edge is taken once, a conjugate edge `N - 1` times. -/
def edgeCopies (e : EE) : ℕ := if b e then N - 1 else 1

/-- The residue wanted at a vertex: `T` at a private left vertex, zero
elsewhere. -/
def vertexTarget : (Fin 2 ⊕ W0) ⊕ Y → ℕ
  | .inl (.inl _) => 0
  | .inl (.inr w) => T w
  | .inr _ => 0

/-- The number of loops correcting the weighted degree to the target
residue; none at the marks. -/
def loopCount : (Fin 2 ⊕ W0) ⊕ Y → ℕ
  | .inl (.inl _) => 0
  | v => ((vertexTarget T v + N * (weightedDegree Γ (edgeCopies b N) v + 1) -
      weightedDegree Γ (edgeCopies b N) v) % N) / 2

/-- All multiplicities of the graph with loops. -/
def allCopies : EE ⊕ ((Fin 2 ⊕ W0) ⊕ Y) → ℕ := Sum.elim (edgeCopies b N) (loopCount Γ b N T)

/-- The weighted degree of a vertex in the graph with loops is its weighted degree in `Γ` plus
    twice its loop count. -/
theorem weightedDegree_withLoops (v : (Fin 2 ⊕ W0) ⊕ Y) :
    weightedDegree (withLoops Γ) (allCopies Γ b N T) v =
      weightedDegree Γ (edgeCopies b N) v + 2 * loopCount Γ b N T v := by
  unfold weightedDegree
  have hs : ∀ g : EE ⊕ ((Fin 2 ⊕ W0) ⊕ Y) → ℕ, (∑ x, g x) = (∑ e, g (.inl e)) + ∑ u, g (.inr u) :=
    fun g => Fintype.sum_sum_type g
  rw [hs, hs]
  have h1 : (∑ u : (Fin 2 ⊕ W0) ⊕ Y, if (withLoops Γ).src (Sum.inr u) = v then
      allCopies Γ b N T (Sum.inr u) else 0) = loopCount Γ b N T v := by
    rw [Finset.sum_eq_single v]
    · simp [withLoops, allCopies]
    · intro u _ hu
      simp [withLoops, hu]
    · simp
  have h2 : (∑ u : (Fin 2 ⊕ W0) ⊕ Y, if (withLoops Γ).dst (Sum.inr u) = v then
      allCopies Γ b N T (Sum.inr u) else 0) = loopCount Γ b N T v := by
    rw [Finset.sum_eq_single v]
    · simp [withLoops, allCopies]
    · intro u _ hu
      simp [withLoops, hu]
    · simp
  rw [h1, h2]
  have h3 : (∑ e : EE, if (withLoops Γ).src (Sum.inl e) = v then allCopies Γ b N T (Sum.inl e) else 0) =
      ∑ e, if Γ.src e = v then edgeCopies b N e else 0 := rfl
  have h4 : (∑ e : EE, if (withLoops Γ).dst (Sum.inl e) = v then allCopies Γ b N T (Sum.inl e) else 0) =
      ∑ e, if Γ.dst e = v then edgeCopies b N e else 0 := rfl
  rw [h3, h4]
  ring

/-- A sum of indicator-weighted values modulo two. -/
theorem sum_ite_odd_mod {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] (k : α → ℕ)
    (hk : ∀ a, k a % 2 = 1) :
    (∑ a, if p a then k a else 0) % 2 = (Finset.univ.filter p).card % 2 := by
  rw [Finset.card_filter, Finset.sum_nat_mod, Finset.sum_nat_mod (s := Finset.univ)]
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [hk a]

omit [Fintype W0] [Fintype Y] in
/-- With even multiplicities, the weighted degrees are even. -/
theorem weightedDegree_even (hN : Even N) (h2 : 2 ≤ N)
    (heven : ∀ v, Even ((Finset.univ.filter fun e => Γ.src e = v).card +
      (Finset.univ.filter fun e => Γ.dst e = v).card)) (v : (Fin 2 ⊕ W0) ⊕ Y) :
    Even (weightedDegree Γ (edgeCopies b N) v) := by
  have hk : ∀ e, edgeCopies b N e % 2 = 1 := by
    intro e
    unfold edgeCopies
    obtain ⟨m, hm⟩ := hN
    split_ifs <;> omega
  have hv := heven v
  rw [Nat.even_iff] at hv ⊢
  unfold weightedDegree
  rw [Nat.add_mod, sum_ite_odd_mod _ _ hk, sum_ite_odd_mod _ _ hk, ← Nat.add_mod]
  exact hv

/-- With `N` even, even targets and even degrees, the weighted degree with loops of each vertex
    outside the two terminals agrees with its target modulo `N`. -/
theorem weightedDegree_withLoops_mod (hN : Even N) (h2 : 2 ≤ N) (hT : ∀ w, Even (T w))
    (heven : ∀ v, Even ((Finset.univ.filter fun e => Γ.src e = v).card +
      (Finset.univ.filter fun e => Γ.dst e = v).card))
    (v : (Fin 2 ⊕ W0) ⊕ Y) (hv : ∀ i, v ≠ .inl (.inl i)) :
    weightedDegree (withLoops Γ) (allCopies Γ b N T) v % N = vertexTarget T v % N := by
  rw [weightedDegree_withLoops]
  set d := weightedDegree Γ (edgeCopies b N) v
  have hd := weightedDegree_even Γ b N hN h2 heven v
  have htv : Even (vertexTarget T v) := by
    rcases v with (i | w) | u
    · exact absurd rfl (hv i)
    · exact hT w
    · exact ⟨0, rfl⟩
  have hl : loopCount Γ b N T v = ((vertexTarget T v + N * (d + 1) - d) % N) / 2 := by
    rcases v with (i | w) | u
    · exact absurd rfl (hv i)
    · rfl
    · rfl
  set X := vertexTarget T v + N * (d + 1) - d
  have hle : d ≤ vertexTarget T v + N * (d + 1) := by nlinarith
  have hm : Even (vertexTarget T v + N * (d + 1)) := htv.add (hN.mul_right _)
  have hX : Even X := (Nat.even_sub hle).mpr (iff_of_true hm hd)
  have h2N : 2 ∣ N := even_iff_two_dvd.mp hN
  have hXN : Even (X % N) := by
    rw [Nat.even_iff, Nat.mod_mod_of_dvd _ h2N]
    exact Nat.even_iff.mp hX
  have h2l : 2 * (X % N / 2) = X % N := Nat.two_mul_div_two_of_even hXN
  rw [hl, h2l]
  have hdX : d + X = vertexTarget T v + N * (d + 1) := Nat.add_sub_cancel' hle
  calc (d + X % N) % N = (d + X) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    _ = _ := by rw [hdX, Nat.add_mul_mod_self_left]

end Loops

end SymPlGH.Evaluation.Parity
