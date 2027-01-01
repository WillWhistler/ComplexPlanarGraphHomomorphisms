module

public import SymPlGH.Paper.Gadgets

/-!
# Corollary 8.5(i) for every matrix, square or not

Let `H` be a matrix with rows `L` and columns `R` and entries in a commutative
ring (complex entries, for instance), square or not. Its twinned matrix
`H^± = H ⊗ (1 -1; -1 1)` has the rows `L × {0,1}` and the columns `R × {0,1}`,
and `bip(H^±)` is the symmetric matrix of the bipartite block with matrix `H^±`
(`blockTable`). For every graph `G`:

* `Z_{bip(H^±)}(G)` is `2^{|V|}` times the sum of the values with sides `Z_H(G)`
  over the ways of naming the sides of `G` if every degree of `G` is even, and
  `0` otherwise;
* for every naming of the sides (in particular every bipartite graph with its
  sides named), the value with sides `Z_{H^±}(G)` is `2^{|V|} Z_H(G)` if every
  degree is even, and `0` otherwise.

The value with sides sums over the colourings that give the left vertices rows
and the right vertices columns, one entry of `bip` per edge; a naming of the sides
is a map `V → {0,1}` under which every edge joins the two sides.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement
open scoped BigOperators Classical

variable {K : Type} [CommRing K] {L R : Type} [Fintype L] [Fintype R]

/-- **The twinned matrix** `H^± = H ⊗ (1 -1; -1 1)`: the entry at
`((a, s), (b, t))` is `H(a, b)`, with the sign `-1` when `s ≠ t`. -/
def twinnedPM (H : Matrix L R K) : Matrix (L × Fin 2) (R × Fin 2) K :=
  fun x y => (if x.2 = y.2 then 1 else -1) * H x.1 y.1

/-- The value of a graph in a square matrix. -/
def graphValue {C V E : Type} [Fintype C] [Fintype V] [Fintype E] (M : Matrix C C K)
    (G : MultiGraph V E) : K :=
  ∑ σ : V → C, ∏ e, M (σ (G.src e)) (σ (G.dst e))

/-- **The value with sides** of a graph for a block with matrix `H`, at the naming
`side` of the sides: the sum over the colourings that respect the sides of one
entry of `bip(H)` per edge. -/
def sidedGraphValue {L' R' V E : Type} [Fintype L'] [Fintype R'] [Fintype V] [Fintype E]
    (H : Matrix L' R' K) (G : MultiGraph V E) (side : V → Fin 2) : K :=
  ∑ f : {f : V → L' ⊕ R' // ∀ v, shore (f v) = side v},
    ∏ e, blockTable H (f.1 (G.src e)) (f.1 (G.dst e))

/-- A naming of the sides of a graph: every edge joins the two sides. -/
def IsSideNaming {V E : Type} (G : MultiGraph V E) (side : V → Fin 2) : Prop :=
  ∀ e, side (G.src e) ≠ side (G.dst e)

/-- `2^{|V|}` if every degree is even, and `0` otherwise. -/
def evenFactor {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E) : K :=
  if ∀ v, Even (vertexDegree G v) then 2 ^ Fintype.card V else 0

private def sgn (c : Fin 2) : K := if c = 0 then 1 else -1

private theorem sum_sgn_pow (d : ℕ) : ∑ c : Fin 2, (sgn c : K) ^ d = if Even d then 2 else 0 := by
  rw [Fin.sum_univ_two]
  simp only [sgn, Fin.isValue, ↓reduceIte, one_pow, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  rcases Nat.even_or_odd d with h | h
  · rw [h.neg_one_pow, ite_eq_left_of_eq_true _ _ (eq_true h)]; norm_num
  · rw [h.neg_one_pow, ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_even_iff_odd.mpr h))]; ring

private theorem sum_signs {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph V E) :
    ∑ s : V → Fin 2, ∏ e, (sgn (s (G.src e)) : K) * sgn (s (G.dst e)) = evenFactor G := by
  rw [Finset.sum_congr rfl fun s _ => (prod_pow_vertexDegree G (fun v => (sgn (s v) : K))).symm]
  rw [← Fintype.prod_sum (fun v c => (sgn c : K) ^ vertexDegree G v)]
  simp_rw [sum_sgn_pow]
  unfold evenFactor
  split_ifs with h
  · rw [Finset.prod_congr rfl fun v _ => ite_eq_left_of_eq_true _ _ (eq_true (h v)), Finset.prod_const, Finset.card_univ]
  · obtain ⟨v, hv⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right_of_eq_false _ _ (eq_false hv))

/-- The colours of `bip(H^±)` are pairs of a colour of `bip(H)` and a sign. -/
private def split : (L × Fin 2) ⊕ (R × Fin 2) ≃ (L ⊕ R) × Fin 2 :=
  (Equiv.sumProdDistrib L R (Fin 2)).symm

omit [Fintype L] [Fintype R] in
private theorem blockTable_twinnedPM (H : Matrix L R K) (u u' : (L × Fin 2) ⊕ (R × Fin 2)) :
    blockTable (twinnedPM H) u u' =
      (sgn (split u).2 * sgn (split u').2) * blockTable H (split u).1 (split u').1 := by
  rcases u with ⟨a, s⟩ | ⟨b, s⟩ <;> rcases u' with ⟨a', t⟩ | ⟨b', t⟩ <;>
    fin_cases s <;> fin_cases t <;>
    simp [blockTable, twinnedPM, split, sgn, Matrix.fromBlocks, Equiv.sumProdDistrib]

omit [Fintype L] [Fintype R] in
private theorem shore_split (u : (L × Fin 2) ⊕ (R × Fin 2)) : shore (split u).1 = shore u := by
  rcases u with ⟨a, s⟩ | ⟨b, s⟩ <;> rfl

/-- Colourings of `bip(H^±)` are pairs of a colouring of `bip(H)` and signs. -/
private def splitColourings (V : Type) :
    (V → (L × Fin 2) ⊕ (R × Fin 2)) ≃ (V → L ⊕ R) × (V → Fin 2) where
  toFun σ := (fun v => (split (σ v)).1, fun v => (split (σ v)).2)
  invFun p v := split.symm (p.1 v, p.2 v)
  left_inv σ := funext fun v => by simp
  right_inv p := by ext v <;> simp

private theorem sum_twinnedPM {V E : Type} [Fintype V] [Fintype E] (H : Matrix L R K)
    (G : MultiGraph V E) (Φ : (V → L ⊕ R) → K) :
    ∑ σ : V → (L × Fin 2) ⊕ (R × Fin 2), Φ (fun v => (split (σ v)).1) *
        ∏ e, blockTable (twinnedPM H) (σ (G.src e)) (σ (G.dst e)) =
      evenFactor G * ∑ g : V → L ⊕ R, Φ g * ∏ e, blockTable H (g (G.src e)) (g (G.dst e)) := by
  rw [← Fintype.sum_equiv (splitColourings V).symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  calc _ = ∑ g : V → L ⊕ R, ∑ s : V → Fin 2, (∏ e, (sgn (s (G.src e)) : K) * sgn (s (G.dst e))) *
        (Φ g * ∏ e, blockTable H (g (G.src e)) (g (G.dst e))) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun s _ => ?_
        simp only [splitColourings, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply,
          blockTable_twinnedPM, Finset.prod_mul_distrib]
        ring
    _ = ∑ g : V → L ⊕ R, (∑ s : V → Fin 2, ∏ e, (sgn (s (G.src e)) : K) * sgn (s (G.dst e))) *
        (Φ g * ∏ e, blockTable H (g (G.src e)) (g (G.dst e))) := by simp_rw [Finset.sum_mul]
    _ = _ := by rw [sum_signs, Finset.mul_sum]

private theorem sidedGraphValue_eq_sum {L' R' V E : Type} [Fintype L'] [Fintype R'] [Fintype V]
    [Fintype E] (H : Matrix L' R' K) (G : MultiGraph V E) (side : V → Fin 2) :
    sidedGraphValue H G side = ∑ g : V → L' ⊕ R',
      (if ∀ v, shore (g v) = side v then 1 else 0) *
        ∏ e, blockTable H (g (G.src e)) (g (G.dst e)) := by
  unfold sidedGraphValue
  rw [← Finset.sum_subtype (Finset.univ.filter fun g : V → L' ⊕ R' => ∀ v, shore (g v) = side v)
    (by simp) (fun g => ∏ e, blockTable H (g (G.src e)) (g (G.dst e))), Finset.sum_filter]
  exact Finset.sum_congr rfl fun g _ => by split_ifs <;> simp

private theorem sidedGraphValue_eq_zero {V E : Type} [Fintype V] [Fintype E] (H : Matrix L R K)
    (G : MultiGraph V E) (side : V → Fin 2) (h : ¬ IsSideNaming G side) :
    sidedGraphValue H G side = 0 := by
  unfold IsSideNaming at h
  push Not at h
  obtain ⟨e, he⟩ := h
  refine Finset.sum_eq_zero fun f _ => Finset.prod_eq_zero (Finset.mem_univ e) ?_
  have h1 := f.2 (G.src e)
  have h2 := f.2 (G.dst e)
  rcases hs : f.1 (G.src e) with a | b <;> rcases hd : f.1 (G.dst e) with a' | b' <;>
    rw [hs] at h1 <;> rw [hd] at h2 <;> simp [shore] at h1 h2 <;>
    first | rfl | (exfalso; rw [← h1, ← h2] at he; exact absurd he (by decide))

/-- **Corollary 8.5(i) (twins of opposite sign), for every matrix.** Let `H` be a
matrix with entries in a commutative ring, square or not. For every graph `G`, the
value `Z_{bip(H^±)}(G)` is `2^{|V|}` times the sum of the values with sides
`Z_H(G)` over the ways of naming the sides of `G` if every degree of `G` is even,
and `0` otherwise; and for every naming of the sides of `G` (every bipartite graph
with its sides named), the value with sides `Z_{H^±}(G)` is `2^{|V|} Z_H(G)` if
every degree is even, and `0` otherwise. -/
theorem twinsOppositeSign_value (H : Matrix L R K) :
    (∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E),
      graphValue (blockTable (twinnedPM H)) G =
        (if ∀ v, Even (vertexDegree G v) then 2 ^ Fintype.card V else 0) *
          ∑ side ∈ Finset.univ.filter (IsSideNaming G), sidedGraphValue H G side) ∧
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph V E) (side : V → Fin 2),
      sidedGraphValue (twinnedPM H) G side =
        (if ∀ v, Even (vertexDegree G v) then 2 ^ Fintype.card V else 0) *
          sidedGraphValue H G side := by
  refine ⟨fun V E _ _ G => ?_, fun V E _ _ G side => ?_⟩
  · have h := sum_twinnedPM H G (fun _ => 1)
    simp only [one_mul] at h
    unfold graphValue
    rw [h]
    change evenFactor G * _ = evenFactor G * _
    congr 1
    rw [Finset.sum_filter]
    have hz : ∀ side : V → Fin 2, (if IsSideNaming G side then sidedGraphValue H G side else 0) =
        sidedGraphValue H G side := fun side => by
      split_ifs with hs
      · rfl
      · exact (sidedGraphValue_eq_zero H G side hs).symm
    simp_rw [hz, sidedGraphValue_eq_sum, Finset.sum_comm (γ := V → Fin 2), ← Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hone : ∑ side : V → Fin 2, (if ∀ v, shore (g v) = side v then (1 : K) else 0) = 1 := by
      simp_rw [show ∀ side : V → Fin 2, (∀ v, shore (g v) = side v) ↔
        (fun v => shore (g v)) = side from fun side => funext_iff.symm]
      simp
    rw [hone, one_mul]
  · have h := sum_twinnedPM H G (fun g => if ∀ v, shore (g v) = side v then 1 else 0)
    simp only [shore_split] at h
    rw [sidedGraphValue_eq_sum, h, ← sidedGraphValue_eq_sum]
    rfl

end SymPlGH.Paper
