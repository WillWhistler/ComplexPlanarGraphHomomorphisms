module

public import SymPlGH.Paper.OrderEight.FiniteType

/-!
# Bipartite doubles of symmetric matrices

For a symmetric matrix `B` on colours `L`, a gadget of the bipartite block `B` with a shore
declared at every vertex has, at a colouring `x` of its terminals on the declared shores, the
value of the same gadget for `B` at the colours of `x` if every edge joins two different shores,
and zero otherwise (`typedValue_eq`): the gadget values of the block are images of the gadget
values of `B` under one of two linear maps.
-/

@[expose] public section

namespace SymPlGH.Paper.OrderEight

open PlanarCounting.Statement SymPlGH.FiniteType
open scoped Classical

section Block

variable {K L : Type} [Field K] [Fintype L] (B : Matrix L L K)

/-- The colour of a two-sorted colour, forgetting the shore. -/
def strip : L ⊕ L → L := Sum.elim id id

omit [Fintype L] in
theorem doubleTable_eq (hB : ∀ a b, B a b = B b a) (p p' : L ⊕ L) :
    doubleTable B p p' = if shoreOf p ≠ shoreOf p' then B (strip p) (strip p') else 0 := by
  rcases p with a | a <;> rcases p' with b | b <;>
    simp [doubleTable, shoreOf, strip, Matrix.fromBlocks, hB]

/-- Read an ordinary tensor on the colours of the terminals, on the declared shores. -/
noncomputable def readOnShores {m : ℕ} (word : Fin m → Fin 2) :
    ((Fin m → L) → K) →ₗ[K] ((Fin m → L ⊕ L) → K) where
  toFun T x := if ∀ i, shoreOf (x i) = word i then T (strip ∘ x) else 0
  map_add' T T' := by funext x; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

/-- The colouring with declared shores lifting a colouring `g`. -/
def liftShores {V : Type} (sort : V → Fin 2) (g : V → L) : V → L ⊕ L :=
  fun v => if sort v = 0 then .inl (g v) else .inr (g v)

omit [Fintype L] in
theorem shoreOf_liftShores {V : Type} (sort : V → Fin 2) (g : V → L) (v : V) :
    shoreOf (liftShores sort g v) = sort v := by
  unfold liftShores
  split_ifs with h
  · simp [shoreOf, h]
  · simp only [shoreOf, Sum.elim_inr]
    revert h; generalize sort v = s; revert s; decide

omit [Fintype L] in
theorem strip_liftShores {V : Type} (sort : V → Fin 2) (g : V → L) (v : V) :
    strip (liftShores sort g v) = g v := by
  unfold liftShores; split_ifs <;> rfl

omit [Fintype L] in
theorem eq_liftShores {V : Type} (sort : V → Fin 2) (f : V → L ⊕ L)
    (hf : ∀ v, shoreOf (f v) = sort v) : f = liftShores sort (strip ∘ f) := by
  funext v
  have h := hf v
  unfold liftShores
  rcases hv : f v with a | a <;> rw [hv] at h <;> simp [shoreOf] at h
  · simp [← h, strip, hv]
  · rw [← h]; simp [strip, hv]


/-- The value of a gadget of the bipartite block `B`: on the declared shores, the value of the
same gadget for `B` if every edge joins different shores, and zero otherwise. -/
theorem typedValue_eq (hB : ∀ a b, B a b = B b a) {m : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin m ⊕ V) E) (word : Fin m → Fin 2) (sort : V → Fin 2) :
    SymPlGH.typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim word sort) =
      if ∀ e, Sum.elim word sort (G.src e) ≠ Sum.elim word sort (G.dst e) then
        readOnShores word (SymPlGH.boundaryGraphValue G (fun _ => B) (fun _ => 1))
      else 0 := by
  funext x
  by_cases fits : ∀ i, shoreOf (x i) = Sum.elim word sort (.inl i)
  swap
  · push Not at fits
    obtain ⟨i, hi⟩ := fits
    rw [SymPlGH.typedBoundaryGraphValue_zero_of_wrongPin _ _ _ _ _ i hi]
    split_ifs
    · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk]
      rw [ite_eq_right (fun h => hi (h i))]
    · rfl
  rw [SymPlGH.typedBoundaryGraphValue_eq_pinned _ _ _ _ _ fits]
  -- only the lifts of colourings `g : V → L` contribute
  refine (?_ : _ = ∑ g : V → L, ∏ e : E, doubleTable B (Sum.elim x (liftShores sort g) (G.src e))
    (Sum.elim x (liftShores sort g) (G.dst e))).trans ?_
  · -- only the lifts of colourings `g : V → L` contribute
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f : V → L ⊕ L => ∀ v, shoreOf (f v) = sort v)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter
      (fun f : V → L ⊕ L => ¬ ∀ v, shoreOf (f v) = sort v)) (fun f hf => by
        have := (Finset.mem_filter.mp hf).2
        push Not at this
        obtain ⟨v, hv⟩ := this
        rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]), add_zero]
    refine Finset.sum_bij' (fun f _ => strip ∘ f) (fun g _ => liftShores sort g) ?_ ?_ ?_ ?_ ?_
    · intro f _; exact Finset.mem_univ _
    · intro g _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, shoreOf_liftShores sort g⟩
    · intro f hf
      exact (eq_liftShores sort f (Finset.mem_filter.mp hf).2).symm
    · intro g _
      funext v
      exact strip_liftShores sort g v
    · intro f hf
      have hf' := (Finset.mem_filter.mp hf).2
      rw [Finset.prod_eq_one (fun v _ => by simp [hf' v]), one_mul, ← eq_liftShores sort f hf']
  have hcol : ∀ g : V → L, ∀ u : Fin m ⊕ V,
      shoreOf (Sum.elim x (liftShores sort g) u) = Sum.elim word sort u ∧
        strip (Sum.elim x (liftShores sort g) u) = Sum.elim (strip ∘ x) g u := by
    intro g u
    rcases u with i | v
    · exact ⟨fits i, rfl⟩
    · exact ⟨shoreOf_liftShores sort g v, strip_liftShores sort g v⟩
  split_ifs with hprop
  · simp only [readOnShores, LinearMap.coe_mk, AddHom.coe_mk]
    rw [ite_eq_left (show ∀ i, shoreOf (x i) = word i from fits), SymPlGH.boundaryGraphValue]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_const_one, one_mul]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [doubleTable_eq B hB, ite_eq_left, (hcol g _).2, (hcol g _).2]
    rw [(hcol g _).1, (hcol g _).1]
    exact hprop e
  · push Not at hprop
    obtain ⟨e, he⟩ := hprop
    refine Finset.sum_eq_zero fun g _ => Finset.prod_eq_zero (Finset.mem_univ e) ?_
    rw [doubleTable_eq B hB, ite_eq_right]
    rw [(hcol g _).1, (hcol g _).1]
    exact not_not.mpr he

end Block

end SymPlGH.Paper.OrderEight
