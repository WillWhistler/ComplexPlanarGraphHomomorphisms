module

public import SymPlGH.FiniteType.DegreeTensors

/-!
# Sorted boundary values with prescribed mark shores and degrees

Lemma 7.6 in sorted mode
attaches paths at an exposed mark of the chosen shore and single edges
at a mark of the other shore. Here a typed graph is tracked with the
shores and the degrees of all its marks through the ordered
operations: a bare new port of a given shore, an edge between the first
two ports, a block rotation of the cut and closing the first two ports
into one internal vertex of their common shore.

A tensor of `sDeg B n word d` agrees with a typed value at every
boundary colouring that fits `word`; nothing is asserted elsewhere.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators Classical

variable {L R K : Type} [Fintype L] [Fintype R] [Field K] (B : Matrix L R K)

/-- Sorted values at `n` distinct ordered marks with shores `word` and
degrees `d`, at the colourings fitting `word`. -/
def sDeg (n : ℕ) (word : Fin n → Fin 2) (d : Fin n → ℕ) : Set ((Fin n → L ⊕ R) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = d i) ∧
      ∃ sort : V → Fin 2, ∀ x, (∀ i, shoreOf (x i) = word i) →
        f x = typedBoundaryGraphValue G (fun _ => doubleTable B) shoreOf (Sum.elim word sort) x}

variable {B}

/-- Every sorted marked tensor lies among the sorted degree tensors of some degree vector. -/
theorem sDeg_of_sortedMarked {n : ℕ} {word : Fin n → Fin 2} {f : (Fin n → L ⊕ R) → K}
    (hf : f ∈ sortedMarkedTensors B word) : ∃ d, f ∈ sDeg B n word d := by
  obtain ⟨V, E, _, _, G, hD, sort, rfl⟩ := hf
  exact ⟨fun i => G.degree (.inl i), V, E, inferInstance, inferInstance, G, hD, fun _ => rfl,
    sort, fun _ _ => rfl⟩

/-- If `f` has sorted degree `0` on the right sort and `1` on the left sort, its restriction to
    left-sort inputs is a sorted degree-one tensor. -/
theorem sDeg_degreeOne {n : ℕ} {f : (Fin n → L ⊕ R) → K}
    (hf : f ∈ sDeg B n (fun _ => 0) (fun _ => 1)) :
    (fun x : Fin n → L => f (fun i => Sum.inl (x i))) ∈ sortedDegreeOneTensors B n := by
  obtain ⟨V, E, _, _, G, hD, hdeg, sort, hval⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, G, hD, hdeg, sort,
    funext fun x => hval _ (fun i => rfl)⟩

/-- Sorted degree tensors are invariant under equal data. -/
theorem sDeg_congr {n : ℕ} {w w' : Fin n → Fin 2} {d d' : Fin n → ℕ}
    {f f' : (Fin n → L ⊕ R) → K} (hf : f ∈ sDeg B n w d) (hw : w = w') (hd : d = d')
    (hff : ∀ x, (∀ i, shoreOf (x i) = w' i) → f x = f' x) : f' ∈ sDeg B n w' d' := by
  subst hw hd
  obtain ⟨V, E, _, _, G, hD, hdeg, sort, hval⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, G, hD, hdeg, sort, fun x hx =>
    (hff x hx).symm.trans (hval x hx)⟩

/-- Reindexing a sorted degree tensor along a cast gives a sorted degree tensor for the cast word
    and degrees. -/
theorem sDeg_cast {n n' : ℕ} {w : Fin n → Fin 2} {d : Fin n → ℕ} {f : (Fin n → L ⊕ R) → K}
    (hf : f ∈ sDeg B n w d) (h : n = n') :
    (fun p : Fin n' → L ⊕ R => f (p ∘ Fin.cast h)) ∈
      sDeg B n' (w ∘ Fin.cast h.symm) (d ∘ Fin.cast h.symm) := by
  subst h
  exact hf

/-- A new isolated first mark of shore `σ`. -/
theorem sDeg_prepend (σ : Fin 2) {n : ℕ} {w : Fin (n + 1) → Fin 2} {d : Fin (n + 1) → ℕ}
    {f : (Fin (n + 1) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 1) w d) :
    (fun x => f (x ∘ Fin.succ)) ∈ sDeg B (n + 2) (Fin.cons σ w) (Fin.cons 0 d) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, sort, hval⟩ := hf
  have hsrc : ∀ e, (prependBarePortGraph G).src e = Sum.map Fin.succ id (G.src e) := fun _ => rfl
  have hdst : ∀ e, (prependBarePortGraph G).dst e = Sum.map Fin.succ id (G.dst e) := fun _ => rfl
  refine ⟨V, E, inferInstance, inferInstance, prependBarePortGraph G, ⟨D.prependBarePort⟩,
    fun i => ?_, sort, fun x hx => ?_⟩
  · simp only [degree_eq_sum, hsrc, hdst]
    refine Fin.cases ?_ (fun j => ?_) i
    · have : ∀ u : Fin (n + 1) ⊕ V, Sum.map Fin.succ id u ≠ .inl 0 := by
        rintro (k | v) <;> simp [Fin.succ_ne_zero]
      simp [this]
    · have : ∀ u : Fin (n + 1) ⊕ V, (Sum.map Fin.succ id u = .inl j.succ) ↔ u = .inl j := by
        rintro (k | v) <;> simp
      simp only [this, Fin.cons_succ, ← hdeg j, degree_eq_sum]
      convert rfl
  · have hx' : ∀ i, shoreOf ((x ∘ Fin.succ) i) = w i := fun i => by
      simpa using hx i.succ
    beta_reduce
    rw [hval _ hx', typedBoundaryGraphValue_eq_pinned _ _ _ _ _ hx',
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ hx]
    refine Finset.sum_congr rfl fun c _ => ?_
    have colour (v : Fin (n + 1) ⊕ V) :
        Sum.elim x c (Sum.map Fin.succ id v) = Sum.elim (x ∘ Fin.succ) c v := by
      cases v <;> rfl
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.prod_congr rfl fun e _ => by rw [hsrc, hdst, colour, colour]

/-- One edge between the first two marks. -/
theorem sDeg_edge01 {n : ℕ} {w : Fin (n + 2) → Fin 2} {d : Fin (n + 2) → ℕ}
    {f : (Fin (n + 2) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 2) w d) :
    (fun x => f x * doubleTable B (x 0) (x 1)) ∈ sDeg B (n + 2) w
      (fun j => d j + (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, sort, hval⟩ := hf
  let i : Fin (n + 2 - 1) := ⟨0, by omega⟩
  have D' : OrderedBoundaryDrawing (G.withEdge (.inl 0) (.inl 1)) := D.addAdjacentEdge i
  refine ⟨V, E ⊕ Unit, inferInstance, inferInstance, G.withEdge (.inl 0) (.inl 1), ⟨D'⟩,
    fun j => ?_, sort, fun x hx => ?_⟩
  · rw [degree_withEdge, hdeg]
    by_cases h0 : j = 0
    · subst h0
      simp [Fin.ext_iff]
    · by_cases h1 : j = 1
      · subst h1
        simp [Fin.ext_iff]
      · have h0' : ¬ (0 : Fin (n + 2)) = j := Ne.symm h0
        have h1' : ¬ (1 : Fin (n + 2)) = j := Ne.symm h1
        simp [h0, h1, h0', h1']
  · beta_reduce
    rw [hval x hx, typedBoundaryGraphValue_eq_pinned _ _ _ _ _ hx,
      typedBoundaryGraphValue_eq_pinned _ _ _ _ _ hx, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [MultiGraph.withEdge, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fintype.prod_unique]
    ring

/-- Multiplying a sorted degree tensor by `doubleTable B (x 0) (x 1) ^ k` gives a sorted degree
    tensor whose first two degrees are raised by `k`. -/
theorem sDeg_edge01_pow {n : ℕ} {w : Fin (n + 2) → Fin 2} {d : Fin (n + 2) → ℕ}
    {f : (Fin (n + 2) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 2) w d) (k : ℕ) :
    (fun x => f x * doubleTable B (x 0) (x 1) ^ k) ∈ sDeg B (n + 2) w
      (fun j => d j + (if j = 0 then k else 0) + (if j = 1 then k else 0)) := by
  induction k with
  | zero => exact sDeg_congr hf rfl (by simp) (fun x _ => by simp)
  | succ k ih =>
    have := sDeg_edge01 ih
    refine sDeg_congr this rfl ?_ ?_
    · funext j
      split_ifs <;> omega
    · intro x _
      ring

/-- Move the first block of the cut to the end. -/
theorem sDeg_rotateBlocks {a b : ℕ} {w : Fin (a + b) → Fin 2} {d : Fin (a + b) → ℕ}
    {f : (Fin (a + b) → L ⊕ R) → K} (hf : f ∈ sDeg B (a + b) w d) :
    (fun p : Fin (b + a) → L ⊕ R => f (p ∘ finAddFlip)) ∈
      sDeg B (b + a) (w ∘ finAddFlip.symm) (d ∘ finAddFlip.symm) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, sort, hval⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, cyclicBlockBoundaryGraph G, ⟨D.rotateBlocks⟩,
    fun j => ?_, sort, fun x hx => ?_⟩
  · rw [cyclicBlockBoundaryGraph, degree_reindex_ports, hdeg]
    rfl
  · have hx' : ∀ i, shoreOf ((x ∘ finAddFlip) i) = w i := fun i => by
      have := hx (finAddFlip i)
      simpa using this
    beta_reduce
    rw [hval _ hx', typedBoundaryGraphValue_portMap G (cyclicBlockBoundaryGraph G) finAddFlip
      finAddFlip.surjective (fun _ => rfl) (fun _ => rfl) (fun _ => doubleTable B) shoreOf
      (w ∘ finAddFlip.symm) sort x]
    have hw : (fun i => (w ∘ finAddFlip.symm) (finAddFlip i)) = w :=
      funext fun i => by simp only [Function.comp_apply, Equiv.symm_apply_apply]
    rw [hw]

/-- Close the first two marks, both of shore `σ`, into one internal
vertex of shore `σ`. -/
theorem sDeg_cap (σ : Fin 2) {n : ℕ} {w : Fin (2 + n) → Fin 2} {d : Fin (2 + n) → ℕ}
    {f : (Fin (2 + n) → L ⊕ R) → K} (hf : f ∈ sDeg B (2 + n) w d)
    (hw : ∀ k : Fin 2, w (Fin.castAdd n k) = σ) :
    (fun x => ∑ c, if shoreOf c = σ then f (Fin.append (fun _ : Fin 2 => c) x) else 0) ∈
      sDeg B n (fun i => w (Fin.natAdd 2 i)) (fun i => d (Fin.natAdd 2 i)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, sort, hval⟩ := hf
  refine ⟨Unit ⊕ V, E, inferInstance, inferInstance, capInitialBoundaryGraph G, ⟨D.capInitial⟩,
    fun j => ?_, Sum.elim (fun _ => σ) sort, fun x hx => ?_⟩
  · show _ = d (Fin.natAdd 2 j)
    rw [← hdeg]
    refine degree_map G (capInitialBoundaryGraph G) capVertex' (fun _ => rfl) (fun _ => rfl) _ _ ?_
    rintro (i | v)
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · simp only [capVertex', Fin.addCases_left, reduceCtorEq, false_iff, Sum.inl.injEq]
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · simp [capVertex']
    · simp [capVertex']
  · beta_reduce
    rw [typedBoundaryGraphValue_eq_pinned _ _ _ _ _ hx, PlanarHom.TwoTerminal.sum_colorings_sum]
    symm
    let _ : DecidableEq Unit := PlanarHom.TwoTerminal.instDecidableEq Unit
    apply Fintype.sum_equiv (Equiv.funUnique Unit (L ⊕ R))
    intro cU
    symm
    simp only [Equiv.funUnique_apply]
    have fitsc : shoreOf (cU default) = σ →
        ∀ i, shoreOf (Fin.append (fun _ : Fin 2 => cU default) x i) = w i := by
      intro hc i
      refine Fin.addCases (fun k => ?_) (fun k => ?_) i
      · rw [Fin.append_left, hc, hw k]
      · rw [Fin.append_right]; exact hx k
    have colour (p : V → L ⊕ R) (v : Fin (2 + n) ⊕ V) :
        Sum.elim x (Sum.elim cU p) (capVertex' v) =
          Sum.elim (Fin.append (fun _ : Fin 2 => cU default) x) p v := by
      rcases v with i | v
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [capVertex', Fin.addCases_left, Sum.elim_inr, Sum.elim_inl, Fin.append_left]
        · simp only [capVertex', Fin.addCases_right, Sum.elim_inl, Fin.append_right]
      · rfl
    have hsrc : ∀ e, (capInitialBoundaryGraph G).src e = capVertex' (G.src e) := fun _ => rfl
    have hdst : ∀ e, (capInitialBoundaryGraph G).dst e = capVertex' (G.dst e) := fun _ => rfl
    by_cases hc : shoreOf (cU default) = σ
    · rw [ite_eq_left hc, hval _ (fitsc hc),
        typedBoundaryGraphValue_eq_pinned _ _ _ _ _ (fitsc hc)]
      symm
      refine Finset.sum_congr rfl fun p _ => ?_
      have hc' : shoreOf (Sum.elim cU p (Sum.inl (default : Unit))) =
          Sum.elim (fun i => w (Fin.natAdd 2 i)) (Sum.elim (fun _ => σ) sort)
            (Sum.inr (Sum.inl (default : Unit))) := hc
      rw [Fintype.prod_sum_type, Fintype.prod_unique, ite_eq_left_of_eq_true _ _ (eq_true hc'), one_mul]
      first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
      exact Finset.prod_congr rfl fun e _ => by rw [hsrc, hdst, colour, colour]
    · rw [ite_eq_right hc]
      symm
      refine Finset.sum_eq_zero fun p _ => ?_
      have hc' : ¬ shoreOf (Sum.elim cU p (Sum.inl (default : Unit))) =
          Sum.elim (fun i => w (Fin.natAdd 2 i)) (Sum.elim (fun _ => σ) sort)
            (Sum.inr (Sum.inl (default : Unit))) := hc
      rw [Fintype.prod_sum_type, Fintype.prod_unique, ite_eq_right_of_eq_false _ _ (eq_false hc'),
        zero_mul, zero_mul]

/-- Close the first mark: a bare mark of the same shore is put in front
and the two are capped. -/
theorem sDeg_hide {n : ℕ} {w : Fin (n + 2) → Fin 2} {d : Fin (n + 2) → ℕ}
    {f : (Fin (n + 2) → L ⊕ R) → K} (hf : f ∈ sDeg B (n + 2) w d) :
    (fun p => ∑ c, if shoreOf c = w 0 then f (Fin.cons c p) else 0) ∈
      sDeg B (n + 1) (fun i => w i.succ) (fun i => d i.succ) := by
  have h1 := sDeg_cast (sDeg_prepend (w 0) hf) (by omega : n + 1 + 2 = 2 + (n + 1))
  have h2 := sDeg_cap (w 0) h1 (fun k => by
    fin_cases k
    · simp [Function.comp_apply]
      rfl
    · simp [Function.comp_apply]
      have : (Fin.cast (by omega : 2 + (n + 1) = n + 1 + 2) (Fin.castAdd (n + 1) (1 : Fin 2)) :
          Fin (n + 1 + 2)) = (0 : Fin (n + 2)).succ := by ext; simp
      rw [this, Fin.cons_succ])
  have hidx : ∀ i : Fin (n + 1), Fin.cast (by omega : 2 + (n + 1) = n + 1 + 2) (Fin.natAdd 2 i) =
      (i.succ).succ := fun i => by ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
  refine sDeg_congr h2 ?_ ?_ ?_
  · funext i
    simp only [Function.comp_apply, hidx, Fin.cons_succ]
  · funext i
    simp only [Function.comp_apply, hidx, Fin.cons_succ]
  · intro p _
    refine Finset.sum_congr rfl fun c _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    congr 1
    funext i
    simp only [Function.comp_apply, append_apply_val, cons_apply_val, Fin.val_cast, Fin.val_succ]
    by_cases hi : (i : ℕ) = 0
    · simp [hi]
    · have h3 : ¬ ((i : ℕ) + 1 < 2) := by omega
      simp only [h3, hi, dite_false]
      congr 1

end SymPlGH.FiniteType
