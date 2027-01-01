module

public import SymPlGH.Paper.SymmetryCertificate

@[expose] public section

attribute [local simp] Function.swap

/-!
# The value of the synchronised power, both kinds (Lemma 41.2(a))

Let `λ = (λ_0, …, λ_p)` be a list of exponents and `σ_{λ_i}` the twists of `ℚ(ζ_N)`.

* Nonbipartite kind. The synchronised power of a matrix `D` is `syncPower λ D`, on the tuples of
  colours, and the value of a gadget over it is the power of its value over `D`
  (`gadgetValue_syncPower`). So the same graph, with the same terminals, is a gadget of the power,
  and its value is `pw(f)` (`powerValue_mem_gadgetValues`).
* Bipartite kind. The synchronised power of a block `B` with rows `L` and columns `R` is the block
  `blockSyncPower λ B` with rows the tuples of rows, columns the tuples of columns, and entries
  `∏_i σ_{λ_i}(B(u_i, v_i))`. A colour of the power is a tuple of rows or a tuple of columns; its
  `i`th member is a colour of `B` on the same side (`tupleColour`). The power of a function `f` of
  `n` colours of `B` is `blockPower λ f (x¹, …, xⁿ) = ∏_i σ_{λ_i}(f(x¹_i, …, xⁿ_i))`. With the
  sides of all vertices kept, the value of a gadget over the power is the power of its value over
  `B` (`blockGadgetValue_syncPower`), and the same graph, with the same terminals and the same
  sides, is a gadget of the power with the value `pw(f)` (`blockPower_mem_blockGadgetValues`).

The proof: a colouring by tuples that respects the sides is the same as a list of `p + 1`
colourings by colours that respect the sides (`sidedTupleEquiv`), and each twist respects sums
and products. The drawing is not used.
-/

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Decision.Arithmetic

section Block

variable {N : ℕ} {L R : Type} [Fintype L] [Fintype R] {d : ℕ}

/-- **The synchronised power of a block**: rows are tuples of rows, columns are tuples of columns,
and the entry at `(u, v)` is `∏_i σ_{λ_i}(B(u_i, v_i))`. -/
def blockSyncPower (lam : Fin d → ℕ) (B : Matrix L R (cycField N)) :
    Matrix (Fin d → L) (Fin d → R) (cycField N) :=
  fun u v => ∏ i, cycTwist N (lam i) (B (u i) (v i))

/-- The `i`th member of a colour of the power, a tuple of rows or a tuple of columns: a colour of
the block on the same side. -/
def tupleColour (i : Fin d) : (Fin d → L) ⊕ (Fin d → R) → L ⊕ R :=
  Sum.map (fun u => u i) (fun v => v i)

/-- **The power of a function of colours of a block**:
`pw(f)(x¹, …, xⁿ) = ∏_i σ_{λ_i}(f(x¹_i, …, xⁿ_i))`. -/
def blockPower (lam : Fin d → ℕ) {n : ℕ} (f : (Fin n → L ⊕ R) → cycField N) :
    (Fin n → (Fin d → L) ⊕ (Fin d → R)) → cycField N :=
  fun w => ∏ i, cycTwist N (lam i) (f fun t => tupleColour i (w t))

omit [Fintype L] [Fintype R] in
theorem shore_tupleColour (i : Fin d) (c : (Fin d → L) ⊕ (Fin d → R)) :
    shore (tupleColour i c) = shore c := by
  cases c <;> rfl

omit [Fintype L] [Fintype R] in
theorem isLeft_of_shore {c : L ⊕ R} (h : shore c = 0) : c.isLeft = true := by
  cases c with
  | inl _ => rfl
  | inr _ => simp [shore] at h

omit [Fintype L] [Fintype R] in
theorem isRight_of_shore {c : L ⊕ R} (h : shore c ≠ 0) : c.isRight = true := by
  cases c with
  | inl _ => simp [shore] at h
  | inr _ => rfl

omit [Fintype L] [Fintype R] in
theorem inl_getLeft_eq (c : L ⊕ R) (h : c.isLeft = true) : Sum.inl (c.getLeft h) = c := by
  cases c with
  | inl _ => rfl
  | inr _ => simp at h

omit [Fintype L] [Fintype R] in
theorem inr_getRight_eq (c : L ⊕ R) (h : c.isRight = true) : Sum.inr (c.getRight h) = c := by
  cases c with
  | inl _ => simp at h
  | inr _ => rfl

/-- The tuple of rows, or of columns, whose members are the given colours of one side. -/
def assembleColour (s : Fin 2) (c : Fin d → L ⊕ R) (hc : ∀ i, shore (c i) = s) :
    (Fin d → L) ⊕ (Fin d → R) :=
  if hs : s = 0 then
    Sum.inl fun i => (c i).getLeft (isLeft_of_shore ((hc i).trans hs))
  else
    Sum.inr fun i => (c i).getRight (isRight_of_shore fun h => hs ((hc i).symm.trans h))

omit [Fintype L] [Fintype R] in
theorem shore_assembleColour (s : Fin 2) (c : Fin d → L ⊕ R) (hc : ∀ i, shore (c i) = s) :
    shore (assembleColour s c hc) = s := by
  unfold assembleColour
  split_ifs with hs
  · exact hs.symm
  · have : s = 1 := by omega
    exact this.symm

omit [Fintype L] [Fintype R] in
theorem tupleColour_assembleColour (s : Fin 2) (c : Fin d → L ⊕ R) (hc : ∀ i, shore (c i) = s)
    (i : Fin d) : tupleColour i (assembleColour s c hc) = c i := by
  unfold assembleColour
  split_ifs with hs
  · exact inl_getLeft_eq _ _
  · exact inr_getRight_eq _ _

omit [Fintype L] [Fintype R] in
theorem assembleColour_tupleColour (s : Fin 2) (c : (Fin d → L) ⊕ (Fin d → R))
    (hc : shore c = s) (hc' : ∀ i, shore (tupleColour i c) = s) :
    assembleColour s (fun i => tupleColour i c) hc' = c := by
  unfold assembleColour
  cases c with
  | inl u =>
    have hs : s = 0 := hc.symm
    rw [dite_eq_left_of_eq_true (eq_true hs)]
    rfl
  | inr v =>
    have hs : ¬ s = 0 := by rw [← hc]; simp [shore]
    rw [dite_eq_right_of_eq_false (eq_false hs)]
    rfl

/-- **A colouring by tuples that respects the sides is a list of colourings that respect the
sides.** -/
def sidedTupleEquiv {W : Type} (sort : W → Fin 2) :
    {f : W → (Fin d → L) ⊕ (Fin d → R) // ∀ v, shore (f v) = sort v} ≃
      (Fin d → {f : W → L ⊕ R // ∀ v, shore (f v) = sort v}) where
  toFun f i := ⟨fun v => tupleColour i (f.val v), fun v => by
    rw [shore_tupleColour]; exact f.property v⟩
  invFun g := ⟨fun v => assembleColour (sort v) (fun i => (g i).val v) fun i => (g i).property v,
    fun v => shore_assembleColour _ _ _⟩
  left_inv f := by
    apply Subtype.ext
    funext v
    exact assembleColour_tupleColour (sort v) (f.val v) (f.property v)
      (fun i => by rw [shore_tupleColour]; exact f.property v)
  right_inv g := by
    funext i
    apply Subtype.ext
    funext v
    exact tupleColour_assembleColour (sort v) (fun i => (g i).val v) (fun i => (g i).property v) i

omit [Fintype L] [Fintype R] in
theorem blockTable_blockSyncPower (hd : 0 < d) (lam : Fin d → ℕ) (B : Matrix L R (cycField N))
    (a b : (Fin d → L) ⊕ (Fin d → R)) :
    blockTable (blockSyncPower lam B) a b =
      ∏ i, cycTwist N (lam i) (blockTable B (tupleColour i a) (tupleColour i b)) := by
  cases a <;> cases b <;>
    simp [blockTable, blockSyncPower, tupleColour, Matrix.fromBlocks, Matrix.transpose_apply,
      hd.ne']

omit [Fintype L] [Fintype R] in
open scoped Classical in
theorem prod_indicator_eq {X : Type} (u u' : Fin d → X) :
    (if u = u' then (1 : cycField N) else 0) = ∏ i, (if u i = u' i then (1 : cycField N) else 0) := by
  classical
  rw [Finset.prod_boole]
  by_cases h : u = u'
  · subst h
    simp
  · have h' : ¬ ∀ i ∈ Finset.univ, u i = u' i := fun h' =>
      h (funext fun i => h' i (Finset.mem_univ i))
    simp only [h, h', ite_false]

omit [Fintype L] [Fintype R] in
open scoped Classical in
theorem indicator_tupleColour (hd : 0 < d) (lam : Fin d → ℕ) (a b : (Fin d → L) ⊕ (Fin d → R)) :
    (if a = b then (1 : cycField N) else 0) =
      ∏ i, cycTwist N (lam i) (if tupleColour i a = tupleColour i b then 1 else 0) := by
  classical
  cases a with
  | inl u =>
    cases b with
    | inl u' =>
      simp only [tupleColour, Sum.map_inl, Sum.inl.injEq, apply_ite (cycTwist N _), map_one,
        map_zero]
      exact prod_indicator_eq u u'
    | inr v' => simp [tupleColour, hd.ne']
  | inr v =>
    cases b with
    | inl u' => simp [tupleColour, hd.ne']
    | inr v' =>
      simp only [tupleColour, Sum.map_inr, Sum.inr.injEq, apply_ite (cycTwist N _), map_one,
        map_zero]
      exact prod_indicator_eq v v'

open scoped Classical in
/-- **The value of a gadget over the synchronised power of a block** (Lemma 41.2(a), bipartite
kind): the same graph with the same sides at all vertices, its terminals coloured by tuples
`w`, has the value `∏_i σ_{λ_i}(f(w_i))`, where `f` is its value over the block and `w_i` takes the
`i`th member at every terminal. -/
theorem blockGadgetValue_syncPower (hd : 0 < d) (lam : Fin d → ℕ) (B : Matrix L R (cycField N))
    {n : ℕ} {V E : Type} [Fintype V] [Fintype E] (G : MultiGraph (Fin n ⊕ V) E)
    (sort : Fin n ⊕ V → Fin 2) (w : Fin n → (Fin d → L) ⊕ (Fin d → R)) :
    blockGadgetValue (blockSyncPower lam B) G sort w =
      ∏ i, cycTwist N (lam i) (blockGadgetValue B G sort fun t => tupleColour i (w t)) := by
  unfold blockGadgetValue
  simp only [map_sum]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (sidedTupleEquiv sort) _ _ fun f => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  congr 1
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun t _ => ?_
    convert indicator_tupleColour (N := N) hd lam (f.val (.inl t)) (w t)
    all_goals rfl
  · rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun e _ => ?_
    exact blockTable_blockSyncPower hd lam B _ _

/-- **The same graph is a gadget of the power of a block** (Lemma 41.2(a), bipartite kind): if `f`
is the value of a gadget of `B` with terminals of sides `word`, then `pw(f)` is the value of the
same graph, with the same terminals and the same sides, over the synchronised power. -/
theorem blockPower_mem_blockGadgetValues (hd : 0 < d) (lam : Fin d → ℕ)
    (B : Matrix L R (cycField N)) {n : ℕ} {word : Fin n → Fin 2}
    {f : (Fin n → L ⊕ R) → cycField N} (hf : f ∈ blockGadgetValues B word) :
    blockPower lam f ∈ blockGadgetValues (blockSyncPower lam B) word := by
  obtain ⟨V, E, _, _, G, hD, sort, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, G, hD, sort, ?_⟩
  funext w
  rw [blockGadgetValue_syncPower hd lam B G]
  rfl

end Block

section Ordinary

variable {N : ℕ} {C : Type} [Fintype C] {d : ℕ}

/-- **The power of a function of colours**: `pw(f)(x¹, …, xⁿ) = ∏_i σ_{λ_i}(f(x¹_i, …, xⁿ_i))`. -/
def powerValue (lam : Fin d → ℕ) {n : ℕ} (f : (Fin n → C) → cycField N) :
    (Fin n → Fin d → C) → cycField N :=
  fun w => ∏ i, cycTwist N (lam i) (f fun t => w t i)

/-- **The same graph is a gadget of the power** (Lemma 41.2(a), nonbipartite kind): if `f` is the
value of a gadget of `D`, then `pw(f)` is the value of the same graph, with the same terminals,
over the synchronised power. -/
theorem powerValue_mem_gadgetValues (lam : Fin d → ℕ) (D : Matrix C C (cycField N)) {n : ℕ}
    {f : (Fin n → C) → cycField N} (hf : f ∈ gadgetValues D n) :
    powerValue lam f ∈ gadgetValues (syncPower lam D) n := by
  obtain ⟨V, E, _, _, G, hD, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, G, hD, ?_⟩
  funext w
  rw [gadgetValue_syncPower lam D G]
  rfl

end Ordinary

end SymPlGH.Paper
