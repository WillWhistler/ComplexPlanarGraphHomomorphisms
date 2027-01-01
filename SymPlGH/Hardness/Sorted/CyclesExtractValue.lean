module

public import SymPlGH.Hardness.Sorted.CyclesExtractCounts

/-!
# The Holant value of an extraction code

See Lemma 27.12. Over any palette whose right rows read the
identity binary, whose ring rows read the ternary equality, whose seed
rows read a binary `S`, whose nullary rows read the domain size `d` and
whose constraint rows read tables `Tab r`, the code `extractionCode`
has Holant value

  `d^{#iso} · ∑_{ys} [ys constant around every variable] ∑_τ ∏_r Tab r (τ|r) · ∏_e (S^j)(ys e, τ e)`

(`holant_extractionCode`): the identity binaries and the rings make the
colour of every edge end at a variable the colour of the variable, and
the `j` seeds of a chain compose to the matrix power `S^j` between the
variable and the constraint end.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles.Extract

open SymPlGH.Statement SymPlGH.Bridge
open scoped BigOperators

variable (Ω : RawCode) (hleft : ∀ edge : Fin Ω.edgeCount, (sidePorts Ω.left).count edge = 1)
  (j eqL isoL seedL : ℕ) (conL : ℕ → ℕ)

/-- The colouring of the code edges from a colour per strand (`ys`, the
colour of the variable end of each edge) and a colour per chain edge. -/
def extColour {d : ℕ} (ys : Fin Ω.edgeCount → Fin d) (yc : Fin Ω.edgeCount → Fin (j + 1) → Fin d)
    (z : Fin (Ω.edgeCount * (2 * j + 4))) : Fin d :=
  match (flagEquiv Ω.edgeCount j).symm z with
  | .inl e => ys e
  | .inr (e, none) => ys (nL Ω hleft e)
  | .inr (e, some p) => yc e ⟨p.val / 2, by have := p.isLt; omega⟩

/-- The extended colouring gives the marked flag of an edge `e` the colour `ys e`, its head flag
    the colour `ys (nL e)`, and its chain flag at position `p` the colour `yc e (p / 2)`. -/
theorem extColour_flag {d : ℕ} (ys : Fin Ω.edgeCount → Fin d)
    (yc : Fin Ω.edgeCount → Fin (j + 1) → Fin d) (f : Flag Ω.edgeCount j) :
    extColour Ω hleft j ys yc (flagEdge f) = match f with
      | .inl e => ys e
      | .inr (e, none) => ys (nL Ω hleft e)
      | .inr (e, some p) => yc e ⟨p.val / 2, by have := p.isLt; omega⟩ := by
  have : (flagEquiv Ω.edgeCount j).symm (flagEdge f) = f :=
    (flagEquiv Ω.edgeCount j).symm_apply_apply f
  simp only [extColour, this]

/-- The identity relations of the right rows. -/
def RightRel {d : ℕ} (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) : Prop :=
  (∀ e, x (flagEdge (.inl e)) = x (flagEdge (.inr ((nL Ω hleft).symm e, none)))) ∧
    ∀ (e : Fin Ω.edgeCount) (t : Fin (j + 1)), x (flagEdge (.inr (e, some ⟨2 * t.val, by omega⟩))) =
      x (flagEdge (.inr (e, some ⟨2 * t.val + 1, by omega⟩)))

/-- Every extended colouring satisfies the right relation. -/
theorem rightRel_extColour {d : ℕ} (ys : Fin Ω.edgeCount → Fin d)
    (yc : Fin Ω.edgeCount → Fin (j + 1) → Fin d) : RightRel Ω hleft j (extColour Ω hleft j ys yc) := by
  constructor
  · intro e
    rw [extColour_flag, extColour_flag]
    simp
  · intro e t
    rw [extColour_flag, extColour_flag]
    exact congrArg (yc e) (Fin.ext (by simp only; omega))

/-- The reparametrization of the colourings satisfying the right rows. -/
def rightRelEquiv (d : ℕ) :
    {x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d // RightRel Ω hleft j x} ≃
      (Fin Ω.edgeCount → Fin d) × (Fin Ω.edgeCount → Fin (j + 1) → Fin d) where
  toFun x := (fun e => x.1 (flagEdge (.inl e)),
    fun e t => x.1 (flagEdge (.inr (e, some ⟨2 * t.val, by omega⟩))))
  invFun y := ⟨extColour Ω hleft j y.1 y.2, rightRel_extColour Ω hleft j y.1 y.2⟩
  left_inv := by
    rintro ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := hx
    apply Subtype.ext
    funext z
    obtain ⟨f, rfl⟩ := flagEdge_surjective Ω j z
    show extColour Ω hleft j _ _ (flagEdge f) = x (flagEdge f)
    rw [extColour_flag]
    rcases f with e | ⟨e, _ | p⟩
    · rfl
    · simp only
      rw [hx1 (nL Ω hleft e), Equiv.symm_apply_apply]
    · simp only
      have hp := p.isLt
      rcases Nat.mod_two_eq_zero_or_one p.val with h | h
      · have hp2 : (⟨2 * (p.val / 2), by omega⟩ : Fin (2 * j + 2)) = p := Fin.ext (by simp only; omega)
        change x (flagEdge (.inr (e, some ⟨2 * (p.val / 2), by omega⟩))) = _
        rw [hp2]
      · rw [hx2 e ⟨p.val / 2, by omega⟩]
        have hp2 : (⟨2 * (p.val / 2) + 1, by omega⟩ : Fin (2 * j + 2)) = p :=
          Fin.ext (by simp only; omega)
        change x (flagEdge (.inr (e, some ⟨2 * (p.val / 2) + 1, by omega⟩))) = _
        rw [hp2]
  right_inv := by
    rintro ⟨ys, yc⟩
    simp only [Prod.mk.injEq]
    constructor
    · funext e; rw [extColour_flag]
    · funext e t; rw [extColour_flag]; exact congrArg (yc e) (Fin.ext (by simp))

/-! ### Paths and matrix powers -/

/-- The entries of a matrix power are sums over paths. -/
theorem matrix_pow_apply_paths {K : Type} [CommSemiring K] {d : ℕ} (S : Matrix (Fin d) (Fin d) K) :
    ∀ (j : ℕ) (a b : Fin d), (S ^ j) a b = ∑ w : Fin (j + 1) → Fin d,
      if w 0 = a ∧ w (Fin.last j) = b then ∏ t : Fin j, S (w t.castSucc) (w t.succ) else 0
  | 0, a, b => by
    rw [pow_zero, Matrix.one_apply]
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ (fun c => if c = a ∧ c = b then 1 else 0)
      (fun w => by simp [Fin.last, Equiv.funUnique])]
    by_cases h : a = b
    · subst h; simp
    · simp only [h, ite_false]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      split_ifs with hc
      · exact absurd (hc.1.symm.trans hc.2) h
      · rfl
  | j + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    have lhs : (∑ c, (S ^ j) a c * S c b) = ∑ w : Fin (j + 1) → Fin d,
        if w 0 = a then (∏ t : Fin j, S (w t.castSucc) (w t.succ)) * S (w (Fin.last j)) b else 0 := by
      simp_rw [matrix_pow_apply_paths S j a, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h0 : w 0 = a
      · simp only [h0, true_and, ite_true, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp
      · simp [h0]
    rw [lhs, ← (Fin.snocEquiv (fun _ : Fin (j + 2) => Fin d)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h0 : (Fin.snoc w b : Fin (j + 2) → Fin d) 0 = w 0 :=
      Fin.snoc_castSucc (α := fun _ : Fin (j + 2) => Fin d) (p := w) (x := b) 0
    rw [Finset.sum_eq_single b]
    · simp only [Fin.snocEquiv_apply, Fin.snoc_last, and_true]
      rw [h0, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      have hcs : ∀ t : Fin j, (Fin.snoc w b : Fin (j + 2) → Fin d) t.castSucc.succ = w t.succ := by
        intro t
        rw [Fin.succ_castSucc]
        exact Fin.snoc_castSucc (α := fun _ : Fin (j + 2) => Fin d) (p := w) (x := b) t.succ
      simp only [hcs]
    · intro b' _ hb'
      simp [Fin.snocEquiv_apply, Fin.snoc_last, hb']
    · simp

/-! ### The value -/

open scoped Classical

/-- A product over the list of a tuple is the product over its indices. -/
theorem prod_map_ofFn {α β : Type} [CommMonoid β] {m : ℕ} (g : Fin m → α) (f : α → β) :
    ((List.ofFn g).map f).prod = ∏ i, f (g i) := by
  rw [List.map_ofFn, List.prod_ofFn]
  rfl

/-- The product over a flat map is the product over the outer list of the inner products. -/
theorem prod_map_flatMap {α γ β : Type} [CommMonoid β] (l : List γ) (g : γ → List α)
    (f : α → β) : ((l.flatMap g).map f).prod = (l.map fun i => ((g i).map f).prod).prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]

/-- A product over a flat map over `Fin m` is the product of the inner products. -/
theorem prod_map_flatMap_finRange {α β : Type} [CommMonoid β] {m : ℕ} (g : Fin m → List α)
    (f : α → β) : (((List.finRange m).flatMap g).map f).prod = ∏ i, ((g i).map f).prod := by
  rw [prod_map_flatMap, Fin.prod_univ_def]

variable {K : Type} [CommSemiring K] {d : ℕ} (pal : Palette K d)

/-- If right rows read the identity, their product is the indicator of the right relation. -/
theorem rightProd_eq (hid : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.right x (⟨0, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b then 1 else 0)
    (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) :
    ((extractionCode Ω hleft j eqL isoL seedL conL).right.map (rowValue pal.right x)).prod =
      if RightRel Ω hleft j x then 1 else 0 := by
  change ((strandRows Ω hleft j ++ chainRows Ω j).map (rowValue pal.right x)).prod = _
  have hstrand : ∀ e : Fin Ω.edgeCount, (⟨0, [flagEdge (.inl e),
      flagEdge (.inr ((nL Ω hleft).symm e, none))]⟩ : Row _) ∈ strandRows Ω hleft j ++ chainRows Ω j :=
    fun e => List.mem_append_left _ (List.mem_ofFn.mpr ⟨e, rfl⟩)
  have hchain : ∀ (e : Fin Ω.edgeCount) (t : Fin (j + 1)), chainRow Ω j e t ∈
      strandRows Ω hleft j ++ chainRows Ω j :=
    fun e t => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, List.mem_ofFn.mpr ⟨t, rfl⟩⟩)
  split_ifs with hR
  · apply List.prod_eq_one
    intro v hv
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hv
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨e, rfl⟩ := List.mem_ofFn.mp hrow
      rw [hid]
      simp [hR.1 e]
    · obtain ⟨e, -, he⟩ := List.mem_flatMap.mp hrow
      obtain ⟨t, rfl⟩ := List.mem_ofFn.mp he
      rw [chainRow, hid]
      simp [hR.2 e t]
  · apply List.prod_eq_zero
    simp only [RightRel, not_and_or, not_forall] at hR
    rcases hR with ⟨e, he⟩ | ⟨e, t, ht⟩
    · refine List.mem_map.mpr ⟨_, hstrand e, ?_⟩
      rw [hid]
      simp [he]
    · refine List.mem_map.mpr ⟨_, hchain e t, ?_⟩
      rw [chainRow, hid]
      simp [ht]

/-- If isolated rows read `d`, their product is `d` to the number of isolated rows. -/
theorem isoRows_prod (hiso : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d),
      rowValue pal.left x (⟨isoL, []⟩ : Row (Ω.edgeCount * (2 * j + 4))) = (d : K))
    (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) :
    ((isoRows Ω j isoL).map (rowValue pal.left x)).prod =
      (d : K) ^ (Ω.left.filter fun r => r.ports.isEmpty).length := by
  rw [isoRows, List.map_map]
  simp only [Function.comp_def, hiso]
  rw [List.map_const', List.prod_replicate]

/-- With the ring, seed, isolated and constraint readings, the left product of an extended
    colouring is the product over edges of the indicator that `yc e 0`, `ys (nL e)` and `ys e`
    agree, times the constraint tables at the last chain colours, times the seed entries between
    consecutive chain colours, times `d` to the number of empty variable rows. -/
theorem leftProd_ext (S : Matrix (Fin d) (Fin d) K)
    (Tab : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → K)
    (hring : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b c),
      rowValue pal.left x (⟨eqL, [a, b, c]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b ∧ x b = x c then 1 else 0)
    (hseed : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.left x (⟨seedL, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) = S (x a) (x b))
    (hiso : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d),
      rowValue pal.left x (⟨isoL, []⟩ : Row (Ω.edgeCount * (2 * j + 4))) = (d : K))
    (hcon : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d), ∀ r ∈ Ω.right,
      rowValue pal.left x (⟨conL r.label, r.ports.map fun e => flagEdge (.inr (e, some (qPos j)))⟩ :
        Row (Ω.edgeCount * (2 * j + 4))) =
        Tab r (fun p => x (flagEdge (.inr (r.ports.get p, some (qPos j))))))
    (ys : Fin Ω.edgeCount → Fin d) (yc : Fin Ω.edgeCount → Fin (j + 1) → Fin d) :
    ((extractionCode Ω hleft j eqL isoL seedL conL).left.map
      (rowValue pal.left (extColour Ω hleft j ys yc))).prod =
      (∏ e, if yc e 0 = ys (nL Ω hleft e) ∧ ys (nL Ω hleft e) = ys e then (1 : K) else 0) *
        (Ω.right.map fun r => Tab r (fun p => yc (r.ports.get p) (Fin.last j))).prod *
        (∏ e, ∏ t : Fin j, S (yc e t.castSucc) (yc e t.succ)) *
        (d : K) ^ (Ω.left.filter fun r => r.ports.isEmpty).length := by
  change ((ringRows Ω j eqL ++ conRows Ω j conL ++ seedRows Ω j seedL ++ isoRows Ω j isoL).map
    (rowValue pal.left (extColour Ω hleft j ys yc))).prod = _
  rw [List.map_append, List.map_append, List.map_append, List.prod_append, List.prod_append,
    List.prod_append, isoRows_prod Ω j isoL pal hiso]
  congr 2
  · congr 1
    · rw [ringRows, prod_map_ofFn]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [hring, extColour_flag, extColour_flag, extColour_flag]
      have h0 : (⟨(iPos j).val / 2, by have := (iPos j).isLt; omega⟩ : Fin (j + 1)) = 0 :=
        Fin.ext (by simp [iPos])
      simp only [h0]
    · rw [conRows, List.map_map]
      congr 1
      refine List.map_congr_left fun r hr => ?_
      simp only [Function.comp_apply]
      rw [hcon _ r hr]
      congr 1
      funext p
      rw [extColour_flag]
      exact congrArg _ (Fin.ext (by simp [qPos]; omega))
  · rw [seedRows, prod_map_flatMap_finRange]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [prod_map_ofFn]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [seedRow, hseed, extColour_flag, extColour_flag]
    congr 1
    · exact congrArg _ (Fin.ext (by simp; omega))
    · exact congrArg _ (Fin.ext (by simp))

/-- **The Holant value of an extraction code.** -/
theorem holant_extractionCode (S : Matrix (Fin d) (Fin d) K)
    (Tab : (r : Row Ω.edgeCount) → (Fin r.ports.length → Fin d) → K)
    (hid : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.right x (⟨0, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b then 1 else 0)
    (hring : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b c),
      rowValue pal.left x (⟨eqL, [a, b, c]⟩ : Row (Ω.edgeCount * (2 * j + 4))) =
        if x a = x b ∧ x b = x c then 1 else 0)
    (hseed : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d) (a b),
      rowValue pal.left x (⟨seedL, [a, b]⟩ : Row (Ω.edgeCount * (2 * j + 4))) = S (x a) (x b))
    (hiso : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d),
      rowValue pal.left x (⟨isoL, []⟩ : Row (Ω.edgeCount * (2 * j + 4))) = (d : K))
    (hcon : ∀ (x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d), ∀ r ∈ Ω.right,
      rowValue pal.left x (⟨conL r.label, r.ports.map fun e => flagEdge (.inr (e, some (qPos j)))⟩ :
        Row (Ω.edgeCount * (2 * j + 4))) =
        Tab r (fun p => x (flagEdge (.inr (r.ports.get p, some (qPos j)))))) :
    holant pal (extractionCode Ω hleft j eqL isoL seedL conL) =
      (d : K) ^ (Ω.left.filter fun r => r.ports.isEmpty).length *
        ∑ ys : Fin Ω.edgeCount → Fin d, if ∀ e, ys (nL Ω hleft e) = ys e then
          ∑ τ : Fin Ω.edgeCount → Fin d,
            (Ω.right.map fun r => Tab r (fun p => τ (r.ports.get p))).prod *
              ∏ e, (S ^ j) (ys e) (τ e)
          else 0 := by
  classical
  show (∑ x : Fin (Ω.edgeCount * (2 * j + 4)) → Fin d,
    ((extractionCode Ω hleft j eqL isoL seedL conL).left.map (rowValue pal.left x)).prod *
    ((extractionCode Ω hleft j eqL isoL seedL conL).right.map (rowValue pal.right x)).prod) = _
  simp_rw [rightProd_eq Ω hleft j eqL isoL seedL conL pal hid, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := RightRel Ω hleft j)
    (Finset.univ.filter (RightRel Ω hleft j)) (fun x => by simp)]
  rw [Fintype.sum_equiv (rightRelEquiv Ω hleft j d) _
    (fun y => ((extractionCode Ω hleft j eqL isoL seedL conL).left.map
      (rowValue pal.left (extColour Ω hleft j y.1 y.2))).prod) (fun z => by
        conv_lhs => rw [← (rightRelEquiv Ω hleft j d).symm_apply_apply z]
        rfl)]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ys _ => ?_
  simp_rw [leftProd_ext Ω hleft j eqL isoL seedL conL pal S Tab hring hseed hiso hcon]
  by_cases hU : ∀ e, ys (nL Ω hleft e) = ys e
  · simp only [hU, implies_true, ↓reduceIte, and_true]
    rw [← Finset.sum_mul, mul_comm]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    simp_rw [matrix_pow_apply_paths S j]
    simp_rw [Fintype.prod_sum (fun e (w : Fin (j + 1) → Fin d) =>
      if w 0 = ys e ∧ w (Fin.last j) = _ then ∏ t : Fin j, S (w t.castSucc) (w t.succ) else 0)]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun e => x e (Fin.last j))]
    · simp only [and_true]
      have hsplit : ∀ e, (if x e 0 = ys e then ∏ t : Fin j, S (x e t.castSucc) (x e t.succ) else 0) =
          (if x e 0 = ys e then (1 : K) else 0) * ∏ t : Fin j, S (x e t.castSucc) (x e t.succ) := by
        intro e; split_ifs <;> simp
      simp only [hsplit, Finset.prod_mul_distrib]
      ring
    · intro τ _ hτ
      obtain ⟨e, he⟩ : ∃ e, τ e ≠ x e (Fin.last j) := by
        by_contra h
        push Not at h
        exact hτ (funext h)
      rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [Ne.symm he]), mul_zero]
    · simp
  · simp only [hU, ↓reduceIte, mul_zero]
    push Not at hU
    obtain ⟨e, he⟩ := hU
    refine Finset.sum_eq_zero fun yc _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by simp [he])]
    simp

end SymPlGH.Hardness.Sorted.Cycles.Extract
