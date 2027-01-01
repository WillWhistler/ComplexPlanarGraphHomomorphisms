module

public import SymPlGH.Paper.Section14RecordPlusRunsEntranceStrands
public import SymPlGH.Paper.Section14RecordPlusEntryFlowLetterChains

/-!
# The letters of the readers of a compressed expression (Section 14.10, Lemma 14.47)

The target letter `(o, 1)` of a reader at the leaf `o` carries the variable `varIndex c o` of its leaf, and the letter
`j` of the target of a selection at the leaf `o` the variable `varIndex c o + j` (`mem_varLetters_read`,
`mem_varLetters_select`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

section Readers

variable {n : ℕ} {S : CouponSignature n}

/-- The number of variables of the leaves of `c` (first leaf `o₀`) before the leaf `o`. -/
def varsBefore (c : CExpr S) (o₀ o : ℕ) : ℕ :=
  (((leavesFrom c o₀).filter fun e => e.1 < o).map fun e => (CExpr.varKinds e.2).length).sum

theorem sum_leaves_varKinds : ∀ (c : CExpr S) (o₀ : ℕ),
    ((leavesFrom c o₀).map fun e => (CExpr.varKinds e.2).length).sum = nVars c
  | .comp f g, o₀ => by
      simp only [leavesFrom, List.map_append, List.sum_append, sum_leaves_varKinds f, sum_leaves_varKinds g,
        nVars, CExpr.varKinds, List.length_append]
  | .tensor f g, o₀ => by
      simp only [leavesFrom, List.map_append, List.sum_append, sum_leaves_varKinds f, sum_leaves_varKinds g,
        nVars, CExpr.varKinds, List.length_append]
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => by
      simp [leavesFrom, nVars]

theorem varsBefore_comp_left {f g : CExpr S} {o₀ o : ℕ} (ho : o < o₀ + leafCount f) (tensor : Bool) :
    varsBefore (if tensor then CExpr.tensor f g else CExpr.comp f g) o₀ o = varsBefore f o₀ o := by
  have hg : (leavesFrom g (o₀ + leafCount f)).filter (fun e => e.1 < o) = [] := by
    rw [List.filter_eq_nil_iff]
    intro e he
    have := (leavesFrom_range g _ e he).1
    simp only [decide_eq_true_eq]; omega
  cases tensor <;> simp only [varsBefore, leavesFrom, List.filter_append, hg, List.append_nil, Bool.false_eq_true,
    ↓reduceIte]

theorem varsBefore_comp_right {f g : CExpr S} {o₀ o : ℕ} (ho : o₀ + leafCount f ≤ o) (tensor : Bool) :
    varsBefore (if tensor then CExpr.tensor f g else CExpr.comp f g) o₀ o =
      nVars f + varsBefore g (o₀ + leafCount f) o := by
  have hf : (leavesFrom f o₀).filter (fun e => e.1 < o) = leavesFrom f o₀ := by
    rw [List.filter_eq_self]
    intro e he
    have := (leavesFrom_range f _ e he).2
    simp only [decide_eq_true_eq]; omega
  cases tensor <;> simp only [varsBefore, leavesFrom, List.filter_append, hf, List.map_append, List.sum_append,
    sum_leaves_varKinds, Bool.false_eq_true, ↓reduceIte]

/-- **The letters of the readers of a leaf, in the whole expression**: shifted by the variables of the earlier
leaves. -/
theorem mem_varLetters_of_leaf : ∀ (c : CExpr S) (vb o₀ : ℕ) {o : ℕ} {d : CExpr S}, (o, d) ∈ leavesFrom c o₀ →
    ∀ z ∈ varLetters d 0 o, (z.1, vb + varsBefore c o₀ o + z.2) ∈ varLetters c vb o₀
  | .comp f g, vb, o₀, o, d, h, z, hz => by
      simp only [leavesFrom, List.mem_append] at h
      simp only [varLetters, List.mem_append]
      rcases h with h | h
      · have hr := (leavesFrom_range f _ _ h).2
        have := varsBefore_comp_left (g := g) hr false
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this]
        exact Or.inl (mem_varLetters_of_leaf f vb o₀ h z hz)
      · have hr := (leavesFrom_range g _ _ h).1
        have := varsBefore_comp_right (g := g) hr false
        simp only [Bool.false_eq_true, ↓reduceIte] at this
        rw [this]
        have := mem_varLetters_of_leaf g (vb + nVars f) _ h z hz
        right; convert this using 2; omega
  | .tensor f g, vb, o₀, o, d, h, z, hz => by
      simp only [leavesFrom, List.mem_append] at h
      simp only [varLetters, List.mem_append]
      rcases h with h | h
      · have hr := (leavesFrom_range f _ _ h).2
        have := varsBefore_comp_left (g := g) hr true
        simp only [↓reduceIte] at this
        rw [this]
        exact Or.inl (mem_varLetters_of_leaf f vb o₀ h z hz)
      · have hr := (leavesFrom_range g _ _ h).1
        have := varsBefore_comp_right (g := g) hr true
        simp only [↓reduceIte] at this
        rw [this]
        have := mem_varLetters_of_leaf g (vb + nVars f) _ h z hz
        right; convert this using 2; omega
  | .read a, vb, o₀, o, d, h, z, hz => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [varLetters, List.mem_singleton] at hz ⊢
      subst hz
      simp [varsBefore, leavesFrom]
  | .select ls, vb, o₀, o, d, h, z, hz => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [varLetters, List.mem_map, List.mem_range] at hz ⊢
      obtain ⟨j, hj, rfl⟩ := hz
      exact ⟨j, hj, by simp [varsBefore, leavesFrom]⟩
  | .occ _, _, _, _, _, h, z, hz | .table _ _ _, _, _, _, _, h, z, hz | .identity _, _, _, _, _, h, z, hz
  | .cup _, _, _, _, _, h, z, hz | .cap _, _, _, _, _, h, z, hz => by
      simp only [leavesFrom, List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [varLetters] at hz

theorem varIndex_eq_varsBefore (c : CExpr S) (o : ℕ) : varIndex c o = varsBefore c 0 o := rfl

/-- **The target letter of a reader carries the variable of its leaf.** -/
theorem mem_varLetters_read {c : CExpr S} {o : ℕ} {a : Fin n} (h : (o, CExpr.read a) ∈ leavesFrom c 0) :
    ((o, 1), varIndex c o) ∈ varLetters c 0 0 := by
  have := mem_varLetters_of_leaf c 0 0 h ((o, 1), 0) (by simp [varLetters])
  simpa [varIndex_eq_varsBefore] using this

/-- **The letter `j` of the target of a selection carries the variable `j` of its leaf.** -/
theorem mem_varLetters_select {c : CExpr S} {o : ℕ} {ls : List (Fin n)} (h : (o, CExpr.select ls) ∈ leavesFrom c 0)
    {j : ℕ} (hj : j < ls.length) : ((o, ls.length + j), varIndex c o + j) ∈ varLetters c 0 0 := by
  have := mem_varLetters_of_leaf c 0 0 h ((o, ls.length + j), j) (by simp only [varLetters, List.mem_map, List.mem_range]; exact ⟨j, hj, by simp⟩)
  simpa [varIndex_eq_varsBefore] using this

end Readers

end SymPlGH.Paper.Section14Record
