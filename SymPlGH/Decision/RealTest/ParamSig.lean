module

public import SymPlGH.Decision.RealTest.ParamPoly

/-!
# Parametric signatures of trace forms

Section 45: in the power basis of `ℝ[x]/Q` the symmetric bilinear form `(u, v) ↦ Tr(M_{buv})` has signature
`∑_{Q(r)=0, r ∈ ℝ} sign b(r)`; it is diagonalized by real congruence, using a nonzero diagonal pivot or, if
necessary, the sum of two basis vectors at a nonzero off-diagonal entry.

* `findB`: the first entry of a list passing a branching test.
* `diagB`: congruence diagonalization of a symmetric matrix of fractions,
  branching on the vanishing of pivots and on their signs.  At `y` the
  selected branch returns `σ` with a congruence certificate `CongrCert`
  (of `RealTest/Diagonalize`) for the matrix of values
  (`sim_diagB`).
* `hermiteF`: the trace form matrix, by division with remainder by the monic
  square-free part (no branching).
* `sigmaB`: the signature of the trace form of `∏ Fᵢ^{eᵢ}`, which is the sum of
  the signs of that product over the real roots (`sim_sigmaB`, via
  `hermite_signSum`).
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open Polynomial Frac

/-! ### Matrices of fractions -/

/-- Entry `(a, b)`, zero outside. -/
def lgetF (M : List (List Frac)) (a b : ℕ) : Frac := (M.getD a []).getD b zero

/-- Tabulate an `m × m` matrix. -/
def tabF (m : ℕ) (f : ℕ → ℕ → Frac) : List (List Frac) :=
  (List.range m).map fun a => (List.range m).map fun b => f a b

/-- The matrix of values. -/
def shM {R : Type*} [Field R] (y : ℕ → R) (M : List (List Frac)) : List (List R) :=
  M.map (sh y)

/-- All entries good. -/
def MGood {R : Type*} [Field R] (y : ℕ → R) (M : List (List Frac)) : Prop :=
  ∀ row ∈ M, LGood y row

section Matrices

variable {R : Type*} [Field R] {y : ℕ → R}

/-- The value matrix of a fraction matrix has the values of the entries. -/
theorem lget_shM (M : List (List Frac)) (a b : ℕ) :
    lget (shM y M) a b = ev y (lgetF M a b) := by
  simp only [lget, shM, lgetF, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases M[a]? with
  | none => simp
  | some row => simpa [List.getD_eq_getElem?_getD] using getD_sh (y := y) row b

/-- Every entry of a well-defined matrix of fractions is well defined. -/
theorem MGood.get {M : List (List Frac)} (h : MGood y M) (a b : ℕ) : Good y (lgetF M a b) := by
  unfold lgetF
  by_cases ha : a < M.length
  · have e : M.getD a [] = M[a] := List.getD_eq_getElem _ _ ha
    rw [e]
    exact LGood.getD (h _ (List.getElem_mem ha)) b
  · have e : M.getD a [] = [] := List.getD_eq_default _ _ (by omega)
    rw [e]
    simp [good_zero]

/-- The table of a function has the function values as entries. -/
theorem lgetF_tabF {m : ℕ} {f : ℕ → ℕ → Frac} {a b : ℕ} (ha : a < m) (hb : b < m) :
    lgetF (tabF m f) a b = f a b := by
  simp [lgetF, tabF, List.getD_eq_getElem?_getD, ha, hb]

/-- The table of size `m` has `m` rows. -/
@[simp] theorem length_tabF (m : ℕ) (f : ℕ → ℕ → Frac) : (tabF m f).length = m := by
  simp [tabF]

/-- The table of defined fractions is defined. -/
theorem mgood_tabF {m : ℕ} {f : ℕ → ℕ → Frac} (h : ∀ a b, a < m → b < m → Good y (f a b)) :
    MGood y (tabF m f) := by
  intro row hrow c hc
  simp only [tabF, List.mem_map, List.mem_range] at hrow
  obtain ⟨a, ha, rfl⟩ := hrow
  simp only [List.mem_map, List.mem_range] at hc
  obtain ⟨b, hb, rfl⟩ := hc
  exact h a b ha hb

end Matrices

/-- The transposition of `0` and `k`. -/
def swapIdx (k a : ℕ) : ℕ := if a = 0 then k else if a = k then 0 else a

/-- The swap index is the transposition of `0` and `k`. -/
theorem swapIdx_eq (k a : ℕ) : swapIdx k a = Equiv.swap 0 k a := by
  simp only [swapIdx, Equiv.swap_apply_def]

/-- The swap index stays below `m`. -/
theorem swapIdx_lt {k a m : ℕ} (hk : k < m) (ha : a < m) : swapIdx k a < m := by
  unfold swapIdx; split_ifs <;> omega

/-- Congruence by the transposition of the basis vectors `0` and `k`. -/
def swapF (k : ℕ) (M : List (List Frac)) : List (List Frac) :=
  tabF M.length fun a b => lgetF M (swapIdx k a) (swapIdx k b)

/-- `if c then a else 0`. -/
def iteZ (c : Bool) (a : Frac) : Frac := if c then a else zero

/-- Congruence replacing `e_i` by `e_i + e_j`. -/
def addMF (i j : ℕ) (M : List (List Frac)) : List (List Frac) :=
  tabF M.length fun a b =>
    add (add (add (lgetF M a b) (iteZ (a == i) (lgetF M j b))) (iteZ (b == i) (lgetF M a j)))
      (iteZ (a == i && b == i) (lgetF M j j))

/-- Schur complement of the pivot `(0, 0)`. -/
def schurF (H : List (List Frac)) : List (List Frac) :=
  tabF (H.length - 1) fun a b =>
    sub (lgetF H (a + 1) (b + 1))
      (mul (mul (lgetF H (a + 1) 0) (lgetF H 0 (b + 1))) (inv (lgetF H 0 0)))

/-- The first entry of `l` passing a branching test. -/
def findB {α : Type} (l : List α) (test : α → Br Bool) : Br (Option α) :=
  l.foldr (fun a acc => Br.bind (test a) fun t => if t then Br.pure (some a) else acc)
    (Br.pure none)

/-- Searching a list by branching tests finds a member satisfying the property, or shows that none
    does. -/
theorem sim_findB {α : Type} {y : ℕ → ℝ} (l : List α) (test : α → Br Bool) (P : α → Prop)
    [DecidablePred P] (h : ∀ a ∈ l, Br.Sim y (test a) fun t => t = decide (P a)) :
    Br.Sim y (findB l test) fun o =>
      (∀ a, o = some a → a ∈ l ∧ P a) ∧ (o = none → ∀ a ∈ l, ¬ P a) := by
  induction l with
  | nil => exact Br.sim_pure ⟨by simp, by simp⟩
  | cons a l ih =>
    have ih' := ih fun b hb => h b (by simp [hb])
    show Br.Sim y (Br.bind (test a) fun t => if t then Br.pure (some a) else findB l test) _
    refine Br.sim_bind (h a (by simp)) fun t ht => ?_
    subst ht
    by_cases hPa : P a
    · simp only [hPa, decide_true, ↓reduceIte]
      exact Br.sim_pure ⟨by simp [hPa], by simp⟩
    · simp only [hPa, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine Br.sim_mono ih' fun o ho => ⟨fun b hb => ?_, fun hn b hb => ?_⟩
      · exact ⟨List.mem_cons_of_mem _ (ho.1 b hb).1, (ho.1 b hb).2⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact hPa
        · exact ho.2 hn b hb

/-- A pivot step after a congruence `H` has been chosen. -/
def pivotStep (H : List (List Frac)) (acc : ℤ) : Br (List (List Frac) × ℤ × Bool) :=
  Br.bind (signB (lgetF H 0 0)) fun s => Br.pure (schurF H, acc + s, false)

/-- One step of the diagonalization: the state is `(M, acc, done)`. -/
def diagStep (st : List (List Frac) × ℤ × Bool) : Br (List (List Frac) × ℤ × Bool) :=
  if st.2.2 then Br.pure st else
  if st.1.length = 0 then Br.pure (st.1, st.2.1, true) else
  Br.bind (findB (List.range st.1.length)
      (fun k => Br.map (!·) (isZeroB (lgetF st.1 k k)))) fun ko =>
    match ko with
    | some k => pivotStep (swapF k st.1) st.2.1
    | none =>
      Br.bind (findB (pairsBelow st.1.length)
          (fun p => Br.map (!·) (isZeroB (lgetF st.1 p.1 p.2)))) fun po =>
        match po with
        | some p => pivotStep (swapF p.1 (addMF p.1 p.2 st.1)) st.2.1
        | none => Br.pure (st.1, st.2.1, true)

/-- The sign sum of a congruence diagonalization. -/
def diagB (M : List (List Frac)) : Br ℤ :=
  Br.map (fun st => st.2.1) (Br.iter M.length (fun _ => diagStep) (M, 0, false))

section Diag

variable {y : ℕ → ℝ}

/-- The matrix of values as a function. -/
noncomputable def gOf (y : ℕ → ℝ) (M : List (List Frac)) : ℕ → ℕ → ℝ := lget (shM y M)

/-- Invariant of the diagonalization. -/
def DiagInv (y : ℕ → ℝ) (n : ℕ) (G0 : ℕ → ℕ → ℝ) (i : ℕ)
    (st : List (List Frac) × ℤ × Bool) : Prop :=
  MGood y st.1 ∧
    (∀ a b, a < st.1.length → b < st.1.length → gOf y st.1 a b = gOf y st.1 b a) ∧
    (st.2.2 = true → ∀ a b, a < st.1.length → b < st.1.length → gOf y st.1 a b = 0) ∧
    (∀ σ, CongrCert (entryMatrix st.1.length (gOf y st.1)) σ →
      CongrCert (entryMatrix n G0) (st.2.1 + σ)) ∧
    (st.2.2 = true ∨ st.1.length + i ≤ n)

/-- The zero matrix has the zero congruence certificate. -/
theorem congrCert_zero {m : ℕ} {g : ℕ → ℕ → ℝ} (h : ∀ a b, a < m → b < m → g a b = 0) :
    CongrCert (entryMatrix m g) 0 := by
  refine ⟨1, fun _ => 0, by simp, ?_, by simp [signSum]⟩
  ext a b
  simp [entryMatrix, h a b a.2 b.2]

/-- The pivot step is correct for a congruence `H` of `M` with nonzero pivot. -/
theorem sim_pivotStep {n : ℕ} {G0 : ℕ → ℕ → ℝ} {i : ℕ} {M H : List (List Frac)} {acc : ℤ}
    (hinv : DiagInv y n G0 i (M, acc, false)) (hm : M.length ≠ 0)
    (hH : MGood y H) (hHlen : H.length = M.length)
    (hHsym : ∀ a b, a < M.length → b < M.length → gOf y H a b = gOf y H b a)
    (hp : gOf y H 0 0 ≠ 0)
    (hcong : ∀ σ, CongrCert (entryMatrix M.length (gOf y H)) σ →
      CongrCert (entryMatrix M.length (gOf y M)) σ) :
    Br.Sim y (pivotStep H acc) (DiagInv y n G0 (i + 1)) := by
  obtain ⟨-, -, -, hcc, hlen⟩ := hinv
  simp only at hcc hlen
  obtain ⟨m, hm'⟩ : ∃ m, M.length = m + 1 := ⟨M.length - 1, by omega⟩
  have hlen' : M.length + i ≤ n := hlen.resolve_left (by simp)
  have hpg : Good y (lgetF H 0 0) := hH.get 0 0
  refine Br.sim_bind (sim_signB hpg) fun s hs => Br.sim_pure ?_
  have hsl : (schurF H).length = m := by simp [schurF, hHlen, hm']
  have hent : ∀ a b, a < m → b < m →
      gOf y (schurF H) a b = schurEntries (gOf y H) a b := by
    intro a b ha hb
    simp only [gOf, lget_shM]
    rw [schurF, lgetF_tabF (by omega) (by omega)]
    have hinvg : Good y (inv (lgetF H 0 0)) := Good.inv (by rw [← lget_shM]; exact hp)
    rw [ev_sub (hH.get _ _) (((hH.get _ _).mul (hH.get _ _)).mul hinvg), ev_mul, ev_mul,
      ev_inv]
    simp only [schurEntries, ← lget_shM]
    rw [div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only
    refine mgood_tabF fun a b _ _ => ?_
    have hinvg : Good y (inv (lgetF H 0 0)) := Good.inv (by rw [← lget_shM]; exact hp)
    exact (hH.get _ _).sub (((hH.get _ _).mul (hH.get _ _)).mul hinvg)
  · simp only [hsl]
    intro a b ha hb
    rw [hent a b ha hb, hent b a hb ha]
    simp only [schurEntries]
    rw [hHsym (a + 1) (b + 1) (by omega) (by omega), hHsym (a + 1) 0 (by omega) (by omega),
      hHsym 0 (b + 1) (by omega) (by omega)]
    ring
  · simp
  · simp only
    intro σ hσ
    rw [hsl] at hσ
    have h1 : CongrCert (entryMatrix m (schurEntries (gOf y H))) σ := by
      rwa [entryMatrix_congr (g := gOf y (schurF H)) (g' := schurEntries (gOf y H))
        (fun a b ha hb => hent a b ha hb)] at hσ
    have hsym' : ∀ a b, a < m + 1 → b < m + 1 → gOf y H a b = gOf y H b a := by
      intro a b ha hb; exact hHsym a b (by omega) (by omega)
    have h2 := schur_cert (gOf y H) hsym' hp h1
    rw [← hm'] at h2
    have h3 := hcc _ (hcong _ h2)
    rw [hs]
    have : sgn (ev y (lgetF H 0 0)) = ((SignType.sign (gOf y H 0 0) : SignType) : ℤ) := by
      simp [sgn, gOf, lget_shM]
    rw [this, ← add_assoc] at *
    exact h3
  · right; simp only [hsl]; omega

/-- One diagonalization step keeps the diagonalization invariant. -/
theorem sim_diagStep {n : ℕ} {G0 : ℕ → ℕ → ℝ} {i : ℕ} {st : List (List Frac) × ℤ × Bool}
    (h : DiagInv y n G0 i st) : Br.Sim y (diagStep st) (DiagInv y n G0 (i + 1)) := by
  obtain ⟨M, acc, d⟩ := st
  unfold diagStep
  by_cases hd : d = true
  · subst hd
    simp only [↓reduceIte]
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    exact Br.sim_pure ⟨h1, h2, h3, h4, Or.inl rfl⟩
  have hd' : d = false := by simpa using hd
  subst hd'
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hg, hsym, -, hcc, hlen⟩ := h
  simp only at hg hsym hcc hlen
  by_cases hm : M.length = 0
  · simp only [hm, ↓reduceIte]
    exact Br.sim_pure ⟨hg, hsym, fun _ a b ha => by simp [hm] at ha, hcc, Or.inl rfl⟩
  simp only [hm, ↓reduceIte]
  have hinv : DiagInv y n G0 i (M, acc, false) := ⟨hg, hsym, by simp, hcc, hlen⟩
  have hdiagtest : ∀ k ∈ List.range M.length, Br.Sim y
      (Br.map (!·) (isZeroB (lgetF M k k))) fun t => t = decide (gOf y M k k ≠ 0) := by
    intro k _
    refine Br.sim_map (Br.sim_mono (sim_isZeroB (hg.get k k)) fun z hz => ?_)
    simp [hz, gOf, lget_shM]
  refine Br.sim_bind (sim_findB _ _ _ hdiagtest) fun ko hko => ?_
  rcases ko with _ | k
  · -- no nonzero diagonal entry
    have hdiag : ∀ k, k < M.length → gOf y M k k = 0 := by
      intro k hk; simpa using hko.2 rfl k (List.mem_range.2 hk)
    have hofftest : ∀ p ∈ pairsBelow M.length, Br.Sim y
        (Br.map (!·) (isZeroB (lgetF M p.1 p.2))) fun t => t = decide (gOf y M p.1 p.2 ≠ 0) := by
      intro p _
      refine Br.sim_map (Br.sim_mono (sim_isZeroB (hg.get _ _)) fun z hz => ?_)
      simp [hz, gOf, lget_shM]
    refine Br.sim_bind (sim_findB _ _ _ hofftest) fun po hpo => ?_
    rcases po with _ | p
    · have hzero : ∀ a b, a < M.length → b < M.length → gOf y M a b = 0 := by
        intro a b ha hb
        simpa using hpo.2 rfl (a, b) (mem_pairsBelow.2 ⟨ha, hb⟩)
      exact Br.sim_pure ⟨hg, hsym, fun _ => hzero, hcc, Or.inl rfl⟩
    · obtain ⟨hpmem, hpp⟩ := hpo.1 p rfl
      rw [mem_pairsBelow] at hpmem
      have hij : p.1 ≠ p.2 := fun h => hpp (by rw [← h]; exact hdiag _ hpmem.1)
      set A := addMF p.1 p.2 M
      have hAlen : A.length = M.length := by simp [A, addMF]
      have hAent : ∀ a b, a < M.length → b < M.length →
          gOf y A a b = addEntries p.1 p.2 (gOf y M) a b := by
        intro a b ha hb
        simp only [gOf, lget_shM, A, addMF]
        rw [lgetF_tabF ha hb]
        have gi : ∀ (c : Bool) (x : Frac), Good y x → Good y (iteZ c x) ∧
            ev y (iteZ c x) = if c then ev y x else 0 := by
          intro c x hx; cases c <;> simp [iteZ, hx]
        obtain ⟨g1, e1⟩ := gi (a == p.1) _ (hg.get p.2 b)
        obtain ⟨g2, e2⟩ := gi (b == p.1) _ (hg.get a p.2)
        obtain ⟨g3, e3⟩ := gi (a == p.1 && b == p.1) _ (hg.get p.2 p.2)
        rw [ev_add (((hg.get _ _).add g1).add g2) g3, ev_add ((hg.get _ _).add g1) g2,
          ev_add (hg.get _ _) g1, e1, e2, e3]
        simp only [addEntries, ← lget_shM, beq_iff_eq, Bool.and_eq_true]
      have hAg : MGood y A := by
        refine mgood_tabF fun a b _ _ => ?_
        have gi : ∀ (c : Bool) (x : Frac), Good y x → Good y (iteZ c x) := by
          intro c x hx; cases c <;> simp [iteZ, hx]
        exact (((hg.get _ _).add (gi _ _ (hg.get _ _))).add (gi _ _ (hg.get _ _))).add
          (gi _ _ (hg.get _ _))
      have hAsym : ∀ a b, a < M.length → b < M.length → gOf y A a b = gOf y A b a := by
        intro a b ha hb
        rw [hAent a b ha hb, hAent b a hb ha]
        simp only [addEntries]
        rw [hsym a b ha hb, hsym p.2 b hpmem.2 hb, hsym a p.2 ha hpmem.2]
        by_cases h1 : a = p.1 <;> by_cases h2 : b = p.1 <;>
          simp [h1, h2, add_comm, add_left_comm, add_assoc]
      set H := swapF p.1 A
      have hHlen : H.length = M.length := by simp [H, swapF, hAlen]
      have hHent : ∀ a b, a < M.length → b < M.length →
          gOf y H a b = swapEntries p.1 (addEntries p.1 p.2 (gOf y M)) a b := by
        intro a b ha hb
        simp only [gOf, lget_shM, H, swapF]
        rw [hAlen, lgetF_tabF ha hb, ← lget_shM, ← gOf, swapEntries, swapIdx_eq, swapIdx_eq,
          hAent _ _ (by rw [← swapIdx_eq]; exact swapIdx_lt hpmem.1 ha)
            (by rw [← swapIdx_eq]; exact swapIdx_lt hpmem.1 hb)]
        rfl
      refine sim_pivotStep hinv hm ?_ hHlen ?_ ?_ ?_
      · exact mgood_tabF fun a b _ _ => hAg.get _ _
      · intro a b ha hb
        rw [hHent a b ha hb, hHent b a hb ha]
        simp only [swapEntries, ← swapIdx_eq]
        rw [← hAent _ _ (swapIdx_lt hpmem.1 ha) (swapIdx_lt hpmem.1 hb),
          ← hAent _ _ (swapIdx_lt hpmem.1 hb) (swapIdx_lt hpmem.1 ha)]
        exact hAsym _ _ (swapIdx_lt hpmem.1 ha) (swapIdx_lt hpmem.1 hb)
      · rw [hHent 0 0 (by omega) (by omega)]
        simp only [swapEntries, Equiv.swap_apply_left, addEntries, ↓reduceIte, and_self]
        rw [hdiag _ hpmem.1, hdiag _ hpmem.2, hsym p.2 p.1 hpmem.2 hpmem.1]
        intro h0
        apply hpp
        have : (2 : ℝ) * gOf y M p.1 p.2 = 0 := by linear_combination h0
        exact (mul_eq_zero.1 this).resolve_left two_ne_zero
      · intro σ hσ
        obtain ⟨hEF, hc1⟩ := add_congr (gOf y M) ⟨p.1, hpmem.1⟩ ⟨p.2, hpmem.2⟩
          (fun h => hij (congrArg Fin.val h))
        obtain ⟨hEE, hc2⟩ := swap_congr (addEntries p.1 p.2 (gOf y M)) p.1 hpmem.1
        rw [entryMatrix_congr (g := gOf y H)
          (g' := swapEntries p.1 (addEntries p.1 p.2 (gOf y M))) hHent] at hσ
        exact CongrCert.of_congr hEF hc1 (CongrCert.of_congr hEE hc2 hσ)
  · -- a nonzero diagonal entry
    obtain ⟨hkmem, hkp⟩ := hko.1 k rfl
    rw [List.mem_range] at hkmem
    set H := swapF k M
    have hHlen : H.length = M.length := by simp [H, swapF]
    have hHent : ∀ a b, a < M.length → b < M.length → gOf y H a b = swapEntries k (gOf y M) a b := by
      intro a b ha hb
      simp only [gOf, lget_shM, H, swapF]
      rw [lgetF_tabF ha hb, ← lget_shM, swapEntries, swapIdx_eq, swapIdx_eq]
    refine sim_pivotStep hinv hm ?_ hHlen ?_ ?_ ?_
    · exact mgood_tabF fun a b _ _ => hg.get _ _
    · intro a b ha hb
      rw [hHent a b ha hb, hHent b a hb ha]
      simp only [swapEntries]
      apply hsym <;> rw [← swapIdx_eq] <;> exact swapIdx_lt hkmem (by assumption)
    · rw [hHent 0 0 (by omega) (by omega)]
      simpa [swapEntries] using hkp
    · intro σ hσ
      obtain ⟨hEE, hc⟩ := swap_congr (gOf y M) k hkmem
      rw [entryMatrix_congr (g := gOf y H) (g' := swapEntries k (gOf y M)) hHent] at hσ
      exact CongrCert.of_congr hEE hc hσ

/-- **Diagonalization** (Lemma 17.29): a congruence certificate for the matrix
of values. -/
theorem sim_diagB (M : List (List Frac)) (hg : MGood y M)
    (hsym : ∀ a b, a < M.length → b < M.length → gOf y M a b = gOf y M b a) :
    Br.Sim y (diagB M) fun σ => CongrCert (entryMatrix M.length (gOf y M)) σ := by
  have h := Br.sim_iter (I := DiagInv y M.length (gOf y M)) (step := fun _ => diagStep)
    (init := (M, 0, false)) (y := y) M.length
    ⟨hg, hsym, by simp, fun σ hσ => by simpa using hσ, Or.inr (by simp)⟩
    fun i st hst => sim_diagStep hst
  refine Br.sim_map (Br.sim_mono h fun st hst => ?_)
  obtain ⟨-, -, hz, hcc, hlen⟩ := hst
  have h0 : CongrCert (entryMatrix st.1.length (gOf y st.1)) 0 := by
    rcases hlen with hd | hl
    · exact congrCert_zero (hz hd)
    · exact congrCert_zero fun a b ha _ => absurd ha (by omega)
  simpa using hcc 0 h0

end Diag

/-! ### The trace form -/

/-- `Tr(M_f)` on `K[X]/(Q)` for `Q` monic of degree `n`. -/
def traceF (n : ℕ) (Q f : List Frac) : Frac :=
  Frac.sum ((List.range n).map fun l =>
    ((divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2).getD l zero)

/-- The trace form matrix of `b`. -/
def hermiteF (n : ℕ) (Q b : List Frac) : List (List Frac) :=
  tabF n fun i j => traceF n Q (mulLF b (xpowLF (i + j)))

section Trace

variable {y : ℕ → ℝ}

/-- The sum of `f` over `List.range n` is the sum over `Finset.range n`. -/
theorem list_sum_range_eq {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, ih, Finset.sum_range_succ]

/-- The trace fraction of `f` modulo a monic `Q` is defined and has the trace of multiplication by
    `f`. -/
theorem traceF_spec {Q f : List Frac} (hQ : LGood y Q) (hQne : Q ≠ []) (hQn : Normal (sh y Q))
    (hQm : (toPoly (sh y Q)).Monic) (hf : LGood y f) :
    Good y (traceF (Q.length - 1) Q f) ∧
      ev y (traceF (Q.length - 1) Q f) =
        traceMul (Q.length - 1) (toPoly (sh y Q)) (toPoly (sh y f)) := by
  obtain ⟨hdeg, -, hlead⟩ := natDegree_toPoly_of_normal hQn (by simpa [sh] using hQne)
  rw [length_sh] at hdeg
  have hci : Good y (inv (leadLF Q)) := Good.inv (by rw [ev_leadLF]; exact hlead)
  have hrem : ∀ l, LGood y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2 ∧
      toPoly (sh y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2) =
        (X ^ l * toPoly (sh y f)) %ₘ toPoly (sh y Q) := by
    intro l
    obtain ⟨gx, sx⟩ := xpowLF_spec (y := y) l
    obtain ⟨gm, sm⟩ := mulLF_spec gx hf
    obtain ⟨gq, gr, hdiv, hrl⟩ := divModWith_spec hQne hQ hlead hci
      (by rw [ev_inv, ev_leadLF]) gm
    refine ⟨gr, ?_⟩
    have hQ0 : toPoly (sh y Q) ≠ 0 := hQm.ne_zero
    have hdeglt : (toPoly (sh y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2)).degree <
        (toPoly (sh y Q)).degree := by
      rw [degree_eq_natDegree hQ0, hdeg]
      calc _ < (((sh y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2).length : ℕ) :
            WithBot ℕ) := degree_toPoly_lt _
        _ ≤ ((Q.length - 1 : ℕ) : WithBot ℕ) := by
          simp only [length_sh]; exact_mod_cast (by omega)
    have hA : toPoly (sh y (mulLF (xpowLF l) f)) = X ^ l * toPoly (sh y f) := by
      rw [sm, toPoly_mulL, sx, toPoly_xpowL]
    have := (div_modByMonic_unique (f := X ^ l * toPoly (sh y f))
      (toPoly (sh y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).1))
      (toPoly (sh y (divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2)) hQm
      ⟨(by rw [← hA, hdiv]; ring), hdeglt⟩).2
    exact this.symm
  have hgood : ∀ c ∈ (List.range (Q.length - 1)).map (fun l =>
      ((divModWith (inv (leadLF Q)) Q (mulLF (xpowLF l) f)).2).getD l zero), Good y c := by
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨l, -, rfl⟩ := hc
    exact (hrem l).1.getD l
  obtain ⟨g, e⟩ := good_sum _ hgood
  refine ⟨g, ?_⟩
  rw [traceF, e, List.map_map, list_sum_range_eq, traceMul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Function.comp_apply]
  rw [← (hrem l).2, coeff_toPoly, getD_sh]

end Trace

/-- `∏ Fᵢ^{eᵢ}` for exponents in a list. -/
def powProdLF (F : List (List Frac)) (es : List ℕ) : List Frac :=
  (F.zip es).foldr (fun pe acc => mulLF (powLF pe.1 pe.2) acc) [one]

/-- The power product of fractions is defined and has the power product of the value polynomials. -/
theorem powProdLF_spec {y : ℕ → ℝ} (F : List (List Frac)) (hF : ∀ p ∈ F, LGood y p)
    (es : List (Fin 3)) :
    LGood y (powProdLF F (es.map Fin.val)) ∧
      toPoly (sh y (powProdLF F (es.map Fin.val))) =
        powProd (F.map fun p => toPoly (sh y p)) es := by
  induction F generalizing es with
  | nil => simp [powProdLF, powProd, LGood]
  | cons p F ih =>
    cases es with
    | nil => simp [powProdLF, powProd, LGood]
    | cons e es =>
      obtain ⟨g1, s1⟩ := ih (fun q hq => hF q (by simp [hq])) es
      obtain ⟨g2, s2⟩ := powLF_spec (hF p (by simp)) e
      obtain ⟨g3, s3⟩ := mulLF_spec g2 g1
      refine ⟨g3, ?_⟩
      change toPoly (sh y (mulLF (powLF p e) (powProdLF F (es.map Fin.val)))) = _
      rw [s3, toPoly_mulL, s2, s1]
      rfl

/-- The signature of the trace form of `∏ Fᵢ^{eᵢ}` on `K[X]/(Q)`. -/
def sigmaB (Q : List Frac) (F : List (List Frac)) (es : List ℕ) : Br ℤ :=
  diagB (hermiteF (Q.length - 1) Q (powProdLF F es))

/-- **Signature of the trace form** (Lemma 17.29, with Hermite's theorem): the
sum of the signs of `∏ Fᵢ^{eᵢ}` over the real roots of `Q`. -/
theorem sim_sigmaB {y : ℕ → ℝ} {P : ℝ[X]} {Q : List Frac} (hQ : SqfreeOut y P Q)
    (F : List (List Frac)) (hF : ∀ p ∈ F, LGood y p) (es : List (Fin 3)) :
    Br.Sim y (sigmaB Q F (es.map Fin.val)) fun σ =>
      σ = ∑ r ∈ (toPoly (sh y Q)).roots.toFinset,
        ((SignType.sign ((powProd (F.map fun p => toPoly (sh y p)) es).eval r) : SignType) : ℤ) := by
  have hnd := hQ.nodup
  obtain ⟨gQ, hQne, hQn, hQm, -⟩ := hQ
  set n := Q.length - 1
  obtain ⟨gb, sb⟩ := powProdLF_spec F hF es
  set b := powProdLF F (es.map Fin.val)
  have hent : ∀ i j (hi : i < n) (hj : j < n), gOf y (hermiteF n Q b) i j =
      hermiteMatrix n (toPoly (sh y Q)) (toPoly (sh y b)) ⟨i, by omega⟩ ⟨j, by omega⟩ := by
    intro i j hi hj
    obtain ⟨gx, sx⟩ := xpowLF_spec (y := y) (i + j)
    obtain ⟨gm, sm⟩ := mulLF_spec gb gx
    rw [gOf, lget_shM, hermiteF, lgetF_tabF hi hj, (traceF_spec gQ hQne hQn hQm gm).2]
    simp [hermiteMatrix, sm, sx]
    rfl
  have hg : MGood y (hermiteF n Q b) := by
    refine mgood_tabF fun i j _ _ => ?_
    obtain ⟨gx, -⟩ := xpowLF_spec (y := y) (i + j)
    exact (traceF_spec gQ hQne hQn hQm (mulLF_spec gb gx).1).1
  have hlen : (hermiteF n Q b).length = n := by simp [hermiteF]
  have hsym : ∀ a c, a < (hermiteF n Q b).length → c < (hermiteF n Q b).length →
      gOf y (hermiteF n Q b) a c = gOf y (hermiteF n Q b) c a := by
    intro a c ha hc
    rw [hlen] at ha hc
    rw [hent a c ha hc, hent c a hc ha]
    simp only [hermiteMatrix, Matrix.of_apply, add_comm]
  refine Br.sim_mono (sim_diagB _ hg hsym) fun σ hσ => ?_
  rw [hlen] at hσ
  obtain ⟨Pm, d, hPm, hcert, hσd⟩ := hσ
  have hdeg := (natDegree_toPoly_of_normal hQn (by simpa [sh] using hQne)).1
  rw [length_sh] at hdeg
  have hH : hermiteMatrix n (toPoly (sh y Q)) (toPoly (sh y b)) = Pm.transpose * Matrix.diagonal d * Pm := by
    rw [← hcert]
    ext i j
    simp only [entryMatrix, Matrix.of_apply]
    rw [hent i j i.2 j.2]
  have := hermite_signSum n (toPoly (sh y Q)) (toPoly (sh y b)) hQm hdeg
    hnd Pm d hPm hH
  rw [hσd, this, sb]

end SymPlGH.Decision.RealTest
