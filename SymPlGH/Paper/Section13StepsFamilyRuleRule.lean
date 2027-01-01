module

public import SymPlGH.Paper.Section13StepsFamilyRuleClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Several label wires: the rule (Lemma 13.17)

The trace of a map on a string of a family is obtained by closing its legs with cups `cp 1_k` of all
kinds and their adjoints, summed over the kinds (`DiagramK.closeK`, `DiagramK.eval_closeK`); so for two
formal diagrams `tr(f^* g)` is a sum of values of formal diagrams without legs, and is the same for
every map `s` with `IsSymmetryK κ S s` (`DiagramK.trace_eqK`).

`diagramsK κ S j k` are the diagrams of the family: the linear combinations of the values with the
exchange of the formal diagrams. For `P` with `IsSymmetryK κ S P`, `ruleK hP` sends the value with the
exchange of a formal diagram to its value with `P`; it is well defined, injective, preserves
`tr(f^* g)`, respects composition, juxtaposition and adjoints and carries the generators to themselves
and the exchange to `P` (`ruleK_isRuleK`); it is the only linear map with these properties
(`IsRuleK.eq_ruleK`), and its values are linear combinations of realisable maps when the generators
and `P` are realisable (`ruleK_mem_span`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFamilyRule

open Equiv SymPlGH.Paper.Coordinates
open scoped Matrix ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {σ : Type} [DecidableEq σ] [Fintype σ] {κ : I → σ}
  {S : Set I}

/-! ### The exchange -/

/-- **The exchange has the shared properties**, for every set of labels and every kind map. -/
theorem isSymmetryK_exchM (κ : I → σ) (S : Set I) : IsSymmetryK κ S (exchM I) := by
  have h := isSymmetry_exchM S
  have e11 : exchM I = permOp I (bm 1 1) := by rw [exchM_eq]; congr 1; decide
  have e01 : permOp I (bm 0 1) = 1 := by
    rw [show bm 0 1 = Equiv.refl (Fin 1) by decide, permOp_refl]
  refine ⟨h.square, h.selfAdjoint, h.braid, fun k => ?_, h.copyAdj, h.copy, h.basis⟩
  rw [e11, permOp_bm_juxt, e01, Matrix.mul_one]

/-! ### The trace -/

/-- The adjoint of a formal diagram, generator by generator. -/
def DiagramK.adj : {j k : ℕ} → DiagramK κ S j k → DiagramK κ S k j
  | _, _, .id n => .id n
  | _, _, .gen g => .gen g.adj
  | _, _, .comp f g => .comp (DiagramK.adj g) (DiagramK.adj f)
  | _, _, .tensor f g => .tensor (DiagramK.adj f) (DiagramK.adj g)

theorem DiagramK.eval_adj {s : Mat I 2 2} (hs : sᴴ = s) :
    ∀ {j k : ℕ} (t : DiagramK κ S j k), t.adj.eval s = (t.eval s)ᴴ
  | _, _, .id n => by simp [DiagramK.adj, DiagramK.eval]
  | _, _, .gen g => by simp only [DiagramK.adj, DiagramK.eval]; exact genValK_adj hs g
  | _, _, .comp f g => by
    simp only [DiagramK.adj, DiagramK.eval, Matrix.conjTranspose_mul, DiagramK.eval_adj hs f,
      DiagramK.eval_adj hs g]
  | _, _, .tensor f g => by
    simp only [DiagramK.adj, DiagramK.eval, juxt_conjTranspose, DiagramK.eval_adj hs f,
      DiagramK.eval_adj hs g]

/-- The cup `cp 1_k` of the kind `k`. -/
def cupK (k : σ) : DiagramK κ S 0 2 := .comp (.gen (.ones k)) (.gen .cp)

/-- The adjoint of the cup of the kind `k`. -/
def capK (k : σ) : DiagramK κ S 2 0 := .comp (.gen .cpAdj) (.gen (.onesAdj k))

/-- Closing the last leg of a formal diagram with the cup of the kind `k` and its adjoint. -/
def DiagramK.ptrK {n : ℕ} (k : σ) (t : DiagramK κ S (n + 1) (n + 1)) : DiagramK κ S n n :=
  DiagramK.comp (k := n + 1 + 1)
    (DiagramK.comp (k := n + 1 + 1) (DiagramK.tensor (DiagramK.id n) (cupK k))
      (DiagramK.tensor t (DiagramK.id 1)))
    (DiagramK.tensor (DiagramK.id n) (capK k))

/-- The partial trace over the last leg, restricted to the labels of the kind `k`. -/
def ptraceK {n : ℕ} (k : σ) (M : Mat I (n + 1) (n + 1)) : Mat I n n :=
  Matrix.of fun y x => ∑ c : I, if κ c = k then M (Fin.snoc y c) (Fin.snoc x c) else 0

variable (κ) in
theorem sum_ptraceK {n : ℕ} (M : Mat I (n + 1) (n + 1)) : ∑ k, ptraceK (κ := κ) k M = ptrace M := by
  ext y x
  simp only [ptraceK, ptrace, Matrix.sum_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp

theorem cupVK_apply (k : σ) (w : Fin 2 → I) (u : Fin 0 → I) :
    ((cpM I) * onesK κ k) w u = if w 0 = w 1 ∧ κ (w 0) = k then 1 else 0 := by
  erw [Matrix.mul_apply]
  simp only [cpM, onesK, Matrix.of_apply]
  rw [Finset.sum_eq_single (fun _ => w 0)]
  · by_cases h : w 0 = w 1
    · by_cases hk : κ (w 0) = k
      · simp [h, hk]
      · simp [h, hk]
    · simp [h, Ne.symm h]
  · intro v _ hv
    rw [if_neg, zero_mul]
    rintro ⟨h0, -⟩
    exact hv (funext fun i => by rw [Subsingleton.elim i 0, h0])
  · simp

theorem juxt_cupK_apply {n : ℕ} (k : σ) (Y : Fin (n + 2) → I) (x : Fin n → I) :
    juxt (1 : Mat I n n) ((cpM I) * onesK κ k) Y x =
      if (fun i => Y (Fin.castAdd 2 i)) = x ∧ (Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) ∧
        κ (Y (Fin.natAdd n 0)) = k) then 1 else 0 := by
  rw [juxt_apply, cupVK_apply, Matrix.one_apply]
  rw [show (fun i => x (Fin.castAdd 0 i)) = x from rfl, ite_one_mul_ite_one]

theorem sum_cupK_mul {n : ℕ} (k : σ) (y : Fin n → I) (F : (Fin (n + 2) → I) → ℂ) :
    ∑ Y : Fin (n + 2) → I, (if (fun i => Y (Fin.castAdd 2 i)) = y ∧
      (Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) ∧ κ (Y (Fin.natAdd n 0)) = k) then (1 : ℂ) else 0) *
        F Y = ∑ c : I, if κ c = k then F (Fin.append y ![c, c]) else 0 := by
  rw [← (Fin.appendEquiv n 2).sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single y]
  · simp only [Fin.appendEquiv_apply, Fin.append_left, Fin.append_right]
    rw [← (piFinTwoEquiv fun _ => I).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single c]
    · simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, true_and]
      by_cases hk : κ c = k
      · rw [if_pos hk, if_pos hk, one_mul]; congr 2
      · rw [if_neg hk, if_neg hk, zero_mul]
    · intro d _ hd
      simp only [piFinTwoEquiv_symm_apply, Fin.cons_zero, Fin.cons_one, true_and]
      rw [if_neg (fun h => hd h.1.symm), zero_mul]
    · simp
  · intro y' _ hy'
    refine Finset.sum_eq_zero fun w _ => ?_
    simp only [Fin.appendEquiv_apply, Fin.append_left]
    rw [if_neg (fun h => hy' h.1), zero_mul]
  · simp

/-- Closing the last leg with the cup of the kind `k` is the partial trace over the labels of the
kind `k`. -/
theorem DiagramK.eval_ptrK {s : Mat I 2 2} {n : ℕ} (k : σ) (t : DiagramK κ S (n + 1) (n + 1)) :
    (t.ptrK k).eval s = ptraceK (κ := κ) k (t.eval s) := by
  simp only [DiagramK.ptrK, DiagramK.eval, cupK, capK, genValK]
  set B := juxt (1 : Mat I n n) ((cpM I) * onesK κ k) with hB
  have hcap : juxt (1 : Mat I n n) ((onesK κ k)ᴴ * (cpM I)ᴴ) = Bᴴ := by
    rw [hB, juxt_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_one]
  rw [hcap]
  refine Matrix.ext fun y x => ?_
  erw [Matrix.mul_apply]
  simp only [ptraceK, Matrix.of_apply]
  have hrow : ∀ Y : Fin (n + 2) → I, Bᴴ y Y = if (fun i => Y (Fin.castAdd 2 i)) = y ∧
      (Y (Fin.natAdd n 0) = Y (Fin.natAdd n 1) ∧ κ (Y (Fin.natAdd n 0)) = k) then 1 else 0 := by
    intro Y
    rw [Matrix.conjTranspose_apply, hB, juxt_cupK_apply]
    split_ifs <;> simp
  simp only [hrow]
  rw [sum_cupK_mul k y]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hk : κ c = k
  · rw [if_pos hk, if_pos hk]
    erw [Matrix.mul_apply]
    have hcol : ∀ X : Fin (n + 2) → I, B X x = if (fun i => X (Fin.castAdd 2 i)) = x ∧
        (X (Fin.natAdd n 0) = X (Fin.natAdd n 1) ∧ κ (X (Fin.natAdd n 0)) = k) then 1 else 0 :=
      fun X => by rw [hB, juxt_cupK_apply]
    simp only [hcol]
    simp_rw [mul_comm _ (if _ then (1 : ℂ) else 0)]
    rw [sum_cupK_mul k x]
    rw [Finset.sum_eq_single c]
    · have hE : (fun i : Fin 1 => Fin.append y ![c, c] (Fin.natAdd (n + 1) i)) =
          (fun i => Fin.append x ![c, c] (Fin.natAdd (n + 1) i)) := funext fun i => by
        rw [Subsingleton.elim i 0, append_last, append_last]
      rw [if_pos hk, juxt_apply, append_castAdd_snoc, append_castAdd_snoc]
      simp [Matrix.one_apply, hE]
    · intro d _ hd
      have hE : (fun i : Fin 1 => Fin.append y ![c, c] (Fin.natAdd (n + 1) i)) ≠
          (fun i => Fin.append x ![d, d] (Fin.natAdd (n + 1) i)) := fun h => by
        have := congrFun h 0
        rw [append_last, append_last] at this
        exact hd this.symm
      split_ifs
      · rw [juxt_apply]
        simp [Matrix.one_apply, hE]
      · rfl
    · simp
  · rw [if_neg hk, if_neg hk]

/-- Closing all legs, the kinds of the cups given. -/
def DiagramK.closeK : (n : ℕ) → (Fin n → σ) → DiagramK κ S n n → DiagramK κ S 0 0
  | 0, _, t => t
  | n + 1, ks, t => DiagramK.closeK n (fun i => ks i.castSucc) (t.ptrK (ks (Fin.last n)))

/-- **The trace by closing the legs**: the sum over the kinds of the cups of the values of the closed
diagrams is the trace. -/
theorem DiagramK.eval_closeK {s : Mat I 2 2} :
    ∀ (n : ℕ) (t : DiagramK κ S n n),
      ∑ ks : Fin n → σ, (t.closeK n ks).eval s = (t.eval s).trace • (1 : Mat I 0 0)
  | 0, t => by
    rw [Fintype.sum_unique]
    exact mat_zero_eq _
  | n + 1, t => by
    rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => σ)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv_apply, DiagramK.closeK, Fin.snoc_castSucc, Fin.snoc_last]
    simp only [DiagramK.eval_closeK n, DiagramK.eval_ptrK, ← Finset.sum_smul, ← Matrix.trace_sum,
      sum_ptraceK, trace_ptrace]

/-- **The trace form is a sum of values of closed diagrams**, hence the same for every `s`. -/
theorem DiagramK.trace_eqK [Nonempty σ] {j k : ℕ} (f g : DiagramK κ S j k) {s s' : Mat I 2 2}
    (hs : IsSymmetryK κ S s) (hs' : IsSymmetryK κ S s') :
    ((f.eval s)ᴴ * g.eval s).trace = ((f.eval s')ᴴ * g.eval s').trace := by
  have key : ∀ (s : Mat I 2 2), IsSymmetryK κ S s →
      ∑ ks : Fin j → σ, ((DiagramK.comp g f.adj).closeK j ks).eval s =
        ((f.eval s)ᴴ * g.eval s).trace • (1 : Mat I 0 0) :=
    fun s hs => by rw [DiagramK.eval_closeK, DiagramK.eval, DiagramK.eval_adj hs.selfAdjoint]
  have h : ∑ ks : Fin j → σ, ((DiagramK.comp g f.adj).closeK j ks).eval s =
      ∑ ks : Fin j → σ, ((DiagramK.comp g f.adj).closeK j ks).eval s' :=
    Finset.sum_congr rfl fun ks _ => DiagramK.eval_closed _ hs hs'
  rw [key s hs, key s' hs'] at h
  have := congrFun (congrFun h (fun i => i.elim0)) (fun i => i.elim0)
  simpa using this

/-! ### The rule -/

section Comb

variable (κ S)

/-- The value of a linear combination of formal diagrams, with `s` for the exchange. -/
def combK (s : Mat I 2 2) (j k : ℕ) : (DiagramK κ S j k →₀ ℂ) →ₗ[ℂ] Mat I k j :=
  Finsupp.linearCombination ℂ fun t : DiagramK κ S j k => t.eval s

/-- **The diagrams of the family** with `j` inputs and `k` outputs: the linear combinations of the
values of the formal diagrams with the exchange. -/
def diagramsK (j k : ℕ) : Submodule ℂ (Mat I k j) :=
  Submodule.span ℂ (Set.range fun t : DiagramK κ S j k => t.eval (exchM I))

variable {κ S}

theorem diagramsK_eq_range (j k : ℕ) :
    diagramsK κ S j k = LinearMap.range (combK κ S (exchM I) j k) :=
  (Finsupp.range_linearCombination ℂ).symm

theorem eval_mem_diagramsK {j k : ℕ} (t : DiagramK κ S j k) : t.eval (exchM I) ∈ diagramsK κ S j k :=
  Submodule.subset_span ⟨t, rfl⟩

theorem combK_mem_diagramsK {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) :
    combK κ S (exchM I) j k c ∈ diagramsK κ S j k := by
  rw [diagramsK_eq_range]; exact ⟨c, rfl⟩

theorem exists_combK {j k : ℕ} {A : Mat I k j} (hA : A ∈ diagramsK κ S j k) :
    ∃ c, combK κ S (exchM I) j k c = A := by
  rw [diagramsK_eq_range] at hA; exact hA

theorem combK_apply (s : Mat I 2 2) {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) :
    combK κ S s j k c = ∑ t ∈ c.support, c t • t.eval s := by
  simp [combK, Finsupp.linearCombination_apply, Finsupp.sum]

theorem combK_trace [Nonempty σ] {s s' : Mat I 2 2} (hs : IsSymmetryK κ S s)
    (hs' : IsSymmetryK κ S s') {j k : ℕ} (c d : DiagramK κ S j k →₀ ℂ) :
    ((combK κ S s j k c)ᴴ * combK κ S s j k d).trace =
      ((combK κ S s' j k c)ᴴ * combK κ S s' j k d).trace := by
  simp only [combK_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul,
    Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [DiagramK.trace_eqK t' t hs hs']

theorem combK_eq_zero_iff [Nonempty σ] {s s' : Mat I 2 2} (hs : IsSymmetryK κ S s)
    (hs' : IsSymmetryK κ S s') {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) :
    combK κ S s j k c = 0 ↔ combK κ S s' j k c = 0 := by
  rw [← Matrix.trace_conjTranspose_mul_self_eq_zero_iff, combK_trace hs hs',
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

theorem ker_combK [Nonempty σ] {s s' : Mat I 2 2} (hs : IsSymmetryK κ S s)
    (hs' : IsSymmetryK κ S s') (j k : ℕ) :
    LinearMap.ker (combK κ S s j k) = LinearMap.ker (combK κ S s' j k) := by
  ext c; simp only [LinearMap.mem_ker]; exact combK_eq_zero_iff hs hs' c

end Comb

section Rule

variable [Nonempty σ] {P : Mat I 2 2}

/-- **The rule of the family**: the linear map from the diagrams that sends the value with the
exchange of a formal diagram to its value with `P`. -/
def ruleK (hP : IsSymmetryK κ S P) (j k : ℕ) : diagramsK κ S j k →ₗ[ℂ] Mat I k j :=
  ((LinearMap.ker (combK κ S (exchM I) j k)).liftQ (combK κ S P j k)
      (ker_combK (isSymmetryK_exchM κ S) hP j k).le) ∘ₗ
    (combK κ S (exchM I) j k).quotKerEquivRange.symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (diagramsK_eq_range j k)).toLinearMap

theorem ruleK_comb (hP : IsSymmetryK κ S P) {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) :
    ruleK hP j k ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ = combK κ S P j k c := by
  simp only [ruleK, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe]
  rw [show (LinearEquiv.ofEq _ _ (diagramsK_eq_range j k))
      ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ =
      ⟨combK κ S (exchM I) j k c, LinearMap.mem_range_self _ c⟩ from rfl,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

theorem combK_single (s : Mat I 2 2) {j k : ℕ} (t : DiagramK κ S j k) :
    combK κ S s j k (Finsupp.single t 1) = t.eval s := by
  simp [combK]

theorem ruleK_eval (hP : IsSymmetryK κ S P) {j k : ℕ} (t : DiagramK κ S j k) :
    ruleK hP j k ⟨t.eval (exchM I), eval_mem_diagramsK t⟩ = t.eval P := by
  have := ruleK_comb hP (Finsupp.single t 1)
  simp only [combK_single] at this
  exact this

end Rule

section Algebra

/-- The linear combination of the composites. -/
def combMulK {j k l : ℕ} (c : DiagramK κ S k l →₀ ℂ) (d : DiagramK κ S j k →₀ ℂ) :
    DiagramK κ S j l →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (DiagramK.comp t' t) (a * b)

/-- The linear combination of the juxtapositions. -/
def combJuxtK {j k j' k' : ℕ} (c : DiagramK κ S j k →₀ ℂ) (d : DiagramK κ S j' k' →₀ ℂ) :
    DiagramK κ S (j + j') (k + k') →₀ ℂ :=
  c.sum fun t a => d.sum fun t' b => Finsupp.single (DiagramK.tensor t t') (a * b)

/-- The linear combination of the adjoints. -/
def combAdjK {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) : DiagramK κ S k j →₀ ℂ :=
  c.sum fun t a => Finsupp.single t.adj (star a)

theorem combK_single' (s : Mat I 2 2) {j k : ℕ} (t : DiagramK κ S j k) (a : ℂ) :
    combK κ S s j k (Finsupp.single t a) = a • t.eval s := by
  simp [combK]

theorem combK_combMulK (s : Mat I 2 2) {j k l : ℕ} (c : DiagramK κ S k l →₀ ℂ)
    (d : DiagramK κ S j k →₀ ℂ) :
    combK κ S s j l (combMulK c d) = combK κ S s k l c * combK κ S s j k d := by
  simp only [combMulK, map_finsuppSum, combK_single', DiagramK.eval]
  rw [combK_apply s c, combK_apply s d]
  simp only [Finsupp.sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem combK_combJuxtK (s : Mat I 2 2) {j k j' k' : ℕ} (c : DiagramK κ S j k →₀ ℂ)
    (d : DiagramK κ S j' k' →₀ ℂ) :
    combK κ S s (j + j') (k + k') (combJuxtK c d) = juxt (combK κ S s j k c) (combK κ S s j' k' d) := by
  simp only [combJuxtK, map_finsuppSum, combK_single', DiagramK.eval]
  rw [combK_apply s c, combK_apply s d, juxt_sum_left]
  simp only [Finsupp.sum, juxt_sum_right, juxt_smul_left, juxt_smul_right, smul_smul]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
  rw [mul_comm]

theorem combK_combAdjK {s : Mat I 2 2} (hs : sᴴ = s) {j k : ℕ} (c : DiagramK κ S j k →₀ ℂ) :
    combK κ S s k j (combAdjK c) = (combK κ S s j k c)ᴴ := by
  simp only [combAdjK, map_finsuppSum, combK_single', DiagramK.eval_adj hs]
  rw [combK_apply s c, Matrix.conjTranspose_sum]
  simp only [Finsupp.sum, Matrix.conjTranspose_smul]

theorem mul_mem_diagramsK {j k l : ℕ} {A : Mat I l k} {B : Mat I k j} (hA : A ∈ diagramsK κ S k l)
    (hB : B ∈ diagramsK κ S j k) : A * B ∈ diagramsK κ S j l := by
  obtain ⟨c, rfl⟩ := exists_combK hA
  obtain ⟨d, rfl⟩ := exists_combK hB
  rw [← combK_combMulK]; exact combK_mem_diagramsK _

theorem juxt_mem_diagramsK {j k j' k' : ℕ} {A : Mat I k j} {B : Mat I k' j'}
    (hA : A ∈ diagramsK κ S j k) (hB : B ∈ diagramsK κ S j' k') :
    juxt A B ∈ diagramsK κ S (j + j') (k + k') := by
  obtain ⟨c, rfl⟩ := exists_combK hA
  obtain ⟨d, rfl⟩ := exists_combK hB
  rw [← combK_combJuxtK]; exact combK_mem_diagramsK _

theorem adjoint_mem_diagramsK {j k : ℕ} {A : Mat I k j} (hA : A ∈ diagramsK κ S j k) :
    Aᴴ ∈ diagramsK κ S k j := by
  obtain ⟨c, rfl⟩ := exists_combK hA
  rw [← combK_combAdjK (isSymmetry_exchM S).selfAdjoint]; exact combK_mem_diagramsK _

theorem one_mem_diagramsK (n : ℕ) : (1 : Mat I n n) ∈ diagramsK κ S n n :=
  eval_mem_diagramsK (DiagramK.id n)

theorem gen_mem_diagramsK {j k : ℕ} (g : GenK κ S j k) : genValK (exchM I) g ∈ diagramsK κ S j k :=
  eval_mem_diagramsK (DiagramK.gen g)

end Algebra

section IsRule

variable (κ S) (P : Mat I 2 2)

/-- The properties of the rule of a family: a linear map from the diagrams that respects composition
(and identities), juxtaposition and adjoints, and carries `cp₀` to `cp`, each `1_k` to itself, the
exchange `σ₀` to `P`, and the basis vectors of the labels in `S` to themselves. -/
structure IsRuleK (Φ : ∀ j k : ℕ, diagramsK κ S j k →ₗ[ℂ] Mat I k j) : Prop where
  one : ∀ n, Φ n n ⟨1, one_mem_diagramsK n⟩ = 1
  mul : ∀ {j k l : ℕ} (A : diagramsK κ S k l) (B : diagramsK κ S j k),
    Φ j l ⟨A.1 * B.1, mul_mem_diagramsK A.2 B.2⟩ = Φ k l A * Φ j k B
  juxt : ∀ {j k j' k' : ℕ} (A : diagramsK κ S j k) (B : diagramsK κ S j' k'),
    Φ (j + j') (k + k') ⟨juxt A.1 B.1, juxt_mem_diagramsK A.2 B.2⟩ = juxt (Φ j k A) (Φ j' k' B)
  adjoint : ∀ {j k : ℕ} (A : diagramsK κ S j k),
    Φ k j ⟨A.1ᴴ, adjoint_mem_diagramsK A.2⟩ = (Φ j k A)ᴴ
  copy : Φ 1 2 ⟨cpM I, gen_mem_diagramsK GenK.cp⟩ = cpM I
  ones : ∀ k, Φ 0 1 ⟨onesK κ k, gen_mem_diagramsK (GenK.ones k)⟩ = onesK κ k
  exchange : Φ 2 2 ⟨exchM I, gen_mem_diagramsK GenK.swap⟩ = P
  basis : ∀ (a : I) (ha : a ∈ S),
    Φ 0 1 ⟨basisM I a, gen_mem_diagramsK (GenK.basis a ha)⟩ = basisM I a

variable {κ S P}

theorem ruleK_isRuleK [Nonempty σ] (hP : IsSymmetryK κ S P) : IsRuleK κ S P (ruleK hP) := by
  have key : ∀ {j k : ℕ} (A : diagramsK κ S j k),
      ∃ c, A = ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ :=
    fun A => by obtain ⟨c, hc⟩ := exists_combK A.2; exact ⟨c, Subtype.ext hc.symm⟩
  refine ⟨fun n => ?_, fun A B => ?_, fun A B => ?_, fun A => ?_, ?_, fun k => ?_, ?_, fun a ha => ?_⟩
  · exact ruleK_eval hP (DiagramK.id n)
  · obtain ⟨c, rfl⟩ := key A
    obtain ⟨d, rfl⟩ := key B
    calc _ = ruleK hP _ _ ⟨combK κ S (exchM I) _ _ (combMulK c d), combK_mem_diagramsK _⟩ :=
          congrArg _ (Subtype.ext (combK_combMulK _ c d).symm)
      _ = _ := by rw [ruleK_comb, ruleK_comb, ruleK_comb, combK_combMulK]
  · obtain ⟨c, rfl⟩ := key A
    obtain ⟨d, rfl⟩ := key B
    calc _ = ruleK hP _ _ ⟨combK κ S (exchM I) _ _ (combJuxtK c d), combK_mem_diagramsK _⟩ :=
          congrArg _ (Subtype.ext (combK_combJuxtK _ c d).symm)
      _ = _ := by rw [ruleK_comb, ruleK_comb, ruleK_comb, combK_combJuxtK]
  · obtain ⟨c, rfl⟩ := key A
    calc _ = ruleK hP _ _ ⟨combK κ S (exchM I) _ _ (combAdjK c), combK_mem_diagramsK _⟩ :=
          congrArg _ (Subtype.ext (combK_combAdjK (isSymmetry_exchM S).selfAdjoint c).symm)
      _ = _ := by rw [ruleK_comb, ruleK_comb, combK_combAdjK hP.selfAdjoint]
  · exact ruleK_eval hP (DiagramK.gen GenK.cp)
  · exact ruleK_eval hP (DiagramK.gen (GenK.ones k))
  · exact ruleK_eval hP (DiagramK.gen GenK.swap)
  · exact ruleK_eval hP (DiagramK.gen (GenK.basis a ha))

theorem IsRuleK.eval_eq {Ψ : ∀ j k : ℕ, diagramsK κ S j k →ₗ[ℂ] Mat I k j} (hΨ : IsRuleK κ S P Ψ) :
    ∀ {j k : ℕ} (t : DiagramK κ S j k), Ψ j k ⟨t.eval (exchM I), eval_mem_diagramsK t⟩ = t.eval P
  | _, _, .id n => hΨ.one n
  | _, _, .gen g => by
    cases g with
    | cp => exact hΨ.copy
    | ones k => exact hΨ.ones k
    | swap => exact hΨ.exchange
    | basis a ha => exact hΨ.basis a ha
    | cpAdj =>
      have := hΨ.adjoint ⟨cpM I, gen_mem_diagramsK GenK.cp⟩
      rw [hΨ.copy] at this; exact this
    | onesAdj k =>
      have := hΨ.adjoint ⟨onesK κ k, gen_mem_diagramsK (GenK.ones k)⟩
      rw [hΨ.ones k] at this; exact this
    | basisAdj a ha =>
      have := hΨ.adjoint ⟨basisM I a, gen_mem_diagramsK (GenK.basis a ha)⟩
      rw [hΨ.basis a ha] at this; exact this
  | _, _, .comp f g => by
    have := hΨ.mul ⟨g.eval (exchM I), eval_mem_diagramsK g⟩ ⟨f.eval (exchM I), eval_mem_diagramsK f⟩
    rw [IsRuleK.eval_eq hΨ g, IsRuleK.eval_eq hΨ f] at this
    exact this
  | _, _, .tensor f g => by
    have := hΨ.juxt ⟨f.eval (exchM I), eval_mem_diagramsK f⟩ ⟨g.eval (exchM I), eval_mem_diagramsK g⟩
    rw [IsRuleK.eval_eq hΨ f, IsRuleK.eval_eq hΨ g] at this
    exact this

/-- **Uniqueness.** -/
theorem IsRuleK.eq_ruleK [Nonempty σ] (hP : IsSymmetryK κ S P)
    {Ψ : ∀ j k : ℕ, diagramsK κ S j k →ₗ[ℂ] Mat I k j} (hΨ : IsRuleK κ S P Ψ) : Ψ = ruleK hP := by
  funext j k
  refine LinearMap.ext fun A => ?_
  obtain ⟨c, hc⟩ := exists_combK A.2
  have hA : A = ∑ t ∈ c.support, c t •
      (⟨t.eval (exchM I), eval_mem_diagramsK t⟩ : diagramsK κ S j k) := by
    apply Subtype.ext
    rw [← hc, combK_apply, Submodule.coe_sum]
    simp
  have hA' : A = ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ := Subtype.ext hc.symm
  rw [hA', ruleK_comb, ← hA', hA, map_sum, combK_apply]
  simp only [map_smul, IsRuleK.eval_eq hΨ]

end IsRule

section Properties

variable [Nonempty σ] {P : Mat I 2 2}

theorem ruleK_injective (hP : IsSymmetryK κ S P) (j k : ℕ) : Function.Injective (ruleK hP j k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  obtain ⟨c, hc⟩ := exists_combK A.2
  have hA' : A = ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ := Subtype.ext hc.symm
  rw [hA', ruleK_comb] at hA
  rw [hA']
  exact Subtype.ext ((combK_eq_zero_iff (isSymmetryK_exchM κ S) hP c).mpr hA)

/-- **The rule preserves `tr (f^* g)`.** -/
theorem ruleK_trace (hP : IsSymmetryK κ S P) {j k : ℕ} (A B : diagramsK κ S j k) :
    ((ruleK hP j k A)ᴴ * ruleK hP j k B).trace = ((A : Mat I k j)ᴴ * (B : Mat I k j)).trace := by
  obtain ⟨c, hc⟩ := exists_combK A.2
  obtain ⟨d, hd⟩ := exists_combK B.2
  have hA' : A = ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ := Subtype.ext hc.symm
  have hB' : B = ⟨combK κ S (exchM I) j k d, combK_mem_diagramsK d⟩ := Subtype.ext hd.symm
  rw [hA', hB', ruleK_comb, ruleK_comb]
  exact combK_trace hP (isSymmetryK_exchM κ S) c d

/-- **A linear relation holds among diagrams iff it holds among their images.** -/
theorem ruleK_relation_iff (hP : IsSymmetryK κ S P) {j k : ℕ} {ι : Type} (u : Finset ι) (c : ι → ℂ)
    (A : ι → diagramsK κ S j k) :
    ∑ i ∈ u, c i • (A i : Mat I k j) = 0 ↔ ∑ i ∈ u, c i • ruleK hP j k (A i) = 0 := by
  have e : ∑ i ∈ u, c i • ruleK hP j k (A i) = ruleK hP j k (∑ i ∈ u, c i • A i) := by
    rw [map_sum]; simp only [map_smul]
  rw [e, ← map_zero (ruleK hP j k), (ruleK_injective hP j k).eq_iff, Subtype.ext_iff,
    Submodule.coe_sum]
  simp

theorem RealisableMaps.eval_memK (R : RealisableMaps I) (hcp : R.mem (cpM I))
    (hones : ∀ k, R.mem (onesK κ k)) (hP : R.mem P) (hbasis : ∀ a ∈ S, R.mem (basisM I a)) :
    ∀ {j k : ℕ} (t : DiagramK κ S j k), R.mem (t.eval P)
  | _, _, .id n => R.one_mem n
  | _, _, .gen g => by
    cases g with
    | cp => exact hcp
    | cpAdj => exact R.adjoint_mem hcp
    | ones k => exact hones k
    | onesAdj k => exact R.adjoint_mem (hones k)
    | swap => exact hP
    | basis a ha => exact hbasis a ha
    | basisAdj a ha => exact R.adjoint_mem (hbasis a ha)
  | _, _, .comp f g => R.mul_mem (RealisableMaps.eval_memK R hcp hones hP hbasis g)
      (RealisableMaps.eval_memK R hcp hones hP hbasis f)
  | _, _, .tensor f g => R.juxt_mem (RealisableMaps.eval_memK R hcp hones hP hbasis f)
      (RealisableMaps.eval_memK R hcp hones hP hbasis g)

/-- **The values of the rule are linear combinations of realisable maps** if the copying tensor, the
vectors `1_k`, the passage and the basis vectors among the generators are realisable. -/
theorem ruleK_mem_span (hP : IsSymmetryK κ S P) (R : RealisableMaps I) (hcp : R.mem (cpM I))
    (hones : ∀ k, R.mem (onesK κ k)) (hPR : R.mem P) (hbasis : ∀ a ∈ S, R.mem (basisM I a))
    {j k : ℕ} (A : diagramsK κ S j k) :
    ruleK hP j k A ∈ Submodule.span ℂ {M : Mat I k j | R.mem M} := by
  obtain ⟨c, hc⟩ := exists_combK A.2
  have hA' : A = ⟨combK κ S (exchM I) j k c, combK_mem_diagramsK c⟩ := Subtype.ext hc.symm
  rw [hA', ruleK_comb, combK_apply]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
    (Submodule.subset_span (RealisableMaps.eval_memK R hcp hones hPR hbasis t))

end Properties

end SymPlGH.Paper.StepsFamilyRule
