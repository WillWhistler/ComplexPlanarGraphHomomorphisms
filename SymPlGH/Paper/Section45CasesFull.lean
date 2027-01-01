module

public import SymPlGH.Paper.PartsPrinted

/-!
# Lemma 45.1 in full

`lemma_45_1_printed_full`: parts (a) and (b) of Lemma 45.1, and part (c) with the list of codes
`secondCodeList` related to the printed list: for `ω = exp(2πi/n'_tor)` and
`n'_tor = lcm(1, …, 2bm²)`, the code list has no repetitions, distinct codes give distinct matrices
`ω^k`, the matrices `ω^k` are exactly the Hadamard matrices `R` of order `m` with `n'_tor`th roots of
unity as entries, `R(0, 0) = 1` and first row sum `S` with `|S|² = m`; the list has at most
`n'_tor^(m²)` members; the computed check is the check of the list; a member that passes it gives a
twinned Hadamard matrix of the bipartite kind whose finite type implies that of the matrix; at
finite type some member passes and has finite type; and with the scalar `1` the entries of a member
that passes the check are `n'_tor`th roots of unity.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

/-- The number of sections of a list of lists is the product of the lengths. -/
theorem length_sectionsL {α : Type} : ∀ L : List (List α),
    (sectionsL L).length = (L.map List.length).prod
  | [] => rfl
  | l :: L => by
    have ih := length_sectionsL L
    change (List.flatMap (fun s => l.map (· :: s)) (sectionsL L)).length = _
    rw [List.length_flatMap, List.map_cons, List.prod_cons, ← ih]
    simp only [List.length_map]
    rw [List.map_const', List.sum_replicate_nat, mul_comm]

/-- The sections of a list of lists without repetitions have no repetitions. -/
theorem nodup_sectionsL {α : Type} : ∀ L : List (List α), (∀ l ∈ L, l.Nodup) →
    (sectionsL L).Nodup
  | [] => fun _ => List.nodup_singleton _
  | l :: L => fun h => by
    have ih := nodup_sectionsL L fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    have hl : l.Nodup := h l List.mem_cons_self
    change (List.flatMap (fun s => l.map (· :: s)) (sectionsL L)).Nodup
    rw [List.nodup_flatMap]
    refine ⟨fun s _ => hl.map fun a b hab => (List.cons_eq_cons.mp hab).1, ?_⟩
    refine ih.pairwise_of_forall_ne fun s _ t _ hst => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, -, hb⟩ := List.mem_map.mp hx'
    exact hst (List.cons_eq_cons.mp hb).2.symm

theorem length_relTables (r n N : ℕ) : (relTables r n N).length = N ^ (n * r) := by
  unfold relTables
  rw [length_sectionsL, List.map_replicate, List.prod_replicate, length_sectionsL,
    List.map_replicate, List.prod_replicate, List.length_range, pow_mul]

theorem nodup_relTables (r n N : ℕ) : (relTables r n N).Nodup := by
  unfold relTables
  refine nodup_sectionsL _ fun l hl => ?_
  rw [List.eq_of_mem_replicate hl]
  refine nodup_sectionsL _ fun l' hl' => ?_
  rw [List.eq_of_mem_replicate hl']
  exact List.nodup_range

/-- The shape of a table of `relTables r n N`: `r` rows of length `n` with entries below `N`. -/
theorem shape_of_mem_relTables {r n N : ℕ} {k : List (List ℕ)} (hk : k ∈ relTables r n N) :
    k.length = r ∧ ∀ row ∈ k, row.length = n ∧ ∀ x ∈ row, x < N := by
  unfold relTables at hk
  rw [mem_sectionsL] at hk
  have hrow : ∀ row ∈ k, row ∈ sectionsL (List.replicate n (List.range N)) := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    have := List.forall₂_iff_get.mp hk
    have h2 := this.2 i hi (by rw [← this.1]; exact hi)
    simpa using h2
  refine ⟨by simpa using hk.length_eq, fun row hr => ?_⟩
  have h := hrow row hr
  rw [mem_sectionsL] at h
  refine ⟨by simpa using h.length_eq, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := List.forall₂_iff_get.mp h
  have h2 := this.2 i hi (by rw [← this.1]; exact hi)
  simpa using h2

/-- Two tables of `relTables m m N` with the same entries at all `a, α < m` are equal. -/
theorem eq_of_kAt_eq {m N : ℕ} {k k' : List (List ℕ)} (hk : k ∈ relTables m m N)
    (hk' : k' ∈ relTables m m N) (h : ∀ a α, a < m → α < m → kAt k a α = kAt k' a α) : k = k' := by
  obtain ⟨hl, hrow⟩ := shape_of_mem_relTables hk
  obtain ⟨hl', hrow'⟩ := shape_of_mem_relTables hk'
  refine List.ext_getElem (hl.trans hl'.symm) fun a ha ha' => ?_
  have r1 := (hrow _ (List.getElem_mem ha)).1
  have r2 := (hrow' _ (List.getElem_mem ha')).1
  refine List.ext_getElem (r1.trans r2.symm) fun α hα hα' => ?_
  have := h a α (hl ▸ ha) (r1 ▸ hα)
  simp only [kAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem ha', Option.getD_some, List.getElem?_eq_getElem hα,
    List.getElem?_eq_getElem hα'] at this
  exact this

theorem kAt_lt_of_mem_relTables {m N : ℕ} {k : List (List ℕ)} (hk : k ∈ relTables m m N)
    (hN : 0 < N) (a α : ℕ) : kAt k a α < N := by
  obtain ⟨hl, hrow⟩ := shape_of_mem_relTables hk
  unfold kAt
  by_cases ha : a < k.length
  · rw [List.getD_eq_getElem _ _ ha]
    by_cases hα : α < k[a].length
    · rw [List.getD_eq_getElem _ _ hα]
      exact (hrow _ (List.getElem_mem ha)).2 _ (List.getElem_mem hα)
    · rw [List.getD_eq_default _ _ (not_lt.mp hα)]; exact hN
  · rw [List.getD_eq_default _ _ (not_lt.mp ha)]
    simpa using hN

end SymPlGH.Decision.Branch

namespace SymPlGH.Paper.SecondListCode

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Decision.Branch SymPlGH.Assembly SymPlGH.GHStatement SymPlGH.Hardness.Ordinary
open SymPlGH.Paper.SecondList SymPlGH.Evaluation.Parity PlanarCounting.Statement
open scoped BigOperators Matrix ComplexConjugate

variable {q : ℕ} {P : Presentation q}

/-- **The list and the check computed from the code, with the scalar of the lift.** As
`secondCode_correct`, and the renumbered lift `L'` has the scalar of `L`. -/
theorem secondCode_correct_scale {c : SheetCode} (hd : Denotes c (.ordinary P)) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (b : ℕ) :
    ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
      (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧ L'.scale = L.scale ∧
      (∀ R : Matrix (Fin L'.order) (Fin L'.order) ℂ, R ∈ secondList L'.order (secondOrd c b) ↔
        ∃ k ∈ secondCodeList c b, ∀ a α, R a α =
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c b)) ^ kAt k a α) ∧
      ∀ k ∈ secondCodeList c b, (secondCheck c b k = true ↔
        PassesSecondList L' (Matrix.of fun a α =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c b)) ^ kAt k a α)) := by
  obtain ⟨y, hdec, hζ, vM⟩ := exists_env (b := b) hd
  have hd' := hd
  obtain ⟨-, hrows, -, L0, hL0, hent⟩ := hd'
  change c.rows = q at hrows
  subst hrows
  set N := secondOrd c b
  set ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have hN0 : 0 < N := torsionExp_pos _
  have hω : NumC.val y (omegaNum c) ^ 16 = ω := by
    rw [hζ, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have : NeZero N := ⟨hN0.ne'⟩
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N hN0.ne'
  have tw : ∀ x x' : Fin c.rows, secondSame c x x' = true ↔ L.rowClass x = L.rowClass x' :=
    fun x x' => sameB_iff (m := c.rows) (k := c.rows) L.toPeriodicLift hL0
      (fun x j => hent x j) x x'
  have hcls : Function.Surjective L.rowClass := fun a => exists_row_of_class L a
  set σ := classEquiv L.rowClass tw hcls
  set L' := relabelClasses L σ
  have hm : L'.order = secondClasses c := rfl
  have : NeZero L'.order := ⟨L'.order_pos.ne'⟩
  have diag' : ∀ a, L'.core a a = 1 := fun a => hdiag _
  have rowClass' : ∀ x, (L'.rowClass x : ℕ) = secondIdx c x := fun x =>
    classEquiv_cls L.rowClass tw hcls x
  -- the matrices of the tables
  let Rk : List (List ℕ) → Matrix (Fin L'.order) (Fin L'.order) ℂ :=
    fun k => Matrix.of fun a α => ω ^ kAt k a α
  have hadIff : ∀ k, Spec.decideAt (secondVars c b) (hadAtoms c k) = true ↔
      Rk k * (Rk k)ᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) := by
    intro k
    rw [hdec, hadAtoms_iff y hω k]
    change (∀ a a' : Fin L'.order, ∑ α : Fin L'.order,
      ω ^ kAt k a α * starRingEnd ℂ (ω ^ kAt k a' α) = if a = a' then (L'.order : ℂ) else 0) ↔ _
    constructor
    · intro h; ext a a'
      simp only [Rk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RCLike.star_def]
      exact h a a'
    · intro h a a'
      have := Matrix.ext_iff.mpr h a a'
      simp only [Rk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RCLike.star_def] at this
      exact this
  have normIff : ∀ k, Spec.decideAt (secondVars c b) (normAtoms c k) = true ↔
      ‖∑ α, Rk k 0 α‖ ^ 2 = L'.order := by
    intro k
    rw [hdec, normAtoms_iff y hω k, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change _ ↔ ‖∑ α : Fin L'.order, ω ^ kAt k 0 α‖ ^ 2 = (secondClasses c : ℝ)
    norm_cast
  have listIff : ∀ k, k ∈ secondCodeList c b ↔ k ∈ relTables (secondClasses c) (secondClasses c) N ∧
      kAt k 0 0 = 0 ∧ Rk k * (Rk k)ᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) ∧
      ‖∑ α, Rk k 0 α‖ ^ 2 = L'.order := by
    intro k
    unfold secondCodeList
    rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, Spec.decideAt, ← Spec.decideAt]
    have split : Spec.decideAt (secondVars c b) (hadAtoms c k ++ normAtoms c k) = true ↔
        Spec.decideAt (secondVars c b) (hadAtoms c k) = true ∧
          Spec.decideAt (secondVars c b) (normAtoms c k) = true := by
      rw [hdec, hdec, hdec, List.forall_mem_append]
    rw [split, hadIff, normIff]
  have memList : ∀ k ∈ secondCodeList c b, Rk k ∈ secondList L'.order N := by
    intro k hk
    obtain ⟨-, h0, had, hS⟩ := (listIff k).mp hk
    refine mem_secondList.mpr ⟨fun a α => ?_, had, ?_, hS⟩
    · change (ω ^ kAt k a α) ^ N = 1
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    · change ω ^ kAt k (0 : Fin L'.order) (0 : Fin L'.order) = 1
      rw [show ((0 : Fin L'.order) : ℕ) = 0 from rfl, h0, pow_zero]
  refine ⟨L', diag', hm, rowClass', rfl, fun R => ⟨fun hR => ?_, ?_⟩, fun k hk => ?_⟩
  · -- a member gives a table
    obtain ⟨roots, had, h00, hS⟩ := mem_secondList.mp hR
    have hj : ∀ a α, ∃ j < N, ω ^ j = R a α := fun a α => hprim.eq_pow_of_pow_eq_one (roots a α)
    choose jf hjN hjf using hj
    let kList : List (List ℕ) := (List.range L'.order).map fun a => (List.range L'.order).map fun α =>
      if h : a < L'.order ∧ α < L'.order then jf ⟨a, h.1⟩ ⟨α, h.2⟩ else 0
    have hkAt : ∀ a α : Fin L'.order, kAt kList a α = jf a α := by
      intro a α
      simp [kAt, kList, List.getD_eq_getElem?_getD, a.isLt, α.isLt]
    have hRk : Rk kList = R := by
      ext a α; change ω ^ kAt kList a α = R a α; rw [hkAt, hjf]
    refine ⟨kList, (listIff kList).mpr ⟨?_, ?_, by rw [hRk]; exact had, by rw [hRk]; exact hS⟩,
      fun a α => by rw [← hjf, hkAt]⟩
    · rw [relTables, mem_sectionsL, forall₂_mem_replicate]
      refine ⟨by simp [kList, hm], fun row hrow => ?_⟩
      simp only [kList, List.mem_map, List.mem_range] at hrow
      obtain ⟨a, ha, rfl⟩ := hrow
      rw [mem_sectionsL, forall₂_mem_replicate]
      refine ⟨by simp [hm], fun j hj => ?_⟩
      simp only [List.mem_map, List.mem_range] at hj
      obtain ⟨α, hα, rfl⟩ := hj
      split_ifs
      · exact List.mem_range.mpr (hjN _ _)
      · exact List.mem_range.mpr hN0
    · have e := hkAt 0 0
      have h1 : ω ^ jf 0 0 = 1 := by rw [hjf]; exact h00
      have := (hprim.pow_eq_one_iff_dvd _).mp h1
      have hz : jf 0 0 = 0 := Nat.eq_zero_of_dvd_of_lt this (hjN 0 0)
      rw [show ((0 : Fin L'.order) : ℕ) = 0 from rfl] at e
      rw [e, hz]
  · rintro ⟨k, hk, hR⟩
    have e : R = Rk k := by ext a α; exact hR a α
    rw [e]; exact memList k hk
  · -- the check
    have hR := memList k hk
    rw [passesSecondList_iff L' hR]
    rw [secondCheck, hdec]
    unfold triAtoms
    simp only [forall_flatMap, List.mem_range]
    have hS := sNum_spec y hω k
    have hrep : ∀ a : Fin L'.order, ∃ h : secondRepAt c a < c.rows, L.rowClass ⟨secondRepAt c a, h⟩ = σ.symm a := by
      intro a
      have ha : (a : ℕ) < (secondReps c).length := a.isLt
      have e1 : secondRepAt c a = (secondReps c)[(a : ℕ)] := by
        simp [secondRepAt, List.getD_eq_getElem?_getD, ha]
      have hq : (secondReps c)[(a : ℕ)] < c.rows := rep_lt L.rowClass tw (List.getElem_mem ha)
      refine ⟨e1 ▸ hq, ?_⟩
      have : σ.symm a = L.rowClass ⟨(secondReps c)[(a : ℕ)], hq⟩ := rfl
      rw [this]
      exact congrArg L.rowClass (Fin.ext e1)
    have vtri : ∀ a a' a'' : Fin L'.order,
        NumC.Good y (htNum c (secondRepAt c a) (secondRepAt c a') (secondRepAt c a'')) ∧
        NumC.val y (htNum c (secondRepAt c a) (secondRepAt c a') (secondRepAt c a'')) =
          L'.core a'' a * L'.core a'' a' * starRingEnd ℂ (L'.core a a') := by
      intro a a' a''
      obtain ⟨h1, e1⟩ := hrep a
      obtain ⟨h2, e2⟩ := hrep a'
      obtain ⟨h3, e3⟩ := hrep a''
      have h := htNum_spec y L hdiag vM ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
      rw [e1, e2, e3] at h
      exact h
    have vsum : ∀ a a' a'' : Fin L'.order,
        NumC.Good y (sumR (secondClasses c) fun α =>
          NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α)) ∧
        NumC.val y (sumR (secondClasses c) fun α =>
          NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α)) =
          ∑ α, star (Rk k a'' α) * Rk k a α * Rk k a' α := by
      intro a a' a''
      obtain ⟨g, v⟩ := sumR_spec y (secondClasses c) (fun α =>
        NumC.mul (NumC.mul (NumC.conj (rNum c k a'' α)) (rNum c k a α)) (rNum c k a' α))
        (fun i _ => NumC.good_mul _ (NumC.good_mul _ (NumC.good_conj _ (rNum_spec y hω k a'' i).1)
          (rNum_spec y hω k a i).1) (rNum_spec y hω k a' i).1)
      refine ⟨g, ?_⟩
      rw [v]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [NumC.val_mul, NumC.val_mul, NumC.val_conj, (rNum_spec y hω k a'' α).2,
        (rNum_spec y hω k a α).2, (rNum_spec y hω k a' α).2]
      rfl
    have Sval : ∑ α, Rk k 0 α = NumC.val y (sNum c k) := by rw [hS.2]; rfl
    constructor
    · intro h a a' a''
      have := (holds_eqAtoms y (NumC.good_mul _ hS.1 (vtri a a' a'').1) (vsum a a' a'').1).mp
        (h a a.isLt a' a'.isLt a'' a''.isLt)
      rw [NumC.val_mul, (vtri a a' a'').2, (vsum a a' a'').2] at this
      rw [Sval]; exact this
    · intro h a ha a' ha' a'' ha''
      refine (holds_eqAtoms y (NumC.good_mul _ hS.1 (vtri ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).1)
        (vsum ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).1).mpr ?_
      rw [NumC.val_mul, (vtri ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).2,
        (vsum ⟨a, ha⟩ ⟨a', ha'⟩ ⟨a'', ha''⟩).2, ← Sval]
      exact h _ _ _

theorem mem_relTables_of_mem_secondCodeList {c : SheetCode} {b : ℕ} {k : List (List ℕ)}
    (hk : k ∈ secondCodeList c b) :
    k ∈ relTables (secondClasses c) (secondClasses c) (secondOrd c b) :=
  (List.mem_filter.mp hk).1

/-- The entries of a member are `n`th roots of unity, for `n = n'_tor` given by an equation. -/
theorem memberB_pow_of_eq (L : OrdLift P) (hscale : L.scale = 1) (hdiag : ∀ a, L.core a a = 1) {n : ℕ}
    (hn : n = torsionExp (P.field.dimension * L.order ^ 2)) [NeZero n]
    {R : Matrix (Fin L.order) (Fin L.order) ℂ} (hR : R ∈ secondList L.order n) (x : Fin q) (α : Fin L.order) :
    memberB L R x α ^ n = 1 := by
  subst hn
  exact memberB_pow L hscale hdiag hR x α

/-- **Lemma 45.1(c) in full, from the code.** With `b` the degree of the field of the code, for a
code of the table of a factor `L` with unit diagonal and `m ≥ 2` classes, after renumbering the
classes as computed (a lift `L'` with `m` classes and unit diagonal), and with
`n'_tor = lcm(1, …, 2bm²)` and `ω = exp(2πi/n'_tor)`: the computed list of codes has no
repetitions and distinct codes `k` give distinct matrices `ω^k`; the matrices `ω^k` of the list
are exactly the Hadamard matrices `R` of order `m` whose entries are `n'_tor`th roots of unity,
with `R(0, 0) = 1` and first row sum `S` with `|S|² = m`; so the list has at most `n'_tor^(m²)`
members; the computed check is the check of the list; in the case (2) a member that passes the
check gives the twinned Hadamard matrix `B(x, α) = θ_x² R(a_x, α)` of the bipartite kind, whose
finite type implies that of the matrix; if the matrix has finite type, some member passes the
check and has finite type; and when `L` has the scalar `1`, the entries `B(x, α)` of a member that
passes the check are `n'_tor`th roots of unity. -/
theorem secondCode_lemma45_1c_full {c : SheetCode} (hd : Denotes c (.ordinary P)) (L : OrdLift P)
    (hdiag : ∀ a, L.core a a = 1) (h2 : 2 ≤ secondClasses c) :
    ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
      (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧
      secondOrd c P.field.dimension = torsionExp (P.field.dimension * L'.order ^ 2) ∧
      (secondCodeList c P.field.dimension).Nodup ∧
      (∀ k ∈ secondCodeList c P.field.dimension, ∀ k' ∈ secondCodeList c P.field.dimension,
        (Matrix.of fun (a α : Fin L'.order) =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α) =
          (Matrix.of fun (a α : Fin L'.order) =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k' a α) →
        k = k') ∧
      (∀ R : Matrix (Fin L'.order) (Fin L'.order) ℂ,
        ((∀ i j, R i j ^ secondOrd c P.field.dimension = 1) ∧
          R * Rᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) ∧ R 0 0 = 1 ∧
          ‖∑ α, R 0 α‖ ^ 2 = L'.order) ↔
        ∃ k ∈ secondCodeList c P.field.dimension, R = Matrix.of fun (a α : Fin L'.order) =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α) ∧
      (secondCodeList c P.field.dimension).length ≤
        secondOrd c P.field.dimension ^ (L'.order ^ 2) ∧
      (∀ k ∈ secondCodeList c P.field.dimension, (secondCheck c P.field.dimension k = true ↔
        PassesSecondList L' (Matrix.of fun (a α : Fin L'.order) =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
      (OddMomentsVanish L' → ∀ k ∈ secondCodeList c P.field.dimension,
        secondCheck c P.field.dimension k = true →
        Nonempty (PeriodicLift (memberB L' (Matrix.of fun a α =>
          Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
        ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
          (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
              kAt k a α) x α) →
          (EdgeProblem.sorted F B).FRT → (EdgeProblem.ordinary P).FRT) ∧
      ((EdgeProblem.ordinary P).FRT → ∃ k ∈ secondCodeList c P.field.dimension,
        secondCheck c P.field.dimension k = true ∧
        ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
          (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
              kAt k a α) x α) ∧
          (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) ∧
      (L.scale = 1 → ∀ k ∈ secondCodeList c P.field.dimension,
        secondCheck c P.field.dimension k = true → ∀ x α,
          memberB L' (Matrix.of fun a α =>
            Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α) x α ^
            secondOrd c P.field.dimension = 1) := by
  obtain ⟨L', diag', hm, rowClass', hsc, hlist, hcheck⟩ :=
    secondCode_correct_scale hd L hdiag P.field.dimension
  have h2' : 2 ≤ L'.order := hm ▸ h2
  set N := secondOrd c P.field.dimension with hN
  have hN0 : N ≠ 0 := NeZero.ne N
  have hprim := Complex.isPrimitiveRoot_exp N hN0
  have hNt : N = torsionExp (P.field.dimension * L'.order ^ 2) := by rw [hN, hm]; rfl
  refine ⟨L', diag', hm, rowClass', hNt, ?_, ?_, fun R => ?_, ?_, hcheck,
    fun hodd k hk hc => ?_, fun frt => ?_, fun hs k hk _ x α => ?_⟩
  · exact (nodup_relTables _ _ _).filter _
  · intro k hk k' hk' heq
    refine eq_of_kAt_eq (mem_relTables_of_mem_secondCodeList hk)
      (mem_relTables_of_mem_secondCodeList hk') fun a α ha hα => ?_
    have := congrFun (congrFun heq ⟨a, hm ▸ ha⟩) ⟨α, hm ▸ hα⟩
    simp only [Matrix.of_apply] at this
    exact hprim.pow_inj (kAt_lt_of_mem_relTables (mem_relTables_of_mem_secondCodeList hk)
      (Nat.pos_of_ne_zero hN0) _ _) (kAt_lt_of_mem_relTables
        (mem_relTables_of_mem_secondCodeList hk') (Nat.pos_of_ne_zero hN0) _ _) this
  · rw [← mem_secondList, hlist R]
    exact exists_congr fun k => and_congr_right fun _ =>
      ⟨fun h => Matrix.ext h, fun h a α => by rw [h]; rfl⟩
  · refine (List.length_filter_le _ _).trans ?_
    rw [length_relTables, ← hm, sq]
  · exact secondList_sound L' diag' h2' hodd ((hlist _).mpr ⟨k, hk, fun a α => rfl⟩) ((hcheck k hk).mp hc)
  · obtain ⟨R, hR, pass, F, B, hB, sheet, frtS⟩ := secondList_complete L' diag' h2' frt
    have hR' : R ∈ secondList L'.order N := by
      convert hR using 2
    obtain ⟨k, hk, hRk⟩ := (hlist R).mp hR'
    have hReq : R = Matrix.of fun (a α : Fin L'.order) =>
        Complex.exp (2 * Real.pi * Complex.I / N) ^ kAt k a α := by
      ext a α; exact hRk a α
    subst hReq
    exact ⟨k, hk, (hcheck k hk).mpr pass, F, B, hB, sheet, frtS⟩
  · exact memberB_pow_of_eq L' (hsc.trans hs) diag' hNt ((hlist _).mpr ⟨k, hk, fun a α => rfl⟩) x α

end SymPlGH.Paper.SecondListCode

namespace SymPlGH.Paper.PartsPrinted

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Bounded SymPlGH.Decision.Branch
open SymPlGH.Assembly SymPlGH.Assembly.OuterJoin SymPlGH.GHStatement PlanarCounting.Statement
open SymPlGH.Paper.SecondListCode SymPlGH.Paper.SecondList SymPlGH.Evaluation.Parity
open SymPlGH.Hardness.Ordinary SymPlGH.Decision.Arithmetic
open scoped Matrix

/-- **Lemma 45.1 (the cases), in full.** Let the matrix be a twinned Hadamard matrix with scalar
`1`, given by a code. (a) The case is computed from the code, and all moments at odd degrees of a
twin class with `t` colours vanish iff those at the odd degrees below `2t` do. (b) In the cases (3)
and (4) a finite list of candidates is computed, with a computable check of exact arithmetic, such
that a candidate that passes the check is candidate data (it describes candidate data `P` for the
matrix, `CertMatches w P`: its sizes, periods, classes and splits are those of `P`, its two-power
table is the Hadamard factor of `P`, and its moment entries are the supports and the two-power
parts of the moments of `P` relative to a moment of the support), and some candidate passes if the matrix
has finite type. (c) In the case (2) a finite list of codes of matrices of bipartite blocks is
computed, with a computable check, such that (with `b` the degree of the field, `m` the order of the
Hadamard factor, `n'_tor = lcm(1, …, 2bm²)`, `ω = exp(2πi/n'_tor)`) the list has one member `ω^k`
for each Hadamard matrix `R` of order `m` whose entries are `n'_tor`th roots of unity, with
`R(0, 0) = 1` and first row sum `S` with `|S|² = m`, so at most `n'_tor^(m²)` members; a member
that passes the check gives the twinned Hadamard matrix `B(x, α) = θ_x² R(a_x, α)` of the
bipartite kind, whose finite type implies that of the matrix; at finite type some member passes
the check and has finite type; and the entries of a member that passes the check are `n'_tor`th
roots of unity (the scalar `1` being that of the lift `L`). -/
theorem lemma_45_1_printed_full :
    -- (a)
    (Computable branchOf ∧
      (∀ {q : ℕ} {P : Presentation q} {c : SheetCode} (_hd : Denotes c (.ordinary P))
        (sheet : (EdgeProblem.ordinary P).IsSheet),
        (branchOf c = .orderOne ↔ (Evaluation.Parity.sheetLift P sheet).order = 1) ∧
        (branchOf c = .ordinaryEven ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
          Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet)) ∧
        (branchOf c = .ordinaryOdd ↔ 2 ≤ (Evaluation.Parity.sheetLift P sheet).order ∧
          ¬ Evaluation.Parity.OddMomentsVanish (Evaluation.Parity.sheetLift P sheet))) ∧
      (∀ {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SheetCode}
        (_hd : Denotes c (.sorted F B)) (Lf : PeriodicLift fun x y => F.complexEmbedding (B x y)),
        (branchOf c = .orderOne ↔ Lf.order = 1) ∧
        (branchOf c = .sortedEven ↔ 2 ≤ Lf.order ∧
          OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose) ∧
        (branchOf c = .sortedOdd ↔ 2 ≤ Lf.order ∧
          ¬ (OddRowMomentsVanish Lf ∧ OddRowMomentsVanish Lf.transpose))) ∧
      (∀ {ι : Type} [Fintype ι] (z : ι → ℂ), (∀ n, Odd n → ∑ i, z i ^ n = 0) ↔
        ∀ n, Odd n → n < 2 * Fintype.card ι → ∑ i, z i ^ n = 0)) ∧
    -- (b)
    (Computable primCands ∧ Computable (fun p : SheetCode × PrimCert => primaryCertFull p.1 p.2) ∧
      PrimarySoundC primaryCertFull ∧
      (∀ {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K} {c : SheetCode}
        {w : PrimCert}, Denotes c (.sorted F B) → (EdgeProblem.sorted F B).IsSheet →
        primaryCertFull c w = true → ∃ P : PrimaryData F B, CertMatches w P) ∧
      PrimaryCompleteB primaryCertFull primCands) ∧
    -- (c)
    ((Computable fun p : SheetCode × ℕ => secondCodeList p.1 p.2) ∧
      (Computable fun p : (SheetCode × ℕ) × List (List ℕ) => secondCheck p.1.1 p.1.2 p.2) ∧
      ∀ {q : ℕ} {P : Presentation q} {c : SheetCode} (_hd : Denotes c (.ordinary P)) (L : OrdLift P)
        (_hdiag : ∀ a, L.core a a = 1) (_h2 : 2 ≤ secondClasses c),
        ∃ L' : OrdLift P, (∀ a, L'.core a a = 1) ∧ L'.order = secondClasses c ∧
          (∀ x, (L'.rowClass x : ℕ) = secondIdx c x) ∧
          secondOrd c P.field.dimension = torsionExp (P.field.dimension * L'.order ^ 2) ∧
          (secondCodeList c P.field.dimension).Nodup ∧
          (∀ k ∈ secondCodeList c P.field.dimension, ∀ k' ∈ secondCodeList c P.field.dimension,
            (Matrix.of fun (a α : Fin L'.order) =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α) =
              (Matrix.of fun (a α : Fin L'.order) =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k' a α) →
            k = k') ∧
          (∀ R : Matrix (Fin L'.order) (Fin L'.order) ℂ,
            ((∀ i j, R i j ^ secondOrd c P.field.dimension = 1) ∧
              R * Rᴴ = (L'.order : ℂ) • (1 : Matrix (Fin L'.order) (Fin L'.order) ℂ) ∧ R 0 0 = 1 ∧
              ‖∑ α, R 0 α‖ ^ 2 = L'.order) ↔
            ∃ k ∈ secondCodeList c P.field.dimension, R = Matrix.of fun (a α : Fin L'.order) =>
              Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α) ∧
          (secondCodeList c P.field.dimension).length ≤
            secondOrd c P.field.dimension ^ (L'.order ^ 2) ∧
          (∀ k ∈ secondCodeList c P.field.dimension, (secondCheck c P.field.dimension k = true ↔
            PassesSecondList L' (Matrix.of fun (a α : Fin L'.order) =>
              Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
          (OddMomentsVanish L' → ∀ k ∈ secondCodeList c P.field.dimension,
            secondCheck c P.field.dimension k = true →
            Nonempty (PeriodicLift (memberB L' (Matrix.of fun a α =>
              Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α))) ∧
            ∀ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
              (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
                  kAt k a α) x α) →
              (EdgeProblem.sorted F B).FRT → (EdgeProblem.ordinary P).FRT) ∧
          ((EdgeProblem.ordinary P).FRT → ∃ k ∈ secondCodeList c P.field.dimension,
            secondCheck c P.field.dimension k = true ∧
            ∃ (F : ExactFieldPresentation) (B : Fin q → Fin L'.order → F.K),
              (∀ x α, F.complexEmbedding (B x α) = memberB L' (Matrix.of fun a α =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^
                  kAt k a α) x α) ∧
              (EdgeProblem.sorted F B).IsSheet ∧ (EdgeProblem.sorted F B).FRT) ∧
          (L.scale = 1 → ∀ k ∈ secondCodeList c P.field.dimension,
            secondCheck c P.field.dimension k = true → ∀ x α,
              memberB L' (Matrix.of fun a α =>
                Complex.exp (2 * Real.pi * Complex.I / (secondOrd c P.field.dimension)) ^ kAt k a α)
                  x α ^ secondOrd c P.field.dimension = 1)) :=
  ⟨lemma_45_1_printed_core.1,
    ⟨lemma_45_1_printed_core.2.1.1, lemma_45_1_printed_core.2.1.2.1, lemma_45_1_printed_core.2.1.2.2.1,
      fun hd hs hp => primaryCertFull_matches hd hs hp, lemma_45_1_printed_core.2.1.2.2.2⟩,
    ⟨secondCodeList_computable, secondCheck_computable,
      fun hd L hdiag h2 => secondCode_lemma45_1c_full hd L hdiag h2⟩⟩

/-- **Lemma 45.1 (the cases).** The printed statement: `lemma_45_1_printed_full`. -/
alias lemma_45_1_printed := lemma_45_1_printed_full

end SymPlGH.Paper.PartsPrinted
