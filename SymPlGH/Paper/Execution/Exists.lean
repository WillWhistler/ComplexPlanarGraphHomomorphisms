module

public import SymPlGH.Paper.Execution.Models

@[expose] public section

attribute [local simp] Function.swap

/-!
# Every block has executions

The choices of an execution can always be made, so Section 47.5 speaks about a nonempty set of
executions of every block:

* colours in the twin classes (`chosenColoursOut`);
* common orders of the relative phases and of the phases: the product of their orders
  (`exists_commonOrder₂`);
* admissible multiplicities on each side, here of the form `n_ρ = t^{i(ρ)}` for a numbering `i`
  of the magnitudes and an integer `t ≥ 1` off the finitely many roots of a nonzero polynomial
  (`exists_admissible`);
* square roots of the quotients (`IsAlgClosed.exists_pow_nat_eq`);
* an order of the labellings: there are finitely many labellings (`finite_classLabelling`,
  `finite_symLabelling`), listed once each.

So every complex table with a purification has an execution (`nonempty_execution`,
`nonempty_symmetricExecution`), and so has every block of algebraic numbers, read in `ℂ`
(`nonempty_execution_qbar`, `nonempty_symmetricExecution_qbar`).
-/

noncomputable section

namespace SymPlGH.Paper.Stages

open PlanarCounting.Statement SymPlGH.Structure SymPlGH.Paper.Magnitudes SymPlGH.Paper.Procedure
  SymPlGH.Paper.Choices
open scoped BigOperators

variable {l r q : ℕ}

/-! ### Colours and orders -/

/-- A colour chosen in each twin class: a representative of the class. -/
def chosenColoursOut (T : Fin l → Fin r → ℂ) : ChosenColours T where
  pick C := Quotient.out C
  pick_mem C := Quotient.out_eq C

/-- Two finite families of roots of unity have a common positive order. -/
theorem exists_commonOrder₂ {X Y : Type} [Fintype X] [Fintype Y] (f : X → ℂ) (g : Y → ℂ) :
    ((∀ x, IsOfFinOrder (f x)) → (∀ y, IsOfFinOrder (g y)) →
      0 < (∏ x, orderOf (f x)) * ∏ y, orderOf (g y)) ∧
    (∀ x, f x ^ ((∏ x, orderOf (f x)) * ∏ y, orderOf (g y)) = 1) ∧
    (∀ y, g y ^ ((∏ x, orderOf (f x)) * ∏ y, orderOf (g y)) = 1) := by
  refine ⟨fun hf hg => Nat.mul_pos (Finset.prod_pos fun x _ => (hf x).orderOf_pos)
    (Finset.prod_pos fun y _ => (hg y).orderOf_pos), fun x => ?_, fun y => ?_⟩
  · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _)
  · exact orderOf_dvd_iff_pow_eq_one.mp (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)) _)

/-! ### Admissible multiplicities -/

/-- For finitely many nonzero functions supported in a finite set `M`, there is an integer
`t ≥ 1` such that, for a numbering `i` of `M`, no weighted sum `∑_{ρ ∈ M} t^{i(ρ)} p(ρ)`
vanishes. -/
theorem exists_good_base {ι : Type} (S : Finset ι) (p : ι → ℝ → ℂ) (M : Finset ℝ)
    (hsupp : ∀ k ∈ S, ∀ ρ ∉ M, p k ρ = 0) (hne : ∀ k ∈ S, p k ≠ 0) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ k ∈ S,
      ∑ ρ ∈ M.attach, ((t : ℂ) ^ (M.equivFin ρ : ℕ)) * p k ρ ≠ 0 := by
  classical
  set P : ι → Polynomial ℂ := fun k =>
    ∑ ρ ∈ M.attach, Polynomial.C (p k ρ) * Polynomial.X ^ (M.equivFin ρ : ℕ)
  have heval : ∀ k (z : ℂ), (P k).eval z = ∑ ρ ∈ M.attach, z ^ (M.equivFin ρ : ℕ) * p k ρ := by
    intro k z
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact Finset.sum_congr rfl fun ρ _ => mul_comm _ _
  have hP : ∀ k ∈ S, P k ≠ 0 := by
    intro k hk h0
    obtain ⟨ρ₀, hρ₀⟩ := Function.ne_iff.mp (hne k hk)
    have hm : ρ₀ ∈ M := by
      by_contra hm; exact hρ₀ (hsupp k hk ρ₀ hm)
    have hc := congrArg (fun Q : Polynomial ℂ => Q.coeff (M.equivFin ⟨ρ₀, hm⟩ : ℕ)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at hc
    rw [Finset.sum_eq_single ⟨ρ₀, hm⟩] at hc
    · simp only [if_pos] at hc; exact hρ₀ hc
    · intro ρ _ hρ
      rw [if_neg]
      intro e
      exact hρ (M.equivFin.injective (Fin.ext e.symm))
    · simp
  set Q : Polynomial ℂ := ∏ k ∈ S, P k
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr hP
  have : ∃ t : ℕ, Q.eval ((t + 1 : ℕ) : ℂ) ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hQ
    refine Polynomial.eq_zero_of_infinite_isRoot Q ?_
    have hinj : Function.Injective fun t : ℕ => ((t + 1 : ℕ) : ℂ) := by
      intro a b e; simpa using e
    exact Set.infinite_of_injective_forall_mem hinj fun t => hall t
  obtain ⟨t, ht⟩ := this
  refine ⟨t + 1, Nat.le_add_left 1 t, fun k hk => ?_⟩
  rw [Polynomial.eval_prod] at ht
  have := (Finset.prod_ne_zero_iff.mp ht) k hk
  rwa [heval] at this

/-- **Admissible multiplicities exist** on every side, for every `h`. -/
theorem exists_admissible {T : Fin l → Fin r → ℂ} (c : ChosenColours T) (h : ℕ) :
    ∃ n : ℝ → ℕ, Admissible c h n := by
  classical
  set M := Finset.univ.image (magnitude T)
  set S := (Finset.univ : Finset (TwinClass T × Fin h)).filter fun k => profile c k.1 k.2 ≠ 0
  have hsupp : ∀ k ∈ S, ∀ ρ ∉ M, profile c k.1 k.2 ρ = 0 := by
    intro k _ ρ hρ
    unfold profile
    refine Finset.sum_eq_zero fun x _ => ite_eq_right fun hx => ?_
    exact absurd (hx.2 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hρ
  obtain ⟨t, ht1, ht⟩ := exists_good_base S (fun k => profile c k.1 k.2) M hsupp
    (fun k hk => (Finset.mem_filter.mp hk).2)
  refine ⟨fun ρ => if hρ : ρ ∈ M then t ^ (M.equivFin ⟨ρ, hρ⟩ : ℕ) else 1, fun x => ?_,
    fun C d hd hne => ?_⟩
  · beta_reduce
    split_ifs <;> positivity
  · have hk : (C, (⟨d, hd⟩ : Fin h)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have e := ht _ hk
    rw [← Finset.sum_attach M]
    convert e using 2 with ρ _
    beta_reduce
    rw [dif_pos ρ.2]
    push_cast
    rfl

/-! ### Finitely many labellings -/

theorem lt_card_of_equiv {P : Type} [Fintype P] {e m : ℕ} (hm : 0 < m)
    (τ : P ≃ (Fin e → Bool) × Fin m) : e < Fintype.card P + 1 ∧ m < Fintype.card P + 1 := by
  have hc : Fintype.card P = 2 ^ e * m := by
    rw [Fintype.card_congr τ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
  have h1 : e < 2 ^ e := Nat.lt_two_pow_self
  constructor
  · rw [hc]; nlinarith
  · rw [hc]; nlinarith [Nat.one_le_two_pow (n := e)]

/-- There are finitely many labellings of two finite sets of classes. -/
theorem finite_classLabelling (P Q : Type) [Fintype P] [Fintype Q] :
    Finite (ClassLabelling P Q) := by
  classical
  set N := Fintype.card P + 1
  let f : ClassLabelling P Q → Σ k : Fin N × Fin N,
      (P ≃ (Fin k.1 → Bool) × Fin k.2) × (Q ≃ (Fin k.1 → Bool) × Fin k.2) := fun σ =>
    ⟨(⟨σ.e, (lt_card_of_equiv σ.m_pos σ.left).1⟩, ⟨σ.m, (lt_card_of_equiv σ.m_pos σ.left).2⟩),
      (σ.left, σ.right)⟩
  refine Finite.of_injective f fun σ σ' h => ?_
  obtain ⟨e, m, hm, τ, τ'⟩ := σ
  obtain ⟨e', m', hm', ρ, ρ'⟩ := σ'
  simp only [f, Sigma.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
  simp only [heq_eq_eq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rfl

/-- There are finitely many labellings of a finite set of classes by one bijection. -/
theorem finite_symLabelling (P : Type) [Fintype P] : Finite (SymLabelling P) := by
  classical
  set N := Fintype.card P + 1
  let f : SymLabelling P → Σ k : Fin N × Fin N, P ≃ (Fin k.1 → Bool) × Fin k.2 := fun σ =>
    ⟨(⟨σ.e, (lt_card_of_equiv σ.m_pos σ.equiv).1⟩, ⟨σ.m, (lt_card_of_equiv σ.m_pos σ.equiv).2⟩),
      σ.equiv⟩
  refine Finite.of_injective f fun σ σ' h => ?_
  obtain ⟨e, m, hm, τ⟩ := σ
  obtain ⟨e', m', hm', ρ⟩ := σ'
  simp only [f, Sigma.mk.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
  simp only [heq_eq_eq] at h2
  subst h2
  rfl

/-- A list of all elements of a finite type, each once. -/
theorem exists_list_all (X : Type) [Finite X] : ∃ L : List X, L.Nodup ∧ ∀ x, x ∈ L := by
  classical
  have := Fintype.ofFinite X
  exact ⟨Finset.univ.toList, Finset.nodup_toList _, fun x => by simp⟩

/-! ### Executions exist -/

/-- **Every complex table with a purification has an execution of the procedure.** -/
theorem nonempty_execution {A B : Fin l → Fin r → ℂ} (hP : IsPurification A B) :
    Nonempty (Execution A) := by
  classical
  set c := chosenColoursOut B
  set c' := chosenColoursOut (transposeTable B)
  obtain ⟨o1, o2, o3⟩ := exists_commonOrder₂ (relPhase c) (relPhase c')
  obtain ⟨n, hn⟩ := exists_admissible c ((∏ x, orderOf (relPhase c x)) *
    ∏ y, orderOf (relPhase c' y))
  obtain ⟨n', hn'⟩ := exists_admissible c' ((∏ x, orderOf (relPhase c x)) *
    ∏ y, orderOf (relPhase c' y))
  have := finite_classLabelling (TwinClass B) (TwinClass (transposeTable B))
  obtain ⟨L, hL, hL'⟩ := exists_list_all (ClassLabelling (TwinClass B) (TwinClass (transposeTable B)))
  let root : (σ : ClassLabelling (TwinClass B) (TwinClass (transposeTable B))) → Fin σ.e → ℂ :=
    fun σ j => (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c' σ j) two_pos).choose
  have hroot : ∀ σ j, root σ j ^ 2 = couplingQuotient c c' σ j := fun σ j =>
    (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c' σ j) two_pos).choose_spec
  exact ⟨{
    B := B
    purification := hP
    left := c
    right := c'
    h := _
    h_spec := fun t2 t2' => ⟨⟨o1 t2 t2', o2⟩, ⟨o1 t2 t2', o3⟩⟩
    n := n
    n' := n'
    admissible := fun _ => ⟨hn, hn'⟩
    order := L
    order_nodup := hL
    order_complete := hL'
    root := root
    root_sq := hroot
    h' := fun σ => (∏ x, orderOf (phase c c' σ (root σ) x)) *
      ∏ y, orderOf (phase' c c' σ (root σ) y)
    h'_spec := fun σ t2 t2' p2 => by
      obtain ⟨q1, q2, q3⟩ := exists_commonOrder₂ (phase c c' σ (root σ)) (phase' c c' σ (root σ))
      exact ⟨q1 (fun x => (t2 x).mul (p2.2.1 _)) (fun y => (t2' y).mul (p2.2.2 _)), q2, q3⟩ }⟩

/-- **Every complex table with a purification has an execution of the procedure for a
nonbipartite block.** -/
theorem nonempty_symmetricExecution {A B : Fin q → Fin q → ℂ} (hP : IsPurification A B) :
    Nonempty (SymmetricExecution A) := by
  classical
  set c := chosenColoursOut B
  obtain ⟨o1, o2, -⟩ := exists_commonOrder₂ (relPhase c) (relPhase c)
  obtain ⟨n, hn⟩ := exists_admissible c ((∏ x, orderOf (relPhase c x)) *
    ∏ y, orderOf (relPhase c y))
  have := finite_symLabelling (TwinClass B)
  obtain ⟨L, hL, hL'⟩ := exists_list_all (SymLabelling (TwinClass B))
  let root : (σ : SymLabelling (TwinClass B)) → Fin σ.e → ℂ :=
    fun σ j => (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c σ.both j) two_pos).choose
  have hroot : ∀ σ j, root σ j ^ 2 = couplingQuotient c c σ.both j := fun σ j =>
    (IsAlgClosed.exists_pow_nat_eq (couplingQuotient c c σ.both j) two_pos).choose_spec
  exact ⟨{
    B := B
    purification := hP
    colours := c
    h := _
    h_spec := fun t2 => ⟨o1 t2 t2, o2⟩
    n := n
    admissible := fun _ => hn
    order := L
    order_nodup := hL
    order_complete := hL'
    root := root
    root_sq := hroot
    h' := fun σ => (∏ x, orderOf (phase c c σ.both (root σ) x)) *
      ∏ y, orderOf (phase' c c σ.both (root σ) y)
    h'_spec := fun σ t2 p2 => by
      obtain ⟨q1, q2, q3⟩ := exists_commonOrder₂ (phase c c σ.both (root σ))
        (phase' c c σ.both (root σ))
      exact ⟨q1 (fun x => (t2 x).mul (p2.2.1 _)) (fun y => (t2 y).mul (p2.2.2 _)), q2, q3⟩ }⟩

/-- **Every bipartite block of algebraic numbers has an execution** on its image in `ℂ`. -/
theorem nonempty_execution_qbar {A : Fin l → Fin r → Qbar} (hA : ∀ x y, A x y ≠ 0) :
    Nonempty (Execution fun x y => qbarι (A x y)) :=
  nonempty_execution (SymPlGH.Paper.convBB_purification hA)

/-- **Every nonbipartite block of algebraic numbers has an execution** on its image in `ℂ`. -/
theorem nonempty_symmetricExecution_qbar {A : Fin q → Fin q → Qbar} (hA : ∀ x y, A x y ≠ 0)
    (symm : ∀ x y, A x y = A y x) : Nonempty (SymmetricExecution fun x y => qbarι (A x y)) :=
  nonempty_symmetricExecution (SymPlGH.Paper.convB_purification hA symm)

end SymPlGH.Paper.Stages
