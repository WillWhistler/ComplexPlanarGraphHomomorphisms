module

public import SymPlGH.Decision.Even.Exist.EvenCertAtFRT
public import SymPlGH.Paper.SharpCounts.BankField

/-!
# The replica has its entries and weights in the `ℓ`-th roots of unity

Step 2 of the proof of Theorem 42.2: the maps of the displacement wires have entries in the field of the `ℓ`-th roots
of unity, `ℓ = 2^t` the period, which contains the entries of all gadget values of the replica. At an outcome of
Lemma 45.1 the block of the replica `x ↦ (x₁, x₂, x₃, x₄)` is the product of the powers `C(xᵢ, yᵢ)^{λᵢ}`,
`λ = (1, 1, 1, 3)`, of the two-power table, an `ℓ`-th root of unity (`replica_block_pow`). A field of the frame is a
constant `c` times a product of values `0` or `ζ_ℓ^e` of the moment patterns, and is itself `0` or a `2ℓ`-th root
of unity; so `c^{2ℓ} = 1` where the field is not zero, and the field of the replica, the product of the powers
`f(xᵢ)^{λᵢ}` with `∑ λᵢ = 6`, is `0` or an `ℓ`-th root of unity (`replica_left_roots`, `replica_right_roots`).
Hence a bank of the replica has at most `3^(φ(ℓ) n'^4)` currents (`card_tableBank_le_period`), and the banks of
the two shores together have at most `3^(φ(2ℓ) n^16) = n_dis` currents (`card_tableBank_add_le`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Even.Cert SymPlGH.Decision.Run
open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH.Decision.Branch SymPlGH.Decision.Even.Bound
open SymPlGH.Decision.ReplicaDatum PlanarCounting.Statement
open scoped BigOperators
open SymPlGH.Decision.Arithmetic (sortedLam sortedLam_coprime sortedLam_pos sortedWeight sortedLam_eq)

/-- **A product of four scaled roots with the exponents `(1, 1, 1, 3)` is zero or an `M`-th root of unity**, when
the roots are zero or `M`-th roots of unity and each scaled root is zero or a `2M`-th root of unity. -/
theorem prod_scaled_roots {M : ℕ} (c : ℂ) (u : Fin 4 → ℂ) (hu : ∀ i, u i = 0 ∨ u i ^ M = 1)
    (hc : ∀ i, c * u i = 0 ∨ (c * u i) ^ (2 * M) = 1) :
    (∏ i, (c * u i) ^ sortedLam i) = 0 ∨ (∏ i, (c * u i) ^ sortedLam i) ^ M = 1 := by
  by_cases h0 : ∃ i, c * u i = 0
  · obtain ⟨i, hi⟩ := h0
    left
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact zero_pow (sortedLam_pos i).ne')
  · push Not at h0
    right
    have hu1 : ∀ i, u i ^ M = 1 := fun i => (hu i).resolve_left fun h => h0 i (by rw [h, mul_zero])
    have hc1 : c ^ (2 * M) = 1 := by
      have h := (hc 0).resolve_left (h0 0)
      rw [mul_pow, pow_mul' (u 0), hu1 0, one_pow, mul_one] at h
      exact h
    have e : (∏ i, (c * u i) ^ sortedLam i) ^ M =
        (c ^ (2 * M)) ^ 3 * u 0 ^ M * u 1 ^ M * u 2 ^ M * (u 3 ^ M) ^ 3 := by
      rw [sortedLam_eq, Fin.prod_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    rw [e, hc1, hu1, hu1, hu1, hu1]
    ring

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- A product of values `0` or `ζ_ℓ^e` of patterns is `0` or an `ℓ`-th root of unity. -/
theorem prod_patVal_roots {α : Type*} (t : ℕ) (L : List α) (g : α → Pat) (x : ℕ) :
    (L.map fun a => patVal (zetaTwo t) (g a) x).prod = 0 ∨
      (L.map fun a => patVal (zetaTwo t) (g a) x).prod ^ 2 ^ t = 1 := by
  induction L with
  | nil => right; simp
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases hf : (g a).getD x none with _ | e
    · left; simp only [patVal, hf, Option.elim, zero_mul]
    · rcases ih with h | h
      · left; rw [h, mul_zero]
      · right
        rw [mul_pow, h, mul_one]
        simp only [patVal, hf, Option.elim]
        rw [← pow_mul, mul_comm, pow_mul, zetaTwo_pow, one_pow]

/-- **The block of the replica is an `ℓ`-th root of unity.** -/
theorem replica_block_pow {P : PrimaryData F B} (hpos : ∀ i, sortedLam i ≠ 0)
    (x y : Fin (P.n ^ 4)) :
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
        ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.block x y) ^ 2 ^ P.t = 1 := by
  rw [P.frame.replicaBy_presentation_block_apply]
  show (P.cyclic.rootField 4).complexEmbedding (∏ i, (P.cyclic.rootDigits sortedLam hpos i)
    (P.frame.gaugedBlock ((digits P.n 4) x i) ((digits P.n 4) y i))) ^ 2 ^ P.t = 1
  rw [map_prod, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [P.cyclic.rootDigits_read sortedLam hpos i, ← FramedProductData.presentation_block_eq]
  show (F.complexEmbedding (P.frame.presentation.block ((digits P.n 4) x i) ((digits P.n 4) y i)) ^ sortedLam i) ^
    2 ^ P.t = 1
  have hC : ∀ a b : Fin P.n, F.complexEmbedding (P.C a b) ^ 2 ^ P.t = 1 := fun a b => by
    rw [← map_pow, P.innerRoots a b, map_one]
  rw [Primary.primaryFrame_block, ← pow_mul, mul_comm, pow_mul, hC, one_pow]

/-- **The left fields of the replica are zero or `ℓ`-th roots of unity.** -/
theorem replica_left_roots {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (hpos : ∀ i, sortedLam i ≠ 0)
    (μ : Fin (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.leftFields.length)
    (X : Fin (P.n ^ 4)) :
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
        ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.leftFields.get μ X) = 0 ∨
      (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
        ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.leftFields.get μ X) ^ 2 ^ P.t = 1 := by
  obtain ⟨ν, -, hget⟩ := P.frame.exists_replicaByLeftOrigin (P.cyclic.rootDigits sortedLam hpos) μ
  obtain ⟨ws, hws, -⟩ := frameLeft_word P ν
  obtain ⟨C, -, hsc⟩ := indLeftProd_scale hm ws
  set u : Fin P.n → ℂ := fun x => (ws.map fun m => patVal (zetaTwo P.t) (momentPat w false m.val) x.val).prod
  have hval : ∀ x, F.complexEmbedding (P.frame.presentation.leftFields.get ν x) = F.complexEmbedding C * u x := by
    intro x
    rw [hws, gradedProductTable_inducedLeft]
    exact hsc x
  have hN : P.cyclic.tagPeriod = 2 * 2 ^ P.t := by
    show 2 ^ (P.t + 1) = _
    rw [pow_succ, mul_comm]
  have hfac : ∀ i, (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      ((P.cyclic.rootDigits sortedLam hpos i) (P.frame.presentation.leftFields.get ν (digits P.n 4 X i))) =
        (F.complexEmbedding C * u (digits P.n 4 X i)) ^ sortedLam i := by
    intro i
    rw [← hval]
    exact P.cyclic.rootDigits_read sortedLam hpos i _
  have hprod : (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.leftFields.get μ X) =
        ∏ i, (F.complexEmbedding C * u (digits P.n 4 X i)) ^ sortedLam i := by
    rw [hget]
    exact (map_prod (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      _ _).trans (Finset.prod_congr rfl fun i _ => hfac i)
  rw [hprod]
  refine prod_scaled_roots _ _ (fun i => prod_patVal_roots P.t ws _ _) fun i => ?_
  rw [← hval]
  rcases P.cyclic.leftRoots ν (digits P.n 4 X i) with h | h
  · left; rw [h]; exact map_zero _
  · right; rw [hN] at h
    exact (map_pow F.complexEmbedding _ _).symm.trans ((congrArg F.complexEmbedding h).trans (map_one _))

/-- **The right fields of the replica are zero or `ℓ`-th roots of unity.** -/
theorem replica_right_roots {w : PrimCert} {P : PrimaryData F B} (hm : CertMatches w P)
    (hpos : ∀ i, sortedLam i ≠ 0)
    (μ : Fin (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.rightFields.length)
    (X : Fin (P.n ^ 4)) :
    (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
        ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.rightFields.get μ X) = 0 ∨
      (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
        ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.rightFields.get μ X) ^ 2 ^ P.t = 1 := by
  obtain ⟨ν, -, hget⟩ := P.frame.exists_replicaByRightOrigin (P.cyclic.rootDigits sortedLam hpos) μ
  obtain ⟨ws, hws, -⟩ := frameRight_word P ν
  obtain ⟨C, -, hsc⟩ := indRightProd_scale hm ws
  set u : Fin P.n → ℂ := fun x => (ws.map fun m => patVal (zetaTwo P.t) (momentPat w true m.val) x.val).prod
  have hval : ∀ x, F.complexEmbedding (P.frame.presentation.rightFields.get ν x) = F.complexEmbedding C * u x := by
    intro x
    rw [hws, gradedProductTable_inducedRight]
    exact hsc x
  have hN : P.cyclic.tagPeriod = 2 * 2 ^ P.t := by
    show 2 ^ (P.t + 1) = _
    rw [pow_succ, mul_comm]
  have hfac : ∀ i, (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      ((P.cyclic.rootDigits sortedLam hpos i) (P.frame.presentation.rightFields.get ν (digits P.n 4 X i))) =
        (F.complexEmbedding C * u (digits P.n 4 X i)) ^ sortedLam i := by
    intro i
    rw [← hval]
    exact P.cyclic.rootDigits_read sortedLam hpos i _
  have hprod : (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      ((P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.rightFields.get μ X) =
        ∏ i, (F.complexEmbedding C * u (digits P.n 4 X i)) ^ sortedLam i := by
    rw [hget]
    exact (map_prod (P.frame.replicaBy (P.cyclic.rootDigits sortedLam hpos)).presentation.field.complexEmbedding
      _ _).trans (Finset.prod_congr rfl fun i _ => hfac i)
  rw [hprod]
  refine prod_scaled_roots _ _ (fun i => prod_patVal_roots P.t ws _ _) fun i => ?_
  rw [← hval]
  rcases P.cyclic.rightRoots ν (digits P.n 4 X i) with h | h
  · left; rw [h]; exact map_zero _
  · right; rw [hN] at h
    exact (map_pow F.complexEmbedding _ _).symm.trans ((congrArg F.complexEmbedding h).trans (map_one _))

end SymPlGH.Decision.Even.Exist
