module

public import SymPlGH.Decision.Even.Open.SeedTwist
public import SymPlGH.Decision.Branch.ListedPairs
public import SymPlGH.Decision.ReplicaDatum.Statement
public import SymPlGH.Even.Direct.Seed.SeedNormalStates

/-!
# The listed pairs of the code at the replica

Theorem 42.1, test 1 (every nonzero replicated placement `f` is included with its residue `k`), and
Lemma 41.2 (the field sets of the mixed replica `D'` are the mixed replicas `R_λ(f)` with the original labels):
the field of a mark of the mixed replica frame at the digit exponents `(1,1,1,3)`, read on the replica colours, is
the sixth power of the scalar of the original field times the weighted replicated pattern (`replica_patVal`); and a
pattern that is not zero on the labels gives a replica colour where the replicated pattern is not zero
(`replicaPat_isSome_const`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Exist

open SymPlGH.TwoSorted PlanarCounting.Statement SymPlGH.Record.Direct SymPlGH.Decision.Branch
open SymPlGH.Decision.ReplicaDatum
open scoped BigOperators
open SymPlGH.Decision.Arithmetic (sortedLam sortedWeight)

/-- The product of `f` over `List.range m` is the product over `Finset.range m`. -/
alias list_prod_range := SymPlGH.Decision.Run.Sheet.list_prod_range

/-- The `i`-th digit of `a` is the base-`n` digit `Cert.digit n a i`. -/
theorem digits_val (n m : ℕ) (a : Fin (n ^ m)) (i : Fin m) : (digits n m a i).val = Cert.digit n a.val i := by
  simp [digits, Cert.digit, finFunctionFinEquiv_symm_apply_val]

/-- **The mixed replica of a field read through a pattern** is the sixth power of the scalar times the weighted
replicated pattern (the digit exponents `(1,1,1,3)` sum to `6`). -/
theorem replica_patVal {n : ℕ} {K₀ K' : Type} [Field K₀] [Field K'] (e₀ : K₀ →+* ℂ) (e' : K' →+* ℂ)
    (ψ : Fin 4 → K₀ →*₀ K') (hψ : ∀ i z, e' (ψ i z) = e₀ z ^ sortedLam i) (f : Fin n → K₀) (κ ζ : ℂ) (pat : Pat)
    (hf : ∀ x : Fin n, e₀ (f x) = κ * patVal ζ pat x.val) (a : Fin (n ^ 4)) :
    e' (∏ i, ψ i (f (digits n 4 a i))) = κ ^ 6 * (Cert.replicaPat n pat a.val).elim 0 fun e => ζ ^ e := by
  rw [map_prod, Open.replicaPat_elim, list_prod_range]
  simp_rw [hψ, hf, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← Fin.prod_univ_eq_prod_range (fun i => patVal ζ pat (Cert.digit n a.val i) ^ sortedWeight i) 4]
  simp_rw [digits_val]
  have h6 : ∑ i : Fin 4, sortedLam i = 6 := by
    simp [Fin.sum_univ_four, sortedLam, sortedWeight]
  rw [h6]
  rfl

/-- A pattern with a value at a label has a replica colour (all digits that label) where the replicated pattern is
not zero. -/
theorem replicaPat_isSome_const {n : ℕ} {pat : Pat} {x : ℕ} (hx : x < n) (hs : (pat.getD x none).isSome) :
    ∃ a < n ^ 4, (Cert.replicaPat n pat a).isSome := by
  refine ⟨((digits n 4).symm fun _ => ⟨x, hx⟩).val, ((digits n 4).symm _).isLt, ?_⟩
  have h := Open.replicaPat_elim (1 : ℂ) n pat ((digits n 4).symm fun _ => ⟨x, hx⟩).val
  rw [list_prod_range] at h
  have hd : ∀ i ∈ Finset.range 4, patVal (1 : ℂ) pat (Cert.digit n ((digits n 4).symm fun _ => ⟨x, hx⟩).val i) ^
      sortedWeight i = 1 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have e := digits_val n 4 ((digits n 4).symm fun _ => ⟨x, hx⟩) ⟨i, hi'⟩
    rw [Equiv.apply_symm_apply] at e
    rw [← e]
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hs
    show patVal (1 : ℂ) pat x ^ sortedWeight i = 1
    unfold patVal
    rw [hv]
    simp
  rw [Finset.prod_congr rfl hd, Finset.prod_const_one] at h
  cases hr : Cert.replicaPat n pat ((digits n 4).symm fun _ => ⟨x, hx⟩).val with
  | none => rw [hr] at h; simp at h
  | some _ => rfl

end SymPlGH.Decision.Even.Exist
