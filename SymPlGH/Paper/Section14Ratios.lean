module

public import SymPlGH.Core.SUnitLedgerBasis
public import SymPlGH.Complexity.Structured.FixedIntegerDivision
public import SymPlGH.Complexity.Structured.FixedFiniteValueTable
public import SymPlGH.Complexity.Structured.FixedIntegerVectorCircuit
public import SymPlGH.Complexity.Structured.IntegerAddition
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Evaluation.Odd.Skeleton

/-!
# Ratios of entries (Section 14, after Lemma 14.37)

Let `𝔞₁, …, 𝔞_r` be fixed elements of a commutative group (the fixed elements of the number field of which all
scalars are products). The subgroup `⟨𝔞⟩` they generate has elements `𝔟₁, …, 𝔟_s` whose images form a basis of
`⟨𝔞⟩` modulo its roots of unity, and `𝔞_i = ζ_i ∏_j 𝔟_j^{e_ij}` with roots of unity `ζ_i` and integers `e_ij`
(eq. (14.torsionfree)). If a product `∏_i 𝔞_i^{m_i}` is a root of unity, it is `∏_i ζ_i^{m_i}`
(`ratios_torsionfree`).

So, for a tuple `z₀` of the support of a table and every tuple `z`, the quotient `F(z)/F(z₀)` is computed in
polynomial time, as an element of the number field written out in its fixed basis, from the exponents of `F(z)`
(or "zero") and of `F(z₀)` over the `𝔞_i`, whenever that quotient is zero or a root of unity
(`ratios_program`): the exponent differences are reduced modulo the orders of the `ζ_i`, and the product of the
`ζ_i` is read from a fixed finite table.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Ratios

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.UnitEquation
open PlanarCounting.Statement (ExactFieldPresentation)

section Group

variable {M : Type*} [CommGroup M]

theorem isOfFinOrder_prod_zpow {r : ℕ} (ζ : Fin r → M) (hζ : ∀ i, IsOfFinOrder (ζ i)) (m : Fin r → ℤ) :
    IsOfFinOrder (∏ i, ζ i ^ m i) := by
  classical
  refine Finset.prod_induction _ (fun x => IsOfFinOrder x) (fun x y hx hy => hx.mul hy) IsOfFinOrder.one ?_
  intro i _
  exact (hζ i).zpow

theorem prod_prod_zpow {r s : ℕ} (b : Fin s → M) (e : Fin r → Fin s → ℤ) (m : Fin r → ℤ) :
    ∏ i, (∏ j, b j ^ e i j) ^ m i = ∏ j, b j ^ (∑ i, m i * e i j) := by
  simp_rw [← Finset.prod_zpow, ← zpow_mul]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsum : b j ^ (∑ i, m i * e i j) = ∏ i, b j ^ (m i * e i j) :=
    map_sum (zpowersHom M (b j) |>.toAdditiveRight) (fun i => m i * e i j) Finset.univ
  rw [hsum]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_comm]

/-- **Ratios (eq. (14.torsionfree))**: for fixed elements `𝔞₁, …, 𝔞_r` there are `𝔟₁, …, 𝔟_s` in `⟨𝔞⟩` whose
images form a basis of `⟨𝔞⟩` modulo its roots of unity (no nonzero exponent vector gives a root of unity), roots of
unity `ζ_i` in `⟨𝔞⟩` and integers `e_ij` with `𝔞_i = ζ_i ∏_j 𝔟_j^{e_ij}`; and every product `∏_i 𝔞_i^{m_i}` that is a
root of unity is `∏_i ζ_i^{m_i}`. -/
theorem ratios_torsionfree {r : ℕ} (a : Fin r → M) :
    ∃ (s : ℕ) (b : Fin s → M) (ζ : Fin r → M) (e : Fin r → Fin s → ℤ),
      (∀ j, b j ∈ Subgroup.closure (Set.range a)) ∧ (∀ i, ζ i ∈ Subgroup.closure (Set.range a)) ∧
      (∀ v : Fin s → ℤ, IsOfFinOrder (∏ j, b j ^ v j) → v = 0) ∧
      (∀ i, IsOfFinOrder (ζ i)) ∧ (∀ i, a i = ζ i * ∏ j, b j ^ e i j) ∧
      ∀ m : Fin r → ℤ, IsOfFinOrder (∏ i, a i ^ m i) → ∏ i, a i ^ m i = ∏ i, ζ i ^ m i := by
  classical
  let H : Subgroup M := Subgroup.closure (Set.range a)
  have hfg : Group.FG H := by
    exact Subgroup.instIsMulFGSubtypeMemClosureOfFiniteElem (Set.range a)
  obtain ⟨s, g, indep, repr⟩ := exists_groupLedgerGenerators H
  have mem : ∀ i, a i ∈ H := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  choose v z hz hrep using fun i => repr ⟨a i, mem i⟩
  have coe_fin : ∀ x : H, IsOfFinOrder (x : M) → IsOfFinOrder x := fun x hx => by
    rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
    obtain ⟨k, hk, h⟩ := hx
    exact ⟨k, hk, Subtype.ext (by simpa using h)⟩
  have fin_coe : ∀ x : H, IsOfFinOrder x → IsOfFinOrder (x : M) := fun x hx => by
    rw [isOfFinOrder_iff_pow_eq_one] at hx ⊢
    obtain ⟨k, hk, h⟩ := hx
    exact ⟨k, hk, by simpa using congrArg Subtype.val h⟩
  refine ⟨s, fun j => (g j : M), fun i => (z i : M), v, fun j => (g j).2, fun i => (z i).2, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply indep w
    apply coe_fin
    simpa [Subgroup.val_finsetProd] using hw
  · intro i
    exact fin_coe _ (hz i)
  · intro i
    have := congrArg (fun x : H => (x : M)) (hrep i)
    simpa [Subgroup.val_finsetProd] using this
  · intro m hm
    have hζ : ∀ i, IsOfFinOrder ((z i : H) : M) := fun i => fin_coe _ (hz i)
    have ha : ∀ i, a i = (z i : M) * ∏ j, (g j : M) ^ v i j := by
      intro i
      have := congrArg (fun x : H => (x : M)) (hrep i)
      simpa [Subgroup.val_finsetProd] using this
    have split : ∏ i, a i ^ m i = (∏ i, (z i : M) ^ m i) * ∏ j, (g j : M) ^ (∑ i, m i * v i j) := by
      simp_rw [ha, mul_zpow, Finset.prod_mul_distrib, prod_prod_zpow]
    have hfree : IsOfFinOrder (∏ j, (g j : M) ^ (∑ i, m i * v i j)) := by
      have h1 := hm.mul (isOfFinOrder_prod_zpow _ hζ m).inv
      rw [split] at h1
      simpa [mul_comm, mul_assoc] using h1
    have zero : (fun j => ∑ i, m i * v i j) = 0 := by
      apply indep
      apply coe_fin
      simpa [Subgroup.val_finsetProd] using hfree
    rw [split]
    have : ∀ j, (∑ i, m i * v i j) = 0 := fun j => congrFun zero j
    simp [this]

end Group

section Program

variable (L : ExactFieldPresentation)

/-- The exponent vectors of the residues: each coordinate `i` in `[0, o_i)`. -/
def residueVectors {r : ℕ} (o : Fin r → ℕ) : List (Fin r → ℤ) :=
  (Finset.univ : Finset ((i : Fin r) → Fin (o i))).toList.map fun f i => ((f i : ℕ) : ℤ)

theorem mem_residueVectors {r : ℕ} (o : Fin r → ℕ) (w : Fin r → ℤ) (hw : ∀ i, 0 ≤ w i ∧ w i < o i) :
    w ∈ residueVectors o := by
  unfold residueVectors
  rw [List.mem_map]
  refine ⟨fun i => ⟨(w i).toNat, by have := hw i; omega⟩, by simp, ?_⟩
  funext i
  have := hw i
  simp only
  omega

/-- The exponent difference `m_i - m₀_i` reduced modulo `o_i`. -/
def residueProgram {r : ℕ} (o : Fin r → ℕ) (ho : ∀ i, 0 < o i) (i : Fin r) :
    Program ((Fin r → ℤ) × (Fin r → ℤ)) ℤ
      (prodBitEncoding (integerVectorEncoding r) (integerVectorEncoding r)) intBitEncoding :=
  (projectSecond intBitEncoding intBitEncoding).comp
    ((fixedIntegerDivModProgram (o i : ℤ) (by have := ho i; omega)).comp
      (integerSubtraction.comp
        (((integerVectorGet r i).comp (projectFirst (integerVectorEncoding r) (integerVectorEncoding r))).fanout
          ((integerVectorGet r i).comp (projectSecond (integerVectorEncoding r) (integerVectorEncoding r))))))

@[simp] theorem residueProgram_run {r : ℕ} (o : Fin r → ℕ) (ho : ∀ i, 0 < o i) (i : Fin r)
    (x : (Fin r → ℤ) × (Fin r → ℤ)) :
    (residueProgram o ho i).run x = (x.1 i - x.2 i) % (o i : ℤ) := by
  simp [residueProgram]

/-- **Ratios, as a program**: for fixed units `𝔞₁, …, 𝔞_r` of the number field there is a polynomial-time program
that, from the exponents of `F(z)` over the `𝔞_i` (or `none` for "zero") and those of `F(z₀)`, returns the quotient
`F(z)/F(z₀)` written out in the fixed basis of the field, whenever that quotient is a root of unity (and `0` for
"zero"). -/
theorem ratios_program {r : ℕ} (a : Fin r → L.Kˣ) :
    ∃ program : Program (Option (Fin r → ℤ) × (Fin r → ℤ)) L.K
        (prodBitEncoding (optionBitEncoding (integerVectorEncoding r)) (integerVectorEncoding r))
        (SymPlGH.Evaluation.Odd.fieldBits L),
      (∀ m₀, program.run (none, m₀) = 0) ∧
      ∀ m m₀, IsOfFinOrder ((∏ i, a i ^ m i) / ∏ i, a i ^ m₀ i) →
        program.run (some m, m₀) = (((∏ i, a i ^ m i) / ∏ i, a i ^ m₀ i : L.Kˣ) : L.K) := by
  classical
  obtain ⟨s, b, ζ, e, -, -, -, hζ, -, hroot⟩ := ratios_torsionfree a
  let o : Fin r → ℕ := fun i => orderOf (ζ i)
  have ho : ∀ i, 0 < o i := fun i => (hζ i).orderOf_pos
  let VE := integerVectorEncoding r
  let IE := prodBitEncoding (optionBitEncoding VE) VE
  let present : Program (Option (Fin r → ℤ) × (Fin r → ℤ)) Bool IE boolBitEncoding :=
    (optionIsSome VE).comp (projectFirst (optionBitEncoding VE) VE)
  let pair : Program (Option (Fin r → ℤ) × (Fin r → ℤ)) ((Fin r → ℤ) × (Fin r → ℤ)) IE
      (prodBitEncoding VE VE) :=
    ((optionGetD VE 0).comp (projectFirst (optionBitEncoding VE) VE)).fanout (projectSecond (optionBitEncoding VE) VE)
  let residues : Program (Option (Fin r → ℤ) × (Fin r → ℤ)) (Fin r → ℤ) IE VE :=
    vectorFixedIntegerPrograms IE r fun i => (residueProgram o ho i).comp pair
  let keys : List (Bool × (Fin r → ℤ)) := (residueVectors o).map fun w => (true, w)
  let value : Bool × (Fin r → ℤ) → L.K := fun k =>
    if k.1 then ((∏ i, ζ i ^ k.2 i : L.Kˣ) : L.K) else 0
  let table := fixedFiniteValueTableProgram (prodBitEncoding boolBitEncoding VE)
    (SymPlGH.Evaluation.Odd.fieldBits L) keys value 0
  refine ⟨table.comp (present.fanout residues), ?_, ?_⟩
  · intro m₀
    simp only [Program.comp_run, Program.fanout_run]
    rw [fixedFiniteValueTableProgram_run]
    have hnot : ((false : Bool), residues.run (none, m₀)) ∉ keys := by simp [keys]
    have : present.run (none, m₀) = false := by simp [present]
    rw [this, List.idxOf_eq_length hnot]
    simp
  · intro m m₀ hfin
    simp only [Program.comp_run, Program.fanout_run]
    have hres : residues.run (some m, m₀) = fun i => (m i - m₀ i) % (o i : ℤ) := by
      funext i
      simp [residues, pair, vectorFixedIntegerPrograms]
    have hp : present.run (some m, m₀) = true := by simp [present]
    rw [hp, hres]
    have hmem : ((true : Bool), fun i => (m i - m₀ i) % (o i : ℤ)) ∈ keys := by
      simp only [keys, List.mem_map, Prod.mk.injEq, true_and]
      refine ⟨_, mem_residueVectors o _ fun i => ?_, rfl⟩
      have hpos : (0 : ℤ) < o i := by exact_mod_cast ho i
      exact ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    rw [fixedFiniteValueTableProgram_mem _ _ _ _ _ _ hmem]
    simp only [value, ite_true]
    congr 1
    have hq : (∏ i, a i ^ m i) / ∏ i, a i ^ m₀ i = ∏ i, a i ^ (m i - m₀ i) := by
      rw [div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← zpow_neg, ← zpow_add, sub_eq_add_neg]
    rw [hq] at hfin ⊢
    rw [hroot _ hfin]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpow : ζ i ^ (o i : ℤ) = 1 := by
      rw [zpow_natCast]; exact pow_orderOf_eq_one (ζ i)
    conv_rhs => rw [← Int.emod_add_mul_ediv (m i - m₀ i) (o i : ℤ)]
    rw [zpow_add, zpow_mul, hpow, one_zpow, mul_one]

end Program

end SymPlGH.Paper.Section14Ratios
