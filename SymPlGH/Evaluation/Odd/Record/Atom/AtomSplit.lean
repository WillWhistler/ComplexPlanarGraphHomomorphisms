module

public import SymPlGH.Evaluation.Odd.Record.ChargedInputsOver
public import SymPlGH.Evaluation.Odd.Record.CentralIdem
public import SymPlGH.Evaluation.Odd.Record.Member.MemberBlocks

/-!
# The record field splits the centre

Lemma 15.24 (the blocks of the members of the family; the central idempotents `1_α` of the simple
blocks of `e R`), Lemma 15.23 (the datum is read in a number field).

Over a number field the centre of the reference is a product of fields, and an atom of the central idempotents (a
nonzero central idempotent with no central idempotent below it but `0` and itself, `RecordDatum.IsAtomIdem`) need not
be one on which every central element is a scalar of the field (`RecordDatum.MinimalCentral`). It is when the unit is a
sum of nonzero central idempotents with that property (`RecordDatum.minimalCentral_of_atomCover`): an atom `a` is the
sum of the products `a e_j = c_j e_j` with `c_j ∈ {0, 1}`, so some `e_j` lies below `a` and equals it.

Such a family comes from complex minimal central idempotents summing to the unit when the field contains their entries
(`RecordDatum.minimalCentral_of_complexAtoms`): their lifts are central idempotents, and the scalar of a central
element on one of them is a ratio of entries, so it lies in the field. For the charged datum read in the record field
(`ChargedInputData.base`), whose product and unit read in `ℂ` are those of the compressed frame algebra (`emb_mul_eq`,
`unitVecC_eq`), the complex family is that of the algebraic minimal central idempotents of the compressed frame algebra
(`exists_compAtomFamily`; `ChargedInputData.minimalCentral_of_atoms`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted SymPlGH.CopyPartition

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The atoms split the centre when the unit is a sum of central idempotents that do**
(Section 15): if `1 = Σ_j e_j` with `e_j` nonzero central idempotents on each of which every central
element is a scalar,
then every atom of the central idempotents has the same property (it is one of the `e_j`). -/
theorem minimalCentral_of_atomCover (laws : R.Laws) {m : ℕ} (e : Fin m → R.Reg → L.K)
    (hc : ∀ j, R.IsCentralIdem (e j)) (h0 : ∀ j, e j ≠ 0) (hmin : ∀ j, R.MinimalCentral (e j))
    (hsum : ∑ j, e j = R.unit) {a : R.Reg → L.K} (ha : R.IsAtomIdem a) : R.MinimalCentral a := by
  classical
  choose c hcj using fun j => hmin j a ha.1.1
  have hidem : ∀ j, c j = 0 ∨ c j = 1 := by
    intro j
    have hci := (prod_central_idem laws (hc j) ha.1).2
    rw [hcj j, R.prod_smul_left, R.prod_smul_right, (hc j).2, smul_smul] at hci
    have hz : (c j * (c j - 1)) • e j = 0 := by rw [mul_sub, mul_one, sub_smul, hci, sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (sub_eq_zero.mp h')
    · exact absurd h (h0 j)
  have hsplit : a = ∑ j, c j • e j := by
    calc a = R.prod a R.unit := (R.prod_unit_right' laws a).symm
      _ = ∑ j, R.prod a (e j) := by rw [← hsum, R.prod_sum_right]
      _ = ∑ j, c j • e j := Finset.sum_congr rfl fun j _ => by
          rw [prod_comm_of_central ha.1.1 (e j), hcj j]
  have hex : ∃ j, c j = 1 := by
    by_contra hne
    apply ha.2.1
    rw [hsplit]
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases hidem j with h | h
    · rw [h, zero_smul]
    · exact absurd ⟨j, h⟩ hne
  obtain ⟨j, hj⟩ := hex
  have hle : R.prod (e j) a = e j := by rw [hcj j, hj, one_smul]
  rcases ha.2.2 (e j) (hc j) hle with h | h
  · exact absurd h (h0 j)
  · rw [← h]
    exact hmin j

/-- **The lifts of complex minimal central idempotents with entries in the field** (Section 15): for a complex
table `M` reading the product of `R` in `ℂ`, nonzero central idempotents `e_j` of `M` on each of which every central
element of `M` is a complex scalar, summing to the unit read in `ℂ`, with entries in the field, are the readings of
nonzero central idempotents `g_j` of `R` summing to the unit, on each of which every central element of `R` is a
scalar of the field: the scalar is a ratio of entries. -/
theorem exists_lift_complexAtoms (M : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hM : ∀ i ab, L.complexEmbedding (R.mul i ab) = M i ab) {m : ℕ} (e : Fin m → R.Reg → ℂ)
    (he : ∀ j, Matrix.of (fun i b => ∑ a, M i (a, b) * e j a) = Matrix.of (fun i a => ∑ b, M i (a, b) * e j b) ∧
      (fun i => ∑ x, ∑ y, M i (x, y) * e j x * e j y) = e j ∧ e j ≠ 0 ∧
      ∀ z : R.Reg → ℂ, Matrix.of (fun i b => ∑ a, M i (a, b) * z a) = Matrix.of (fun i a => ∑ b, M i (a, b) * z b) →
        ∃ c : ℂ, (fun i => ∑ x, ∑ y, M i (x, y) * z x * e j y) = c • e j)
    (hsum : ∑ j, e j = fun i => L.complexEmbedding (R.unit i))
    (hrange : ∀ j i, e j i ∈ L.complexEmbedding.range) :
    ∃ g : Fin m → R.Reg → L.K, (∀ j i, L.complexEmbedding (g j i) = e j i) ∧ (∀ j, R.IsCentralIdem (g j)) ∧
      (∀ j, g j ≠ 0) ∧ (∀ j, R.MinimalCentral (g j)) ∧ ∑ j, g j = R.unit := by
  classical
  choose g hg using fun j i => RingHom.mem_range.mp (hrange j i)
  have inj : Function.Injective L.complexEmbedding := L.complexEmbedding.injective
  have vinj : ∀ u v : R.Reg → L.K, (∀ i, L.complexEmbedding (u i) = L.complexEmbedding (v i)) → u = v :=
    fun u v h => funext fun i => inj (h i)
  have hprod : ∀ (u v : R.Reg → L.K) (i : R.Reg),
      L.complexEmbedding (R.prod u v i) = ∑ x, ∑ y, M i (x, y) * L.complexEmbedding (u x) *
        L.complexEmbedding (v y) := by
    intro u v i
    simp only [RecordDatum.prod, map_sum, map_mul, hM]
  have hleft : ∀ u : R.Reg → L.K, (R.leftMul u).map L.complexEmbedding =
      Matrix.of (fun i b => ∑ a, M i (a, b) * L.complexEmbedding (u a)) := by
    intro u
    ext i b
    simp only [Matrix.map_apply, RecordDatum.leftMul, Matrix.of_apply, map_sum, map_mul, hM]
  have hright : ∀ u : R.Reg → L.K, (R.rightMul u).map L.complexEmbedding =
      Matrix.of (fun i a => ∑ b, M i (a, b) * L.complexEmbedding (u b)) := by
    intro u
    ext i a
    simp only [Matrix.map_apply, RecordDatum.rightMul, Matrix.of_apply, map_sum, map_mul, hM]
  have hcen : ∀ u : R.Reg → L.K, R.IsCentral u ↔
      Matrix.of (fun i b => ∑ a, M i (a, b) * L.complexEmbedding (u a)) =
        Matrix.of (fun i a => ∑ b, M i (a, b) * L.complexEmbedding (u b)) := by
    intro u
    rw [← hleft, ← hright]
    exact (Matrix.map_injective inj).eq_iff.symm
  refine ⟨g, hg, fun j => ⟨?_, ?_⟩, fun j => ?_, fun j => ?_, ?_⟩
  · rw [hcen]
    simp only [hg]
    exact (he j).1
  · apply vinj
    intro i
    rw [hprod]
    simp only [hg]
    exact congrFun (he j).2.1 i
  · intro h0
    apply (he j).2.2.1
    funext i
    rw [← hg j i, h0]
    simp
  · intro z hz
    obtain ⟨c, hc⟩ := (he j).2.2.2 (fun i => L.complexEmbedding (z i)) ((hcen z).1 hz)
    obtain ⟨i0, hi0⟩ : ∃ i, e j i ≠ 0 := by
      by_contra hcon
      apply (he j).2.2.1
      funext i
      by_contra h'
      exact hcon ⟨i, h'⟩
    have hpi : ∀ i, L.complexEmbedding (R.prod z (g j) i) = c * e j i := by
      intro i
      rw [hprod]
      simp only [hg]
      exact congrFun hc i
    refine ⟨R.prod z (g j) i0 / g j i0, ?_⟩
    rw [← prod_comm_of_central hz (g j)]
    apply vinj
    intro i
    rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, hpi, hpi, hg, hg, mul_div_assoc, div_self hi0, mul_one]
  · apply vinj
    intro i
    rw [Finset.sum_apply, map_sum]
    simp only [hg]
    have h1 := congrFun hsum i
    rw [Finset.sum_apply] at h1
    exact h1

/-- **The record field splits the centre when it contains the entries of complex minimal central idempotents summing
to the unit** (Section 15): every atom of the central idempotents of `R` is one on which every
central element is a scalar of the field; it is one of the lifts of `exists_lift_complexAtoms`. -/
theorem minimalCentral_of_complexAtoms (laws : R.Laws) (M : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hM : ∀ i ab, L.complexEmbedding (R.mul i ab) = M i ab) {m : ℕ} (e : Fin m → R.Reg → ℂ)
    (he : ∀ j, Matrix.of (fun i b => ∑ a, M i (a, b) * e j a) = Matrix.of (fun i a => ∑ b, M i (a, b) * e j b) ∧
      (fun i => ∑ x, ∑ y, M i (x, y) * e j x * e j y) = e j ∧ e j ≠ 0 ∧
      ∀ z : R.Reg → ℂ, Matrix.of (fun i b => ∑ a, M i (a, b) * z a) = Matrix.of (fun i a => ∑ b, M i (a, b) * z b) →
        ∃ c : ℂ, (fun i => ∑ x, ∑ y, M i (x, y) * z x * e j y) = c • e j)
    (hsum : ∑ j, e j = fun i => L.complexEmbedding (R.unit i))
    (hrange : ∀ j i, e j i ∈ L.complexEmbedding.range) :
    ∀ a, R.IsAtomIdem a → R.MinimalCentral a := by
  obtain ⟨g, -, hc, h0, hmin, hs⟩ := exists_lift_complexAtoms M hM e he hsum hrange
  exact fun a ha => R.minimalCentral_of_atomCover laws g hc h0 hmin hs ha

/-- The left multiplication read in `ℂ`, applied to the unit read in `ℂ`. -/
theorem leftMulC_mulVec_unitC (laws : R.Laws) (x : R.Reg → L.K) :
    R.leftMulC x *ᵥ (fun i => L.complexEmbedding (R.unit i)) = fun i => L.complexEmbedding (x i) := by
  funext i
  have h := congrFun (leftMul_mulVec_unit laws x) i
  rw [← h]
  simp only [leftMulC, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- The left multiplication read in `ℂ` through a complex table of the product. -/
theorem leftMulC_eq_table (M : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hM : ∀ i ab, L.complexEmbedding (R.mul i ab) = M i ab) (x : R.Reg → L.K) :
    R.leftMulC x = Matrix.of (fun i b => ∑ a, M i (a, b) * L.complexEmbedding (x a)) := by
  ext i b
  simp only [leftMulC, Matrix.map_apply, leftMul_apply, Matrix.of_apply, map_sum, map_mul, hM]

/-- Complex left multiplication by a finite sum is the sum of the left multiplications. -/
theorem leftMulC_sum {ι : Type} (s : Finset ι) (x : ι → R.Reg → L.K) :
    R.leftMulC (∑ j ∈ s, x j) = ∑ j ∈ s, R.leftMulC (x j) := by
  ext i b
  simp only [leftMulC, Matrix.map_apply, leftMul_apply, Finset.sum_apply, Matrix.sum_apply, Finset.mul_sum, map_sum]
  exact Finset.sum_comm

/-- Complex left multiplication by `a • x` is the complex embedding of `a` times the left multiplication by `x`. -/
theorem leftMulC_smul (a : L.K) (x : R.Reg → L.K) :
    R.leftMulC (a • x) = L.complexEmbedding a • R.leftMulC x := by
  ext i b
  simp only [leftMulC, Matrix.map_apply, leftMul_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
    Finset.mul_sum, map_sum, map_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- **An element of the reference in `ℂ` is the left multiplication of the table by its value at the unit.** -/
theorem eq_table_of_mem_refAlgebra (laws : R.Laws) (M : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hM : ∀ i ab, L.complexEmbedding (R.mul i ab) = M i ab) {q : Matrix R.Reg R.Reg ℂ}
    (hq : q ∈ R.refAlgebra laws) :
    q = Matrix.of (fun i b => ∑ a, M i (a, b) * (q *ᵥ fun i => L.complexEmbedding (R.unit i)) a) := by
  change q ∈ Submodule.span ℂ (Set.range R.leftMulC) at hq
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    rw [leftMulC_mulVec_unitC laws x]
    exact leftMulC_eq_table M hM x
  | zero =>
    ext i b
    simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    ext i b
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    ext i b
    simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring

variable (R) in
/-- **The central idempotents of the reference in `ℂ` are read from the field** (Section 15): every
central idempotent `p` of the reference in `ℂ` is the left multiplication `L_z` read in `ℂ` of a central idempotent
`z` over the field. -/
def CentralIdemsFromField (laws : R.Laws) : Prop :=
  ∀ p ∈ R.refAlgebra laws, (∀ a ∈ R.refAlgebra laws, a * p = p * a) → p * p = p →
    ∃ z : R.Reg → L.K, R.IsCentral z ∧ R.prod z z = z ∧ R.leftMulC z = p

/-- **Every central idempotent of the reference in `ℂ` is read from a central idempotent over the field** when the
field contains the entries of complex minimal central idempotents summing to the unit (Section 15): a
central idempotent `p` of the reference is the sum of the readings `L_{g_j}` of the lifts with `p L_{g_j} ≠ 0`. -/
theorem exists_centralIdem_of_complexAtoms (laws : R.Laws) (M : Matrix R.Reg (R.Reg × R.Reg) ℂ)
    (hM : ∀ i ab, L.complexEmbedding (R.mul i ab) = M i ab) {m : ℕ} (e : Fin m → R.Reg → ℂ)
    (he : ∀ j, Matrix.of (fun i b => ∑ a, M i (a, b) * e j a) = Matrix.of (fun i a => ∑ b, M i (a, b) * e j b) ∧
      (fun i => ∑ x, ∑ y, M i (x, y) * e j x * e j y) = e j ∧ e j ≠ 0 ∧
      ∀ z : R.Reg → ℂ, Matrix.of (fun i b => ∑ a, M i (a, b) * z a) = Matrix.of (fun i a => ∑ b, M i (a, b) * z b) →
        ∃ c : ℂ, (fun i => ∑ x, ∑ y, M i (x, y) * z x * e j y) = c • e j)
    (hsum : ∑ j, e j = fun i => L.complexEmbedding (R.unit i))
    (hrange : ∀ j i, e j i ∈ L.complexEmbedding.range) {p : Matrix R.Reg R.Reg ℂ} (hp : p ∈ R.refAlgebra laws)
    (hpc : ∀ a ∈ R.refAlgebra laws, a * p = p * a) (hpp : p * p = p) :
    ∃ k : R.Reg → L.K, R.IsCentral k ∧ R.prod k k = k ∧ R.leftMulC k = p := by
  classical
  obtain ⟨g, hg, hc, -, -, hs⟩ := exists_lift_complexAtoms M hM e he hsum hrange
  have hEu : ∀ j, R.leftMulC (g j) *ᵥ (fun i => L.complexEmbedding (R.unit i)) = e j := fun j => by
    rw [leftMulC_mulVec_unitC laws]
    funext i
    exact hg j i
  have hEmem : ∀ j, R.leftMulC (g j) ∈ R.refAlgebra laws := fun j => Submodule.subset_span ⟨g j, rfl⟩
  have hEE : ∀ j, R.leftMulC (g j) * R.leftMulC (g j) = R.leftMulC (g j) := fun j => by
    rw [leftMulC_mul laws, (hc j).2]
  have hE0 : ∀ j, R.leftMulC (g j) ≠ 0 := fun j h => (he j).2.2.1 (by rw [← hEu j, h, Matrix.zero_mulVec])
  have hp_eq := eq_table_of_mem_refAlgebra laws M hM hp
  have hpv : ∀ v : R.Reg → ℂ, p *ᵥ v = fun i => ∑ x, ∑ y, M i (x, y) *
      (p *ᵥ fun i => L.complexEmbedding (R.unit i)) x * v y := by
    intro v
    conv_lhs => rw [hp_eq]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hw : Matrix.of (fun i b => ∑ a, M i (a, b) * (p *ᵥ fun i => L.complexEmbedding (R.unit i)) a) =
      Matrix.of (fun i a => ∑ b, M i (a, b) * (p *ᵥ fun i => L.complexEmbedding (R.unit i)) b) := by
    rw [← hp_eq]
    ext i a
    have h1 : p *ᵥ (R.leftMulC (Pi.single a 1) *ᵥ fun i => L.complexEmbedding (R.unit i)) =
        R.leftMulC (Pi.single a 1) *ᵥ (p *ᵥ fun i => L.complexEmbedding (R.unit i)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hpc _ (Submodule.subset_span ⟨_, rfl⟩)]
    rw [leftMulC_mulVec_unitC laws, leftMulC_eq_table M hM] at h1
    have h2 := congrFun h1 i
    have hδ : ∀ a' : R.Reg, L.complexEmbedding ((Pi.single a (1 : L.K) : R.Reg → L.K) a') =
        if a' = a then 1 else 0 := by
      intro a'
      by_cases h : a' = a
      · subst h
        simp
      · simp [h]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h2
    rw [h2]
    rfl
  have hpE : ∀ j, ∃ c : ℂ, p * R.leftMulC (g j) = c • R.leftMulC (g j) := by
    intro j
    obtain ⟨c, hc'⟩ := (he j).2.2.2 (p *ᵥ fun i => L.complexEmbedding (R.unit i)) hw
    refine ⟨c, ?_⟩
    have hm : p * R.leftMulC (g j) ∈ R.refAlgebra laws := (R.refAlgebra laws).mul_mem hp (hEmem j)
    have h3 : (p * R.leftMulC (g j)) *ᵥ (fun i => L.complexEmbedding (R.unit i)) = c • e j := by
      rw [← Matrix.mulVec_mulVec, hEu j, hpv]
      exact hc'
    rw [eq_table_of_mem_refAlgebra laws M hM hm, h3, leftMulC_eq_table M hM (g j)]
    ext i b
    simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, hg]
    exact Finset.sum_congr rfl fun a _ => by ring
  choose c hcE using hpE
  have hc01 : ∀ j, c j = 0 ∨ c j = 1 := by
    intro j
    have h1 : (p * R.leftMulC (g j)) * (p * R.leftMulC (g j)) = p * R.leftMulC (g j) := by
      calc (p * R.leftMulC (g j)) * (p * R.leftMulC (g j))
          = p * (R.leftMulC (g j) * p) * R.leftMulC (g j) := by simp only [Matrix.mul_assoc]
        _ = p * (p * R.leftMulC (g j)) * R.leftMulC (g j) := by rw [hpc _ (hEmem j)]
        _ = (p * p) * (R.leftMulC (g j) * R.leftMulC (g j)) := by simp only [Matrix.mul_assoc]
        _ = p * R.leftMulC (g j) := by rw [hpp, hEE j]
    rw [hcE j, Matrix.smul_mul, Matrix.mul_smul, hEE j, smul_smul] at h1
    have hz : (c j * (c j - 1)) • R.leftMulC (g j) = 0 := by rw [mul_sub, mul_one, sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (sub_eq_zero.mp h')
    · exact absurd h (hE0 j)
  let ct : Fin m → L.K := fun j => if c j = 0 then 0 else 1
  have hct : ∀ j, L.complexEmbedding (ct j) = c j := fun j => by
    rcases hc01 j with h | h
    · simp [ct, h]
    · simp [ct, h]
  have hkp : R.leftMulC (∑ j, ct j • g j) = p := by
    rw [leftMulC_sum]
    calc ∑ j, R.leftMulC (ct j • g j) = ∑ j, p * R.leftMulC (g j) :=
          Finset.sum_congr rfl fun j _ => by rw [leftMulC_smul, hct, hcE j]
      _ = p * R.leftMulC (∑ j, g j) := by rw [leftMulC_sum, Matrix.mul_sum]
      _ = p := by rw [hs, leftMulC_unit laws, Matrix.mul_one]
  have hkc : R.IsCentral (∑ j, ct j • g j) := by
    refine R.isCentral_of_comm fun w => ?_
    rw [R.prod_sum_left, R.prod_sum_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [R.prod_smul_left, R.prod_smul_right, prod_comm_of_central (hc j).1 w]
  refine ⟨∑ j, ct j • g j, hkc, ?_, hkp⟩
  have hinj : ∀ x y : R.Reg → L.K, R.leftMulC x = R.leftMulC y → x = y := fun x y h =>
    leftMul_injective laws (Matrix.map_injective L.complexEmbedding.injective h)
  apply hinj
  rw [← leftMulC_mul laws, hkp, hpp]

end RecordDatum

variable {qP : ℕ} {P : Presentation qP qP} {Rp : ResiduePalette P}
  {D : FramedProductData P Rp} {period : ℕ} [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ]
  {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {rd : ∀ a, F.Reader (chargedCarrier period V W a) (letterSort a)}

namespace ChargedInputData

variable (X : ChargedInputData D period R V W letterSort rd)

/-- **The record field splits the centre of the charged datum when it contains the entries of algebraic minimal
central idempotents of the compressed frame algebra summing to its unit** (Section 15): every
atom of the central idempotents of the datum read in the field is one on which every central element is a scalar of
the field. The product and the unit of the datum read in `ℂ` are those of the compressed frame algebra
(`emb_mul_eq`, `unitVecC_eq`). -/
theorem minimalCentral_of_atoms {m : ℕ} (e : Fin m → Fin k → ℂ)
    (he : ∀ j, CompCentral (R := R) (e j) ∧ compProd (R := R) (e j) (e j) = e j ∧ e j ≠ 0 ∧
      ∀ z, CompCentral (R := R) z → ∃ c : ℂ, compProd (R := R) z (e j) = c • e j)
    (hsum : ∑ j, e j = R.ιᴴ *ᵥ F.frameUnit sort)
    (hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range) :
    ∀ a, X.base.IsAtomIdem a → X.base.MinimalCentral a :=
  RecordDatum.minimalCentral_of_complexAtoms X.base_laws (F.compMulOf sort R.ι)
    (fun i ab => X.emb_mul_eq i ab.1 ab.2) e he
    (hsum.trans (funext fun i => X.unitVecC_eq i)) hrange

/-- **Every central idempotent of the reference of the charged datum in `ℂ` is read from the record field** when the
field contains the entries of algebraic minimal central idempotents of the compressed frame algebra summing to its
unit (Section 15): such an idempotent is a sum of some of them. -/
theorem centralIdemsFromField_of_atoms {m : ℕ} (e : Fin m → Fin k → ℂ)
    (he : ∀ j, CompCentral (R := R) (e j) ∧ compProd (R := R) (e j) (e j) = e j ∧ e j ≠ 0 ∧
      ∀ z, CompCentral (R := R) z → ∃ c : ℂ, compProd (R := R) z (e j) = c • e j)
    (hsum : ∑ j, e j = R.ιᴴ *ᵥ F.frameUnit sort)
    (hrange : ∀ j i, e j i ∈ X.L.complexEmbedding.range) :
    X.base.CentralIdemsFromField X.base_laws :=
  fun _ hp hpc hpp => RecordDatum.exists_centralIdem_of_complexAtoms X.base_laws (F.compMulOf sort R.ι)
    (fun i ab => X.emb_mul_eq i ab.1 ab.2) e he (hsum.trans (funext fun i => X.unitVecC_eq i)) hrange hp hpc hpp

end ChargedInputData

end SymPlGH.Evaluation.Odd.Record
