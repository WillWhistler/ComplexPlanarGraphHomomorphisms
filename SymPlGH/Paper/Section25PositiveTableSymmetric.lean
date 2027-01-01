module

public import SymPlGH.Paper.WordProbeHalfInsertable

@[expose] public section

attribute [local simp] Function.swap

/-!
# Lemma 25.3(b): the positive binary of a nonbipartite block, symmetric

Lemma 25.3(b) of the paper. For a nonbipartite block, with a factorisation with the sign law in
which no coupling is `±i`, there is a positive symmetric matrix `Y°`, each entry of which is
`2^{-k}` for an integer `k ≥ 0`, with `Y°(x, y) = 1` if and only if `s(y) = s(x)`; `Y°` is a
limit of binary gadget values of the symmetric matrix, and it is insertable for `Pl-GH(B̂)`.

The exponent is `k(x, y) = ∑_j [s_j(x) ≠ s_j(y)] g_j` with `g_j > 0`, symmetric in `x, y`:
`exists_wordProbe_symmetric` is the word probe with this symmetry stated.

* `exists_wordProbe_symmetric`: the symmetric word probe;
* `lemma25_3b`: Lemma 25.3(b).
-/

noncomputable section

namespace SymPlGH.Structure

open scoped BigOperators ComplexConjugate
open SymPlGH.GHStatement SymPlGH.TwoSorted

/-- **The word probe, symmetric.** For a reduced ordinary presentation of a table in the binary
graph closure of an edge, with fibres of one size over core labels and words, a table
`2^{-dist}` lies in the closure, where `dist` is symmetric and vanishes exactly on pairs of
equal words. -/
theorem exists_wordProbe_symmetric {q : ℕ} (P : Presentation q) {A : Fin q → Fin q → ℂ}
    (G : GridPresentation A) (edge : (fun p : Fin q × Fin q => A p.1 p.2) ∈ P.binaryGraphClosure)
    (ordinary : G.IsOrdinary) (reduced : G.Reduced) (inhabited : 0 < q) (t : ℕ)
    (fibre : ∀ a s, (Finset.univ.filter fun x => G.leftCore x = a ∧ G.leftWord x = s).card = t) :
    ∃ distance : Fin q → Fin q → ℕ, (∀ i j, distance i j = distance j i) ∧
      (∀ i j, distance i j = 0 ↔ G.leftWord i = G.leftWord j) ∧
      (fun ij : Fin q × Fin q => (((2⁻¹ : ℚ) ^ distance ij.1 ij.2 : ℚ) : ℂ)) ∈
        P.binaryGraphClosure := by
  classical
  obtain ⟨hcore, hword, hphase, hsymm⟩ := ordinary
  let x0 : Fin q := ⟨0, inhabited⟩
  have : Nonempty G.Core := ⟨G.leftCore x0⟩
  have tpos : t ≠ 0 := by
    rw [← fibre (G.leftCore x0) (G.leftWord x0)]
    exact (Finset.card_pos.mpr ⟨x0, by simp⟩).ne'
  have rightFibre : ∀ b u,
      (Finset.univ.filter fun y => G.rightCore y = b ∧ G.rightWord y = u).card = t := by
    rw [hcore, hword]; exact fibre
  -- The symmetric table and its closure points.
  have symmetric (x y : Fin q) : A x y = A y x := by
    rw [G.entry, G.entry, hcore, hword, hphase, wordFactor_comm]
    have := congrFun (congrFun hsymm (G.leftCore y)) (G.leftCore x)
    rw [Matrix.transpose_apply] at this
    rw [this]
    ring
  let K0value : ℂ := (Fintype.card G.Core : ℂ) * t * t * Complex.normSq G.scale
  have K0ne : K0value ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by exact_mod_cast Fintype.card_ne_zero)
      (by exact_mod_cast tpos)) (by exact_mod_cast tpos)) ?_
    exact_mod_cast (Complex.normSq_pos.mpr G.scale_ne_zero).ne'
  let K0 : ℂˣ := Units.mk0 K0value K0ne
  let Γ := ProbeGroup G K0
  let read := ProbeGroup.read G K0
  -- Step 1: the path of length three.
  let W (x y : Fin q) : ℂ := ∑ y', ∑ x', A x y' * conj (A x' y') * A x' y
  have cubic (x y : Fin q) : W x y = A x y * read (ProbeGroup.quotient G K0 x y) := by
    rw [ProbeGroup.read_quotient]
    have := cubic_entry G t t fibre rightFibre x y
    simp only [W, this]
    simp only [K0, K0value, Units.val_mk0]
    ring
  have conjugate := conj_mem_binaryGraphClosure edge
  have Wmem : (fun p : Fin q × Fin q => W p.1 p.2) ∈ P.binaryGraphClosure := by
    have series := series_mem_binaryGraphClosure (series_mem_binaryGraphClosure edge conjugate) edge
    convert series using 1
    funext p
    simp only [W, gridTableSeries, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
    rw [symmetric x' y']
  -- Step 2: the power and the character.
  let κ (j : G.Axis) : Γ := ProbeGroup.parameter G K0 j
  let h (j : G.Axis) : Γ := ProbeGroup.differentFactor G K0 j * (ProbeGroup.equalFactor G K0 j)⁻¹
  have good : ∀ j, IsOfFinOrder (κ j) → ¬ IsOfFinOrder (h j) := by
    intro j torsion ht
    have axisTorsion : IsOfFinOrder (G.axis j) := read.isOfFinOrder torsion
    have ratio := read.isOfFinOrder ht
    have value : read (h j) = (3 + (G.axis j ^ 2)⁻¹) / (3 + G.axis j ^ 2) := by
      rw [← threeRatio_of_torsion axisTorsion]
      simp only [h, map_mul, map_inv, div_eq_mul_inv]
      rfl
    rw [value] at ratio
    refine not_isOfFinOrder_threeRatio axisTorsion.pow ?_ ?_ ratio
    · intro one
      have : (G.axis j - 1) * (G.axis j + 1) = 0 := by linear_combination one
      rcases mul_eq_zero.mp this with e | e
      · exact G.axis_ne_one j (sub_eq_zero.mp e)
      · exact G.axis_ne_neg_one j (eq_neg_of_add_eq_zero_left e)
    · intro minus
      have : (G.axis j - Complex.I) * (G.axis j + Complex.I) = 0 := by
        linear_combination minus - Complex.I_sq
      rcases mul_eq_zero.mp this with e | e
      · exact (reduced j).1 (sub_eq_zero.mp e)
      · exact (reduced j).2 (eq_neg_of_add_eq_zero_left e)
  obtain ⟨Pw, Ppos, free⟩ := exists_power_not_isOfFinOrder κ h good
  obtain ⟨χ, hχ⟩ := exists_integerCharacter_of_finset
    (Finset.univ.image fun j => κ j ^ Pw * h j) (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      exact free j)
  -- Step 3: the separated table.
  let two : ℚˣ := Units.mk0 2 two_ne_zero
  let value : Γ →* ℚ := (Units.coeHom ℚ).comp ((zpowersHom ℚˣ two).comp χ)
  let ψ (g : Γ) : ℤ := Multiplicative.toAdd (χ g)
  have valueRead (g : Γ) : value g = (2 : ℚ) ^ ψ g := by
    simp only [value, MonoidHom.comp_apply, zpowersHom_apply, Units.coeHom_apply,
      Units.val_zpow_eq_zpow_val, two, Units.val_mk0, ψ]
  have valueTorsion {g : Γ} (hg : IsOfFinOrder g) : value g = 1 := by
    simp only [value, MonoidHom.comp_apply, character_eq_one_of_isOfFinOrder χ hg, map_one]
  let α (j : G.Axis) : ℤ := ψ (ProbeGroup.equalFactor G K0 j)
  let β (j : G.Axis) : ℤ := ψ (κ j ^ Pw * ProbeGroup.differentFactor G K0 j)
  have separated (j : G.Axis) : α j ≠ β j := by
    intro e
    apply hχ (κ j ^ Pw * h j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    have : κ j ^ Pw * h j = (κ j ^ Pw * ProbeGroup.differentFactor G K0 j) *
        (ProbeGroup.equalFactor G K0 j)⁻¹ := by simp only [h]; group
    rw [this, map_mul, map_inv]
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_inv]
    change β j + -α j = 0
    rw [e]; ring
  let V (x y : Fin q) : Γ := ProbeGroup.entry G K0 x y ^ Pw * ProbeGroup.quotient G K0 x y
  let Λ : ℚ := value (ProbeGroup.scale G K0) ^ Pw * value (ProbeGroup.constant G K0)
  have Λne : Λ ≠ 0 := by
    simp only [Λ, valueRead]
    exact mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ two_ne_zero)) (zpow_ne_zero _ two_ne_zero)
  have separatedRead (x y : Fin q) :
      value (V x y) = separatedTable G.leftWord Λ α β x y := by
    have gauge (g : ProbeGenerator G) (hg : IsOfFinOrder (probeGenerator G K0 g : ℂ)) :
        value (ProbeGroup.gen G K0 g) = 1 :=
      valueTorsion ((ProbeGroup.read_injective G K0).isOfFinOrder_iff.mp hg)
    have left := gauge (.inl x) (G.leftPhase_torsion x)
    have right := gauge (.inr (.inl y)) (G.rightPhase_torsion y)
    have core := gauge (.inr (.inr (.inl (G.leftCore x, G.rightCore y))))
      (G.core_torsion (G.leftCore x) (G.rightCore y))
    simp only [V, ProbeGroup.entry, ProbeGroup.quotient, map_mul, map_pow, map_prod,
      apply_ite value, map_one]
    rw [left, right, core, separatedTable, ← hword, mul_one, mul_one, mul_one, mul_pow,
      ← Finset.prod_pow, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold axisFactor
    split_ifs
    · rw [one_pow, one_mul, valueRead]
    · rw [← map_pow, ← map_mul, valueRead]
  -- The table `V` lies in the closure, and so does its specialization.
  have Vmem : (fun p : Fin q × Fin q => read (V p.1 p.2)) ∈ P.binaryGraphClosure := by
    have power := hadamard_mem_binaryGraphClosure (pow_mem_binaryGraphClosure edge (Pw - 1)) Wmem
    convert power using 1
    funext p
    simp only [V, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, cubic]
    rw [show read (ProbeGroup.entry G K0 p.1 p.2) = A p.1 p.2 from ProbeGroup.read_entry G K0 _ _]
    obtain ⟨k, hk⟩ : ∃ k, Pw = k + 1 := ⟨Pw - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ]
    ring
  have Nmem := mem_binaryGraphClosure_of_groupHom (fun p : Fin q × Fin q => V p.1 p.2) read
    ((Rat.castHom ℂ : ℚ →+* ℂ).toMonoidHom.comp value) (ProbeGroup.read_injective G K0) Vmem
  have Nread : (fun p : Fin q × Fin q => (Rat.castHom ℂ : ℚ →+* ℂ).toMonoidHom.comp value
      (V p.1 p.2)) = fun p => ((separatedTable G.leftWord Λ α β p.1 p.2 : ℚ) : ℂ) := by
    funext p
    simp only [MonoidHom.comp_apply, separatedRead]
    rfl
  rw [Nread] at Nmem
  -- Step 4: the two-step path in the `2`-adic norm.
  have Tmem := series_mem_binaryGraphClosure Nmem Nmem
  have Tread : gridTableSeries (fun p : Fin q × Fin q =>
      ((separatedTable G.leftWord Λ α β p.1 p.2 : ℚ) : ℂ))
      (fun p => ((separatedTable G.leftWord Λ α β p.1 p.2 : ℚ) : ℂ)) =
      fun p => ((∑ z, separatedTable G.leftWord Λ α β p.1 z *
        separatedTable G.leftWord Λ α β z p.2 : ℚ) : ℂ) := by
    funext p
    simp only [gridTableSeries]
    push_cast
    rfl
  rw [Tread] at Tmem
  have normMem := mem_binaryGraphClosure_of_ratHom (fun p : Fin q × Fin q =>
    ∑ z, separatedTable G.leftWord Λ α β p.1 z * separatedTable G.leftWord Λ α β z p.2) twoNorm Tmem
  obtain ⟨K, Kne, g, gpos, norm⟩ :=
    twoNorm_twoStep G.leftCore G.leftWord t tpos fibre Λ Λne α β separated
  refine ⟨fun x y => ∑ j, if G.leftWord x j = G.leftWord y j then 0 else g j,
    fun x y => Finset.sum_congr rfl fun j _ => by simp only [eq_comm],
    fun x y => twoStepDistance_eq_zero_iff gpos _ _, ?_⟩
  have scaled := smul_mem_binaryGraphClosure normMem ((K : ℂ)⁻¹)
  convert scaled using 1
  funext p
  simp only [norm]
  push_cast
  field_simp


end SymPlGH.Structure

namespace SymPlGH.Paper.PositiveTableSymmetric

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Structure
open SymPlGH.Assembly PlanarHom.Complexity PlanarHom.Complexity.MixedCode

/-- **Lemma 25.3(b).** For a nonbipartite block (a lifted symmetric edge `P` with a reduced
ordinary presentation `G`) there are integers `k(x, y) = k(y, x) ≥ 0`, zero exactly when `x` and
`y` carry the same bit vector, such that the positive symmetric matrix `Y° = 2^{-k}`, which is
`1` exactly at the pairs of equal bit vectors, lies in the binary graph closure of `P` (it is a
limit of binary gadget values of the symmetric matrix) and is insertable for `Pl-GH(B̂)`: it is
added to the edge in one exact field, and the problem of the list reduces to `Pl-GH(B̂)`. -/
theorem lemma25_3b {q : ℕ} (P : Presentation q)
    (G : GridPresentation (EdgeProblem.entry (.ordinary P)))
    (lifted : (EdgeProblem.ordinary P).Lifted) (ordinary : G.IsOrdinary) (reduced : G.Reduced) :
    ∃ k : Fin q → Fin q → ℕ, (∀ i j, k i j = k j i) ∧
      (∀ i j, k i j = 0 ↔ G.leftWord i = G.leftWord j) ∧
      (∀ i j, (2⁻¹ : ℚ) ^ k i j = 1 ↔ G.leftWord i = G.leftWord j) ∧
      (fun ij : Fin q × Fin q => (((2⁻¹ : ℚ) ^ k ij.1 ij.2 : ℚ) : ℂ)) ∈ P.binaryGraphClosure ∧
      ∃ (F : ExactFieldPresentation) (φ : P.field.K →ₐ[ℚ] F.K)
        (b : ℕ) (M : Fin b → Matrix (Fin q) (Fin q) F.K)
        (B : Fin b → Fin 1 → Fin 1 → Prop) (original probe : Fin b),
        (∀ x, F.intoQbar (φ x) = P.field.intoQbar x) ∧
        M original = (Matrix.of P.interaction.table).map φ ∧ B original 0 0 ∧ B probe 0 0 ∧
        (∀ i j, M probe i j = (((2⁻¹ : ℚ) ^ k i j : ℚ) : F.K)) ∧
        Nonempty (DomainProductQuery F.planarHomBasis M (Fin.elim0 : Fin 0 → Fin q → F.K)
          (fun _ => 1) (symmetricFullDomain q) B NoUnaryPlacement publicInputBits.toFinEncoding
          (numberFieldEncoding P.field.planarHomBasis).toFinEncoding (value P)) := by
  have inhabited : 0 < q := lifted.1
  obtain ⟨k, symm, zero, member⟩ := exists_wordProbe_symmetric P G
    (edge_mem_binaryGraphClosure P) ordinary reduced inhabited _
    (leftFibre_card G lifted.2.2.2.1 ⟨0, inhabited⟩)
  have one (i j : Fin q) : (2⁻¹ : ℚ) ^ k i j = 1 ↔ G.leftWord i = G.leftWord j := by
    rw [← zero i j]
    constructor
    · intro h
      by_contra hk
      have e := (pow_eq_one_iff_of_nonneg (by norm_num : (0 : ℚ) ≤ 2⁻¹) hk).mp h
      norm_num at e
    · intro h
      rw [h, pow_zero]
  obtain ⟨F, φ, b, M, B, original, probe, compat, old, placedOld, placedProbe, read, paid⟩ :=
    exists_paidPositiveRationalBinary P (fun i j => (2⁻¹ : ℚ) ^ k i j)
      (fun i j => by positivity) member
  exact ⟨k, symm, zero, one, member, F, φ, b, M, B, original, probe, compat, old, placedOld,
    placedProbe, read, paid⟩

end SymPlGH.Paper.PositiveTableSymmetric
