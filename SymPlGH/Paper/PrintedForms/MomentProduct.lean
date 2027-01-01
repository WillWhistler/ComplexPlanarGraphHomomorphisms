module

public import SymPlGH.Structure.Primary.FieldsPhase
public import SymPlGH.Structure.Primary.MomentLaws

/-!
# Every moment is a product

Theorem 10.1 of the paper. Let `A` be a bipartite twinned Hadamard matrix of
finite type with the Hadamard factor `H = χ ⊗ C` (an odd part `χ`, the character
table of an abelian group `Ξ` of odd order, and a two-power part `C`), and let
`μ_d` be a moment that is not zero. Then the support of `μ_d` is a product
`U × V` of a coset `U` of a subgroup of `Ξ` (of its dual, on the other side) and a
subset `V` of the two-power labels, and

  `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`

with `c_d ≠ 0`, `g_d` zero off `U` with `P`th roots of unity as values on `U`
(`P` the odd period), and `f_d` zero off `V` with `2^t`th roots of unity as
values on `V`.

* `exists_productForm`: the algebra. A table on `Fin m × Fin n` with
  rectangular support, whose `P`th power depends on the second label only and
  whose `Q`th power depends on the first label only, `P` and `Q` coprime, is
  `c g(α) f(x)` with `g^P = 1` and `f^Q = 1` on the supports.
* `MomentLaws.productForm`: the product form of every nonzero moment from the
  moment laws (`MomentLaws`), with the coset support of `g`.
* `momentProductForm`: Theorem 10.1, from the hypotheses under which the library
  proves the support laws (`momentSupport_of_binaryTorsion`) and the phase laws
  (`phaseNecessity`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper

/-- **The product form of a table** (the algebra of Theorem 10.1). Let `μ` be a
table on `Fin m × Fin n` over a field, not identically zero, whose support is the
product of its row support and its column support, such that on the support
`μ(α, x)^P` depends only on `x` and `μ(α, x)^Q` depends only on `α`, with `P` and
`Q` coprime. Then `μ(α, x) = c g(α) f(x)` with `c ≠ 0`, `g` zero exactly off the
row support and with `g^P = 1` on it, and `f` zero exactly off the column support
and with `f^Q = 1` on it. -/
theorem exists_productForm {K : Type*} [Field K] {m n : ℕ} (μ : Fin m → Fin n → K)
    {P Q : ℕ} (hcop : Nat.Coprime P Q)
    (rect : ∀ a b, μ a b ≠ 0 ↔ (∃ y, μ a y ≠ 0) ∧ ∃ x, μ x b ≠ 0)
    (colLaw : ∀ b a a', μ a b ≠ 0 → μ a' b ≠ 0 → μ a b ^ P = μ a' b ^ P)
    (rowLaw : ∀ a b b', μ a b ≠ 0 → μ a b' ≠ 0 → μ a b ^ Q = μ a b' ^ Q)
    (live : ∃ a b, μ a b ≠ 0) :
    ∃ (c : K) (g : Fin m → K) (f : Fin n → K), c ≠ 0 ∧ (∀ a b, μ a b = c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y, μ a y ≠ 0) ∧ (∀ a, g a ≠ 0 → g a ^ P = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x, μ x b ≠ 0) ∧ (∀ b, f b ≠ 0 → f b ^ Q = 1) := by
  classical
  obtain ⟨a₀, b₀, h₀⟩ := live
  set c := μ a₀ b₀ with hc
  have hU (a : Fin m) (ha : ∃ y, μ a y ≠ 0) : μ a b₀ ≠ 0 := (rect a b₀).2 ⟨ha, a₀, h₀⟩
  have hV (b : Fin n) (hb : ∃ x, μ x b ≠ 0) : μ a₀ b ≠ 0 := (rect a₀ b).2 ⟨⟨b₀, h₀⟩, hb⟩
  set u := Nat.gcdA P Q
  set v := Nat.gcdB P Q
  have bez : (P : ℤ) * u + (Q : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab P Q
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let g : Fin m → K := fun a => if ∃ y, μ a y ≠ 0 then (μ a b₀ / c) ^ ((Q : ℤ) * v) else 0
  let f : Fin n → K := fun b => if ∃ x, μ x b ≠ 0 then (μ a₀ b / c) ^ ((P : ℤ) * u) else 0
  have gPow (a : Fin m) (ha : ∃ y, μ a y ≠ 0) : (μ a b₀ / c) ^ P = 1 := by
    rw [div_pow, colLaw b₀ a a₀ (hU a ha) h₀, div_self (pow_ne_zero _ h₀)]
  have fPow (b : Fin n) (hb : ∃ x, μ x b ≠ 0) : (μ a₀ b / c) ^ Q = 1 := by
    rw [div_pow, rowLaw a₀ b b₀ (hV b hb) h₀, div_self (pow_ne_zero _ h₀)]
  refine ⟨c, g, f, h₀, fun a b => ?_, fun a => ?_, fun a ha => ?_, fun b => ?_, fun b hb => ?_⟩
  · by_cases hab : μ a b = 0
    · obtain hnot | hnot : ¬ (∃ y, μ a y ≠ 0) ∨ ¬ (∃ x, μ x b ≠ 0) := by
        by_contra h
        push Not at h
        exact (rect a b).2 h hab
      · simp [g, hab, hnot]
      · simp [f, hab, hnot]
    · have ha : ∃ y, μ a y ≠ 0 := ⟨b, hab⟩
      have hb : ∃ x, μ x b ≠ 0 := ⟨a, hab⟩
      have w0 : μ a b / c ≠ 0 := div_ne_zero hab h₀
      have e1 : (μ a b / c) ^ P = (μ a₀ b / c) ^ P := by
        rw [div_pow, div_pow, colLaw b a a₀ hab (hV b hb)]
      have e2 : (μ a b / c) ^ Q = (μ a b₀ / c) ^ Q := by
        rw [div_pow, div_pow, rowLaw a b b₀ hab (hU a ha)]
      have key : μ a b / c = (μ a b₀ / c) ^ ((Q : ℤ) * v) * (μ a₀ b / c) ^ ((P : ℤ) * u) := by
        calc μ a b / c = (μ a b / c) ^ ((P : ℤ) * u + (Q : ℤ) * v) := by rw [bez, zpow_one]
          _ = ((μ a b / c) ^ P) ^ u * ((μ a b / c) ^ Q) ^ v := by
            rw [zpow_add₀ w0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
          _ = ((μ a₀ b / c) ^ P) ^ u * ((μ a b₀ / c) ^ Q) ^ v := by rw [e1, e2]
          _ = _ := by rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
      simp only [g, f, ite_eq_left ha, ite_eq_left hb]
      rw [mul_assoc, ← key, mul_div_cancel₀ _ h₀]
  · constructor
    · intro hg
      by_contra h
      exact hg (by simp [g, h])
    · intro ha
      simp only [g, ite_eq_left ha]
      exact zpow_ne_zero _ (div_ne_zero (hU a ha) h₀)
  · have ha' : ∃ y, μ a y ≠ 0 := by
      by_contra h
      exact ha (by simp [g, h])
    simp only [g, ite_eq_left ha']
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, gPow a ha', one_zpow]
  · constructor
    · intro hf
      by_contra h
      exact hf (by simp [f, h])
    · intro hb
      simp only [f, ite_eq_left hb]
      exact zpow_ne_zero _ (div_ne_zero (hV b hb) h₀)
  · have hb' : ∃ x, μ x b ≠ 0 := by
      by_contra h
      exact hb (by simp [f, h])
    simp only [f, ite_eq_left hb']
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, fPow b hb', one_zpow]

/-- A table whose support is that of a table with coset support has coset
support. -/
theorem cosetSupport_of_support_iff {m : ℕ} {J K : Type*} [CommGroup J] [Zero K]
    {e : Fin m ≃ J} {f g : Fin m → K}
    (hfg : ∀ a, f a ≠ 0 ↔ g a ≠ 0)
    (hf : SymPlGH.TwoSorted.TwinPhaseCompletionData.CosetSupport e f) :
    SymPlGH.TwoSorted.TwinPhaseCompletionData.CosetSupport e g := by
  rcases hf with zero | ⟨a₀, H, hH⟩
  · exact .inl fun a => by
      by_contra h
      exact (hfg a).2 h (zero a)
  · exact .inr ⟨a₀, H, fun a => (hfg a).symm.trans (hH a)⟩

end SymPlGH.Paper

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Paper

variable {F : ExactFieldPresentation} {l r q m n : ℕ}
  (D : TwinPhaseCompletionData F l r q q) {row column : Fin q ≃ Fin m × Fin n}
  {G : Type} [CommGroup G]

/-- **The product form of a moment from the moment laws.** Under the moment laws
at an odd period `P` and the two-power exponent `t`, every normalized moment
`μ_d` on either side that is not zero is `μ_{(α,x)}(d) = c g(α) f(x)` with `c ≠ 0`;
`g` is zero exactly off the odd support `U` and takes `P`th roots of unity on `U`,
`f` is zero exactly off the two-power support `V` and takes `2^t`th roots of unity
on `V`; and `U` is a coset of a subgroup of the row group on the rows, of its dual
on the columns. -/
theorem MomentLaws.productForm {oddRows : Fin m ≃ G} {oddColumns : Fin m ≃ (G →* ℂˣ)}
    {P t : ℕ} (laws : D.MomentLaws row column oddRows oddColumns P t) (hP : Odd P)
    (side : Bool) (d : ℕ) (live : ∃ i, D.normalizedMomentAt side d i ≠ 0) :
    ∃ (c : F.K) (g : Fin m → F.K) (f : Fin n → F.K), c ≠ 0 ∧
      (∀ a b, D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) =
        c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y,
        D.normalizedMomentAt side d ((if side then column else row).symm (a, y)) ≠ 0) ∧
      (∀ a, g a ≠ 0 → g a ^ P = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x,
        D.normalizedMomentAt side d ((if side then column else row).symm (x, b)) ≠ 0) ∧
      (∀ b, f b ≠ 0 → f b ^ (2 ^ t : ℕ) = 1) ∧
      (side = false → CosetSupport oddRows g) ∧ (side = true → CosetSupport oddColumns g) := by
  set e := if side then column else row with he
  set μ : Fin m → Fin n → F.K := fun a b => D.normalizedMomentAt side d (e.symm (a, b)) with hμ
  obtain ⟨i, hi⟩ := live
  have live' : μ (e i).1 (e i).2 ≠ 0 := by simpa [μ] using hi
  obtain ⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ⟩ := exists_productForm μ
    (hP.coprime_two_right.pow_right t) (laws.rectangle side d)
    (laws.twoPart side d) (laws.oddPart side d) ⟨_, _, live'⟩
  refine ⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ, fun hs => ?_, fun hs => ?_⟩
  · subst hs
    refine cosetSupport_of_support_iff (fun a => ?_) (laws.leftCoset d (e i).2)
    rw [hg a]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨y, hy⟩ => ((laws.rectangle false d a (e i).2).2
      ⟨⟨y, hy⟩, ⟨_, live'⟩⟩)⟩
  · subst hs
    refine cosetSupport_of_support_iff (fun a => ?_) (laws.rightCoset d (e i).2)
    rw [hg a]
    exact ⟨fun h => ⟨_, h⟩, fun ⟨y, hy⟩ => ((laws.rectangle true d a (e i).2).2
      ⟨⟨y, hy⟩, ⟨_, live'⟩⟩)⟩

end SymPlGH.TwoSorted.TwinPhaseCompletionData

namespace SymPlGH.Paper

open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom SymPlGH.Structure.Primary SymPlGH.Evaluation.Sorted
open SymPlGH (PlanarBinaryGraphValue HasTorsionRatios)
open SymPlGH.TwoSorted SymPlGH.TwoSorted.ResidueBoundaryGadget
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open scoped Classical Matrix BigOperators

/-- **Theorem 10.1, every moment is a product.** Let `D` be the completed data of
a bipartite twinned Hadamard matrix whose actual binaries have torsion ratios,
with the Hadamard factor `χ ⊗ C` split into an odd part `A` (`A(i,j)^P = 1`, read
as the character table of an abelian group `G` of odd order) and a two-power part
`C` (`C(i,j)^{2^t} = 1`), and with finite unmarked rays. Then every normalized
moment `μ_d` on either side that is not zero is

  `μ_{(α,x)}(d) = c g(α) f(x)`, `c ≠ 0`,

where `g` is zero exactly off the odd support `U`, a coset of a subgroup of `G` on
the rows (of its dual on the columns), with `P`th roots of unity as values on `U`,
and `f` is zero exactly off the two-power support `V`, with `2^t`th roots of unity
as values on `V`. -/
theorem momentProductForm_core {F : ExactFieldPresentation} {l r q m n : ℕ}
    (D : TwinPhaseCompletionData F l r q q)
    (A : Matrix (Fin m) (Fin m) F.K) (C : Matrix (Fin n) (Fin n) F.K)
    (row column : Fin q ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (P t : ℕ)
    (qPos : 0 < q) (oddP : Odd P) (coupon : D.couponExponent = D.period)
    (reduced : D.HasReducedCore) (zeroth : Nonempty D.UniformZerothMoments)
    (periodic : ∀ i j, D.core i j ^ D.period = 1) (wide : 2 ≤ D.period)
    (hadD : (Matrix.of fun i j => F.complexEmbedding (D.core i j)).IsHadamard)
    (tensor : ∀ i j, D.core i j = A (row i).1 (column j).1 * C (row i).2 (column j).2)
    (outerRoots : ∀ i j, A i j ^ P = 1) (innerRoots : ∀ i j, C i j ^ (2 ^ t : ℕ) = 1)
    (hadC : (C.map F.complexEmbedding).IsHadamard) (oddG : Odd (Nat.card G))
    (read : ∀ i j, F.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ))
    (divides : D.period ∣ P * 2 ^ t)
    (roots : ∀ side d i, D.normalizedMomentAt side d i = 0 ∨
      D.normalizedMomentAt side d i ^ (P * 2 ^ t) = 1)
    (finite : ∀ arity (word : Fin arity → Bool),
      (unmarkedRays D.normalizedCompletedPalette word).Finite)
    (torsion : ∀ A : Matrix (Fin (l + r)) (Fin (l + r)) F.K,
      PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) A →
        HasTorsionRatios (fun p : Fin (l + r) × Fin (l + r) => A p.1 p.2))
    (twinL : PlanarBinaryGraphValue (Set.range D.nativeOrientedTable) D.leftNativeTwinIndicator)
    (twinR : PlanarBinaryGraphValue (Set.range D.shoreExchanged.nativeOrientedTable)
      D.shoreExchanged.leftNativeTwinIndicator)
    (leftOnto : Function.Surjective D.leftClass) (rightOnto : Function.Surjective D.rightClass)
    (side : Bool) (d : ℕ) (live : ∃ i, D.normalizedMomentAt side d i ≠ 0) :
    ∃ (c : F.K) (g : Fin m → F.K) (f : Fin n → F.K), c ≠ 0 ∧
      (∀ a b, D.normalizedMomentAt side d ((if side then column else row).symm (a, b)) =
        c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y,
        D.normalizedMomentAt side d ((if side then column else row).symm (a, y)) ≠ 0) ∧
      (∀ a, g a ≠ 0 → g a ^ P = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x,
        D.normalizedMomentAt side d ((if side then column else row).symm (x, b)) ≠ 0) ∧
      (∀ b, f b ≠ 0 → f b ^ (2 ^ t : ℕ) = 1) ∧
      (side = false → CosetSupport oddRows g) ∧ (side = true → CosetSupport oddColumns g) := by
  obtain ⟨rect, leftCoset, rightCoset⟩ := D.momentSupport_of_binaryTorsion A C row column
    oddRows oddColumns (N := P * 2 ^ t) (Nat.mul_pos oddP.pos (by positivity)) oddG tensor
    innerRoots read hadD qPos periodic wide roots torsion twinL twinR leftOnto rightOnto
  have laws := phaseNecessity D A C row column oddRows oddColumns P t qPos oddP coupon reduced
    zeroth periodic hadD tensor outerRoots innerRoots hadC oddG read divides roots finite rect
    leftCoset rightCoset
  exact laws.productForm D oddP side d live

end SymPlGH.Paper
