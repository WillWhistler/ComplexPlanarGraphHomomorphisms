module

public import SymPlGH.Paper.FiniteTypeCompletion

/-!
# The laws of a moment (Theorem 10.1)

Let `Ψ` be a bipartite twinned Hadamard matrix of finite type, with a choice
`T` of its Hadamard factor `H` and phases, at a period `N = N_odd 2^t` with
`N_odd` odd, and with `H((α,x),(β,y)) = χ(α,β) C(x,y)`, where `χ` is the
character table of an abelian group `Ξ` of odd order with `N_odd`th roots of
unity as entries and `C` is a Hadamard matrix with `2^t`th roots of unity as
entries. Every moment `μ_d` of `T` (`TwinnedHadamardBlock.sideMoment`) that is
not zero is `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)` with `c_d ≠ 0`, `g_d` zero
exactly off a coset `U` of a subgroup of `Ξ` (of its group of characters on the
right) with `N_odd`th roots of unity as values on `U`, and `f_d` zero exactly off
a set `V` with `2^t`th roots of unity as values on `V`. The support of `μ_d` is
`U × V`.

* `TwinnedHadamardBlock.Completion.moment_eq`: a moment of `T` is a nonzero
  number times the normalized moment of the completed data.
* `TwinnedHadamardBlock.momentLaws`: Theorem 10.1.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TwinnedHadamardBlock

open PlanarCounting.Statement
open SymPlGH SymPlGH.TwoSorted SymPlGH SymPlGH.FiniteType
open SymPlGH.TwoSorted.TwinPhaseCompletionData (CosetSupport)
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar} {T : TwinnedHadamardBlock Ψ}

namespace Completion

variable {N : ℕ} (C : T.Completion N)

/-- The divisor of the normalized moment at a side and a degree. -/
def divisor (side : Bool) (d : ℕ) : C.field.K :=
  if side then C.data.rightResidueDivisor (C.data.degreeResidue d)
  else C.data.leftResidueDivisor (C.data.degreeResidue d)

theorem divisor_ne_zero (side : Bool) (d : ℕ) : C.divisor side d ≠ 0 := by
  unfold divisor
  split_ifs
  · exact C.data.rightResidueDivisor_ne_zero _
  · exact C.data.leftResidueDivisor_ne_zero _

private theorem classMoment_mod {k o : ℕ} (cls : Fin k → Fin o) (θ : Fin k → C.field.K)
    {M : ℕ} (hθ : ∀ x, θ x ^ M = 1) (i : Fin o) (d : ℕ) :
    classMoment cls θ i (d % M) = classMoment cls θ i d := by
  unfold classMoment
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · conv_rhs => rw [← Nat.mod_add_div d M, pow_add, pow_mul, hθ x, one_pow, mul_one]
  · rfl

/-- **A moment of `T` is a nonzero number times the normalized moment of the
completed data.** -/
theorem moment_eq (side : Bool) (d : ℕ) (i : Fin T.order) :
    T.sideMoment (if side then 1 else 0) i d =
      C.field.intoQbar (C.divisor side d * C.data.normalizedMomentAt side d i) := by
  cases side
  · simp only [Bool.false_eq_true, ite_false, divisor, TwinPhaseCompletionData.normalizedMomentAt,
      TwinPhaseCompletionData.normalizedLeftMoment]
    rw [mul_div_cancel₀ _ (C.data.leftResidueDivisor_ne_zero _), ← C.leftMoment_read]
    congr 1
    exact (C.classMoment_mod _ _ C.data.leftPhase_pow i d).symm
  · simp only [ite_true, divisor, TwinPhaseCompletionData.normalizedMomentAt,
      TwinPhaseCompletionData.normalizedRightMoment]
    rw [mul_div_cancel₀ _ (C.data.rightResidueDivisor_ne_zero _), ← C.rightMoment_read]
    congr 1
    exact (C.classMoment_mod _ _ C.data.rightPhase_pow i d).symm

theorem moment_ne_zero_iff (side : Bool) (d : ℕ) (i : Fin T.order) :
    T.sideMoment (if side then 1 else 0) i d ≠ 0 ↔ C.data.normalizedMomentAt side d i ≠ 0 := by
  rw [C.moment_eq, map_ne_zero, mul_ne_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨C.divisor_ne_zero side d, h⟩⟩

end Completion

/-- **The moment laws from the printed hypotheses.** Under the hypotheses of
Theorem 10.1, the completed data of `T` (over a field containing the entries of
`χ` and `C`) satisfy the moment laws `MomentLaws` at the split `χ ⊗ C`: the
support of every normalized moment is a rectangle with coset odd projection,
its two-power part depends on the two-power label only, and its odd part on the
odd label only. -/
theorem exists_momentLaws (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2) :
    ∃ (C : T.Completion N) (A : Matrix (Fin m) (Fin m) C.field.K)
      (Cf : Matrix (Fin n) (Fin n) C.field.K),
      (∀ i j, C.field.intoQbar (A i j) = χ i j) ∧ (∀ x y, C.field.intoQbar (Cf x y) = Cm x y) ∧
      C.data.MomentLaws row column oddRows oddColumns oddPeriod t := by
  let S : Finset Qbar := Finset.univ.image (fun p : Fin m × Fin m => χ p.1 p.2) ∪
    Finset.univ.image (fun p : Fin n × Fin n => Cm p.1 p.2)
  obtain ⟨C, hS⟩ := T.exists_completion S hN
  have χmem (i j : Fin m) : χ i j ∈ S :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have Cmem (i j : Fin n) : Cm i j ∈ S :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  let A : Matrix (Fin m) (Fin m) C.field.K := fun i j => (hS _ (χmem i j)).choose
  let Cf : Matrix (Fin n) (Fin n) C.field.K := fun i j => (hS _ (Cmem i j)).choose
  have Aread (i j : Fin m) : C.field.intoQbar (A i j) = χ i j := (hS _ (χmem i j)).choose_spec
  have Cread (i j : Fin n) : C.field.intoQbar (Cf i j) = Cm i j := (hS _ (Cmem i j)).choose_spec
  have inj := C.intoQbar_injective
  have nPos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; exact (row ⟨0, T.order_pos⟩).2.elim0
    · exact h
  have tensorF (i j : Fin T.order) :
      C.data.core i j = A (row i).1 (column j).1 * Cf (row i).2 (column j).2 :=
    inj (by rw [map_mul, Aread, Cread, C.core_read, tensor])
  have outerF (i j : Fin m) : A i j ^ oddPeriod = 1 :=
    inj (by rw [map_pow, map_one, Aread, outerRoots])
  have innerF (i j : Fin n) : Cf i j ^ (2 ^ t : ℕ) = 1 :=
    inj (by rw [map_pow, map_one, Cread, innerRoots])
  have readF (i j : Fin m) : C.field.complexEmbedding (A i j) = (oddColumns j (oddRows i) : ℂ) := by
    rw [C.complexEmbedding_eq, Aread, read]
  have hadCF : (Cf.map C.field.complexEmbedding).IsHadamard := by
    let φ := SymPlGH.Bridge.qbarComplexEmbedding
    have Ltors (a b : Fin n) : (Cm.map φ) a b ^ (2 ^ t) = 1 := by
      rw [Matrix.map_apply, ← map_pow, innerRoots a b, map_one]
    exact SymPlGH.Structure.Primary.hadamard_of_gauge (by positivity) nPos Cf (Cm.map φ)
      (IsButsonHadamard.map φ hadC) Ltors (fun _ => 1) (fun _ => 1)
      (fun _ => one_pow _) (fun _ => one_pow _)
      (fun a b => by rw [C.complexEmbedding_eq, Cread]; simp [φ])
  have roots (side' : Bool) (d' : ℕ) (i : Fin T.order) :
      C.data.normalizedMomentAt side' d' i = 0 ∨
        C.data.normalizedMomentAt side' d' i ^ (oddPeriod * 2 ^ t) = 1 := by
    rw [← period]; exact C.roots hN ft side' d' i
  have periodic : ∀ i j, C.data.core i j ^ C.data.period = 1 := C.periodic hN
  have wide : 2 ≤ C.data.period := by rw [C.period_eq]; exact hN.two_le
  have divides : C.data.period ∣ oddPeriod * 2 ^ t := by rw [C.period_eq, period]
  obtain ⟨rect, leftCoset, rightCoset⟩ := C.data.momentSupport_of_binaryTorsion A Cf row column
    oddRows oddColumns (N := oddPeriod * 2 ^ t) (Nat.mul_pos oddPeriodOdd.pos (by positivity)) oddG
    tensorF innerF readF (C.hadamard hN) T.order_pos periodic wide roots (C.torsion ft)
    (C.twinLeft hN) (C.twinRight hN) C.leftOnto C.rightOnto
  exact ⟨C, A, Cf, Aread, Cread, SymPlGH.Evaluation.Sorted.phaseNecessity C.data A Cf row column
    oddRows oddColumns oddPeriod t T.order_pos oddPeriodOdd (C.coupon_eq.trans C.period_eq.symm)
    (C.reduced hN) C.zeroth periodic (C.hadamard hN) tensorF outerF innerF hadCF oddG readF divides
    roots (fun _ word => C.finiteRays hN ft word) rect leftCoset rightCoset⟩

/-- **Theorem 10.1, the laws of a moment.** Let `Ψ` be a bipartite twinned
Hadamard matrix of finite type, with a choice `T` of its Hadamard factor and
phases, at a period `N = N_odd 2^t` with `N_odd` odd. Let the Hadamard factor be
`H((α,x),(β,y)) = χ(α,β) C(x,y)` through the bijections `row`, `column` of its
rows and columns with pairs, where `χ` is the character table of an abelian group
`Ξ` of odd order (rows `oddRows`, columns the characters `oddColumns`) with
`N_odd`th roots of unity as entries, and `C` is a Hadamard matrix with `2^t`th
roots of unity as entries. Let `μ_d` be a moment of `T` on either side that is
not zero. Then

  `μ_{(α,x)}(d) = c_d g_d(α) f_d(x)`, `c_d ≠ 0`,

where `g_d` is zero exactly off the set `U` of the `α` in the support of `μ_d`,
a coset of a subgroup of `Ξ` on the left (of its group of characters on the
right), with `N_odd`th roots of unity as values on `U`, and `f_d` is zero exactly
off the set `V` of the `x` in the support of `μ_d`, with `2^t`th roots of unity
as values on `V`; so the support of `μ_d` is `U × V`. -/
theorem momentLaws (ft : FiniteTypeBlock (Matrix.of Ψ)) {N : ℕ} (hN : T.IsPeriod N)
    {oddPeriod t : ℕ} (oddPeriodOdd : Odd oddPeriod) (period : N = oddPeriod * 2 ^ t)
    {m n : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar) (Cm : Matrix (Fin n) (Fin n) Qbar)
    (row column : Fin T.order ≃ Fin m × Fin n) {G : Type} [CommGroup G] [Fintype G]
    (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ)) (oddG : Odd (Nat.card G))
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    (outerRoots : ∀ i j, χ i j ^ oddPeriod = 1)
    (hadC : IsButsonHadamard Cm) (innerRoots : ∀ i j, Cm i j ^ (2 ^ t : ℕ) = 1)
    (tensor : ∀ i j, T.core i j = χ (row i).1 (column j).1 * Cm (row i).2 (column j).2)
    (side : Bool) (d : ℕ) (live : ∃ i, T.sideMoment (if side then 1 else 0) i d ≠ 0) :
    ∃ (c : Qbar) (g : Fin m → Qbar) (f : Fin n → Qbar), c ≠ 0 ∧
      (∀ a b, T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, b)) d =
        c * g a * f b) ∧
      (∀ a, g a ≠ 0 ↔ ∃ y,
        T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (a, y)) d ≠ 0) ∧
      (∀ a, g a ≠ 0 → g a ^ oddPeriod = 1) ∧
      (∀ b, f b ≠ 0 ↔ ∃ x,
        T.sideMoment (if side then 1 else 0) ((if side then column else row).symm (x, b)) d ≠ 0) ∧
      (∀ b, f b ≠ 0 → f b ^ (2 ^ t : ℕ) = 1) ∧
      (side = false → CosetSupport oddRows g) ∧ (side = true → CosetSupport oddColumns g) := by
  obtain ⟨C, A, Cf, Aread, Cread, laws⟩ := exists_momentLaws ft hN oddPeriodOdd period χ Cm row column oddRows oddColumns oddG read
    outerRoots hadC innerRoots tensor
  obtain ⟨i₀, hi₀⟩ := live
  have live' : ∃ i, C.data.normalizedMomentAt side d i ≠ 0 :=
    ⟨i₀, (C.moment_ne_zero_iff side d i₀).1 hi₀⟩
  obtain ⟨c, g, f, hc, hprod, hg, hgP, hf, hfQ, cosL, cosR⟩ :=
    laws.productForm C.data oddPeriodOdd side d live'
  let ι := C.field.intoQbar
  have gsupp (a : Fin m) : ι (g a) ≠ 0 ↔ g a ≠ 0 := map_ne_zero ι
  have fsupp (b : Fin n) : ι (f b) ≠ 0 ↔ f b ≠ 0 := map_ne_zero ι
  refine ⟨ι (C.divisor side d * c), fun a => ι (g a), fun b => ι (f b),
    (map_ne_zero ι).2 (mul_ne_zero (C.divisor_ne_zero side d) hc), fun a b => ?_,
    fun a => ?_, fun a ha => ?_, fun b => ?_, fun b hb => ?_, fun hs => ?_, fun hs => ?_⟩
  · rw [C.moment_eq, hprod a b]
    simp only [ι, map_mul]
    ring
  · rw [gsupp, hg a]
    exact exists_congr fun y => (C.moment_ne_zero_iff side d _).symm
  · rw [← map_pow, hgP a ((gsupp a).1 ha), map_one]
  · rw [fsupp, hf b]
    exact exists_congr fun x => (C.moment_ne_zero_iff side d _).symm
  · rw [← map_pow, hfQ b ((fsupp b).1 hb), map_one]
  · rcases cosL hs with zero | ⟨a₀, H, hH⟩
    · exact .inl fun a => by show ι (g a) = 0; rw [zero a, map_zero]
    · exact .inr ⟨a₀, H, fun a => (gsupp a).trans (hH a)⟩
  · rcases cosR hs with zero | ⟨a₀, H, hH⟩
    · exact .inl fun a => by show ι (g a) = 0; rw [zero a, map_zero]
    · exact .inr ⟨a₀, H, fun a => (gsupp a).trans (hH a)⟩

end SymPlGH.Paper.TwinnedHadamardBlock
