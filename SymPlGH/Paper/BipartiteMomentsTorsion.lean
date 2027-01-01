module

public import SymPlGH.Paper.FiniteTypeCompletion
public import SymPlGH.Paper.SidedTwoTerminalTorsion

/-!
# The moments of a bipartite twinned Hadamard matrix of finite type (Corollary 7.4(iii), Lemma 10.2)

Let `Ψ` be a bipartite twinned Hadamard matrix with a choice `T` of its Hadamard factor and
phases, and let it have finite type (`FiniteTypeBlock (Matrix.of Ψ)`). For each side `s` and each
degree `d`, the moment `T.sideMoment s a d` is the `d`th power sum of the phases of the colours of
side `s` and index `a`.

* `sideMoment_hasTorsionRatios`: for each side and each degree the nonzero moments differ by
  roots of unity (Lemma 10.2, and the last clause of Corollary 7.4(iii)).
* `bipartite_oneTwoTerminals_moments`: Corollary 7.4(iii) in full: every gadget with one
  terminal, on either side, and every gadget with two terminals of one side has a torsion value,
  and for each degree the nonzero moments of one side differ by roots of unity.

The proof reads the choice in an exact field at a period `N` (`nonempty_completion`). A new
vertex joined to a terminal by `N - n` copies of the phased twin test and a neutral bundle gives
a gadget whose value at a colour of index `a` is a nonzero multiple of the `N`th power of the
moment of `a` at the degree `n` (`leftMoment_ratios_of_phaseTwin`); the value is torsion, and
so are the ratios of the moments. The right side is the left side of the exchanged data.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.TwinnedHadamardBlock

open PlanarCounting.Statement
open SymPlGH SymPlGH.TwoSorted PlanarHom SymPlGH SymPlGH.FiniteType
open scoped Classical Matrix BigOperators

variable {l r : ℕ} {Ψ : Fin l → Fin r → Qbar}

/-- Every choice for a bipartite twinned Hadamard matrix has a period. -/
theorem exists_isPeriod (T : TwinnedHadamardBlock Ψ) : ∃ ℓ, T.IsPeriod ℓ := by
  choose n hn hpow using T.rowPhase_root
  choose n' hn' hpow' using T.colPhase_root
  choose k hk hkpow using T.core_hadamard.1
  have hpos : 0 < (∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b :=
    Nat.mul_pos (Nat.mul_pos (Finset.prod_pos fun x _ => hn x) (Finset.prod_pos fun y _ => hn' y))
      (Finset.prod_pos fun a _ => Finset.prod_pos fun b _ => hk a b)
  refine ⟨2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b),
    ⟨Nat.mul_pos two_pos hpos, even_two_mul _, fun x => ?_, fun y => ?_, fun a b => ?_⟩⟩
  · obtain ⟨c, hc⟩ : n x ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ x)) _) _) _
    rw [hc, pow_mul, hpow, one_pow]
  · obtain ⟨c, hc⟩ : n' y ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ y)) _) _) _
    rw [hc, pow_mul, hpow', one_pow]
  · obtain ⟨c, hc⟩ : k a b ∣ 2 * ((∏ x, n x) * (∏ y, n' y) * ∏ a, ∏ b, k a b) :=
      Dvd.dvd.mul_left (Dvd.dvd.mul_left ((Finset.dvd_prod_of_mem _ (Finset.mem_univ b)).trans
        (Finset.dvd_prod_of_mem (fun a => ∏ b, k a b) (Finset.mem_univ a))) _) _
    rw [hc, pow_mul, hkpow, one_pow]

/-- At a period `N` the moments depend on the degree modulo `N`. -/
theorem sideMoment_mod (T : TwinnedHadamardBlock Ψ) {N : ℕ} (hN : T.IsPeriod N) (s : Fin 2)
    (a : Fin T.order) (d : ℕ) : T.sideMoment s a (d % N) = T.sideMoment s a d := by
  unfold sideMoment
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← pow_eq_pow_mod (T.colourPhase_pow hN u)]

/-- Torsion ratios pass through a field embedding. -/
theorem hasTorsionRatios_of_map {I K : Type} [Field K] (φ : K →+* Qbar) (f : I → K)
    (g : I → Qbar) (read : ∀ i, φ (f i) = g i) (torsion : HasTorsionRatios f) :
    HasTorsionRatios g := by
  intro i j hi hj
  have hi' : f i ≠ 0 := fun h => hi (by rw [← read, h, map_zero])
  have hj' : f j ≠ 0 := fun h => hj (by rw [← read, h, map_zero])
  have t : IsOfFinOrder (f i / f j) := torsion i j hi' hj'
  have t' := φ.toMonoidHom.isOfFinOrder t
  simpa [map_div₀, read] using t'

/-- **Lemma 10.2 (moments are torsion).** If a bipartite twinned Hadamard matrix has finite type,
then for each side and each degree the nonzero moments of that side differ by roots of unity. -/
theorem sideMoment_hasTorsionRatios (T : TwinnedHadamardBlock Ψ)
    (ft : FiniteTypeBlock (Matrix.of Ψ)) (s : Fin 2) (d : ℕ) :
    HasTorsionRatios fun a => T.sideMoment s a d := by
  obtain ⟨N, hN⟩ := T.exists_isPeriod
  obtain ⟨C⟩ := T.nonempty_completion hN
  have := C.nonempty_left
  have := C.nonempty_right
  have hper : C.data.period = N := C.period_eq
  let n : Fin C.data.period := ⟨d % C.data.period, Nat.mod_lt _ C.data.period_pos⟩
  have coupon : 0 < C.data.couponExponent := by rw [C.coupon_eq]; exact hN.pos
  have exponentPos : 0 < N - 1 := by have := hN.two_le; omega
  have back (s : Fin 2) (a : Fin T.order) : T.sideMoment s a n.val = T.sideMoment s a d := by
    change T.sideMoment s a (d % C.data.period) = _
    rw [hper]
    exact T.sideMoment_mod hN s a d
  fin_cases s
  · have actual := C.data.leftNativePhasedTwin_actual (T.colSize : C.field.K) (T.order : C.field.K)
      C.colSizeLive C.orderLive (N - 1) exponentPos (C.rightUnit hN) C.rightBalanced (C.rows hN)
    have ratios := C.data.leftMoment_ratios_of_phaseTwin actual (C.leftUnit hN) coupon
      (C.couponPeriodic hN) C.leftOnto (Classical.arbitrary _) (C.torsion ft) n
    exact hasTorsionRatios_of_map C.field.intoQbar _ _
      (fun a => (C.leftMoment_read a n.val).trans (back 0 a)) ratios
  · have actual := C.data.shoreExchanged.leftNativePhasedTwin_actual (T.rowSize : C.field.K)
      (T.order : C.field.K) C.rowSizeLive C.orderLive (N - 1) exponentPos (C.leftUnit hN)
      C.leftBalanced (C.columns hN)
    have ratios := C.data.shoreExchanged.leftMoment_ratios_of_phaseTwin actual (C.rightUnit hN)
      coupon (fun j i => C.couponPeriodic hN i j) C.rightOnto (Classical.arbitrary _)
      (C.data.swapped_binary_torsion (C.torsion ft)) n
    exact hasTorsionRatios_of_map C.field.intoQbar _ _
      (fun a => (C.rightMoment_read a n.val).trans (back 1 a)) ratios

/-- **Corollary 7.4(iii).** If a bipartite twinned Hadamard matrix has finite type, then every
gadget with one terminal, on either side, and every gadget with two terminals of one side has a
torsion value, and for each degree the nonzero moments of one side differ by roots of unity. -/
theorem bipartite_oneTwoTerminals_moments (T : TwinnedHadamardBlock Ψ)
    (ft : FiniteTypeBlock (Matrix.of Ψ)) :
    (∀ s : Fin 2, ∀ f ∈ blockGadgetValues (Matrix.of Ψ) (fun _ : Fin 1 => s),
        HasTorsionRatios f) ∧
      (∀ s : Fin 2, ∀ f ∈ blockGadgetValues (Matrix.of Ψ) (fun _ : Fin 2 => s),
        HasTorsionRatios f) ∧
      ∀ (s : Fin 2) (d : ℕ), HasTorsionRatios fun a => T.sideMoment s a d :=
  ⟨SymPlGH.Paper.FiniteTypeBlock.oneTerminal_torsion ft,
    SymPlGH.Paper.FiniteTypeBlock.twoTerminal_torsion ft, T.sideMoment_hasTorsionRatios ft⟩

end SymPlGH.Paper.TwinnedHadamardBlock
