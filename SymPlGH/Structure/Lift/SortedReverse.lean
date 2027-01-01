module

public import SymPlGH.Structure.Lift.SortedLiftProps
public import SymPlGH.Structure.Lift.PowerSpecialization

@[expose] public section

attribute [local simp] Function.swap

/-!
# The reverse direction of the sorted lift

Lemma 20.5 in sorted mode, by the argument of `OrdinaryReverse`:
raise the positive parts of all entries to the power `s + 1`. For `s` large
both bases `b^{s+1}` are regular, so the one-shore queries at the
regular base (`liftToRegularFiniteQuery`, twice, with transposes) return
from the raised lift to the raised edge, and the raising homomorphism and its
inverse on the image connect the raised objects with the original ones.
Zero entries of the symmetric blocks have modulus zero.
-/

noncomputable section

namespace SymPlGH.Structure

open SymPlGH.Structure.Tools
open scoped BigOperators

section Unscaled

variable {I K : Type} [Fintype I] [Field K] [Algebra ℚ K]
variable {ι : K →+* ℂ} {e : I → K} {ρ : I → ℚ}

/-- The inverse of raising is a zero-preserving specialization, zeros allowed. -/
theorem specialization_unscaled_nonneg (norm : ∀ i, ‖ι (e i)‖ = (ρ i : ℝ))
    (nonneg : ∀ i, 0 ≤ ρ i) (s : ℕ) : IsZeroPreservingSpecialization (scaledEntries e ρ s) e := by
  have normScaled : ∀ i, ‖ι (scaledEntries e ρ s i)‖ = ((ρ i ^ (s + 1) : ℚ) : ℝ) := by
    intro i
    unfold scaledEntries
    rw [map_mul, norm_mul, norm, show ι (algebraMap ℚ K (ρ i ^ s)) = ((ρ i ^ s : ℚ) : ℂ) from
      eq_ratCast (ι.comp (algebraMap ℚ K)) _]
    have : ((ρ i ^ s : ℚ) : ℂ) = (((ρ i ^ s : ℚ) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by exact_mod_cast pow_nonneg (nonneg i) s)]
    push_cast
    ring
  refine ⟨fun i h => ?_, fun m n hne same => ?_⟩
  · unfold scaledEntries at h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · have hρ : ρ i ^ s = 0 := by
        by_contra ne
        exact (map_ne_zero (algebraMap ℚ K)).mpr ne h
      have hρ0 : ρ i = 0 := pow_eq_zero_iff'.mp hρ |>.1
      have : ‖ι (e i)‖ = 0 := by rw [norm, hρ0]; simp
      exact (map_eq_zero_iff ι ι.injective).mp (norm_eq_zero.mp this)
  · have mod := moduli_eq normScaled same
    have mod' : ∏ i, ρ i ^ m i = ∏ i, ρ i ^ n i := by
      have pm : 0 ≤ ∏ i, ρ i ^ m i := Finset.prod_nonneg fun i _ => pow_nonneg (nonneg i) _
      have pn : 0 ≤ ∏ i, ρ i ^ n i := Finset.prod_nonneg fun i _ => pow_nonneg (nonneg i) _
      refine (pow_left_inj₀ pm pn (Nat.succ_ne_zero s)).mp ?_
      simpa only [← pow_mul, ← Finset.prod_pow, mul_comm] using mod
    rw [prod_scaled] at hne
    have nz : algebraMap ℚ K ((∏ i, ρ i ^ m i) ^ s) ≠ 0 := right_ne_zero_of_mul hne
    rw [prod_scaled, prod_scaled, mod'] at same
    exact mul_right_cancel₀ (by rwa [mod'] at nz) same

end Unscaled

/-- A property of corresponding entries passes to the symmetric blocks. -/
theorem symmetricBlock_rel {α β : Type} [Zero α] [Zero β] {l r : ℕ} (Q : α → β → Prop)
    (B : Fin l → Fin r → α) (C : Fin l → Fin r → β) (h : ∀ a b, Q (B a b) (C a b))
    (h0 : Q 0 0) (i j : Fin (l + r)) :
    Q (SymPlGH.TwoSorted.symmetricBlock B i j) (SymPlGH.TwoSorted.symmetricBlock C i j) := by
  unfold SymPlGH.TwoSorted.symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp only <;> first
    | exact h _ _ | exact h0

/-- Raising commutes with the symmetric block. -/
theorem symmetricBlock_scaled {K : Type} [Field K] [Algebra ℚ K] {l r : ℕ}
    (T : Fin l → Fin r → K) (m : Fin l → Fin r → ℚ) (s : ℕ) (i j : Fin (l + r)) :
    SymPlGH.TwoSorted.symmetricBlock (fun a b => T a b * algebraMap ℚ K (m a b ^ s)) i j =
      SymPlGH.TwoSorted.symmetricBlock T i j *
        algebraMap ℚ K (SymPlGH.TwoSorted.symmetricBlock m i j ^ s) := by
  unfold SymPlGH.TwoSorted.symmetricBlock
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp

end SymPlGH.Structure


namespace SymPlGH.Structure.SortedLift

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.TwoSorted SymPlGH.Assembly
  SymPlGH.Structure.Tools
open scoped BigOperators Classical

namespace Shore

variable {l r : ℕ} (S : Shore l r) (H : ℕ)

/-- For all large enough `m`, every nonzero profile row gives a nonzero power sum of the level
    ratios. -/
theorem exists_regular_power : ∃ N : ℕ, ∀ m ≥ N, ∀ r' : Fin H, S.p H r' ≠ 0 →
    ∑ a, S.ι (S.p H r' a) * (((S.b a : ℚ) : ℝ) : ℂ) ^ m ≠ 0 := by
  have all : ∀ᶠ m in Filter.atTop, ∀ r' : Fin H, S.p H r' ≠ 0 →
      ∑ a, S.ι (S.p H r' a) * (((S.b a : ℚ) : ℝ) : ℂ) ^ m ≠ 0 := by
    rw [Filter.eventually_all]
    intro r'
    by_cases hr : S.p H r' = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hr h
    · have ne : (fun a => S.ι (S.p H r' a)) ≠ 0 := by
        intro h0
        apply hr
        funext a
        have := congrFun h0 a
        simp only [Pi.zero_apply] at this ⊢
        exact (map_eq_zero_iff _ S.ι.injective).mp this
      exact (eventually_powerSum_ne_zero (fun a => ((S.b a : ℚ) : ℝ))
        (fun a => by exact_mod_cast S.b_pos a)
        (fun a a' h => S.b_injective (by simp only at h; exact_mod_cast h))
        _ ne).mono fun _ h _ => h
  exact Filter.eventually_atTop.mp all

/-- The degree zero coefficients of each class have nonzero sum. -/
theorem coefK_zero_sum (i : Fin S.c) : ∑ a, S.coefK i 0 a ≠ 0 := by
  have hcount : ∑ a, S.coefK i 0 a =
      ((Finset.univ.filter (fun x => S.classIdx x = i)).card : S.F.K) := by
    simp only [coefK_eq_sum, pow_zero]
    rw [Finset.sum_comm]
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : S.classIdx x = i
    · simp [hx]
    · simp [hx]
  rw [hcount]
  intro h
  have := congrArg S.ι h
  rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
  exact (Finset.card_pos.mpr ⟨S.mem i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.classIdx_mem i⟩⟩).ne'
    this

variable {H} (dvd : S.period ∣ H) (hH : 0 < H)

/-- If the profile power sums are nonzero from some exponent on, the chart at every larger exponent
    has a regular base. -/
theorem regular {N : ℕ}
    (hN : ∀ m ≥ N, ∀ r' : Fin H, S.p H r' ≠ 0 →
      ∑ a, S.ι (S.p H r' a) * (((S.b a : ℚ) : ℝ) : ℂ) ^ m ≠ 0) (s : ℕ) (hs : N ≤ s) :
    (S.chart dvd hH (s + 1)).RegularBase (fun a => S.alg (S.b a ^ (s + 1))) := by
  intro d ⟨a0, ha0⟩
  change ∑ a, S.p H ⟨d % H, _⟩ a * S.alg (S.b a ^ (s + 1)) ^ d ≠ 0
  set r' : Fin H := ⟨d % H, Nat.mod_lt _ hH⟩
  have active : S.p H r' ≠ 0 := fun h => ha0 (congrFun h a0)
  rcases Nat.eq_zero_or_pos d with rfl | dpos
  · simp only [pow_zero, mul_one]
    have act : S.Active r'.val := by
      by_contra h
      apply active
      funext a
      simp [p, h]
    have hp : ∀ a, S.p H r' a = S.coefK (S.ref r'.val act).1 r'.val a := fun a => by simp [p, act]
    simp only [hp]
    have : r'.val = 0 := by simp [r']
    have key := S.coefK_zero_sum (S.ref r'.val act).1
    rw [← this] at key
    exact key
  · intro h
    have spec := hN ((s + 1) * d)
      (le_trans (le_trans hs (Nat.le_succ _)) (Nat.le_mul_of_pos_right _ dpos)) r' active
    apply spec
    have := congrArg S.ι h
    rw [map_sum, map_zero] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_mul, map_pow, ι_alg, pow_mul]
    push_cast
    rfl

end Shore

namespace Shore

variable {l r : ℕ} (S : Shore l r)

/-- The embedded phase ratios have modulus one. -/
theorem norm_ι_ξ (x : Fin l) : ‖S.ι (S.ξ x)‖ = 1 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.mp (S.ι_ξ_torsion x)
  exact Complex.norm_eq_one_of_pow_eq_one h hn.ne'

/-- For all large `k`, the power condition holds. -/
theorem eventually_powerOK (H : ℕ) : ∀ᶠ k in Filter.atTop, S.PowerOK H k := by
  rw [show S.PowerOK H = fun k => ∀ r' : Fin H, S.p H r' ≠ 0 →
    ∑ a, S.ι (S.p H r' a) * ((S.value a : ℝ) : ℂ) ^ k ≠ 0 from rfl, Filter.eventually_all]
  intro r'
  by_cases hr : S.p H r' = 0
  · exact Filter.Eventually.of_forall fun _ h => absurd hr h
  · have ne : (fun a => S.ι (S.p H r' a)) ≠ 0 := by
      intro h0
      apply hr
      funext a
      have := congrFun h0 a
      simp only [Pi.zero_apply] at this ⊢
      exact (map_eq_zero_iff _ S.ι.injective).mp this
    exact (eventually_powerSum_ne_zero (fun a => ((S.value a : ℚ) : ℝ))
      (fun a => by exact_mod_cast S.value_pos a)
      (fun a a' h => S.value_injective (by simp only at h; exact_mod_cast h))
      _ ne).mono fun _ h _ => h

end Shore

namespace Input

variable {l r : ℕ} (I : Input l r)

/-- Some positive power is admissible for the sorted lift. -/
theorem exists_powerOK : ∃ k, 0 < k ∧ I.PowerOK k := by
  obtain ⟨k, hk, pos⟩ := ((I.rows.eventually_powerOK I.H).and
    ((I.cols.eventually_powerOK I.H).and (Filter.eventually_gt_atTop 0))).exists
  exact ⟨k, pos.2, hk, pos.1⟩

variable (k : ℕ)

/-- The modulus of an entry of the lift. -/
def modQ (i : Fin (Fintype.card (I.rows.Copies k))) (j : Fin (Fintype.card (I.cols.Copies k))) : ℚ :=
  I.rows.unit (I.EL k i) * I.cols.unit (I.ER k j) * I.rows.ρ (I.rows.o (I.EL k i)) (I.cols.o (I.ER k j))

/-- The rational moduli are nonnegative. -/
theorem modQ_nonneg (i j) : 0 ≤ I.modQ k i j :=
  (mul_pos (mul_pos (I.rows.unit_pos _) (I.cols.unit_pos _)) (I.rows.ρ_pos _ _)).le

/-- The lift block at exponent `s + 1`, read in the field of the edge. -/
def liftBlock (s : ℕ) (i : Fin (Fintype.card (I.rows.Copies k)))
    (j : Fin (Fintype.card (I.cols.Copies k))) : I.F.K := (I.liftPres k s).block i j

/-- The raised lift block is the base block times the power of the modulus. -/
theorem liftPres_raised (s : ℕ) (i j) :
    I.liftBlock k s i j = I.liftBlock k 0 i j * algebraMap ℚ I.F.K (I.modQ k i j ^ s) := by
  unfold liftBlock
  rw [I.liftPres_block, I.liftPres_block]
  unfold core modQ
  rw [I.rows_o_mem, I.cols_o_mem, I.rows.u_classIdx, I.cols.u_classIdx]
  simp only [Shore.alg, map_mul, map_pow, pow_zero, map_one, mul_one, mul_pow]
  ring

/-- The lift block entries have the rational moduli as absolute values. -/
theorem norm_liftPres (i j) :
    ‖I.F.complexEmbedding ((I.liftPres k 0).block i j)‖ = (I.modQ k i j : ℝ) := by
  rw [I.liftPres_block]
  unfold core modQ
  rw [I.rows_o_mem, I.cols_o_mem, I.rows.u_classIdx, I.cols.u_classIdx]
  simp only [map_mul, norm_mul, pow_zero, map_one, mul_one, zero_add, pow_one]
  simp only [EL, ER]
  have n1 := I.rows.norm_ι_ξ (I.rows.E k (I.copiesL k) i)
  have n2 := I.cols.norm_ι_ξ (I.cols.E k (I.copiesR k) j)
  have na := I.rows.norm_A (I.rows.o (I.rows.E k (I.copiesL k) i))
    (I.cols.o (I.cols.E k (I.copiesR k) j))
  have u1 : ‖I.F.complexEmbedding (I.rows.alg (I.rows.unit (I.rows.E k (I.copiesL k) i)))‖ =
      (I.rows.unit (I.rows.E k (I.copiesL k) i) : ℝ) := by
    rw [show I.F.complexEmbedding (I.rows.alg _) = _ from I.rows.ι_alg _]
    have : ((I.rows.unit (I.rows.E k (I.copiesL k) i) : ℚ) : ℂ) = (((I.rows.unit (I.rows.E k (I.copiesL k) i) : ℚ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast I.rows.unit_pos _)]
  have u2 : ‖I.F.complexEmbedding (I.cols.alg (I.cols.unit (I.cols.E k (I.copiesR k) j)))‖ =
      (I.cols.unit (I.cols.E k (I.copiesR k) j) : ℝ) := by
    rw [show I.F.complexEmbedding (I.cols.alg _) = _ from I.cols.ι_alg _]
    have : ((I.cols.unit (I.cols.E k (I.copiesR k) j) : ℚ) : ℂ) = (((I.cols.unit (I.cols.E k (I.copiesR k) j) : ℚ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by exact_mod_cast I.cols.unit_pos _)]
  rw [u1, u2, n1, n2, na]
  push_cast
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 20.5, sorted mode: one query back from the raised lift to the
raised edge, at the regular raised bases. -/
def reverseQuery (s : ℕ)
    (regularL : (I.L (s + 1)).RegularBase (fun a => I.rows.alg (I.rows.b a ^ (s + 1))))
    (regularR : (I.R (s + 1)).RegularBase (fun a => I.cols.alg (I.cols.b a ^ (s + 1)))) :
    PublicFiniteQuery (I.liftPres k s).symmetricBlockPresentation
      (pairedAmplitudePresentation (I.L (s + 1)) (I.R (s + 1)) (I.core s)
        (fun a => I.rows.alg (I.rows.b a ^ (s + 1)))
        (fun a => I.cols.alg (I.cols.b a ^ (s + 1)))).symmetricBlockPresentation := by
  let Lc := I.L (s + 1)
  let Rc := I.R (s + 1)
  let baseL := fun a => I.rows.alg (I.rows.b a ^ (s + 1))
  let baseR := fun a => I.cols.alg (I.cols.b a ^ (s + 1))
  let colorL (x : Fin (Fintype.card (I.rows.Copies k))) := ((I.copiesL k) x).1
  let weightL (x : Fin (Fintype.card (I.rows.Copies k))) :=
    multiplicityAmplitude Lc.level (I.rows.νAt k) Lc.torsion ((I.copiesL k) x).1 ((I.copiesL k) x).2
  let kernel (i : Fin I.cols.c) (j : Fin I.rows.c) := I.core s j i
  let M := Lc.liftPresentation (fun y => (Rc.colours y).1)
    (fun y => amplitudeWithLevel Rc.level Rc.torsion baseR (Rc.colours y).1 (Rc.colours y).2)
    (I.core s) (I.rows.νAt k) (I.copiesL k)
  let Q := I.liftPres k s
  have middle : M.transpose = Rc.amplitudePresentation colorL weightL kernel baseR :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have final : Q.transpose = Rc.liftPresentation colorL weightL kernel (I.cols.νAt k) (I.copiesR k) :=
    phasedPresentation_transpose I.F _ _ _ _ _
  have reverseRT : PublicFiniteQuery Q.transpose.symmetricBlockPresentation
      M.transpose.symmetricBlockPresentation := by
    rw [middle, final]
    exact Rc.liftToRegularFiniteQuery colorL weightL kernel (I.cols.νAt k) (I.copiesR k) baseR regularR
  let reverseR := publicFiniteQueryOfTranspose Q M reverseRT
  let reverseL := Lc.liftToRegularFiniteQuery (fun y => (Rc.colours y).1)
    (fun y => amplitudeWithLevel Rc.level Rc.torsion baseR (Rc.colours y).1 (Rc.colours y).2)
    (I.core s) (I.rows.νAt k) (I.copiesL k) baseL regularL
  exact reverseL.comp reverseR

/-- Lemma 20.5, sorted mode: hardness of the lift gives hardness of the edge. -/
theorem hard_of_lift (hard : IsTuringHard (I.lift k).member.2) :
    IsTuringHard (EdgeProblem.sorted I.F I.B).member.2 := by
  obtain ⟨NL, hNL⟩ := I.rows.exists_regular_power I.H
  obtain ⟨NR, hNR⟩ := I.cols.exists_regular_power I.H
  let s := max NL NR
  have regularL := I.rows.regular I.dvd_l I.H_pos hNL s (le_max_left _ _)
  have regularR := I.cols.regular I.dvd_r I.H_pos hNR s (le_max_right _ _)
  -- the lift to its raised copy
  have special : IsZeroPreservingSpecialization
      (fun p : Fin _ × Fin _ => (I.liftPres k s).symmetricBlockPresentation.interaction.table p.1 p.2)
      (fun p => (I.liftPres k 0).symmetricBlockPresentation.interaction.table p.1 p.2) := by
    have e : (fun p : Fin _ × Fin _ =>
        (I.liftPres k s).symmetricBlockPresentation.interaction.table p.1 p.2) =
        scaledEntries (fun p => symmetricBlock (I.liftBlock k 0) p.1 p.2)
          (fun p => symmetricBlock (I.modQ k) p.1 p.2) s := by
      funext p
      change symmetricBlock (I.liftBlock k s) p.1 p.2 = _
      rw [show I.liftBlock k s = fun i j =>
        I.liftBlock k 0 i j * algebraMap ℚ I.F.K (I.modQ k i j ^ s) from
        funext fun i => funext fun j => I.liftPres_raised k s i j]
      exact symmetricBlock_scaled _ _ s p.1 p.2
    rw [e]
    show IsZeroPreservingSpecialization _ (fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
    exact specialization_unscaled_nonneg (ι := I.F.complexEmbedding)
      (e := fun p : Fin _ × Fin _ => symmetricBlock (I.liftBlock k 0) p.1 p.2)
      (ρ := fun p : Fin _ × Fin _ => symmetricBlock (I.modQ k) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (t : I.F.K) (m : ℚ) => ‖I.F.complexEmbedding t‖ = (m : ℝ))
        (I.liftBlock k 0) (I.modQ k) (fun a b => I.norm_liftPres k a b) (by simp) p.1 p.2)
      (fun p => symmetricBlock_rel (fun (_ : ℚ) (m : ℚ) => 0 ≤ m) (I.modQ k) (I.modQ k)
        (fun i j => I.modQ_nonneg k i j) le_rfl p.1 p.2) s
  have step1 : IsTuringHard (I.liftPres k s).symmetricBlockPresentation :=
    (specialization_transfers (I.liftPres k s).symmetricBlockPresentation
      (I.liftPres k 0).symmetricBlockPresentation.interaction special).2 hard
  have step2 := isTuringHard_of_publicFiniteQuery _ _ (I.reverseQuery k s regularL regularR) step1
  rw [I.paired_eq s] at step2
  -- the raised edge back to the edge
  have special' : IsZeroPreservingSpecialization
      (fun p : Fin _ × Fin _ =>
        (unmarkedPresentation I.F I.B).symmetricBlockPresentation.interaction.table p.1 p.2)
      (fun p => (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction.table
        p.1 p.2) := by
    have e : (fun p : Fin _ × Fin _ =>
        (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction.table p.1 p.2) =
        scaledEntries (fun p => symmetricBlock I.B p.1 p.2)
          (fun p => symmetricBlock I.rows.ρ p.1 p.2) s := by
      funext p
      exact symmetricBlock_scaled I.B I.rows.ρ s p.1 p.2
    rw [e]
    show IsZeroPreservingSpecialization (fun p : Fin _ × Fin _ => symmetricBlock I.B p.1 p.2) _
    exact specialization_scaled (ι := I.F.complexEmbedding)
      (e := fun p : Fin _ × Fin _ => symmetricBlock I.B p.1 p.2)
      (ρ := fun p : Fin _ × Fin _ => symmetricBlock I.rows.ρ p.1 p.2)
      (fun p => symmetricBlock_rel (fun (t : I.F.K) (m : ℚ) => ‖I.F.complexEmbedding t‖ = (m : ℝ))
        I.B I.rows.ρ (fun x y => I.rows.norm_A x y) (by simp) p.1 p.2) s
  exact (specialization_transfers (unmarkedPresentation I.F I.B).symmetricBlockPresentation
    (unmarkedPresentation I.F (I.raised s)).symmetricBlockPresentation.interaction special').2 step2

end Input

end SymPlGH.Structure.SortedLift

end
