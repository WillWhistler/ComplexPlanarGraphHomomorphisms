module

public import SymPlGH.Decision.RealTest.Witness
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The corollary for fixed tables

Lemma 17.29, for fixed tables: given finitely many real numbers (the
real and imaginary parts of finitely many complex arrays), there are real algebraic numbers
satisfying every polynomial identity with real algebraic coefficients that held initially,
and any finite list of strict polynomial inequalities that held initially. Used by
Section 15 (the algebraic realization chosen before the pins).

The proof follows the text. The ideal of polynomials over the real algebraic numbers
vanishing at the tuple is finitely generated (Hilbert's basis theorem). Each coefficient of
the generators and of the inequalities becomes a variable pinned by an isolating
description, the polynomials become integer polynomials in these variables and the
unknowns, and the algebraic point theorem (`exists_alg_formula`) gives an
algebraic solution. Isolating descriptions force the coefficient variables back to the
coefficients, so the generators vanish at the new point and hence the whole ideal does.
-/

@[expose] public section

namespace SymPlGH.Decision.RealTest

open MvPolynomial

variable {N : ℕ}

/-! ## Encoding a polynomial with coefficient variables -/

/-- The exponent list of `y_slot · ∏ᵢ y_{M+i}^{mᵢ}`. -/
def slotExp (M slot : ℕ) (m : Fin N →₀ ℕ) : List ℕ :=
  List.ofFn fun j : Fin (M + N) =>
    if j.val = slot then 1 else if h : M ≤ j.val then m ⟨j.val - M, by omega⟩ else 0

/-- The slot monomial evaluates to the slot variable times the monomial in the shifted variables. -/
theorem monoEval_slotExp (y : ℕ → ℝ) {M slot : ℕ} (hs : slot < M) (m : Fin N →₀ ℕ) :
    MPoly.monoEval y (slotExp M slot m) = y slot * ∏ i : Fin N, y (M + i) ^ m i := by
  rw [MPoly.monoEval_eq_prod y _ (M + N) (by simp [slotExp]), Finset.prod_range_add]
  congr 1
  · rw [Finset.prod_eq_single slot]
    · simp [slotExp, List.getD_eq_getElem?_getD, show slot < M + N by omega]
    · intro j hj hne
      simp only [Finset.mem_range] at hj
      simp [slotExp, List.getD_eq_getElem?_getD, show j < M + N by omega, hne,
        show ¬ M ≤ j by omega]
    · intro h
      simp only [Finset.mem_range] at h
      omega
  · rw [Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : M + i.val < M + N := by omega
    have h2 : M + i.val ≠ slot := by omega
    simp [slotExp, List.getD_eq_getElem?_getD, h1, h2]

/-- A polynomial with its coefficients replaced by the variables `base, base + 1, …` in the
order of its support list. -/
noncomputable def encodePoly (M base : ℕ) (P : MvPolynomial (Fin N) ℝ) : MPoly :=
  P.support.toList.map fun m => (1, slotExp M (base + P.support.toList.idxOf m) m)

/-- The encoded polynomial evaluates to the polynomial at the shifted variables when the slots hold
    its coefficients. -/
theorem eval_encodePoly (y : ℕ → ℝ) (M base : ℕ) (P : MvPolynomial (Fin N) ℝ)
    (hM : base + P.support.card ≤ M)
    (hslots : ∀ m ∈ P.support, y (base + P.support.toList.idxOf m) = P.coeff m) :
    MPoly.eval y (encodePoly M base P) = MvPolynomial.eval (fun i : Fin N => y (M + i)) P := by
  rw [MvPolynomial.eval_eq', MPoly.eval, encodePoly, List.map_map, ← Finset.sum_map_toList]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  have mem : m ∈ P.support := Finset.mem_toList.mp hm
  have lt : P.support.toList.idxOf m < P.support.card := by
    rw [← Finset.length_toList]
    exact List.idxOf_lt_length_of_mem hm
  simp only [Function.comp, Int.cast_one, one_mul]
  rw [monoEval_slotExp y (by omega) m, hslots m mem]

/-! ## Conjunctions -/

/-- The conjunction of a list of formulas. -/
def conjF : List RFormula → RFormula
  | [] => .tt
  | φ :: φs => .and φ (conjF φs)

/-- A conjunction of formulas holds exactly when every formula holds. -/
theorem holds_conjF (y : ℕ → ℝ) (φs : List RFormula) :
    (conjF φs).Holds y ↔ ∀ φ ∈ φs, φ.Holds y := by
  induction φs with
  | nil => simp [conjF, RFormula.Holds]
  | cons φ φs ih => simp [conjF, RFormula.Holds, ih]

/-! ## Simultaneous algebraic realization of finitely many conditions -/

/-- The slot width: larger than every support size. -/
noncomputable def slotWidth (Ps : List (MvPolynomial (Fin N) ℝ)) : ℕ :=
  (Ps.map fun P => P.support.card).sum + 1

/-- Every listed polynomial has fewer monomials than the slot width. -/
theorem card_lt_slotWidth {Ps : List (MvPolynomial (Fin N) ℝ)} {P : MvPolynomial (Fin N) ℝ}
    (h : P ∈ Ps) : P.support.card < slotWidth Ps := by
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun P : MvPolynomial (Fin N) ℝ =>
    P.support.card) h)
  unfold slotWidth
  omega

/-- The coefficient environment: slot `k * T + t` holds the `t`-th support coefficient of the
`k`-th polynomial. -/
noncomputable def coefEnv (Ps : List (MvPolynomial (Fin N) ℝ)) (j : ℕ) : ℝ :=
  match Ps[j / slotWidth Ps]? with
  | some P => ((P.support.toList[j % slotWidth Ps]?).map P.coeff).getD 0
  | none => 0

/-- The coefficient environment holds each coefficient at its slot. -/
theorem coefEnv_slot {Ps : List (MvPolynomial (Fin N) ℝ)} {k : ℕ} (hk : k < Ps.length)
    {m : Fin N →₀ ℕ} (hm : m ∈ Ps[k].support) :
    coefEnv Ps (k * slotWidth Ps + Ps[k].support.toList.idxOf m) = Ps[k].coeff m := by
  have hT : 0 < slotWidth Ps := Nat.succ_pos _
  have lt : Ps[k].support.toList.idxOf m < slotWidth Ps := by
    have := card_lt_slotWidth (List.getElem_mem hk)
    have h2 : Ps[k].support.toList.idxOf m < Ps[k].support.card := by
      rw [← Finset.length_toList]
      exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hm)
    omega
  have hdiv : (k * slotWidth Ps + Ps[k].support.toList.idxOf m) / slotWidth Ps = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ hT, Nat.div_eq_of_lt lt, zero_add]
  have hmod : (k * slotWidth Ps + Ps[k].support.toList.idxOf m) % slotWidth Ps =
      Ps[k].support.toList.idxOf m := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
  unfold coefEnv
  rw [hdiv, hmod, List.getElem?_eq_getElem hk]
  simp only
  rw [List.getElem?_eq_getElem (by
      rw [Finset.length_toList]
      rw [← Finset.length_toList]
      exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hm))]
  simp [List.getElem_idxOf]

/-- The coefficient environment takes algebraic values when the coefficients are algebraic. -/
theorem coefEnv_mem (Ps : List (MvPolynomial (Fin N) ℝ))
    (alg : ∀ P ∈ Ps, ∀ m, P.coeff m ∈ AlgR) (j : ℕ) : coefEnv Ps j ∈ AlgR := by
  unfold coefEnv
  split
  · rename_i P hP
    have mem : P ∈ Ps := List.mem_of_getElem? hP
    cases h : P.support.toList[j % slotWidth Ps]? with
    | none => simp
    | some m => simpa using alg P mem m
  · simp

/-- A condition on one polynomial: vanishing or positivity. -/
def condOf (positive : Bool) : Cond := if positive then posC else zeroC

/-- The condition atom holds exactly when the polynomial is positive, for `positive = true`, or
    zero, for `positive = false`. -/
theorem holds_condOf (y : ℕ → ℝ) (p : MPoly) (positive : Bool) :
    Atom.Holds y (p, condOf positive) ↔ (if positive then 0 < MPoly.eval y p else MPoly.eval y p = 0) := by
  cases positive
  · simpa [condOf] using holds_zeroC y p
  · simpa [condOf] using holds_posC y p

/-- **Simultaneous algebraic realization.** Finitely many polynomial conditions with real
algebraic coefficients, each a vanishing or a strict positivity, holding at a real point
hold at a real algebraic point. -/
theorem exists_algebraic_of_conditions (x : Fin N → ℝ)
    (Ps : List (MvPolynomial (Fin N) ℝ × Bool))
    (alg : ∀ P ∈ Ps, ∀ m, P.1.coeff m ∈ AlgR)
    (holds : ∀ P ∈ Ps, if P.2 then 0 < MvPolynomial.eval x P.1 else MvPolynomial.eval x P.1 = 0) :
    ∃ y : Fin N → ℝ, (∀ i, y i ∈ AlgR) ∧
      ∀ P ∈ Ps, if P.2 then 0 < MvPolynomial.eval y P.1 else MvPolynomial.eval y P.1 = 0 := by
  classical
  let Qs := Ps.map Prod.fst
  let T := slotWidth Qs
  let M := Qs.length * T
  have algQ : ∀ P ∈ Qs, ∀ m, P.coeff m ∈ AlgR := by
    intro P hP m
    obtain ⟨⟨P', b⟩, hmem, rfl⟩ := List.mem_map.mp hP
    exact alg _ hmem m
  -- descriptions of the coefficient slots
  have hdesc : ∀ j, ∃ d : Iso, Describes d (coefEnv Qs j) :=
    fun j => exists_describes (coefEnv_mem Qs algQ j)
  let ds : List Iso := List.ofFn fun j : Fin M => Classical.choose (hdesc j)
  -- the atoms, the `k`-th polynomial with base `k * T`
  let atoms : List RFormula := List.ofFn fun k : Fin Ps.length =>
    .atom (encodePoly M (k * T) Ps[k].1) (condOf Ps[k].2)
  let Φ : RFormula := .and (rootsF ds 0) (conjF atoms)
  let L : List ℝ := List.ofFn (fun j : Fin M => coefEnv Qs j) ++ List.ofFn x
  have envL : ∀ j, j < M → envOf L j = coefEnv Qs j := by
    intro j hj
    simp only [envOf, L, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp; omega)]
    simp [hj]
  have envX : ∀ i : Fin N, envOf L (M + i) = x i := by
    intro i
    simp [envOf, L, List.getD_eq_getElem?_getD]
  -- the slots of the `k`-th polynomial lie below `M`
  have slotsBelow : ∀ k : Fin Ps.length, k * T + Ps[k].1.support.card ≤ M := by
    intro k
    have mem : Ps[k].1 ∈ Qs := List.mem_map_of_mem (List.getElem_mem _)
    have := card_lt_slotWidth mem
    have hkl : (k : ℕ) + 1 ≤ Qs.length := by simp [Qs]
    calc k * T + Ps[k].1.support.card ≤ k * T + T := by omega
      _ = (k + 1) * T := by ring
      _ ≤ Qs.length * T := Nat.mul_le_mul_right _ hkl
  -- evaluation of an encoded polynomial at an environment whose slots hold the coefficients
  have evalAt : ∀ (y : ℕ → ℝ), (∀ j, j < M → y j = coefEnv Qs j) → ∀ k : Fin Ps.length,
      MPoly.eval y (encodePoly M (k * T) Ps[k].1) =
        MvPolynomial.eval (fun i : Fin N => y (M + i)) Ps[k].1 := by
    intro y hy k
    refine eval_encodePoly y M (k * T) Ps[k].1 (slotsBelow k) fun m hm => ?_
    have lt : Ps[k].1.support.toList.idxOf m < Ps[k].1.support.card := by
      rw [← Finset.length_toList]
      exact List.idxOf_lt_length_of_mem (Finset.mem_toList.mpr hm)
    rw [hy _ (by have := slotsBelow k; omega)]
    have hkQ : (k : ℕ) < Qs.length := by simp [Qs]
    have := coefEnv_slot (Ps := Qs) hkQ (m := m) (by simpa [Qs] using hm)
    simpa [Qs] using this
  -- Φ holds at `L`
  have holdsL : Φ.Holds (envOf L) := by
    refine ⟨(holds_rootsF ds 0 _).mpr fun i hi => ?_, (holds_conjF _ _).mpr fun φ hφ => ?_⟩
    · have hiM : i < M := by simpa [ds] using hi
      rw [zero_add, envL i hiM]
      simpa [ds] using Classical.choose_spec (hdesc i)
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hφ
      change Atom.Holds _ _
      rw [holds_condOf, evalAt (envOf L) envL k]
      have := holds Ps[k] (List.getElem_mem _)
      simpa [envX] using this
  obtain ⟨L', hlen, halg, hΦ⟩ := exists_alg_formula Φ L holdsL
  -- the slots of `L'` are the coefficients again
  have slots' : ∀ j, j < M → envOf L' j = coefEnv Qs j := by
    intro j hj
    have hjd : j < ds.length := by simpa [ds] using hj
    have hr := (holds_rootsF ds 0 _).mp hΦ.1 j hjd
    rw [zero_add] at hr
    have hd : Describes (ds[j]'hjd) (coefEnv Qs j) := by
      simpa [ds] using Classical.choose_spec (hdesc j)
    exact describes_unique hr hd
  refine ⟨fun i => envOf L' (M + i), fun i => ?_, fun P hP => ?_⟩
  · have hlt : M + i < L'.length := by rw [hlen]; simp [L]
    simp only [envOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact halg _ (List.getElem_mem hlt)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hP
    have hφ := (holds_conjF _ _).mp hΦ.2 (.atom (encodePoly M (k * T) Ps[k].1) (condOf Ps[k].2))
      (List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩)
    change Atom.Holds _ _ at hφ
    have e : MPoly.eval (envOf L') (encodePoly M (k * T) Ps[k].1) =
        MvPolynomial.eval (fun i : Fin N => envOf L' (M + i)) Ps[k].1 :=
      evalAt (envOf L') slots' ⟨k, hk⟩
    rw [holds_condOf, e] at hφ
    exact hφ

/-! ## The corollary for fixed tables -/

/-- **(Lemma 17.29), corollary for fixed tables (real form).** For a real tuple `x` there is a
real algebraic tuple `y` at which every polynomial with real algebraic coefficients vanishing
at `x` vanishes, and at which a prescribed finite list of such polynomials positive at `x`
stays positive. -/
theorem exists_algebraic_realization (x : Fin N → ℝ) (ineqs : List (MvPolynomial (Fin N) ℝ))
    (algI : ∀ Q ∈ ineqs, ∀ m, Q.coeff m ∈ AlgR) (pos : ∀ Q ∈ ineqs, 0 < MvPolynomial.eval x Q) :
    ∃ y : Fin N → ℝ, (∀ i, y i ∈ AlgR) ∧ (∀ Q ∈ ineqs, 0 < MvPolynomial.eval y Q) ∧
      ∀ P : MvPolynomial (Fin N) ℝ, (∀ m, P.coeff m ∈ AlgR) →
        MvPolynomial.eval x P = 0 → MvPolynomial.eval y P = 0 := by
  classical
  let ι : AlgR →+* ℝ := algebraMap AlgR ℝ
  let φ : (Fin N → ℝ) → MvPolynomial (Fin N) AlgR →+* ℝ := fun z =>
    (MvPolynomial.eval z).comp (MvPolynomial.map ι)
  -- Hilbert's basis theorem: the relations at `x` are finitely generated
  obtain ⟨G, hG⟩ : (RingHom.ker (φ x)).FG := IsNoetherian.noetherian _
  let Ps : List (MvPolynomial (Fin N) ℝ × Bool) :=
    (G.toList.map fun g => (MvPolynomial.map ι g, false)) ++ ineqs.map fun Q => (Q, true)
  have alg : ∀ P ∈ Ps, ∀ m, P.1.coeff m ∈ AlgR := by
    intro P hP m
    rcases List.mem_append.mp hP with h | h
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp h
      rw [MvPolynomial.coeff_map]
      exact (g.coeff m).2
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h
      exact algI Q hQ m
  have holds : ∀ P ∈ Ps, if P.2 then 0 < MvPolynomial.eval x P.1 else MvPolynomial.eval x P.1 = 0 := by
    intro P hP
    rcases List.mem_append.mp hP with h | h
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
      have : g ∈ RingHom.ker (φ x) := by
        rw [← hG]
        exact Ideal.subset_span (Finset.mem_toList.mp hg)
      simpa [φ] using this
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h
      simpa using pos Q hQ
  obtain ⟨y, yalg, yholds⟩ := exists_algebraic_of_conditions x Ps alg holds
  refine ⟨y, yalg, fun Q hQ => ?_, fun P hP hx => ?_⟩
  · have := yholds (Q, true) (List.mem_append_right _ (List.mem_map_of_mem hQ))
    simpa using this
  · -- `P` comes from a polynomial over the algebraic numbers
    obtain ⟨PA, rfl⟩ : P ∈ Set.range (MvPolynomial.map ι) := by
      rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
      intro c hc
      obtain ⟨m, _, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨P.coeff m, hP m⟩, rfl⟩
    have mem : PA ∈ RingHom.ker (φ x) := by simpa [φ] using hx
    have le : RingHom.ker (φ x) ≤ RingHom.ker (φ y) := by
      rw [← hG, Ideal.span_le]
      intro g hg
      have := yholds (MvPolynomial.map ι g, false)
        (List.mem_append_left _ (List.mem_map_of_mem (Finset.mem_toList.mpr hg)))
      simpa [φ] using this
    simpa [φ] using le mem

end SymPlGH.Decision.RealTest
