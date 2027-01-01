module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesUnit
public import SymPlGH.Evaluation.Odd.Matching.LineFamily

@[expose] public section

attribute [local simp] Function.swap

/-!
# The code of the lines is actual

See Lemma 15.21.

For an actual projection `E` on `t :: w`, the tensor `V = (1 ⊗ Tr∘m_w)(1 ⊗ E ⊗ 1)(m^*_t(1) ⊗ 1)` from
two copies of `w` to `[t, t]` is actual (`codeV_mem`) and reads
`V((a, b), (y', y)) = Σ_o E((b, o), (aᵀ, y')) Tr_w(o, y)` (`codeV_apply`): its columns are the bent
coefficients of `E`, so its range projection (Lemma 13.1) is the projection onto the span of the bent
summands of `E`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj}

/-- The cup of the site tensored with two copies of the word. -/
def codeA1 (t : Fin S.types) (w : List (Fin S.types)) :
    Matrix (WordSiteIdx S ([t, t] ++ (w ++ w))) (WordSiteIdx S (w ++ w)) ℂ :=
  (siteKron (cupC t) (1 : SiteMatrix ℂ S (w ++ w) (w ++ w))).submatrix
    (fun x : WordSiteIdx S ([t, t] ++ (w ++ w)) => x) (fun x : WordSiteIdx S (w ++ w) => x)

/-- `E` on the second site and the first copy of the word. -/
def codeA2 (t : Fin S.types) (w : List (Fin S.types))
    (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) :
    Matrix (WordSiteIdx S ([t, t] ++ (w ++ w))) (WordSiteIdx S ([t, t] ++ (w ++ w))) ℂ :=
  (siteKron (1 : SiteMatrix ℂ S [t] [t]) (siteKron E (1 : SiteMatrix ℂ S w w))).submatrix
    (fun x : WordSiteIdx S ([t, t] ++ (w ++ w)) => x) (fun x : WordSiteIdx S ([t, t] ++ (w ++ w)) => x)

/-- The trace pairing of the two copies of the word. -/
def codeA3 (t : Fin S.types) (w : List (Fin S.types)) :
    Matrix (WordSiteIdx S ([t, t] ++ [])) (WordSiteIdx S ([t, t] ++ (w ++ w))) ℂ :=
  siteKron (1 : SiteMatrix ℂ S [t, t] [t, t]) (capW (L := L) w)

/-- **The bent coefficients of `E`.** -/
def codeV (t : Fin S.types) (w : List (Fin S.types))
    (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) :
    Matrix (WordSiteIdx S ([t, t] ++ [])) (WordSiteIdx S (w ++ w)) ℂ :=
  mulW (B := WordSiteIdx S ([t, t] ++ (w ++ w)))
    (mulW (B := WordSiteIdx S ([t, t] ++ (w ++ w))) (codeA3 (L := L) t w) (codeA2 t w E)) (codeA1 t w)

set_option maxHeartbeats 800000 in
/-- For actual `E`, the code vector map is actual. -/
theorem codeV_mem (t : Fin S.types) (w : List (Fin S.types))
    {E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ}
    (hE : E ∈ CActual C ([t] ++ w) ([t] ++ w)) : codeV (L := L) t w E ∈ CActual C (w ++ w) ([t, t] ++ []) :=
  CActual.mul_mem C (CActual.mul_mem C
    (CActual.kron_mem C (CActual.one_mem C [t, t]) (capW_mem C w))
    (CActual.kron_mem C (CActual.one_mem C [t]) (CActual.kron_mem C hE (CActual.one_mem C w))))
    (CActual.kron_mem C (cupC_mem C t) (CActual.one_mem C (w ++ w)))

/-- The transpose of a coordinate of a site. -/
def trC {t : Fin S.types} (a : SiteIdx S t) : SiteIdx S t := (a.2, a.1)

/-- Entry formula for the second code factor in terms of the entries of `E`. -/
theorem codeA2_apply (t : Fin S.types) (w : List (Fin S.types))
    (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) (k1 k2 m1 m2 : SiteIdx S t)
    (kz mz : WordSiteIdx S (w ++ w)) :
    codeA2 t w E ((k1, (k2, kz)) : WordSiteIdx S ([t, t] ++ (w ++ w))) ((m1, (m2, mz)) : WordSiteIdx S ([t, t] ++ (w ++ w))) =
      if k1 = m1 ∧ (siteAppendEquiv S w w kz).2 = (siteAppendEquiv S w w mz).2 then
        E ((k2, (siteAppendEquiv S w w kz).1) : WordSiteIdx S (t :: w))
          ((m2, (siteAppendEquiv S w w mz).1) : WordSiteIdx S (t :: w)) else 0 := by
  change (1 : SiteMatrix ℂ S [t] [t]) (k1, ()) (m1, ()) *
    (E ((k2, (siteAppendEquiv S w w kz).1) : WordSiteIdx S (t :: w))
      ((m2, (siteAppendEquiv S w w mz).1) : WordSiteIdx S (t :: w)) *
      (1 : SiteMatrix ℂ S w w) (siteAppendEquiv S w w kz).2 (siteAppendEquiv S w w mz).2) = _
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h1 : k1 = m1
  · subst h1
    by_cases h2 : (siteAppendEquiv S w w kz).2 = (siteAppendEquiv S w w mz).2 <;> simp [h2]
  · have : ¬ ((k1, ()) : WordSiteIdx S [t]) = (m1, ()) := fun e => h1 (congrArg Prod.fst e)
    simp [h1, this]

/-- The entry of the third code factor at `((a, b), (k1, (k2, kz)))` is the cap of `w` at `kz` when
    `a = k1` and `b = k2`, and `0` otherwise. -/
theorem codeA3_apply (t : Fin S.types) (w : List (Fin S.types)) (a b k1 k2 : SiteIdx S t)
    (kz : WordSiteIdx S (w ++ w)) :
    codeA3 (L := L) t w ((a, (b, ())) : WordSiteIdx S ([t, t] ++ [])) ((k1, (k2, kz)) : WordSiteIdx S ([t, t] ++ (w ++ w))) =
      if a = k1 ∧ b = k2 then capW (L := L) w () kz else 0 := by
  change (1 : SiteMatrix ℂ S [t, t] [t, t]) (a, (b, ())) (k1, (k2, ())) * capW (L := L) w () kz = _
  rw [Matrix.one_apply]
  by_cases h : a = k1 ∧ b = k2
  · obtain ⟨rfl, rfl⟩ := h; simp
  · have : ¬ ((a, (b, ())) : WordSiteIdx S [t, t]) = (k1, (k2, ())) := by
      intro e; simp only [Prod.mk.injEq] at e; exact h ⟨e.1, e.2.1⟩
    simp [h, this]

/-- Contracting the third code factor against `g` sums `g` over the matching indices. -/
theorem sum_codeA3 (t : Fin S.types) (w : List (Fin S.types)) (a b : SiteIdx S t)
    (g : WordSiteIdx S ([t, t] ++ (w ++ w)) → ℂ) :
    ∑ k, codeA3 (L := L) t w ((a, (b, ())) : WordSiteIdx S ([t, t] ++ [])) k * g k =
      ∑ kz : WordSiteIdx S (w ++ w), capW (L := L) w () kz * g ((a, (b, kz)) : WordSiteIdx S ([t, t] ++ (w ++ w))) := by
  classical
  change ∑ k : SiteIdx S t × (SiteIdx S t × WordSiteIdx S (w ++ w)), _ = _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
    · refine Finset.sum_congr rfl fun kz _ => ?_
      rw [codeA3_apply]; simp
    · intro y _ hy
      refine Finset.sum_eq_zero fun kz _ => ?_
      rw [codeA3_apply]; simp [Ne.symm hy]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun k _ => ?_
    obtain ⟨y, kz⟩ := k
    rw [codeA3_apply]; simp [Ne.symm hx]
  · simp

/-- **The entries of the bent coefficients.** -/
theorem codeV_apply (t : Fin S.types) (w : List (Fin S.types))
    (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) (a b : SiteIdx S t)
    (n : WordSiteIdx S (w ++ w)) :
    codeV (L := L) t w E ((a, (b, ())) : WordSiteIdx S ([t, t] ++ [])) n =
      ∑ o : WordSiteIdx S w, capW (L := L) w () ((siteAppendEquiv S w w).symm (o, (siteAppendEquiv S w w n).2)) *
        E ((b, o) : WordSiteIdx S (t :: w)) ((trC a, (siteAppendEquiv S w w n).1) : WordSiteIdx S (t :: w)) := by
  classical
  unfold codeV mulW
  rw [Matrix.mul_apply]
  have hA1 : codeA1 t w = cupT t (w ++ w) := rfl
  rw [hA1]
  change ∑ j : WordSiteIdx S ([t] ++ ([t] ++ (w ++ w))),
    (codeA3 (L := L) t w * codeA2 t w E) ((a, (b, ())) : WordSiteIdx S ([t, t] ++ [])) j *
      cupT t (w ++ w) j n = _
  rw [sum_mul_cupT]
  simp only [Matrix.mul_apply]
  simp_rw [sum_codeA3 (L := L) t w a b]
  rw [Finset.sum_eq_single a]
  · rw [← (siteAppendEquiv S w w).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.sum_eq_single (siteAppendEquiv S w w n).2]
    · rw [codeA2_apply]; simp [trC]
    · intro q _ hq
      rw [codeA2_apply]; simp [hq]
    · simp
  · intro z _ hz
    refine Finset.sum_eq_zero fun kz _ => ?_
    rw [codeA2_apply]; simp [Ne.symm hz]
  · simp

/-- The bent summand of `Q` as a vector of the word `[t, t]`. -/
def bentLine {t : Fin S.types} (P : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) : WordSiteIdx S [t, t] → ℂ :=
  fun ab => P ab.2.1 (trC ab.1)

/-- A sum over site indices of a two-letter word is a double sum over the site indices of each
    letter. -/
theorem sum_word2' {t : Fin S.types} (f : WordSiteIdx S [t, t] → ℂ) :
    ∑ ab, f ab = ∑ a : SiteIdx S t, ∑ b : SiteIdx S t, f (a, (b, ())) := by
  change ∑ ab : SiteIdx S t × (SiteIdx S t × Unit), f ab = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  simp

/-- For self-adjoint `P`, the overlap of the bent lines of `P` and `P'` is `tr (P P')`. -/
theorem bentLine_dot {t : Fin S.types} (P P' : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) (hP : Pᴴ = P) :
    star (bentLine P) ⬝ᵥ bentLine P' = (P * P').trace := by
  rw [dotProduct, sum_word2']
  simp only [bentLine, Pi.star_apply]
  have e : ∑ a : SiteIdx S t, (∑ b, star (P b (trC a)) * P' b (trC a)) =
      ∑ c : SiteIdx S t, ∑ b, star (P b c) * P' b c :=
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun a => rfl)
  rw [e, trace]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := congrFun (congrFun hP c) b
  rw [conjTranspose_apply] at this
  rw [this]

/-- Entry formula for a summand of a decomposition of `E`. -/
theorem summand_entry {t : Fin S.types} {w : List (Fin S.types)}
    {E : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ}
    {SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)}
    {PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S t) (SiteIdx S t) ℂ}
    (h : Matching.Summands E SQ PQ) (x x' : SiteIdx S t) (y y' : WordSiteIdx S w) :
    E (x, y) (x', y') = ∑ Q ∈ Matching.good SQ PQ, PQ Q x x' * Q y y' := by
  classical
  rw [h.form]
  simp only [Matrix.sum_apply, kroneckerMap_apply]
  symm
  apply Finset.sum_subset
  · intro Q hQ; exact (Matching.mem_good.1 hQ).1
  · intro Q hQ hn
    by_cases h0 : Q = 0
    · simp [h0]
    · have : PQ Q = 0 := by
        by_contra hP; exact hn (Matching.mem_good.2 ⟨hQ, h0, hP⟩)
      simp [this]

/-- **The code of the bent summands is actual** (Lemma 15.21). -/
theorem code_actual {t : Fin S.types} {w : List (Fin S.types)}
    {E : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ}
    (hEmem : E ∈ CActual C (t :: w) (t :: w))
    {SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)}
    {PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S t) (SiteIdx S t) ℂ}
    (h : Matching.Summands E SQ PQ) (hrank : ∀ Q ∈ SQ, Q ≠ 0 → PQ Q ≠ 0 → (PQ Q).trace = 1)
    (hne : (Matching.good SQ PQ).Nonempty) :
    (Matrix.of fun y z : WordSiteIdx S [t, t] => ∑ Q ∈ Matching.good SQ PQ,
      bentLine (PQ Q) y * star (bentLine (PQ Q) z)) ∈ CActual C [t, t] [t, t] := by
  classical
  have hVmem : codeV (L := L) t w E ∈ CActual C (w ++ w) ([t, t] ++ []) := codeV_mem t w hEmem
  -- the columns of `V` are combinations of the bent summands
  have hcol : ∀ n : WordSiteIdx S (w ++ w), ∃ β : Matching.good SQ PQ → ℂ,
      (fun z => codeV (L := L) t w E z n) = ∑ i, β i • bentLine (PQ i) := by
    intro n
    refine ⟨fun i => ∑ o : WordSiteIdx S w, capW (L := L) w () ((siteAppendEquiv S w w).symm
      (o, (siteAppendEquiv S w w n).2)) * (i : Matrix _ _ ℂ) o (siteAppendEquiv S w w n).1, ?_⟩
    funext z
    obtain ⟨a, b, ⟨⟩⟩ := z
    rw [codeV_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bentLine, summand_entry h]
    rw [Finset.sum_coe_sort (Matching.good SQ PQ) (fun Q => (∑ o : WordSiteIdx S w, capW (L := L) w ()
      ((siteAppendEquiv S w w).symm (o, (siteAppendEquiv S w w n).2)) * Q o (siteAppendEquiv S w w n).1) *
        PQ Q b (trC a))]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => Finset.sum_congr rfl fun o _ => by ring
  -- every bent summand is in the range of `V`
  have hrng : ∀ i : Matching.good SQ PQ, ∃ γ : WordSiteIdx S (w ++ w) → ℂ,
      bentLine (PQ i) = codeV (L := L) t w E *ᵥ γ := by
    intro i
    obtain ⟨Q, hQ⟩ := i
    have hQ' := Matching.mem_good.1 hQ
    set c := (Q : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ).trace
    have hc : c ≠ 0 := Matching.trace_ne_zero_of_proj (h.projQ Q hQ'.1).1 (h.projQ Q hQ'.1).2 hQ'.2.1
    set Cap : WordSiteIdx S w → WordSiteIdx S w → ℂ := fun o n2 =>
      capW (L := L) w () ((siteAppendEquiv S w w).symm (o, n2))
    refine ⟨fun n => c⁻¹ * ∑ o', star (Cap o' (siteAppendEquiv S w w n).2) *
      star (Q o' (siteAppendEquiv S w w n).1), ?_⟩
    funext z
    obtain ⟨a, b, ⟨⟩⟩ := z
    change _ = ∑ n, codeV (L := L) t w E ((a, (b, ())) : WordSiteIdx S ([t, t] ++ [])) n * _
    rw [Finset.sum_congr rfl fun n _ => by rw [codeV_apply]]
    rw [← (siteAppendEquiv S w w).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    -- the trace pairing is unitary
    have hU : ∀ o o' : WordSiteIdx S w, ∑ n2, Cap o n2 * star (Cap o' n2) = if o = o' then 1 else 0 :=
      fun o o' => capW_unitary (L := L) w o o'
    have step : ∀ n1 : WordSiteIdx S w,
        ∑ n2, (∑ o, Cap o n2 * E ((b, o) : WordSiteIdx S (t :: w)) ((trC a, n1) : WordSiteIdx S (t :: w))) *
          (c⁻¹ * ∑ o', star (Cap o' n2) * star (Q o' n1)) =
        c⁻¹ * ∑ o, E ((b, o) : WordSiteIdx S (t :: w)) ((trC a, n1) : WordSiteIdx S (t :: w)) * star (Q o n1) := by
      intro n1
      set e : WordSiteIdx S w → ℂ := fun o => E ((b, o) : WordSiteIdx S (t :: w)) ((trC a, n1) : WordSiteIdx S (t :: w))
      calc ∑ n2, (∑ o, Cap o n2 * e o) * (c⁻¹ * ∑ o', star (Cap o' n2) * star (Q o' n1))
          = ∑ n2, ∑ o, ∑ o', Cap o n2 * e o * (c⁻¹ * (star (Cap o' n2) * star (Q o' n1))) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ o, ∑ o', ∑ n2, Cap o n2 * e o * (c⁻¹ * (star (Cap o' n2) * star (Q o' n1))) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun o _ => Finset.sum_comm
        _ = ∑ o, ∑ o', (c⁻¹ * (e o * star (Q o' n1))) * ∑ n2, Cap o n2 * star (Cap o' n2) := by
            refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n2 _ => by ring
        _ = ∑ o, c⁻¹ * (e o * star (Q o n1)) := by
            simp only [hU, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        _ = c⁻¹ * ∑ o, e o * star (Q o n1) := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl fun n1 _ => step n1]
    have hpair : ∀ Q' ∈ Matching.good SQ PQ, ∑ n1, ∑ o, Q' o n1 * star (Q o n1) = if Q' = Q then c else 0 := by
      intro Q' hQ''
      have e : ∑ n1, ∑ o, Q' o n1 * star (Q o n1) = (Q' * Q).trace := by
        rw [Finset.sum_comm, trace]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun n1 _ => ?_
        have := congrFun (congrFun (h.projQ Q hQ'.1).2 n1) o
        rw [conjTranspose_apply] at this
        rw [this]
      rw [e]
      by_cases hq : Q' = Q
      · subst hq; rw [(h.projQ Q' (Matching.mem_good.1 hQ'').1).1]; simp [c]
      · rw [h.orthQ Q' (Matching.mem_good.1 hQ'').1 Q hQ'.1 hq, trace_zero]; simp [hq]
    symm
    set τa := trC a
    calc ∑ n1, c⁻¹ * ∑ o, E ((b, o) : WordSiteIdx S (t :: w)) ((τa, n1) : WordSiteIdx S (t :: w)) * star (Q o n1)
        = c⁻¹ * ∑ n1, ∑ o, ∑ Q' ∈ Matching.good SQ PQ, PQ Q' b τa * (Q' o n1 * star (Q o n1)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n1 _ => ?_
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [summand_entry h, Finset.sum_mul]
          exact Finset.sum_congr rfl fun Q' _ => by ring
      _ = c⁻¹ * ∑ Q' ∈ Matching.good SQ PQ, PQ Q' b τa * ∑ n1, ∑ o, Q' o n1 * star (Q o n1) := by
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_congr rfl fun n1 _ => Finset.sum_comm, Finset.sum_comm]
      _ = c⁻¹ * ∑ Q' ∈ Matching.good SQ PQ, PQ Q' b τa * (if Q' = Q then c else 0) := by
          first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
          exact Finset.sum_congr rfl fun Q' hQ' => by rw [hpair Q' hQ']
      _ = bentLine (PQ Q) ((a, (b, ())) : WordSiteIdx S [t, t]) := by
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq', hQ, ↓reduceIte, bentLine]
          field_simp
          rfl
  -- the range projection
  obtain ⟨Q0, hQ0⟩ := hne
  have hVne : codeV (L := L) t w E ≠ 0 := by
    intro h0
    obtain ⟨γ, hγ⟩ := hrng ⟨Q0, hQ0⟩
    rw [h0, zero_mulVec] at hγ
    apply (Matching.mem_good.1 hQ0).2.2
    ext x x'
    have := congrFun hγ ((trC x', (x, ())) : WordSiteIdx S [t, t])
    simpa [bentLine, trC] using this
  obtain ⟨c, R, hc, h_vv, hRmem, -, hRh, hRV⟩ := exists_rangeProj C hVmem hVne
  have horth : ∀ i j : Matching.good SQ PQ, star (bentLine (PQ i)) ⬝ᵥ bentLine (PQ j) = if i = j then 1 else 0 := by
    intro i j
    have hi := Matching.mem_good.1 i.2
    rw [bentLine_dot _ _ (h.proj_p i hi.1).2]
    by_cases hij : i = j
    · subst hij; rw [(h.proj_p i hi.1).1, hrank i hi.1 hi.2.1 hi.2.2]; simp
    · rw [h.orthP i hi.1 j (Matching.mem_good.1 j.2).1 (fun e => hij (Subtype.ext e)), trace_zero]
      simp [hij]
  have hR := Matching.rangeProj_eq_sum hRh hc hRV h_vv (fun i : Matching.good SQ PQ => bentLine (PQ i))
    horth hcol hrng
  have e : (Matrix.of fun y z : WordSiteIdx S [t, t] => ∑ Q ∈ Matching.good SQ PQ,
      bentLine (PQ Q) y * star (bentLine (PQ Q) z)) = R := by
    rw [hR]
    ext y z
    simp only [Matrix.of_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    exact (Finset.sum_coe_sort (Matching.good SQ PQ) (fun Q => bentLine (PQ Q) y * star (bentLine (PQ Q) z))).symm
  rw [e]
  exact hRmem

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
