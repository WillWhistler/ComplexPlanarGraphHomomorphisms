module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.Supports

@[expose] public section

attribute [local simp] Function.swap

/-!
# Supports in the original site coordinates

See Lemma 12.7.

A self-adjoint idempotent `q` of a corner `c` that is a member of the corner collection is, read in the
base site, `Q = V_c q V_c^*` (`cornerQ`). It is `κ · (r_c g r_c)` for a member `g` of the original
collection and a nonzero `κ` of the corner field; since `Q` is idempotent, `κ` lies in the record field,
and `Q` is one of the actual projections of the base site (`exists_descent`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The entries of a vector of one site are those of an even tensor. -/
theorem vec_parity {D : ActualCollection L S conj} {t : Fin S.types} {v : SiteTensor L S [] [t]}
    (hv : v ∈ D.actual [] [t]) (a b : Fin (S.spin t)) (h : v ((a, b), ()) () ≠ 0) :
    S.parity t a.val = S.parity t b.val := by
  have e := ActualCollection.even_entry v (D.even v hv) ((a, b), ()) ()
  change v ((a, b), ()) () * sgn L.K 0 = sgn L.K (siteParity S (a, b) + 0) * v ((a, b), ()) () at e
  have hp : siteParity S (a, b) = 0 := by
    by_contra hne
    have h1 : siteParity S (a, b) = 1 := by
      generalize siteParity S (a, b) = p at hne
      fin_cases p
      · exact absurd rfl hne
      · rfl
    rw [h1] at e
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp only [sgn, ↓reduceIte, mul_one, add_zero, this] at e
    have h2 : (2 : L.K) * v ((a, b), ()) () = 0 := by linear_combination e
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Pins.two_ne_zero_field h3
    · exact h h3
  unfold siteParity at hp
  have h' : ∀ u w : ZMod 2, u + w = 0 → u = w := by decide
  exact h' _ _ hp

section Descent

variable (C : ActualCollection L S conj)

/-- The columns of a corner as a matrix. -/
def Vm (c : Fin (Kc C).S'.types) : Matrix (Fin (S.spin ((Kc C).data.base c))) (Fin ((Kc C).S'.spin c)) (Kc C).E.K :=
  Matrix.of fun s a => (Kc C).data.V c s a

/-- The conjugate transpose of the columns of a corner. -/
def Vadj (c : Fin (Kc C).S'.types) : Matrix (Fin ((Kc C).S'.spin c)) (Fin (S.spin ((Kc C).data.base c))) (Kc C).E.K :=
  Matrix.of fun a s => (Kc C).conjE ((Kc C).data.V c s a)

/-- The corner isometry is an isometry. -/
theorem Vadj_mul_Vm (c : Fin (Kc C).S'.types) : Vadj C c * Vm C c = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact (Kc C).laws.orth c a b

/-- A matrix of a corner read in its base site: `V_c q V_c^*`. -/
def cornerQ (c : Fin (Kc C).S'.types) (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K) :
    Matrix (Fin (S.spin ((Kc C).data.base c))) (Fin (S.spin ((Kc C).data.base c))) (Kc C).E.K :=
  Vm C c * q * Vadj C c

/-- Entries of a corner projection read back on the original site. -/
theorem cornerQ_apply (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K)
    (s s' : Fin (S.spin ((Kc C).data.base c))) :
    cornerQ C c q s s' = ∑ a, ∑ b, (Kc C).data.V c s a * q a b * (Kc C).conjE ((Kc C).data.V c s' b) := by
  simp only [cornerQ, Matrix.mul_apply, Vm, Vadj, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Carrying matrices to the original site is multiplicative. -/
theorem cornerQ_mul (c : Fin (Kc C).S'.types)
    (q q' : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K) :
    cornerQ C c q * cornerQ C c q' = cornerQ C c (q * q') := by
  unfold cornerQ
  rw [show Vm C c * q * Vadj C c * (Vm C c * q' * Vadj C c) =
      Vm C c * q * (Vadj C c * Vm C c) * q' * Vadj C c by simp only [Matrix.mul_assoc],
    Vadj_mul_Vm, Matrix.mul_one, Matrix.mul_assoc (Vm C c)]

/-- Carrying a self-adjoint matrix to the original site gives a self-adjoint matrix. -/
theorem cornerQ_adj (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K)
    (hq : ∀ a b, q a b = (Kc C).conjE (q b a)) (s s' : Fin (S.spin ((Kc C).data.base c))) :
    cornerQ C c q s s' = (Kc C).conjE (cornerQ C c q s' s) := by
  rw [cornerQ_apply, cornerQ_apply]
  simp only [map_sum, map_mul, (Kc C).laws.involutive]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hq]
  ring

/-- A matrix with zero vector is zero. -/
theorem siteVec_eq_zero {E : ExactFieldPresentation} {S' : SiteAlphabet} {c : Fin S'.types}
    {q : Matrix (Fin (S'.spin c)) (Fin (S'.spin c)) E.K} (h : siteVec q = 0) : q = 0 := by
  ext a b
  exact congrFun (congrFun h ((a, b), ())) ()

/-- The idempotent of a corner, entrywise: `V_c V_c^*`. -/
theorem Vm_mul_Vadj (c : Fin (Kc C).S'.types) (s y : Fin (S.spin ((Kc C).data.base c))) :
    (Vm C c * Vadj C c) s y = (Kc C).ι (pr C ((Kc C).data.base c) ((Kc C).point c) ((s, y), ()) ()) := by
  rw [Matrix.mul_apply, ← vv_fin]
  rfl

/-- **A member idempotent of a corner is a scaled member of the original collection** in the base
site. -/
theorem exists_scaled (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K)
    (hq : siteVec q ∈ (ActualCollection.withZero (Cc C)).actual [] [c]) :
    ∃ κ : (Kc C).E.K, κ ≠ 0 ∧ ∃ h ∈ (ActualCollection.withZero C).actual [] [(Kc C).data.base c],
      ∀ s s', cornerQ C c q s s' = κ * (Kc C).ι (h ((s, s'), ()) ()) := by
  rcases hq with (⟨f, ⟨κ, hκ, g, hg, rfl⟩, hfq⟩ | hq0) | hq0
  · set t := (Kc C).data.base c
    set p := pr C t ((Kc C).point c)
    have hp : p ∈ (ActualCollection.withZero C).actual [] [t] := (pr_mem C t _).1
    refine ⟨κ, hκ, Pins.cornerProj p * g,
      (ActualCollection.withZero C).comp_mem _ _ hg (ResCorners.cornerProj_mem_of hp), fun s s' => ?_⟩
    -- `q = V^* F V` with `F` the matrix of `κ g`
    let F : Matrix (Fin (S.spin t)) (Fin (S.spin t)) (Kc C).E.K :=
      Matrix.of fun y1 y2 => κ * (Kc C).ι (g ((y1, y2), ()) ())
    have hqF : q = Vadj C c * F * Vm C c := by
      ext a b
      have e := congrFun (congrFun hfq ((a, b), ())) ()
      change q a b = _ at e
      rw [e]
      simp only [Corner.compress, Corner.toM, Corner.adjM, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Corner.Φ, Corner.φ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, Matrix.one_apply_eq, mul_one,
        map_mul, (Kc C).laws.involutive, F, Vadj, Vm, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
      ring
    have hQ : cornerQ C c q = (Vm C c * Vadj C c) * F * (Vm C c * Vadj C c) := by
      rw [cornerQ, hqF]
      simp only [Matrix.mul_assoc]
    have hPm : Vm C c * Vadj C c = Matrix.of (fun x y => (Kc C).ι (p ((x, y), ()) ())) := by
      ext x y
      exact Vm_mul_Vadj C c x y
    rw [hQ, hPm]
    simp only [Matrix.mul_apply, F, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    have hcp : ∀ (x : SiteIdx S t) (y : Unit), Pins.cornerProj p ((s, s'), ()) (x, y) =
        p ((s, x.1), ()) () * p ((x.2, s'), ()) () := by
      intro x y
      cases y
      exact ResCorners.cornerProj_apply p (s, s') x
    simp only [hcp, Fintype.sum_prod_type, Fintype.univ_unit, Finset.sum_singleton, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y1 _ => Finset.sum_congr rfl fun y2 _ => ?_
    ring
  · refine ⟨1, one_ne_zero, 0, Or.inr rfl, fun s s' => ?_⟩
    rw [siteVec_eq_zero hq0]
    simp [cornerQ]
  · refine ⟨1, one_ne_zero, 0, Or.inr rfl, fun s s' => ?_⟩
    rw [siteVec_eq_zero hq0]
    simp [cornerQ]

/-- **The descent of a member idempotent of a corner**: read in the base site it is one of the
actual projections of the base site. -/
theorem exists_descent (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K)
    (hq : siteVec q ∈ (ActualCollection.withZero (Cc C)).actual [] [c]) (hqq : q * q = q)
    (hqs : ∀ a b, q a b = (Kc C).conjE (q b a)) :
    ∃ d : Fin (pm C ((Kc C).data.base c)), ∀ s s',
      (Kc C).ι (pr C ((Kc C).data.base c) d ((s, s'), ()) ()) = cornerQ C c q s s' := by
  classical
  set t := (Kc C).data.base c
  obtain ⟨κ, hκ, h, hh, hQ⟩ := exists_scaled C c q hq
  have hinj := (Kc C).ι.injective
  have hidem : ∀ s s', ∑ x, cornerQ C c q s x * cornerQ C c q x s' = cornerQ C c q s s' := by
    intro s s'
    have := congrFun (congrFun (cornerQ_mul C c q q) s) s'
    rw [Matrix.mul_apply, hqq] at this
    exact this
  -- a projection `p'` of the base site with `ι p' = V q V^*`
  obtain ⟨p', hp'mem, hp'Q⟩ : ∃ p' : SiteTensor L S [] [t], p' ∈ (ActualCollection.withZero C).actual [] [t] ∧
      ∀ s s', (Kc C).ι (p' ((s, s'), ()) ()) = cornerQ C c q s s' := by
    by_cases hz : ∀ s s', h ((s, s'), ()) () = 0
    · refine ⟨0, Or.inr rfl, fun s s' => ?_⟩
      rw [hQ, hz]
      simp
    · push Not at hz
      obtain ⟨s0, s0', he⟩ := hz
      have e := hidem s0 s0'
      simp only [hQ] at e
      have e' : κ * (Kc C).ι (∑ x, h ((s0, x), ()) () * h ((x, s0'), ()) ()) =
          (Kc C).ι (h ((s0, s0'), ()) ()) := by
        apply mul_left_cancel₀ hκ
        rw [← e, map_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [map_mul]; ring
      have hHH : ∑ x, h ((s0, x), ()) () * h ((x, s0'), ()) () ≠ 0 := by
        intro h0
        rw [h0, map_zero, mul_zero] at e'
        exact he (hinj (by rw [← e', map_zero]))
      set κ0 := h ((s0, s0'), ()) () / ∑ x, h ((s0, x), ()) () * h ((x, s0'), ()) ()
      have hκ0 : (Kc C).ι κ0 = κ := by
        rw [map_div₀, ← e', mul_div_assoc, div_self ((map_ne_zero _).mpr hHH), mul_one]
      refine ⟨κ0 • h, (ActualCollection.withZero C).smul_mem _ _ (div_ne_zero he hHH) hh,
        fun s s' => ?_⟩
      rw [hQ, ← hκ0, ← map_mul]
      rfl
  have hproj : IsProjV conj p' := by
    refine ⟨fun a b => hinj ?_, fun a b => hinj ?_, fun a b hab => vec_parity hp'mem a b hab⟩
    · change (Kc C).ι (p' ((a, b), ()) ()) = (Kc C).ι (conj (p' ((b, a), ()) ()))
      rw [(Kc C).hι, hp'Q, hp'Q, cornerQ_adj C c q hqs]
    · change (Kc C).ι (∑ x, p' ((a, x), ()) () * p' ((x, b), ()) ()) = (Kc C).ι (p' ((a, b), ()) ())
      rw [map_sum]
      simp only [map_mul, hp'Q]
      exact hidem a b
  obtain ⟨d, hd⟩ := exists_projAt (ActualCollection.withZero C) t ⟨hp'mem, hproj⟩
  refine ⟨d, fun s s' => ?_⟩
  change (Kc C).ι (projAt (ActualCollection.withZero C) t d ((s, s'), ()) ()) = _
  rw [hd, hp'Q]

/-- Carrying a matrix to the original site preserves its trace. -/
theorem trace_cornerQ (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K) :
    (cornerQ C c q).trace = q.trace := by
  unfold cornerQ
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Vadj_mul_Vm, Matrix.one_mul]

/-- The trace of `1 - q` for a self-adjoint idempotent `q` is a sum of squared moduli. -/
theorem emb_trace_sub {E : ExactFieldPresentation} {σ : E.K →+* E.K}
    (hσ : ∀ z, E.complexEmbedding (σ z) = starRingEnd ℂ (E.complexEmbedding z)) {k : ℕ}
    (q : Matrix (Fin k) (Fin k) E.K) (hqq : q * q = q) (hqs : ∀ a b, q a b = σ (q b a)) :
    E.complexEmbedding (1 - q).trace = ((∑ a, ∑ b, Complex.normSq (E.complexEmbedding ((1 - q) a b)) : ℝ) : ℂ) := by
  have hrr : (1 - q) * (1 - q) = 1 - q := by
    rw [sub_mul, mul_sub, mul_sub, hqq, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
    abel
  have hrs : ∀ a b, (1 - q) a b = σ ((1 - q) b a) := by
    intro a b
    simp only [Matrix.sub_apply, Matrix.one_apply, map_sub, hqs a b]
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Matrix.trace, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e := congrFun (congrFun hrr a) a
  rw [Matrix.mul_apply] at e
  rw [Matrix.diag_apply, ← e, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, hrs b a, hσ, Complex.mul_conj]

/-- **The corner of a support**: a member idempotent `q` of the corner `c` gives a corner `c'` over
the same base site with `V_{c'} V_{c'}^* = V_c q V_c^*`, of dimension at most that of `c`, equal to `c`
exactly when `q = 1`. -/
theorem exists_supportCorner (c : Fin (Kc C).S'.types)
    (q : Matrix (Fin ((Kc C).S'.spin c)) (Fin ((Kc C).S'.spin c)) (Kc C).E.K)
    (hq : siteVec q ∈ (ActualCollection.withZero (Cc C)).actual [] [c]) (hqq : q * q = q)
    (hqs : ∀ a b, q a b = (Kc C).conjE (q b a)) :
    ∃ c' : Fin (Kc C).S'.types, (Kc C).data.base c' = (Kc C).data.base c ∧
      (∀ (s s' : ℕ) (hs : s < S.spin ((Kc C).data.base c)) (hs' : s' < S.spin ((Kc C).data.base c)),
        ∑ a ∈ Finset.range ((Kc C).S'.spin c'), Compress.Vn (Kc C).data c' s a *
          (Kc C).conjE (Compress.Vn (Kc C).data c' s' a) = cornerQ C c q ⟨s, hs⟩ ⟨s', hs'⟩) ∧
      (∀ (s s' : ℕ), ¬ (s < S.spin ((Kc C).data.base c) ∧ s' < S.spin ((Kc C).data.base c)) →
        ∑ a ∈ Finset.range ((Kc C).S'.spin c'), Compress.Vn (Kc C).data c' s a *
          (Kc C).conjE (Compress.Vn (Kc C).data c' s' a) = 0) ∧
      (Kc C).S'.spin c' ≤ (Kc C).S'.spin c ∧
      ((Kc C).S'.spin c' = (Kc C).S'.spin c → c' = c) ∧ (c' = c → q = 1) := by
  classical
  obtain ⟨d, hd⟩ := exists_descent C c q hq hqq hqs
  -- the dimensions as traces
  have hcast : (((Kc C).S'.spin ((Kc C).corner ((Kc C).data.base c) d) : ℕ) : (Kc C).E.K) = q.trace := by
    have h1 := congrArg (Kc C).ι (spin_corner C _ d)
    rw [map_natCast, map_sum] at h1
    rw [h1, ← trace_cornerQ C c q, Matrix.trace]
    exact Finset.sum_congr rfl fun s _ => hd s s
  have hcast' : (((Kc C).S'.spin c : ℕ) : (Kc C).E.K) = (1 : Matrix (Fin ((Kc C).S'.spin c))
      (Fin ((Kc C).S'.spin c)) (Kc C).E.K).trace := by
    simp
  have hdiff := emb_trace_sub (Kc C).hconjE q hqq hqs
  rw [Matrix.trace_sub, map_sub, ← hcast, ← hcast', map_natCast, map_natCast] at hdiff
  have hreal : ((Kc C).S'.spin c : ℝ) - ((Kc C).S'.spin ((Kc C).corner ((Kc C).data.base c) d) : ℝ) =
      ∑ a, ∑ b, Complex.normSq ((Kc C).E.complexEmbedding ((1 - q) a b)) := by
    exact_mod_cast hdiff
  have hnn : 0 ≤ ∑ a, ∑ b, Complex.normSq ((Kc C).E.complexEmbedding ((1 - q) a b)) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _
  have hq1 : (Kc C).S'.spin ((Kc C).corner ((Kc C).data.base c) d) = (Kc C).S'.spin c → q = 1 := by
    intro heq
    rw [heq, sub_self] at hreal
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp hreal.symm
    ext a b
    have hb := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _).mp
      (hall a (Finset.mem_univ _)) b (Finset.mem_univ _)
    rw [Complex.normSq_eq_zero, map_eq_zero_iff _ (Kc C).E.complexEmbedding.injective,
      Matrix.sub_apply, sub_eq_zero] at hb
    exact hb.symm
  have hceq : q = 1 → (Kc C).corner ((Kc C).data.base c) d = c := by
    intro h1
    have hpt : pr C _ d = pr C _ ((Kc C).point c) := by
      ext ⟨⟨s, s'⟩, ⟨⟩⟩ ⟨⟩
      apply (Kc C).ι.injective
      rw [hd, h1, ← Vm_mul_Vadj]
      unfold cornerQ
      rw [Matrix.mul_one]
    rw [projAt_injective _ _ hpt]
    exact (Kc C).corner_point c
  refine ⟨(Kc C).corner ((Kc C).data.base c) d, base_corner C _ d, fun s s' hs hs' => ?_, fun s s' hn => ?_, ?_, ?_, ?_⟩
  · rw [vv_corner, ResCorners.siteEntry_of_lt _ _ _ hs hs', hd]
  · rw [vv_corner, ResCorners.siteEntry_of_not _ _ _ hn, map_zero]
  · have : ((Kc C).S'.spin ((Kc C).corner ((Kc C).data.base c) d) : ℝ) ≤ (Kc C).S'.spin c := by linarith
    exact_mod_cast this
  · exact fun h => hceq (hq1 h)
  · intro h
    apply hq1
    rw [h]

end Descent

end Step1

end SymPlGH.Evaluation.Odd.Overlap
