module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.PinChains
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerBasis
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerNorm
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedSpinors
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CornerCollection

/-!
# The corner sites of resolutions

See Lemma 12.7.

For a resolution `r_1, …, r_m` of every site type, each point `r_d` is a sum `∑_j u_j u_j^*/⟨u_j,u_j⟩` of
pairwise orthogonal homogeneous vectors (`CornerBasis.exists_decomp`); their number is the trace of
`r_d`. In one extension field with square roots of the norms the normalised vectors are the columns
of the corner `V_{t,d}`: orthonormal, homogeneous, with `V V^* = r_d`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace ResCorners

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- The entries of a vector of one site as a matrix on `Fin (dim S_t)`. -/
def projMat {t : Fin S.types} (v : SiteTensor L S [] [t]) : Fin (S.spin t) → Fin (S.spin t) → L.K :=
  fun a b => v ((a, b), ()) ()

/-- Over an actual collection, a vector of zero norm is zero. -/
theorem ip_self_zero (C : ActualCollection L S conj) {n : ℕ} (v : Fin n → L.K)
    (h : CornerBasis.ip conj v v = 0) : v = 0 := by
  have hsum : ∑ i, (Complex.normSq (L.complexEmbedding (v i)) : ℂ) = 0 := by
    have := congrArg L.complexEmbedding h
    rw [map_zero, CornerBasis.ip, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, C.conj_embedding, Complex.normSq_eq_conj_mul_self]
  have hsum' : ∑ i, Complex.normSq (L.complexEmbedding (v i)) = 0 := by exact_mod_cast hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp hsum'
  funext i
  have hi := hall i (Finset.mem_univ _)
  rw [Complex.normSq_eq_zero, map_eq_zero_iff _ L.complexEmbedding.injective] at hi
  exact hi

/-- The matrix of each resolution point is a projection. -/
theorem isProj (C : ActualCollection L S conj) {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) (d : Fin m) :
    CornerBasis.IsProj conj (fun a => S.parity t a.val) (projMat (r d)) where
  selfAdj a b := hr.selfAdj d a b
  idem a b := by
    have h := Pins.prod_entries hr d d a b
    simp only [↓reduceIte] at h
    exact h
  even a b h := by
    have h2 := Pins.entry_even hr d (a, b) h
    change S.parity t a.val + S.parity t b.val = 0 at h2
    have h3 := eq_neg_of_add_eq_zero_left h2
    rwa [ZMod.neg_eq_self_mod_two] at h3

/-- Each projection of a resolution has an orthogonal homogeneous decomposition. -/
theorem exists_decomp (C : ActualCollection L S conj) {t : Fin S.types} {m : ℕ}
    {r : Fin m → SiteTensor L S [] [t]} (hr : IsResolution C t m r) (d : Fin m) :
    ∃ l, CornerBasis.Decomp conj (fun a => S.parity t a.val) (projMat (r d)) l :=
  CornerBasis.exists_decomp (Pins.conj_invol C) (ip_self_zero C) _ _ _ rfl (isProj C hr d)

/-- The natural-index corner column inside the range is the corner column. -/
theorem Vn_of_lt {E : ExactFieldPresentation} {S' : SiteAlphabet} (data : Corner.CornerData E S S')
    (c : Fin S'.types) (s a : ℕ) (hs : s < S.spin (data.base c)) (ha : a < S'.spin c) :
    Compress.Vn data c s a = data.V c ⟨s, hs⟩ ⟨a, ha⟩ := by
  unfold Compress.Vn
  split_ifs with h
  · rfl
  · exact absurd ⟨hs, ha⟩ h

/-- The natural-index corner column outside the range is zero. -/
theorem Vn_of_not {E : ExactFieldPresentation} {S' : SiteAlphabet} (data : Corner.CornerData E S S')
    (c : Fin S'.types) (s a : ℕ) (hs : ¬ s < S.spin (data.base c)) : Compress.Vn data c s a = 0 := by
  unfold Compress.Vn
  split_ifs with h
  · exact absurd h.1 hs
  · rfl

/-- The natural-index site entry inside the range is the entry. -/
theorem siteEntry_of_lt {t : Fin S.types} (v : SiteTensor L S [] [t]) (a b : ℕ) (ha : a < S.spin t)
    (hb : b < S.spin t) : siteEntry v a b = v ((⟨a, ha⟩, ⟨b, hb⟩), ()) () := by
  unfold siteEntry
  split_ifs with h
  · rfl
  · exact absurd ⟨ha, hb⟩ h

/-- The natural-index site entry outside the range is zero. -/
theorem siteEntry_of_not {t : Fin S.types} (v : SiteTensor L S [] [t]) (a b : ℕ)
    (h : ¬ (a < S.spin t ∧ b < S.spin t)) : siteEntry v a b = 0 := by
  unfold siteEntry
  split_ifs
  rfl

/-- **The corner sites of a family of resolutions**, over an extension field. -/
structure Corners (D : ActualCollection L S conj) (m : Fin S.types → ℕ)
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) where
  E : ExactFieldPresentation
  ι : L.K →+* E.K
  conjE : E.K →+* E.K
  hι : ∀ z, ι (conj z) = conjE (ι z)
  hconjE : ∀ z, E.complexEmbedding (conjE z) = starRingEnd ℂ (E.complexEmbedding z)
  hemb : ∀ z, E.complexEmbedding (ι z) = L.complexEmbedding z
  S' : SiteAlphabet
  data : Corner.CornerData E S S'
  laws : Corner.CornerLaws data conjE
  corner : (t : Fin S.types) → Fin (m t) → Fin S'.types
  base_corner : ∀ t d, data.base (corner t d) = t
  corner_surj : ∀ c, ∃ t d, corner t d = c
  corner_inj : ∀ t d t' d', corner t d = corner t' d' → (⟨t, d⟩ : Σ t, Fin (m t)) = ⟨t', d'⟩
  sum_spin : ∀ t, ∑ d, S'.spin (corner t d) = S.spin t
  spin_pos : ∀ t d, 0 < S'.spin (corner t d)
  vv : ∀ t d (s s' : ℕ), ∑ a ∈ Finset.range (S'.spin (corner t d)),
    Compress.Vn data (corner t d) s a * conjE (Compress.Vn data (corner t d) s' a) =
      ι (siteEntry (r t d) s s')
  point : (c : Fin S'.types) → Fin (m (data.base c))
  vvc : ∀ c (s s' : ℕ), ∑ a ∈ Finset.range (S'.spin c),
    Compress.Vn data c s a * conjE (Compress.Vn data c s' a) = ι (siteEntry (r (data.base c) (point c)) s s')

/-- Every family of resolutions has corner data Lemma 12.7. -/
theorem exists_corners (D : ActualCollection L S conj) (m : Fin S.types → ℕ)
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (hD : ∀ t, IsResolution D t (m t) (r t)) :
    Nonempty (Corners D m r) := by
  classical
  choose l hl using fun (p : Σ t, Fin (m t)) => exists_decomp D (hD p.1) p.2
  let A := Σ p : (Σ t, Fin (m t)), Fin (l p).length
  let u : (a : A) → Fin (S.spin a.1.1) → L.K := fun a => ((l a.1)[a.2.1]).1
  have hmem : ∀ a : A, (l a.1)[a.2.1] ∈ l a.1 := fun a => List.getElem_mem _
  let N : A → L.K := fun a => CornerBasis.ip conj (u a) (u a)
  let x : A → ℝ := fun a => ∑ i, Complex.normSq (L.complexEmbedding (u a i))
  have hN : ∀ a, L.complexEmbedding (N a) = (x a : ℂ) := by
    intro a
    simp only [N, x, CornerBasis.ip, map_sum, map_mul, D.conj_embedding, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
  have hx : ∀ a, 0 < x a := by
    intro a
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _) (fun h0 => ?_)
    apply (hl a.1).ne _ (hmem a)
    apply L.complexEmbedding.injective
    rw [map_zero]
    exact (hN a).trans (by rw [← h0]; simp)
  obtain ⟨E, ι, conjE, sq, hι, hc, hemb, hsq, hsqc, hsq0⟩ :=
    CornerBasis.exists_sqrtField L conj D.conj_embedding N x hx hN
  have hinvE : ∀ z, conjE (conjE z) = z := by
    intro z
    apply E.complexEmbedding.injective
    rw [hc, hc]
    simp
  let e := Fintype.equivFin (Σ t, Fin (m t))
  let S' : SiteAlphabet := ⟨Fintype.card (Σ t, Fin (m t)), fun c => (l (e.symm c)).length,
    fun c a => if h : a < (l (e.symm c)).length then ((l (e.symm c))[a]).2 else 0⟩
  let data : Corner.CornerData E S S' := ⟨fun c => (e.symm c).1,
    fun c s a => ι (u ⟨e.symm c, a⟩ s) / sq ⟨e.symm c, a⟩⟩
  have hinv := Pins.conj_invol D
  have hsymm : ∀ {n : ℕ} (v w : Fin n → L.K), CornerBasis.ip conj v w = conj (CornerBasis.ip conj w v) := by
    intro n v w
    simp only [CornerBasis.ip, map_sum, map_mul, hinv]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hconjV : ∀ c s a, conjE (data.V c s a) = ι (conj (u ⟨e.symm c, a⟩ s)) / sq ⟨e.symm c, a⟩ := by
    intro c s a
    change conjE (ι (u ⟨e.symm c, a⟩ s) / sq ⟨e.symm c, a⟩) = _
    rw [map_div₀, ← hι, hsqc]
  have hdivN : ∀ (a : A) (z : L.K), ι z / (sq a * sq a) = ι (z / N a) := by
    intro a z
    rw [hsq, map_div₀]
  have orth : ∀ c a b, ∑ s, conjE (data.V c s a) * data.V c s b = if a = b then 1 else 0 := by
    intro c a b
    have hsum : ∑ s, conjE (data.V c s a) * data.V c s b =
        ι (CornerBasis.ip conj (u ⟨e.symm c, a⟩) (u ⟨e.symm c, b⟩)) / (sq ⟨e.symm c, a⟩ * sq ⟨e.symm c, b⟩) := by
      rw [CornerBasis.ip, map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hconjV]
      change ι (conj (u ⟨e.symm c, a⟩ s)) / sq ⟨e.symm c, a⟩ * (ι (u ⟨e.symm c, b⟩ s) / sq ⟨e.symm c, b⟩) = _
      rw [map_mul]
      ring
    rw [hsum]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [hsq]
      exact div_self ((map_ne_zero ι).mpr ((hl _).ne _ (hmem ⟨e.symm c, a⟩)))
    · simp only [hab, ↓reduceIte]
      have hp := List.pairwise_iff_getElem.mp (hl (e.symm c)).pairwise
      have h0 : CornerBasis.ip conj (u ⟨e.symm c, a⟩) (u ⟨e.symm c, b⟩) = 0 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
        · exact hp a.1 b.1 a.2 b.2 h
        · rw [hsymm, hp b.1 a.1 b.2 a.2 h, map_zero]
      rw [h0, map_zero, zero_div]
  have homog : ∀ c s a, data.V c s a ≠ 0 → S.parity (data.base c) s.val = S'.parity c a.val := by
    intro c s a h
    have hu : u ⟨e.symm c, a⟩ s ≠ 0 := by
      intro h0
      apply h
      change ι (u ⟨e.symm c, a⟩ s) / sq ⟨e.symm c, a⟩ = 0
      rw [h0, map_zero, zero_div]
    have := (hl (e.symm c)).homog _ (hmem ⟨e.symm c, a⟩) s hu
    change S.parity (e.symm c).1 s.val = if h : a.val < (l (e.symm c)).length then ((l (e.symm c))[a.val]).2 else 0
    split_ifs with h
    · exact this
    · exact absurd a.2 h
  have vvc : ∀ c (s s' : ℕ), ∑ a ∈ Finset.range (S'.spin c),
      Compress.Vn data c s a * conjE (Compress.Vn data c s' a) =
        ι (siteEntry (r (e.symm c).1 (e.symm c).2) s s') := by
    intro c s s'
    by_cases hs : s < S.spin (e.symm c).1 ∧ s' < S.spin (e.symm c).1
    · rw [Finset.sum_range]
      have hterm : ∀ a : Fin (S'.spin c), Compress.Vn data c s a.val * conjE (Compress.Vn data c s' a.val) =
          ι (u ⟨e.symm c, a⟩ ⟨s, hs.1⟩ * conj (u ⟨e.symm c, a⟩ ⟨s', hs.2⟩) / N ⟨e.symm c, a⟩) := by
        intro a
        rw [Vn_of_lt data c s a.val hs.1 a.2, Vn_of_lt data c s' a.val hs.2 a.2, hconjV, ← hdivN]
        change ι (u ⟨e.symm c, a⟩ ⟨s, hs.1⟩) / sq ⟨e.symm c, a⟩ *
          (ι (conj (u ⟨e.symm c, a⟩ ⟨s', hs.2⟩)) / sq ⟨e.symm c, a⟩) = _
        rw [map_mul]
        ring
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← map_sum, siteEntry_of_lt _ _ _ hs.1 hs.2]
      congr 1
      have h := (hl (e.symm c)).sum ⟨s, hs.1⟩ ⟨s', hs.2⟩
      rw [← Fin.sum_univ_fun_getElem] at h
      exact h.symm
    · rw [siteEntry_of_not _ _ _ hs, map_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : s < S.spin (e.symm c).1
      · have h2 : ¬ s' < S.spin (e.symm c).1 := fun h2 => hs ⟨h1, h2⟩
        rw [Vn_of_not data c s' a h2, map_zero, mul_zero]
      · rw [Vn_of_not data c s a h1, zero_mul]
  have : CharZero L.K := algebraRat.charZero L.K
  have hee : ∀ p, e.symm (e p) = p := e.symm_apply_apply
  have hlen : ∀ p : (Σ t, Fin (m t)), ((l p).length : L.K) = ∑ s, projMat (r p.1 p.2) s s := by
    intro p
    have h1 : ∀ s, projMat (r p.1 p.2) s s =
        ∑ j : Fin (l p).length, (l p)[j.1].1 s * conj ((l p)[j.1].1 s) /
          CornerBasis.ip conj (l p)[j.1].1 (l p)[j.1].1 := by
      intro s
      rw [(hl p).sum s s, Fin.sum_univ_fun_getElem (l p)
        (fun q => q.1 s * conj (q.1 s) / CornerBasis.ip conj q.1 q.1)]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin (l p).length, ∑ s, (l p)[j.1].1 s * conj ((l p)[j.1].1 s) /
        CornerBasis.ip conj (l p)[j.1].1 (l p)[j.1].1 = 1 := by
      intro j
      rw [← Finset.sum_div]
      have : ∑ s, (l p)[j.1].1 s * conj ((l p)[j.1].1 s) = CornerBasis.ip conj (l p)[j.1].1 (l p)[j.1].1 := by
        unfold CornerBasis.ip
        exact Finset.sum_congr rfl fun s _ => mul_comm _ _
      rw [this, div_self ((hl p).ne _ (List.getElem_mem _))]
    simp_rw [h2]
    simp
  have hsum_spin : ∀ t, ∑ d, (l ⟨t, d⟩).length = S.spin t := by
    intro t
    apply Nat.cast_injective (R := L.K)
    push_cast
    simp_rw [hlen]
    refine (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun d s => projMat (r t d) s s)).trans ?_
    have hu : ∀ s : Fin (S.spin t), ∑ d, projMat (r t d) s s = 1 := by
      intro s
      have hsum := congrFun (congrFun (hD t).sum ((s, s), ())) ()
      rw [Matrix.sum_apply] at hsum
      change ∑ d, r t d ((s, s), ()) () = 1
      rw [hsum]
      simp [siteUnit]
    simp_rw [hu]
    simp
  have hspin_pos : ∀ t d, 0 < (l ⟨t, d⟩).length := by
    intro t d
    rw [Nat.pos_iff_ne_zero]
    intro h0
    apply (hD t).ne_zero d
    ext y x
    obtain ⟨⟨a, b⟩, ⟨⟩⟩ := y
    have := (hl ⟨t, d⟩).sum a b
    rw [List.length_eq_zero_iff.mp h0] at this
    exact this
  refine ⟨⟨E, ι, conjE, hι, hc, hemb, S', data, ⟨hinvE, orth, homog⟩, fun t d => e ⟨t, d⟩,
    fun t d => by simp [data], fun c => ⟨(e.symm c).1, (e.symm c).2, by simp⟩,
    fun t d t' d' h => e.injective h,
    fun t => (Finset.sum_congr rfl fun d _ => by
      show (l (e.symm (e ⟨t, d⟩))).length = (l ⟨t, d⟩).length
      rw [hee]).trans (hsum_spin t),
    fun t d => by
      show 0 < (l (e.symm (e ⟨t, d⟩))).length
      rw [hee]
      exact hspin_pos t d,
    fun t d s s' => ?_, fun c => (e.symm c).2, vvc⟩⟩
  have h := vvc (e ⟨t, d⟩) s s'
  rw [Equiv.symm_apply_apply] at h
  exact h

/-- The entry of the corner projection of a site vector `v` at `(Y, Y')` is `v (Y.1, Y'.1) * v
    (Y'.2, Y.2)`. -/
theorem cornerProj_apply {t : Fin S.types} (v : SiteTensor L S [] [t]) (Y Y' : SiteIdx S t) :
    Pins.cornerProj v (Y, ()) (Y', ()) = v ((Y.1, Y'.1), ()) () * v ((Y'.2, Y.2), ()) () := by
  unfold Pins.cornerProj
  change ∑ x : WordSiteIdx S [t, t],
      (if x.1.2 = x.2.1.1 ∧ Y.1 = x.1.1 ∧ Y.2 = x.2.1.2 then (1 : L.K) else 0) *
        ((∑ w : WordSiteIdx S [t, t],
          (if w.1.2 = w.2.1.1 ∧ x.1.1 = w.1.1 ∧ x.1.2 = w.2.1.2 then (1 : L.K) else 0) *
            (v (w.1, ()) () * (1 : SiteTensor L S [t] [t]) w.2 (Y', ()))) * v (x.2.1, ()) ()) = _
  simp [Fintype.sum_prod_type, ite_and, Matrix.one_apply]

/-- The corner projection of an actual site vector is actual. -/
theorem cornerProj_mem_of {D : ActualCollection L S conj} {t : Fin S.types} {v : SiteTensor L S [] [t]}
    (hv : v ∈ D.actual [] [t]) : Pins.cornerProj v ∈ D.actual [t] [t] :=
  D.comp_mem _ _ (D.tensor_mem _ _ (D.comp_mem _ _ (D.tensor_mem _ _ hv (D.id_mem [t])) (D.mul_mem t)) hv)
    (D.mul_mem t)

variable {D : ActualCollection L S conj} {m : Fin S.types → ℕ}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- The sum over the columns of one corner, read on the indices of its base site. -/
theorem vv_fin (K : Corners D m r) (c : Fin K.S'.types) (s s' : Fin (S.spin (K.data.base c))) :
    ∑ a, K.data.V c s a * K.conjE (K.data.V c s' a) =
      K.ι (r (K.data.base c) (K.point c) ((s, s'), ()) ()) := by
  have h := K.vvc c s.val s'.val
  rw [Finset.sum_range, siteEntry_of_lt _ _ _ s.2 s'.2] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Vn_of_lt K.data c s.val a.val s.2 a.2, Vn_of_lt K.data c s'.val a.val s'.2 a.2]

/-- **The corner projections are actual** once the points of the resolutions are. -/
theorem projActual (K : Corners D m r) (hD : ∀ t, IsResolution D t (m t) (r t))
    (hpin : ∀ t d, r t d ∈ D.actual [] [t]) :
    Corner.ProjActual (D.map K.ι K.conjE K.hι K.hconjE) K.data := by
  intro c
  refine ⟨1, one_ne_zero, 1, one_ne_zero, Pins.cornerProj (r (K.data.base c) (K.point c)),
    cornerProj_mem_of (hpin _ _), ?_⟩
  rw [one_smul, one_smul]
  ext y y'
  change (Corner.Φ K.data K.conjE [c] * Corner.adjM K.conjE (Corner.Φ K.data K.conjE [c])) y y' =
    K.ι (Pins.cornerProj (r (K.data.base c) (K.point c)) y y')
  obtain ⟨Y, ⟨⟩⟩ := y
  obtain ⟨Y', ⟨⟩⟩ := y'
  rw [Corner.Φ_single_mul_adj, cornerProj_apply, map_mul]
  have hinv : ∀ z, K.conjE (K.conjE z) = z := K.laws.involutive
  calc ∑ x, Corner.φ K.data K.conjE c Y x * K.conjE (Corner.φ K.data K.conjE c Y' x)
      = (∑ a, K.data.V c Y.1 a * K.conjE (K.data.V c Y'.1 a)) *
          K.conjE (∑ b, K.data.V c Y.2 b * K.conjE (K.data.V c Y'.2 b)) := by
        rw [Fintype.sum_prod_type, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Corner.φ, Matrix.of_apply, map_mul, hinv]
        ring
    _ = _ := by
        rw [vv_fin, vv_fin, ← K.hι, ← (hD _).selfAdj]

/-- The corners of the resolutions resolve the identity of every site. -/
def cornerResolution (K : Corners D m r) (hD : ∀ t, IsResolution D t (m t) (r t)) :
    Compress.CornerResolution K.data K.conjE where
  m := m
  corner := K.corner
  base_corner := K.base_corner
  complete t s s' hs hs' := by
    simp only [K.vv]
    rw [← map_sum]
    have hsum := congrFun (congrFun (hD t).sum ((⟨s, hs⟩, ⟨s', hs'⟩), ())) ()
    rw [Matrix.sum_apply] at hsum
    simp only [siteEntry_of_lt _ _ _ hs hs', hsum]
    simp only [siteUnit, Matrix.of_apply, Fin.mk.injEq]
    split_ifs <;> simp

/-- The sum of squares is at most the square of the sum. -/
theorem sum_sq_le {n : ℕ} (f : Fin n → ℕ) : ∑ i, f i * f i ≤ (∑ i, f i) * (∑ i, f i) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)

/-- For at least two positive terms the sum of squares is less than the square of the sum. -/
theorem sum_sq_lt {n : ℕ} (f : Fin n → ℕ) (hpos : ∀ i, 0 < f i) (hn : 2 ≤ n) :
    ∑ i, f i * f i < (∑ i, f i) * (∑ i, f i) := by
  rw [Finset.sum_mul]
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  refine Finset.sum_lt_sum (fun i hi => Nat.mul_le_mul_left _
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)) ⟨a, Finset.mem_univ _, ?_⟩
  refine Nat.mul_lt_mul_of_pos_left ?_ (hpos a)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have : f b ≤ ∑ x ∈ Finset.univ.erase a, f x :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩)
  have := hpos b
  omega

/-- **The measure decreases**: the corner alphabet of resolutions, one of which has two or more
terms, has a smaller sum of squared dimensions. -/
theorem siteMeasure_lt (K : Corners D m r) (h2 : ∃ t, 2 ≤ m t) : siteMeasure K.S' < siteMeasure S := by
  let φ : (Σ t, Fin (m t)) ≃ Fin K.S'.types := Equiv.ofBijective (fun p => K.corner p.1 p.2)
    ⟨fun p q h => by
      obtain ⟨t, d⟩ := p
      obtain ⟨t', d'⟩ := q
      exact K.corner_inj t d t' d' h,
     fun c => by
      obtain ⟨t, d, h⟩ := K.corner_surj c
      exact ⟨⟨t, d⟩, h⟩⟩
  have hφ : siteMeasure K.S' = ∑ t, ∑ d, K.S'.spin (K.corner t d) * K.S'.spin (K.corner t d) := by
    unfold siteMeasure
    rw [← Equiv.sum_comp φ, Fintype.sum_sigma]
    rfl
  rw [hφ]
  unfold siteMeasure
  obtain ⟨t0, ht0⟩ := h2
  refine Finset.sum_lt_sum (fun t _ => ?_) ⟨t0, Finset.mem_univ _, ?_⟩
  · have := sum_sq_le (fun d => K.S'.spin (K.corner t d))
    rwa [K.sum_spin t] at this
  · have := sum_sq_lt (fun d => K.S'.spin (K.corner t0 d)) (K.spin_pos t0) ht0
    rwa [K.sum_spin t0] at this

end ResCorners

end SymPlGH.Evaluation.Odd.Overlap
