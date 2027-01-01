module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.ResolutionCorners

/-!
# The corner sites of all actual projections

Theorem 15.22.

* `projSet`: the even self-adjoint idempotents of a site that are members of the collection; there are
  finitely many (`projSet_finite`), since a ray holds at most one nonzero idempotent.
* `ProjCorners`, `exists_projCorners`: for a finite family of even self-adjoint idempotents of every
  site, one extension field with corner sites `V_c`, orthonormal and homogeneous, with `V_c V_c^*` the
  idempotent of `c` and the dimension of `c` its trace.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- An even self-adjoint idempotent of one site, entrywise. -/
def IsProjV (conj : L.K →+* L.K) {t : Fin S.types} (p : SiteTensor L S [] [t]) : Prop :=
  CornerBasis.IsProj conj (fun a => S.parity t a.val) (ResCorners.projMat p)

/-- **The actual projections of a site.** -/
def projSet (C : ActualCollection L S conj) (t : Fin S.types) : Set (SiteTensor L S [] [t]) :=
  {p | p ∈ C.actual [] [t] ∧ IsProjV conj p}

/-- Two nonzero projections on the same ray are equal. -/
theorem eq_of_ray {t : Fin S.types} {p q : SiteTensor L S [] [t]} (hp : IsProjV conj p)
    (hq : IsProjV conj q) (hq0 : q ≠ 0) (c : L.K) (h : q = c • p) : q = p := by
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact hq0 (by rw [h, smul_zero])
  obtain ⟨E, hE⟩ : ∃ E, p E () ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hp0 (by ext y u; cases u; exact hall y)
  obtain ⟨⟨a, b⟩, ⟨⟩⟩ := E
  have h1 := hq.idem a b
  simp only [h] at h1
  change ∑ x, c * ResCorners.projMat p a x * (c * ResCorners.projMat p x b) =
    c * ResCorners.projMat p a b at h1
  rw [show ∑ x, c * ResCorners.projMat p a x * (c * ResCorners.projMat p x b) =
    c * c * ∑ x, ResCorners.projMat p a x * ResCorners.projMat p x b from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring, hp.idem a b] at h1
  have hpe : ResCorners.projMat p a b ≠ 0 := hE
  have hc : c * c = c := mul_right_cancel₀ hpe (by rw [h1])
  have hc1 : c = 1 := by
    have hc' : c * (c - 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp hc' with h0 | h1
    · exact absurd (by rw [h, h0, zero_smul]) hq0
    · exact sub_eq_zero.mp h1
  rw [h, hc1, one_smul]

/-- **There are finitely many actual projections of a site.** -/
theorem projSet_finite (C : ActualCollection L S conj) (t : Fin S.types) : (projSet C t).Finite := by
  have hnz : {p | p ∈ projSet C t ∧ p ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := SymPlGH.projectiveRay L.K) ((C.finite [] [t]).subset ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp.1.1, rfl⟩
    · intro p hp q hq hpq
      have hmem : q ∈ SymPlGH.projectiveRay L.K p := by
        rw [hpq]
        exact Submodule.mem_span_singleton_self _
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact (eq_of_ray hp.1.2 hq.1.2 hq.2 c hc.symm).symm
  refine (hnz.union (Set.finite_singleton 0)).subset ?_
  intro p hp
  by_cases h0 : p = 0
  · exact Or.inr h0
  · exact Or.inl ⟨hp, h0⟩

/-- The number of actual projections of a site. -/
def projCount (C : ActualCollection L S conj) (t : Fin S.types) : ℕ :=
  (projSet_finite C t).toFinset.card

/-- The enumeration of the actual projections of a site. -/
def projAt (C : ActualCollection L S conj) (t : Fin S.types) (d : Fin (projCount C t)) :
    SiteTensor L S [] [t] :=
  ((projSet_finite C t).toFinset.equivFin.symm d).1

/-- Each enumerated projection is an actual projection. -/
theorem projAt_mem (C : ActualCollection L S conj) (t : Fin S.types) (d : Fin (projCount C t)) :
    projAt C t d ∈ projSet C t :=
  (Set.Finite.mem_toFinset _).mp ((projSet_finite C t).toFinset.equivFin.symm d).2

/-- The enumeration of the actual projections is injective. -/
theorem projAt_injective (C : ActualCollection L S conj) (t : Fin S.types) :
    Function.Injective (projAt C t) := by
  intro d d' h
  apply (projSet_finite C t).toFinset.equivFin.symm.injective
  exact Subtype.ext h

/-- Every actual projection is enumerated. -/
theorem exists_projAt (C : ActualCollection L S conj) (t : Fin S.types) {p : SiteTensor L S [] [t]}
    (hp : p ∈ projSet C t) : ∃ d, projAt C t d = p :=
  ⟨(projSet_finite C t).toFinset.equivFin ⟨p, (Set.Finite.mem_toFinset _).mpr hp⟩, by
    simp [projAt]⟩

/-- The unit of a site is an actual projection. -/
theorem siteUnit_mem_projSet (C : ActualCollection L S conj) (t : Fin S.types) :
    siteUnit t ∈ projSet C t := by
  refine ⟨C.unit_mem t, ?_, ?_, ?_⟩
  · intro a b
    change (if a = b then (1 : L.K) else 0) = conj (if b = a then 1 else 0)
    by_cases h : a = b
    · subst h; simp
    · simp [h, Ne.symm h]
  · intro a b
    change ∑ c, (if a = c then (1 : L.K) else 0) * (if c = b then 1 else 0) = if a = b then 1 else 0
    simp
  · intro a b h
    change (if a = b then (1 : L.K) else 0) ≠ 0 at h
    by_cases hab : a = b
    · rw [hab]
    · simp [hab] at h

/-! ### Corners of a finite family of projections -/

/-- **Corner sites of a finite family of projections** of every site, over one extension field. -/
structure ProjCorners (D : ActualCollection L S conj) (m : Fin S.types → ℕ)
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
  corner_inj : ∀ t d t' d', corner t d = corner t' d' → (⟨t, d⟩ : Σ t, Fin (m t)) = ⟨t', d'⟩
  point : (c : Fin S'.types) → Fin (m (data.base c))
  corner_point : ∀ c, corner (data.base c) (point c) = c
  vvc : ∀ c (s s' : ℕ), ∑ a ∈ Finset.range (S'.spin c),
    Compress.Vn data c s a * conjE (Compress.Vn data c s' a) =
      ι (siteEntry (r (data.base c) (point c)) s s')
  spin_tr : ∀ c, ((S'.spin c : ℕ) : L.K) = ∑ s, ResCorners.projMat (r (data.base c) (point c)) s s

/-- Every family of projections has corner data. -/
theorem exists_projCorners (D : ActualCollection L S conj) (m : Fin S.types → ℕ)
    (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (hD : ∀ t d, IsProjV conj (r t d)) :
    Nonempty (ProjCorners D m r) := by
  classical
  choose l hl using fun (p : Σ t, Fin (m t)) =>
    CornerBasis.exists_decomp (Pins.conj_invol D) (ResCorners.ip_self_zero D) _ _ _ rfl (hD p.1 p.2)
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
        rw [ResCorners.Vn_of_lt data c s a.val hs.1 a.2, ResCorners.Vn_of_lt data c s' a.val hs.2 a.2,
          hconjV, ← hdivN]
        change ι (u ⟨e.symm c, a⟩ ⟨s, hs.1⟩) / sq ⟨e.symm c, a⟩ *
          (ι (conj (u ⟨e.symm c, a⟩ ⟨s', hs.2⟩)) / sq ⟨e.symm c, a⟩) = _
        rw [map_mul]
        ring
      rw [Finset.sum_congr rfl fun a _ => hterm a, ← map_sum,
        ResCorners.siteEntry_of_lt _ _ _ hs.1 hs.2]
      congr 1
      have h := (hl (e.symm c)).sum ⟨s, hs.1⟩ ⟨s', hs.2⟩
      rw [← Fin.sum_univ_fun_getElem] at h
      exact h.symm
    · rw [ResCorners.siteEntry_of_not _ _ _ hs, map_zero]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases h1 : s < S.spin (e.symm c).1
      · have h2 : ¬ s' < S.spin (e.symm c).1 := fun h2 => hs ⟨h1, h2⟩
        rw [ResCorners.Vn_of_not data c s' a h2, map_zero, mul_zero]
      · rw [ResCorners.Vn_of_not data c s a h1, zero_mul]
  have : CharZero L.K := algebraRat.charZero L.K
  have hlen : ∀ p : (Σ t, Fin (m t)), ((l p).length : L.K) = ∑ s, ResCorners.projMat (r p.1 p.2) s s := by
    intro p
    have h1 : ∀ s, ResCorners.projMat (r p.1 p.2) s s =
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
  have hee : ∀ p, e.symm (e p) = p := e.symm_apply_apply
  refine ⟨⟨E, ι, conjE, hι, hc, hemb, S', data, ⟨hinvE, orth, homog⟩, fun t d => e ⟨t, d⟩,
    fun t d => by simp [data], fun t d t' d' h => e.injective h, fun c => (e.symm c).2,
    fun c => by simp [data], vvc, fun c => hlen (e.symm c)⟩⟩

end Step1

end SymPlGH.Evaluation.Odd.Overlap
