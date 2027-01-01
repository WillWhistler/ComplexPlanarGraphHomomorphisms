module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Pins
public import SymPlGH.Evaluation.Odd.Overlap.Programs.Skeleton

/-!
# The pins of a resolution

Theorem 15.22.

For a resolution `r_1, …, r_m` of a site `t` (`IsResolution`), every `r_d` is a pin: it is copied by
the transported COPY tensor `δ = ∑_e (r_e ⊗ r_e) r_e^*` (`δ r_d = τ_d r_d ⊗ r_d`, `τ_d = tr r_d ≠ 0`),
counted by the trace, paired by the trace of the product (`tr(r_d x) = ⟨r_d, x⟩`), and moved by the
graded moves (it is even). The pin `r_1 ⊗ ⋯ ⊗ r_m` gives the pinned collection
`resolutionCollection`, which contains `C`, every `r_d` (`pin_mem`) and every corner projection
`x ↦ r_d x r_d` (`cornerProj_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Pins

open Matrix Moves KronLaws
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- Two is nonzero in the record field. -/
theorem two_ne_zero_field : (2 : L.K) ≠ 0 := by
  intro h
  have h' := congrArg L.complexEmbedding h
  rw [map_ofNat, map_zero] at h'
  norm_num at h'

/-- The conjugation of an actual collection is an involution. -/
theorem conj_invol (C : ActualCollection L S conj) (z : L.K) : conj (conj z) = z := by
  apply L.complexEmbedding.injective
  rw [C.conj_embedding, C.conj_embedding]
  simp

section Site

variable {C : ActualCollection L S conj} {t : Fin S.types} {m : ℕ}
  {r : Fin m → SiteTensor L S [] [t]}

/-- The entries of a vector of one site, as a matrix. -/
def ent (v : SiteTensor L S [] [t]) (a b : Fin (S.spin t)) : L.K := v ((a, b), ()) ()

/-- The nonzero entries of the resolution projections are even. -/
theorem entry_even (hr : IsResolution C t m r) (d : Fin m) (E : SiteIdx S t)
    (hE : r d (E, ()) () ≠ 0) : siteParity S E = 0 := by
  have h := congrFun (congrFun (hr.even d) (E, ())) ()
  change ∑ z, r d (E, ()) z * parityOp (𝕜 := L.K) (S := S) [] z () =
    ∑ z, parityOp (𝕜 := L.K) (S := S) [t] (E, ()) z * r d z () at h
  simp only [parityOp, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
  by_contra hne
  have h1 : siteParity S E = 1 := by
    generalize siteParity S E = p at hne
    fin_cases p
    · exact absurd rfl hne
    · rfl
  have hw : wordParity S (w := [t]) (E, ()) = 1 := by
    change siteParity S E + wordParity S (w := []) () = 1
    rw [h1]
    rfl
  rw [hw] at h
  simp only [sgn, wordParity, ↓reduceIte, mul_one] at h
  have h2 : (2 : L.K) * r d (E, ()) () = 0 := by
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp only [this, ↓reduceIte, neg_mul, one_mul, Fintype.sum_unique] at h
    linear_combination h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact two_ne_zero_field h3
  · exact hE h3

/-- Each resolution point is even. -/
theorem even_vec (hr : IsResolution C t m r) (d : Fin m) : EvenVec (r d) := by
  intro y hy
  change siteParity S y.1 + wordParity S (w := []) () = 0
  rw [entry_even hr d y.1 hy]
  rfl

/-- Entries of the site multiplication of two site vectors. -/
theorem mul_kron_apply (v w : SiteTensor L S [] [t]) (a b : Fin (S.spin t)) :
    mulT (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron v w) ((a, b), ()) () =
      ∑ c, ent v a c * ent w c b := by
  unfold mulT
  change ∑ x : WordSiteIdx S [t, t],
      (if x.1.2 = x.2.1.1 ∧ a = x.1.1 ∧ b = x.2.1.2 then (1 : L.K) else 0) *
        (v (x.1, ()) () * w (x.2.1, ()) ()) = _
  simp [Fintype.sum_prod_type, ite_and, ent]

/-- The resolution projections are orthogonal idempotents, entrywise. -/
theorem prod_entries (hr : IsResolution C t m r) (e d : Fin m) (a b : Fin (S.spin t)) :
    ∑ c, ent (r e) a c * ent (r d) c b = if e = d then ent (r d) a b else 0 := by
  rw [← mul_kron_apply]
  by_cases h : e = d
  · subst h
    rw [hr.idem e]
    simp [ent]
  · rw [hr.orth e d h]
    simp [h]

/-- The trace of a vector of one site. -/
def tr (v : SiteTensor L S [] [t]) : L.K := ∑ a, ent v a a

/-- The inner product of two vectors of one site. -/
def ip (v w : SiteTensor L S [] [t]) : L.K := ∑ E : SiteIdx S t, conj (v (E, ()) ()) * w (E, ()) ()

/-- The inner product of the resolution projections `r e` and `r d` is the trace of `r d` when `e =
    d`, and `0` otherwise. -/
theorem ip_eq (hr : IsResolution C t m r) (e d : Fin m) :
    ip (conj := conj) (r e) (r d) = if e = d then tr (r d) else 0 := by
  have hsa : ∀ a b, conj (ent (r e) a b) = ent (r e) b a := fun a b => by
    rw [ent, hr.selfAdj e a b, conj_invol C]
    rfl
  unfold ip
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ b, ∑ a, conj (ent (r e) a b) * ent (r d) a b = _
  simp_rw [hsa, prod_entries hr]
  split_ifs <;> simp [tr]

/-- The traces of the resolution projections are nonzero. -/
theorem tr_ne_zero (hr : IsResolution C t m r) (d : Fin m) : tr (r d) ≠ 0 := by
  intro h0
  have hip := ip_eq (conj := conj) hr d d
  simp only [↓reduceIte] at hip
  rw [h0] at hip
  have hsum : ∑ E : SiteIdx S t, (Complex.normSq (L.complexEmbedding (r d (E, ()) ())) : ℂ) = 0 := by
    have := congrArg L.complexEmbedding hip
    rw [map_zero, ip, map_sum] at this
    rw [← this]
    refine Finset.sum_congr rfl fun E _ => ?_
    rw [map_mul, C.conj_embedding, Complex.normSq_eq_conj_mul_self]
  have hsum' : ∑ E : SiteIdx S t, Complex.normSq (L.complexEmbedding (r d (E, ()) ())) = 0 := by
    exact_mod_cast hsum
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun E _ => Complex.normSq_nonneg _)).mp hsum'
  apply hr.ne_zero d
  ext y z
  have hy := hall y.1 (Finset.mem_univ _)
  rw [Complex.normSq_eq_zero, map_eq_zero_iff _ L.complexEmbedding.injective] at hy
  exact hy

/-- The transported COPY tensor of a resolution. -/
def copyTensor (conj : L.K →+* L.K) (r : Fin m → SiteTensor L S [] [t]) : SiteTensor L S [t] [t, t] :=
  ∑ e, mulT (B := Unit) (siteKron (r e) (r e)) (siteAdj conj (r e))

/-- The adjoint of the resolution projection `r e` times `r d` is the trace of `r d` when `e = d`,
    and `0` otherwise. -/
theorem adj_mul_pin (hr : IsResolution C t m r) (e d : Fin m) :
    mulT (B := WordSiteIdx S [t]) (siteAdj conj (r e)) (r d) =
      (if e = d then tr (r d) else 0) • (1 : Matrix Unit Unit L.K) := by
  rw [← ip_eq hr]
  ext u v
  change ∑ x : WordSiteIdx S [t], conj (r e x u) * r d x v = ip (conj := conj) (r e) (r d) * 1
  rw [Fintype.sum_prod_type]
  simp [ip]

/-- The copy tensor applied to a resolution projection is its trace times its tensor square. -/
theorem copyTensor_mul (hr : IsResolution C t m r) (d : Fin m) :
    copyTensor conj r * r d = tr (r d) • siteKron (r d) (r d) := by
  have h : ∀ e, mulT (B := Unit) (siteKron (r e) (r e)) (siteAdj conj (r e)) * r d =
      (if e = d then tr (r d) else 0) • siteKron (r e) (r e) := by
    intro e
    unfold mulT
    rw [Matrix.mul_assoc]
    rw [show siteAdj conj (r e) * r d = (if e = d then tr (r d) else 0) • (1 : Matrix Unit Unit L.K)
      from adj_mul_pin hr e d]
    rw [Matrix.mul_smul, Matrix.mul_one]
  unfold copyTensor
  rw [Matrix.sum_mul]
  simp only [h, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The site trace of a resolution projection is its trace. -/
theorem trace_mul (d : Fin m) :
    siteTrace t * r d = tr (r d) • (1 : SiteTensor L S [] []) := by
  ext y z
  change ∑ x : WordSiteIdx S [t], (if x.1.1 = x.1.2 then (1 : L.K) else 0) * r d x z = tr (r d) * 1
  rw [Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, tr, ent]

/-- Pairing a resolution projection with the site multiplication gives its adjoint. -/
theorem pair_mul (hr : IsResolution C t m r) (d : Fin m) :
    siteTrace t * siteMul t * siteKron (r d) (1 : SiteTensor L S [t] [t]) = siteAdj conj (r d) := by
  ext y x
  change ∑ z : WordSiteIdx S [t, t], (∑ w : WordSiteIdx S [t],
      (if w.1.1 = w.1.2 then (1 : L.K) else 0) *
        (if z.1.2 = z.2.1.1 ∧ w.1.1 = z.1.1 ∧ w.1.2 = z.2.1.2 then 1 else 0)) *
      (r d (z.1, ()) () * (1 : SiteTensor L S [t] [t]) z.2 x) = conj (r d x y)
  have hsa := hr.selfAdj d x.1.2 x.1.1
  simp [Fintype.sum_prod_type, Matrix.one_apply, ite_and]
  rw [Finset.sum_eq_single x.1.2 (fun b _ hb => by simp [hb]) (by simp)]
  simp only [↓reduceIte, Finset.card_singleton, Nat.cast_one, one_mul]
  rw [hsa]

/-- The site Kronecker product is homogeneous in its first factor. -/
theorem siteKron_smul_left {X Y X' Y' : List (Fin S.types)} (c : L.K) (A : SiteTensor L S X Y)
    (B : SiteTensor L S X' Y') : siteKron (c • A) B = c • siteKron A B := by
  ext y x
  change (c * A _ _) * B _ _ = c * (A _ _ * B _ _)
  ring

/-- The site Kronecker product with the empty identity is the identity operation. -/
theorem kron_one_nil (v : SiteTensor L S [] [t]) : siteKron v (1 : SiteTensor L S [] []) = v := by
  ext y x
  change v (y.1, ()) () * (1 : Matrix Unit Unit L.K) () () = v y x
  simp
  rfl

/-- **Every point of a resolution is a pin.** -/
theorem pinData_single (hr : IsResolution C t m r) (d : Fin m) : PinData C [t] (r d) where
  even := even_vec hr d
  copy X := by
    obtain ⟨c, hc, hδ⟩ := hr.spider
    have e1 : (c • copyTensor conj r) * r d = (c * tr (r d)) • siteKron (r d) (r d) := by
      rw [t_smul_mul, copyTensor_mul hr, smul_smul]
    refine ⟨(siteKron (c • copyTensor conj r) (1 : SiteTensor L S X X) :
        SiteTensor L S ([t] ++ X) ([t, t] ++ X)),
      C.tensor_mem _ _ hδ (C.id_mem X), c * tr (r d), mul_ne_zero hc (tr_ne_zero hr d), ?_⟩
    calc (siteKron (c • copyTensor conj r) (1 : SiteTensor L S X X) :
          SiteTensor L S ([t] ++ X) ([t, t] ++ X)) * iota (r d) X
        = siteKron ((c • copyTensor conj r) * r d) (1 : SiteTensor L S X X) := by
          unfold iota
          rw [siteKron_mul_siteKron, Matrix.one_mul]
      _ = siteKron ((c * tr (r d)) • siteKron (r d) (r d)) (1 : SiteTensor L S X X) := by rw [e1]
      _ = (c * tr (r d)) • (iota (r d) ([t] ++ X) * iota (r d) X) := by
          rw [siteKron_smul_left, iota_mul, iota, kron_assoc_single]
  count X := by
    refine ⟨siteKron (siteTrace t) (1 : SiteTensor L S X X), C.tensor_mem _ _ (C.trace_mem t) (C.id_mem X),
      tr (r d), tr_ne_zero hr d, ?_⟩
    unfold iota
    rw [siteKron_mul_siteKron, Matrix.one_mul]
    refine (congrArg (fun A : SiteTensor L S [] [] => siteKron A (1 : SiteTensor L S X X))
      (trace_mul d)).trans ?_
    rw [siteKron_smul_left, siteKron_nil_left]
  pair X := by
    refine ⟨siteKron (siteTrace t * siteMul t) (1 : SiteTensor L S X X),
      C.tensor_mem _ _ (C.comp_mem _ _ (C.mul_mem t) (C.trace_mem t)) (C.id_mem X), 1, one_ne_zero, ?_⟩
    have hι : iota (r d) ([t] ++ X) = siteKron (siteKron (r d) (1 : SiteTensor L S [t] [t]))
        (1 : SiteTensor L S X X) := by
      rw [kron_assoc_single, siteKron_one_one]
      rfl
    rw [hι, siteKron_mul_siteKron, Matrix.one_mul]
    refine (congrArg (fun A : SiteTensor L S [t] [] => siteKron A (1 : SiteTensor L S X X))
      (pair_mul hr d)).trans ?_
    rw [one_smul, iota, siteAdj_siteKron, siteAdj_one]
  move X W := ⟨moveRight conj t X W, moveRight_mem C t X W,
    moveRight_even conj t X W (r d) (entry_even hr d)⟩

/-- The pin of all points of a resolution, in a given order. -/
def pinVec (r : Fin m → SiteTensor L S [] [t]) : ∀ ds : List (Fin m), SiteTensor L S [] (ds.map fun _ => t)
  | [] => (1 : SiteTensor L S [] [])
  | d :: ds => siteKron (r d) (pinVec r ds)

/-- The pin vector of a list of resolution points is pin data. -/
theorem pinData_vec (hr : IsResolution C t m r) :
    ∀ ds : List (Fin m), PinData C (ds.map fun _ => t) (pinVec r ds)
  | [] => pinData_nil C
  | d :: ds => pinData_cons (pinData_single hr d) (pinData_vec hr ds)

/-- Each listed resolution point factors through the insertion of the pin vector. -/
theorem pin_mem_aux (hr : IsResolution C t m r) (d : Fin m) :
    ∀ ds : List (Fin m), d ∈ ds → ∃ h ∈ C.actual ((ds.map fun _ => t) ++ []) [t],
      r d = h * iota (pinVec r ds) []
  | [], hd => absurd hd List.not_mem_nil
  | e :: ds, hd => by
    have hc : iota (P := (e :: ds).map fun _ => t) (pinVec r (e :: ds)) [] =
        iota (r e) ((ds.map fun _ => t) ++ []) * iota (pinVec r ds) [] :=
      iota_cons (r e) (pinVec r ds) []
    rw [hc]
    by_cases hed : d = e
    · subst hed
      obtain ⟨T, hT, c, hc, hTι⟩ := (pinData_vec hr ds).count []
      refine ⟨c⁻¹ • siteKron (1 : SiteTensor L S [t] [t]) T,
        C.smul_mem _ _ (inv_ne_zero hc) (C.tensor_mem _ _ (C.id_mem [t]) hT), ?_⟩
      rw [t_smul_mul, ← t_assoc, ← iota_nat, t_assoc, hTι, t_mul_smul, smul_smul, inv_mul_cancel₀ hc,
        one_smul, t_mul_one, iota, kron_one_nil]
    · have hd' : d ∈ ds := by
        rcases List.mem_cons.mp hd with h | h
        · exact absurd h hed
        · exact h
      obtain ⟨h', hh', hr'⟩ := pin_mem_aux hr d ds hd'
      obtain ⟨T, hT, c, hc, hTι⟩ := (pinData_single hr e).count ((ds.map fun _ => t) ++ [])
      refine ⟨c⁻¹ • (h' * T), C.smul_mem _ _ (inv_ne_zero hc) (C.comp_mem _ _ hT hh'), ?_⟩
      rw [t_smul_mul, ← t_assoc, t_assoc h', hTι, t_mul_smul, t_mul_one, t_smul_mul, smul_smul,
        inv_mul_cancel₀ hc, one_smul, hr']

/-- **The collection of a resolution**: `C` with every point of the resolution pinned. -/
def resolutionCollection (hr : IsResolution C t m r) : ActualCollection L S conj :=
  pinned C (pinData_vec hr (List.finRange m))

/-- Actual maps are actual in the collection generated by a resolution. -/
theorem resolutionCollection_of_mem (hr : IsResolution C t m r) {X Y : List (Fin S.types)}
    {f : SiteTensor L S X Y} (hf : f ∈ C.actual X Y) : f ∈ (resolutionCollection hr).actual X Y :=
  pinned_of_mem _ hf

/-- The resolution projections are actual in the collection they generate. -/
theorem pin_mem (hr : IsResolution C t m r) (d : Fin m) :
    r d ∈ (resolutionCollection hr).actual [] [t] :=
  pin_mem_aux hr d (List.finRange m) (List.mem_finRange d)

/-- The corner projection `x ↦ r x r` of a vector of one site. -/
def cornerProj (v : SiteTensor L S [] [t]) : SiteTensor L S [t] [t] :=
  siteMul t * siteKron (siteMul t * siteKron v (1 : SiteTensor L S [t] [t])) v

end Site

end Pins

end SymPlGH.Evaluation.Odd.Overlap
