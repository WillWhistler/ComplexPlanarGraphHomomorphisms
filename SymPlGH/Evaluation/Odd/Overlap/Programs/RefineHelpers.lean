module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.MarginalBridge

/-!
# Auxiliary facts for the refinement test

See Lemma 12.7.

* `siteVec`: a matrix of one site read as a vector of that site; products, pairings, traces and
  right multiplications of such vectors by the site operations (`siteMul_siteVec`, `pairT_kron`,
  `trace_siteVec`, `rightMul_entry`).
* `marginalMap_mul_codePt`: the controlled marginal map at a product of points is
  `N_ζ T_ζ · projMarg f ζ`.
* `codeNorm_const`, `traceCoeff_const`: with equal traces of the points these scalars do not depend
  on the tuple, and their complex images are positive.
* `entMat_mul_projMarg`: each projected marginal lies under the point at its slot.
* `codePt_append`: the products of points of a concatenated word.
* `even_of_member`: a member applied to an even vector gives an even vector.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-- A matrix of one site, read as a vector of that site. -/
def siteVec {t : Fin S.types} (A : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) : SiteTensor L S [] [t] :=
  Matrix.of fun y _ => A y.1.1 y.1.2

/-- The site vector of the entry matrix of `v` is `v`. -/
theorem siteVec_entMat {t : Fin S.types} (v : SiteTensor L S [] [t]) : siteVec (entMat v) = v := by
  ext y o
  rfl

/-- The site vector is homogeneous. -/
theorem siteVec_smul {t : Fin S.types} (c : L.K) (A : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    siteVec (c • A) = c • siteVec A := by
  ext y o
  rfl

/-- The site vector map is injective. -/
theorem siteVec_injective {t : Fin S.types} :
    Function.Injective (siteVec (L := L) (S := S) (t := t)) := by
  intro A B h
  ext x y
  exact congrFun (congrFun h ((x, y), ())) ()

/-- The site multiplication of two site vectors is the site vector of the product. -/
theorem siteMul_siteVec {t : Fin S.types} (A B : Matrix (Fin (S.spin t)) (Fin (S.spin t)) L.K) :
    mulT (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (siteVec A) (siteVec B)) = siteVec (A * B) := by
  ext y o
  obtain ⟨⟨a, b⟩, u⟩ := y
  cases u; cases o
  rw [mul_kron_apply]
  rfl

/-- The pairing of two site vectors is their trace pairing. -/
theorem pairT_kron {t : Fin S.types} (u u' : SiteTensor L S [] [t]) :
    mulM (B := WordSiteIdx S [t, t]) (pairT L t) (siteKron u u') =
      (∑ x, ∑ y, ent u x y * ent u' y x) • (1 : SiteTensor L S [] []) := by
  ext u0 o
  rw [show mulM (B := WordSiteIdx S [t, t]) (pairT L t) (siteKron u u') u0 o =
    ∑ z : WordSiteIdx S [t, t], pairT L t u0 z * siteKron u u' z o from rfl]
  have hz : ∀ z : WordSiteIdx S [t, t], pairT L t u0 z * siteKron u u' z o =
      (if z.1.2 = z.2.1.1 ∧ z.1.1 = z.2.1.2 then (1 : L.K) else 0) * (u (z.1, ()) () * u' (z.2.1, ()) ()) := by
    intro z
    rw [pairT_apply]
    rfl
  rw [Finset.sum_congr rfl fun z _ => hz z]
  cases u0; cases o
  rw [show (((∑ x, ∑ y, ent u x y * ent u' y x) • (1 : SiteTensor L S [] [])) () ()) =
    ∑ x, ∑ y, ent u x y * ent u' y x from by simp]
  rw [Fintype.sum_prod_type]
  have hin : ∀ E : SiteIdx S t, ∑ R : WordSiteIdx S [t],
      (if (E, R).1.2 = (E, R).2.1.1 ∧ (E, R).1.1 = (E, R).2.1.2 then (1 : L.K) else 0) *
        (u ((E, R).1, ()) () * u' ((E, R).2.1, ()) ()) = u (E, ()) () * u' ((E.2, E.1), ()) () := by
    intro E
    rw [Finset.sum_eq_single ((E.2, E.1), ())]
    · simp
    · intro R _ hR
      have : ¬ (E.2 = R.1.1 ∧ E.1 = R.1.2) := fun h => hR (by
        obtain ⟨⟨x, y⟩, v⟩ := R
        cases v
        simp only at h
        rw [h.1, h.2])
      simp [this]
    · simp
  rw [Finset.sum_congr rfl fun E _ => hin E, Fintype.sum_prod_type]
  rfl

/-- The site trace of a vector is the trace of its entry matrix. -/
theorem trace_vec {t : Fin S.types} (u : SiteTensor L S [] [t]) :
    siteTrace t * u = (∑ x, ent u x x) • (1 : SiteTensor L S [] []) :=
  trace_mul (r := fun _ : Fin 1 => u) 0

/-- Applying a tensor to a standard vector reads a column. -/
theorem col_stdV {X : List (Fin S.types)} {t : Fin S.types} (M : SiteTensor L S [t] X)
    (c : SiteIdx S t) (y : WordSiteIdx S X) :
    (M * stdV L c) y () = M y (c, ()) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (c, ())]
  · simp [stdV]
  · intro b _ hb
    have : b.1 ≠ c := fun e => hb (Prod.ext e rfl)
    simp [stdV, this]
  · simp

/-- Right multiplication on one site by a vector: `x ↦ x u`. -/
theorem rightMul_entry {t : Fin S.types} (u : SiteTensor L S [] [t]) (a b c d : Fin (S.spin t)) :
    mulM (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (1 : SiteTensor L S [t] [t]) u)
        ((a, b), ()) ((c, d), ()) = (if a = c then 1 else 0) * ent u d b := by
  rw [← col_stdV (mulM (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (1 : SiteTensor L S [t] [t]) u))
    (c, d) ((a, b), ())]
  unfold mulM
  rw [Matrix.mul_assoc]
  have hk : mulM (B := WordSiteIdx S [t]) (siteKron (1 : SiteTensor L S [t] [t]) u) (stdV L (c, d)) =
      siteKron (stdV L (c, d)) u := by
    unfold mulM
    conv_lhs => rw [← kron_one_nil (stdV L (c, d))]
    erw [siteKron_mul_siteKron, Matrix.one_mul, Matrix.mul_one]
  unfold mulM at hk
  erw [hk]
  have hm := mul_kron_apply (stdV L (c, d)) u a b
  unfold mulT at hm
  erw [hm]
  rw [Finset.sum_eq_single d]
  · simp [ent, stdV, Prod.ext_iff]
  · intro x _ hx
    simp [ent, stdV, Prod.ext_iff, hx]
  · simp

variable {m : Fin S.types → ℕ} {C : ActualCollection L S conj}
  {r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]}

/-- **The controlled marginal map at a product of points**, as a vector. -/
theorem marginalMap_mul_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) {w : List (Fin S.types)}
    {f : List ℕ → L.K} (hf : HomogeneousOn w f) (i : Fin w.length) (ζ : CodeIdx m w) :
    marginalMap r conj (Doubling.densityOf w f conj) i * codePt r w ζ =
      (codeNorm r w ζ * traceCoeff r w i ζ) • siteVec (projMarg r conj w i f ζ) := by
  ext y o
  obtain ⟨⟨s, s'⟩, u⟩ := y
  cases u; cases o
  rw [marginalMap_densityOf hr hf i ζ s s']
  rfl

/-- The points of every resolution have one trace. -/
def EqualTraces (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t]) (τ : Fin S.types → L.K) :
    Prop :=
  ∀ t d, tr (r t d) = τ t

/-- With equal traces, the code norms do not depend on the code index. -/
theorem codeNorm_const {τ : Fin S.types → L.K} (hτ : EqualTraces r τ) :
    ∀ (v : List (Fin S.types)) (ζ ζ' : CodeIdx m v), codeNorm r v ζ = codeNorm r v ζ'
  | [], _, _ => rfl
  | t :: v, ζ, ζ' => by
    simp only [codeNorm, hτ t, codeNorm_const hτ v ζ.2 ζ'.2]

/-- With equal traces, the trace coefficients do not depend on the code index. -/
theorem traceCoeff_const {τ : Fin S.types → L.K} (hτ : EqualTraces r τ) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ ζ' : CodeIdx m w),
      traceCoeff r w i ζ = traceCoeff r w i ζ'
  | _ :: w, ⟨0, _⟩, ζ, ζ' => codeNorm_const hτ w ζ.2 ζ'.2
  | t :: w, ⟨i + 1, h⟩, ζ, ζ' => by
    simp only [traceCoeff, hτ t, traceCoeff_const hτ w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 ζ'.2]

/-- The trace of each resolution point is positive. -/
theorem tr_pos (hr : ∀ t, IsResolution C t (m t) (r t)) {t : Fin S.types} (d : Fin (m t)) :
    0 < L.complexEmbedding (tr (r t d)) := by
  have hip := ip_eq (conj := conj) (hr t) d d
  simp only [↓reduceIte] at hip
  have h0 : 0 ≤ L.complexEmbedding (tr (r t d)) := by
    rw [← hip, ip, map_sum]
    refine Finset.sum_nonneg fun E _ => ?_
    rw [map_mul, C.conj_embedding]
    exact star_mul_self_nonneg _
  refine lt_of_le_of_ne h0 fun e => tr_ne_zero (hr t) d ?_
  exact L.complexEmbedding.injective (by rw [← e, map_zero])

/-- The code norms are positive. -/
theorem codeNorm_pos (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (v : List (Fin S.types)) (ζ : CodeIdx m v), 0 < L.complexEmbedding (codeNorm r v ζ)
  | [], _ => by simp [codeNorm]
  | t :: v, ζ => by
    rw [codeNorm, map_mul]
    exact mul_pos (tr_pos hr ζ.1) (codeNorm_pos hr v ζ.2)

/-- The trace coefficients are positive. -/
theorem traceCoeff_pos (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w),
      0 < L.complexEmbedding (traceCoeff r w i ζ)
  | _ :: w, ⟨0, _⟩, ζ => codeNorm_pos hr w ζ.2
  | t :: w, ⟨i + 1, h⟩, ζ => by
    rw [traceCoeff, map_mul]
    exact mul_pos (tr_pos hr ζ.1) (traceCoeff_pos hr w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2)

/-- An element with positive complex embedding is fixed by the conjugation. -/
theorem conj_eq_of_pos (C : ActualCollection L S conj) {x : L.K} (hx : 0 < L.complexEmbedding x) : conj x = x := by
  apply L.complexEmbedding.injective
  rw [C.conj_embedding]
  have him : (L.complexEmbedding x).im = 0 := (Complex.pos_iff.mp hx).2.symm
  apply Complex.ext
  · simp
  · simp [him]

/-- Reading a code index at a site returns the chosen point. -/
theorem codeAt_toCode : ∀ (w : List (Fin S.types)) (i : Fin w.length)
    (z : (j : Fin w.length) → Fin (m w[j])), codeAt w i (toCode w z) = z i
  | _ :: _, ⟨0, _⟩, _ => rfl
  | _ :: w, ⟨i + 1, h⟩, z => codeAt_toCode w ⟨i, Nat.lt_of_succ_lt_succ h⟩ (fun j => z j.succ)

/-- The resolution points act as the identity on the marginal coefficients. -/
theorem ent_mul_margCoeff (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (ζ : CodeIdx m w) (a b : SpinIdx S w)
      (s s' : Fin (S.spin w[i])),
      ∑ x, ent (r w[i] (codeAt w i ζ)) s x * margCoeff r w i ζ a b x s' = margCoeff r w i ζ a b s s'
  | t :: w, ⟨0, _⟩, ζ, a, b, s, s' => by
    change ∑ x, ent (r t ζ.1) s x * (ent (r t ζ.1) x a.1 * ent (r t ζ.1) b.1 s' *
      pairCoeff r w ζ.2 a.2 b.2) = ent (r t ζ.1) s a.1 * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2
    have h := prod_entries (hr t) ζ.1 ζ.1 s a.1
    simp only [↓reduceIte] at h
    rw [← h, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  | t :: w, ⟨i + 1, hi⟩, ζ, a, b, s, s' => by
    change ∑ x, ent (r w[(⟨i, Nat.lt_of_succ_lt_succ hi⟩ : Fin w.length)]
        (codeAt w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2)) s x *
      (ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 x s') =
      ent (r t ζ.1) b.1 a.1 * margCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s'
    rw [← ent_mul_margCoeff hr w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a.2 b.2 s s', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- **Each projected marginal lies under the point at its slot.** -/
theorem entMat_mul_projMarg (hr : ∀ t, IsResolution C t (m t) (r t)) (w : List (Fin S.types))
    (i : Fin w.length) (f : List ℕ → L.K) (ζ : CodeIdx m w) :
    entMat (r w[i] (codeAt w i ζ)) * projMarg r conj w i f ζ = projMarg r conj w i f ζ := by
  ext s s'
  simp only [Matrix.mul_apply, entMat, projMarg, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← ent_mul_margCoeff hr w i ζ a b s s', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

/-! ### Concatenated words -/

/-- The tuple of points of a concatenated word, from the tuples of the two parts. -/
def codeJoin : ∀ (v v' : List (Fin S.types)), CodeIdx m v → CodeIdx m v' → CodeIdx m (v ++ v')
  | [], _, _, ζ' => ζ'
  | _ :: v, v', ζ, ζ' => (ζ.1, codeJoin v v' ζ.2 ζ')

/-- The code point of a joined index is the tensor of the code points. -/
theorem codePt_join : ∀ (v v' : List (Fin S.types)) (ζ : CodeIdx m v) (ζ' : CodeIdx m v'),
    codePt r (v ++ v') (codeJoin v v' ζ ζ') = siteKron (codePt r v ζ) (codePt r v' ζ')
  | [], v', _, ζ' => (siteKron_nil_left _).symm
  | t :: v, v', ζ, ζ' => by
    change siteKron (r t ζ.1) (codePt r (v ++ v') (codeJoin v v' ζ.2 ζ')) = _
    rw [codePt_join v v' ζ.2 ζ', codePt_cons, kron_assoc_single]

/-- The code norm of a joined index is the product of the code norms. -/
theorem codeNorm_join : ∀ (v v' : List (Fin S.types)) (ζ : CodeIdx m v) (ζ' : CodeIdx m v'),
    codeNorm r (v ++ v') (codeJoin v v' ζ ζ') = codeNorm r v ζ * codeNorm r v' ζ'
  | [], _, _, _ => (one_mul _).symm
  | t :: v, v', ζ, ζ' => by
    change tr (r t ζ.1) * codeNorm r (v ++ v') (codeJoin v v' ζ.2 ζ') = _
    rw [codeNorm_join v v' ζ.2 ζ', codeNorm]
    ring

/-- The two parts of a tuple of points of a concatenated word. -/
def codeSplit : ∀ (v v' : List (Fin S.types)), CodeIdx m (v ++ v') → CodeIdx m v × CodeIdx m v'
  | [], _, ξ => ((), ξ)
  | _ :: v, v', ξ => ((ξ.1, (codeSplit v v' ξ.2).1), (codeSplit v v' ξ.2).2)

/-- Joining the split of a code index returns it. -/
theorem codeJoin_split : ∀ (v v' : List (Fin S.types)) (ξ : CodeIdx m (v ++ v')),
    codeJoin v v' (codeSplit v v' ξ).1 (codeSplit v v' ξ).2 = ξ
  | [], _, _ => rfl
  | _ :: v, v', ξ => by
    change (ξ.1, codeJoin v v' (codeSplit v v' ξ.2).1 (codeSplit v v' ξ.2).2) = ξ
    rw [codeJoin_split v v' ξ.2]
    rfl

/-- Splitting a joined code index returns the parts. -/
theorem codeSplit_join : ∀ (v v' : List (Fin S.types)) (ζ : CodeIdx m v) (ζ' : CodeIdx m v'),
    codeSplit v v' (codeJoin v v' ζ ζ') = (ζ, ζ')
  | [], _, _, _ => rfl
  | _ :: v, v', ζ, ζ' => by
    change ((ζ.1, (codeSplit v v' (codeJoin v v' ζ.2 ζ')).1),
      (codeSplit v v' (codeJoin v v' ζ.2 ζ')).2) = (ζ, ζ')
    rw [codeSplit_join v v' ζ.2 ζ']

/-! ### Evenness -/

/-- The parity operator multiplies each entry of a vector by its sign. -/
theorem parityOp_mul_apply {X : List (Fin S.types)} (v : SiteTensor L S [] X) (y : WordSiteIdx S X)
    (o : WordSiteIdx S []) : (parityOp (𝕜 := L.K) X * v) y o = sgn L.K (wordParity S y) * v y o := by
  rw [parityOp, Matrix.diagonal_mul]

/-- A vector is even exactly when the parity operator fixes it. -/
theorem evenVec_iff {X : List (Fin S.types)} (v : SiteTensor L S [] X) :
    EvenVec v ↔ parityOp (𝕜 := L.K) X * v = v := by
  constructor
  · intro h
    ext y o
    rw [parityOp_mul_apply]
    by_cases hv : v y () = 0
    · rw [hv, mul_zero]
    · rw [h y hv]; simp [sgn]
  · intro h y hy
    have e := congrFun (congrFun h y) ()
    rw [parityOp_mul_apply] at e
    by_contra hne
    have h1 : wordParity S y = 1 := by
      generalize wordParity S y = p at hne
      fin_cases p
      · exact absurd rfl hne
      · rfl
    rw [h1] at e
    have : (1 : ZMod 2) ≠ 0 := by decide
    simp only [sgn, this, ↓reduceIte, neg_mul, one_mul] at e
    have two : (2 : L.K) * v y () = 0 := by linear_combination -e
    rcases mul_eq_zero.mp two with h2 | h2
    · exact two_ne_zero_field h2
    · exact hy h2

/-- A member applied to an even vector gives an even vector. -/
theorem evenVec_member {X Y : List (Fin S.types)} {M : SiteTensor L S X Y} (hM : M ∈ C.actual X Y)
    {v : SiteTensor L S [] X} (hv : EvenVec v) : EvenVec (M * v) := by
  rw [evenVec_iff] at hv ⊢
  exact (Matrix.mul_assoc (parityOp (𝕜 := L.K) Y) M v).symm.trans
    ((congrArg (fun A : Matrix (WordSiteIdx S Y) (WordSiteIdx S X) L.K => A * v) (C.even M hM).symm).trans
      ((Matrix.mul_assoc M (parityOp (𝕜 := L.K) X) v).trans
        (congrArg (fun B : Matrix (WordSiteIdx S X) Unit L.K => M * B) hv)))

end Refine

end SymPlGH.Evaluation.Odd.Overlap
