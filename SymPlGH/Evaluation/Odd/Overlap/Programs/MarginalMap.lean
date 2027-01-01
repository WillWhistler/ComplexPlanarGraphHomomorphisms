module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Controlled
public import SymPlGH.Evaluation.Odd.Overlap.Programs.DoubledDensity

/-!
# The controlled marginal map

See Lemma 12.7.

For a word `w`, a slot `i` and a vector `v` of `w` (the block density):

* `traceExcept w i : w → w_i`: the standard trace at every slot but `i`;
* `contractExcept w i : w w → w_i`: the first copy (the density) against the second (the controls),
  slot by slot: at `j ≠ i` the pairing `Tr(x y)`, at `i` the product `x y`; the control legs are
  carried to their slots by graded moves;
* `marginalMap ρ w i = mul ∘ (traceExcept ⊗ contractExcept ∘ (ρ ⊗ 1)) ∘ copyW w`, actual when `ρ` is.

At a product of points `e_ζ` the contraction is computed coordinatewise (`contract_codePt`): the
control legs are even, so the graded moves carry no sign.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Refine

open Matrix Moves KronLaws Pins GradedDensity
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

/-! ### Moving an even vector left -/

/-- **Moving an even single-site vector left past a word**: no sign. -/
theorem moveLeft_even {U W : List (Fin S.types)} {t : Fin S.types} (u : SiteTensor L S [] U)
    (v : SiteTensor L S [] [t]) (hv : ∀ E, v (E, ()) () ≠ 0 → siteParity S E = 0)
    (e : SiteTensor L S [] W) :
    mulM (B := WordSiteIdx S (U ++ t :: W)) (moveLeft U t W : SiteTensor L S _ _)
        (siteKron u (siteKron v e)) =
      siteKron v (siteKron u e) := by
  unfold mulM
  ext z o
  obtain ⟨x, rfl⟩ : ∃ x, moveIdx U t W x = z := by
    refine ⟨(siteAppendEquiv S U (t :: W)).symm ((siteAppendEquiv S U W z.2).1,
      (z.1, (siteAppendEquiv S U W z.2).2)), ?_⟩
    rw [moveIdx_eq, Equiv.apply_symm_apply]
    simp
  cases o
  rw [moveLeft, signedPerm_mulVec_apply _ (moveIdx_injective U t W)]
  rw [moveIdx_eq, moveExp_eq]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  set q := siteAppendEquiv S U (t :: W) x
  change sgn L.K (siteParity S q.2.1 * wordParity S q.1) *
      (u q.1 () * (v (q.2.1, ()) () * e q.2.2 ())) =
    v (q.2.1, ()) () * (u (siteAppendEquiv S U W ((siteAppendEquiv S U W).symm (q.1, q.2.2))).1 () *
      e (siteAppendEquiv S U W ((siteAppendEquiv S U W).symm (q.1, q.2.2))).2 ())
  rw [Equiv.apply_symm_apply]
  by_cases hc : v (q.2.1, ()) () = 0
  · simp [hc]
  · rw [hv _ hc, zero_mul]
    simp only [sgn, ↓reduceIte, one_mul]
    ring

/-! ### Slices of a vector -/

/-- The unit vector `E_c` of one site. -/
def stdV (L : ExactFieldPresentation) {t : Fin S.types} (c : SiteIdx S t) : SiteTensor L S [] [t] :=
  Matrix.of fun y _ => if y.1 = c then 1 else 0

/-- The slice of a vector of `t w` at the first coordinate `c`. -/
def sliceV {t : Fin S.types} {w : List (Fin S.types)} (v : SiteTensor L S [] (t :: w)) (c : SiteIdx S t) :
    SiteTensor L S [] w :=
  Matrix.of fun y _ => v (c, y) ()

/-- A vector on `t :: w` decomposes as the sum of standard site vectors tensored with its slices. -/
theorem slice_decomp {t : Fin S.types} {w : List (Fin S.types)} (v : SiteTensor L S [] (t :: w)) :
    v = ∑ c, siteKron (stdV L c) (sliceV v c) := by
  ext y o
  cases o
  rw [Matrix.sum_apply]
  change v y () = ∑ c, (if y.1 = c then (1 : L.K) else 0) * v (c, y.2) ()
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- One step of a slot-by-slot contraction: the control leg of the first slot is carried to the
density leg of that slot without sign. -/
theorem step_kron {t : Fin S.types} {w : List (Fin S.types)} {Y Z : List (Fin S.types)}
    (F : SiteTensor L S [t, t] Y) (G : SiteTensor L S (w ++ w) Z) (c : SiteIdx S t)
    (u : SiteTensor L S [] w) (v : SiteTensor L S [] [t])
    (hv : ∀ E, v (E, ()) () ≠ 0 → siteParity S E = 0) (e : SiteTensor L S [] w) :
    mulM (B := WordSiteIdx S ((t :: w) ++ (t :: w)))
        (mulM (B := WordSiteIdx S (t :: t :: (w ++ w))) (siteKron F G)
          (siteKron (1 : SiteTensor L S [t] [t]) (moveLeft w t w : SiteTensor L S _ _)))
        (siteKron (siteKron (stdV L c) u) (siteKron v e)) =
      siteKron (mulM (B := WordSiteIdx S [t, t]) F (siteKron (stdV L c) v))
        (mulM (B := WordSiteIdx S (w ++ w)) G (siteKron u e)) := by
  unfold mulM
  rw [kron_assoc_single, Matrix.mul_assoc]
  erw [siteKron_mul_siteKron, Matrix.one_mul]
  have h := moveLeft_even (U := w) (W := w) u v hv e
  unfold mulM at h
  erw [h, ← kron_assoc_single, siteKron_mul_siteKron]

/-! ### The contractions -/

/-- The pairing `x ⊗ y ↦ Tr(x y)` of one site. -/
def pairT (L : ExactFieldPresentation) (t : Fin S.types) : SiteTensor L S [t, t] [] :=
  siteTrace t * siteMul t

/-- The standard trace at every slot. -/
def traceAll (L : ExactFieldPresentation) : ∀ w : List (Fin S.types), SiteTensor L S w []
  | [] => 1
  | t :: w => siteKron (siteTrace t) (traceAll L w)

/-- The standard trace at every slot but `i`. -/
def traceExcept (L : ExactFieldPresentation) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length), SiteTensor L S w [w[i]]
  | t :: w, ⟨0, _⟩ => siteKron (1 : SiteTensor L S [t] [t]) (traceAll L w)
  | t :: w, ⟨i + 1, h⟩ => siteKron (siteTrace t) (traceExcept L w ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- The pairing of two copies of a word, slot by slot. -/
def pairAll (L : ExactFieldPresentation) : ∀ w : List (Fin S.types), SiteTensor L S (w ++ w) []
  | [] => (1 : SiteTensor L S [] [])
  | t :: w => mulM (B := WordSiteIdx S (t :: t :: (w ++ w))) (siteKron (pairT L t) (pairAll L w))
      (siteKron (1 : SiteTensor L S [t] [t]) (moveLeft w t w))

/-- The contraction of two copies of a word: the pairing at every slot but `i`, the product at `i`. -/
def contractExcept (L : ExactFieldPresentation) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length), SiteTensor L S (w ++ w) [w[i]]
  | t :: w, ⟨0, _⟩ => mulM (B := WordSiteIdx S (t :: t :: (w ++ w)))
      (siteKron (siteMul t) (pairAll L w)) (siteKron (1 : SiteTensor L S [t] [t]) (moveLeft w t w))
  | t :: w, ⟨i + 1, h⟩ => mulM (B := WordSiteIdx S (t :: t :: (w ++ w)))
      (siteKron (pairT L t) (contractExcept L w ⟨i, Nat.lt_of_succ_lt_succ h⟩))
      (siteKron (1 : SiteTensor L S [t] [t]) (moveLeft w t w))

section Mem

variable (C : ActualCollection L S conj)

/-- The pairing of a site with itself is actual. -/
theorem pairT_mem (t : Fin S.types) : pairT L t ∈ C.actual [t, t] [] :=
  C.comp_mem _ _ (C.mul_mem t) (C.trace_mem t)

/-- The full trace on a word is actual. -/
theorem traceAll_mem : ∀ w : List (Fin S.types), traceAll L w ∈ C.actual w []
  | [] => C.id_mem []
  | t :: w => C.tensor_mem _ _ (C.trace_mem t) (traceAll_mem w)

/-- The trace over all sites but one is actual. -/
theorem traceExcept_mem : ∀ (w : List (Fin S.types)) (i : Fin w.length),
    traceExcept L w i ∈ C.actual w [w[i]]
  | t :: w, ⟨0, _⟩ => C.tensor_mem _ _ (C.id_mem [t]) (traceAll_mem C w)
  | t :: w, ⟨i + 1, h⟩ => C.tensor_mem _ _ (C.trace_mem t) (traceExcept_mem w ⟨i, Nat.lt_of_succ_lt_succ h⟩)

/-- The full pairing on a doubled word is actual. -/
theorem pairAll_mem : ∀ w : List (Fin S.types), pairAll L w ∈ C.actual (w ++ w) []
  | [] => show (1 : SiteTensor L S [] []) ∈ C.actual [] [] from C.id_mem []
  | t :: w => C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [t]) (C.moveLeft_mem w t w))
      (C.tensor_mem _ _ (pairT_mem C t) (pairAll_mem w))

/-- The contraction over all sites but one is actual. -/
theorem contractExcept_mem : ∀ (w : List (Fin S.types)) (i : Fin w.length),
    contractExcept L w i ∈ C.actual (w ++ w) [w[i]]
  | t :: w, ⟨0, _⟩ => C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [t]) (C.moveLeft_mem w t w))
      (C.tensor_mem _ _ (C.mul_mem t) (pairAll_mem C w))
  | t :: w, ⟨i + 1, h⟩ => C.comp_mem _ _ (C.tensor_mem _ _ (C.id_mem [t]) (C.moveLeft_mem w t w))
      (C.tensor_mem _ _ (pairT_mem C t) (contractExcept_mem w ⟨i, Nat.lt_of_succ_lt_succ h⟩))

end Mem

/-! ### Coordinates of the contractions at products of points -/

/-- The entry of the pairing of a site with itself at `z` is `1` when the two halves of `z` are
    transposed pairs, and `0` otherwise. -/
theorem pairT_apply {t : Fin S.types} (u : WordSiteIdx S []) (z : WordSiteIdx S [t, t]) :
    pairT L t u z = if z.1.2 = z.2.1.1 ∧ z.1.1 = z.2.1.2 then 1 else 0 := by
  rw [show pairT L t u z = ∑ w : WordSiteIdx S [t], (siteTrace t : SiteTensor L S [t] []) u w *
    (siteMul t : SiteTensor L S [t, t] [t]) w z from rfl]
  simp only [siteTrace, siteMul, Matrix.of_apply, Fintype.sum_prod_type, Fintype.univ_unit,
    Finset.sum_singleton]
  by_cases h1 : z.1.2 = z.2.1.1 <;> by_cases h2 : z.1.1 = z.2.1.2 <;>
    simp [h1, h2, ite_and, Finset.sum_ite_eq']

/-- The site pairing applied to a standard vector and `v` reads off an entry of `v`. -/
theorem pairT_std {t : Fin S.types} (c : SiteIdx S t) (v : SiteTensor L S [] [t]) :
    mulM (B := WordSiteIdx S [t, t]) (pairT L t) (siteKron (stdV L c) v) =
      ent v c.2 c.1 • (1 : SiteTensor L S [] []) := by
  ext u o
  rw [show mulM (B := WordSiteIdx S [t, t]) (pairT L t) (siteKron (stdV L c) v) u o =
    ∑ z : WordSiteIdx S [t, t], pairT L t u z * siteKron (stdV L c) v z o from rfl]
  have hz : ∀ z : WordSiteIdx S [t, t], pairT L t u z * siteKron (stdV L c) v z o =
      (if z.1.2 = z.2.1.1 ∧ z.1.1 = z.2.1.2 then (1 : L.K) else 0) *
        ((if z.1 = c then 1 else 0) * v (z.2.1, ()) ()) := by
    intro z
    rw [pairT_apply]
    rfl
  rw [Finset.sum_congr rfl fun z _ => hz z]
  cases u; cases o
  rw [show ((ent v c.2 c.1 • (1 : SiteTensor L S [] [])) () ()) = ent v c.2 c.1 from by simp]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single c]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (c.2, c.1)]
    · simp [ent]
    · intro b _ hb
      have : ¬ (c.2 = b.1 ∧ c.1 = b.2) := fun h => hb (Prod.ext h.1.symm h.2.symm)
      simp [this]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The site multiplication applied to a standard vector and `v` reads off entries of `v`. -/
theorem siteMul_std {t : Fin S.types} (c : SiteIdx S t) (v : SiteTensor L S [] [t])
    (x s : Fin (S.spin t)) :
    mulM (B := WordSiteIdx S [t, t]) (siteMul t) (siteKron (stdV L c) v) ((x, s), ()) () =
      (if x = c.1 then 1 else 0) * ent v c.2 s := by
  have h := mul_kron_apply (stdV L c) v x s
  unfold mulT at h
  unfold mulM
  rw [h]
  simp only [ent, stdV, Matrix.of_apply, Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul]
  by_cases hx : x = c.1
  · simp [hx]
  · simp [hx]

/-- A double sum over spin indices of `t :: w` splits into the sum over the first site and the
    tails. -/
theorem sum_spinIdx_cons {t : Fin S.types} {w : List (Fin S.types)}
    (f : SpinIdx S (t :: w) → SpinIdx S (t :: w) → L.K) :
    ∑ a, ∑ b, f a b = ∑ c : SiteIdx S t, ∑ a', ∑ b', f (c.1, a') (c.2, b') := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun b => f _ b)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a1 _ => ?_
  exact Finset.sum_comm

variable {m : Fin S.types → ℕ} (r : (t : Fin S.types) → Fin (m t) → SiteTensor L S [] [t])

/-- The coefficient of the pairing of a density coordinate `(a, b)` with a product of points:
`∏_j r_j(b_j, a_j)`. -/
def pairCoeff : ∀ (w : List (Fin S.types)), CodeIdx m w → SpinIdx S w → SpinIdx S w → L.K
  | [], _, _, _ => 1
  | t :: w, ζ, a, b => ent (r t ζ.1) b.1 a.1 * pairCoeff w ζ.2 a.2 b.2

/-- The coefficient of the contraction of a density coordinate `(a, b)` with a product of points,
at the output `E_{x s'}`: `[x = a_i] r_i(b_i, s') ∏_{j ≠ i} r_j(b_j, a_j)`. -/
def contractCoeff : ∀ (w : List (Fin S.types)) (i : Fin w.length), CodeIdx m w → SpinIdx S w →
    SpinIdx S w → Fin (S.spin w[i]) → Fin (S.spin w[i]) → L.K
  | t :: w, ⟨0, _⟩, ζ, a, b, x, s' =>
      (if x = a.1 then 1 else 0) * ent (r t ζ.1) b.1 s' * pairCoeff r w ζ.2 a.2 b.2
  | t :: w, ⟨i + 1, h⟩, ζ, a, b, x, s' =>
      ent (r t ζ.1) b.1 a.1 * contractCoeff w ⟨i, Nat.lt_of_succ_lt_succ h⟩ ζ.2 a.2 b.2 x s'

variable {C : ActualCollection L S conj} {r}

/-- Given resolutions at every type, the full pairing of `v` with a code point is the stated
    contraction. -/
theorem pairAll_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (v : SiteTensor L S [] w) (ζ : CodeIdx m w),
      mulM (B := WordSiteIdx S (w ++ w)) (pairAll L w) (siteKron v (codePt r w ζ)) =
        (∑ a, ∑ b, v (unitOf a b) () * pairCoeff r w ζ a b) • (1 : SiteTensor L S [] [])
  | [], v, ζ => by
    unfold mulM
    ext u o
    cases u; cases o
    change ∑ z : Unit, (1 : Matrix Unit Unit L.K) () z * (v () () * (1 : Matrix Unit Unit L.K) () ()) =
      (∑ a : Unit, ∑ b : Unit, v () () * 1) * (1 : Matrix Unit Unit L.K) () ()
    simp
  | t :: w, v, ζ => by
    conv_lhs => rw [slice_decomp v]
    rw [kron_sum_left]
    unfold mulM
    rw [Matrix.mul_sum]
    have hterm : ∀ c : SiteIdx S t,
        mulM (B := WordSiteIdx S ((t :: w) ++ (t :: w))) (pairAll L (t :: w))
          (siteKron (siteKron (stdV L c) (sliceV v c)) (codePt r (t :: w) ζ)) =
          (ent (r t ζ.1) c.2 c.1 * ∑ a', ∑ b', sliceV v c (unitOf a' b') () * pairCoeff r w ζ.2 a' b') •
            (1 : SiteTensor L S [] []) := by
      intro c
      rw [codePt_cons]
      unfold pairAll
      have h := step_kron (pairT L t) (pairAll L w) c (sliceV v c) (r t ζ.1)
        (entry_even (hr t) ζ.1) (codePt r w ζ.2)
      erw [h, pairT_std, pairAll_codePt hr w (sliceV v c) ζ.2, kron_scalar_scalar]
    unfold mulM at hterm
    erw [Finset.sum_congr rfl fun c _ => hterm c]
    rw [← Finset.sum_smul]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | refine congrArg (fun t => t * _) ?_ | congr 1
    rw [sum_spinIdx_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    change ent (r t ζ.1) c.2 c.1 * (v (c, unitOf a' b') () * pairCoeff r w ζ.2 a' b') =
      v ((c.1, c.2), unitOf a' b') () * (ent (r t ζ.1) c.2 c.1 * pairCoeff r w ζ.2 a' b')
    ring

/-- The entry of the Kronecker product of a site vector `X` with a scalar `Y` is the entry of `X`
    times the scalar. -/
theorem kron_out_apply {t : Fin S.types} (X : SiteTensor L S [] [t]) (Y : SiteTensor L S [] [])
    (E : SiteIdx S t) : siteKron X Y (E, ()) () = X (E, ()) () * Y () () := rfl

/-- **The contraction at a product of points**, coordinatewise. -/
theorem contract_codePt (hr : ∀ t, IsResolution C t (m t) (r t)) :
    ∀ (w : List (Fin S.types)) (i : Fin w.length) (v : SiteTensor L S [] w) (ζ : CodeIdx m w)
      (x s' : Fin (S.spin w[i])),
      mulM (B := WordSiteIdx S (w ++ w)) (contractExcept L w i) (siteKron v (codePt r w ζ))
          ((x, s'), ()) () =
        ∑ a, ∑ b, v (unitOf a b) () * contractCoeff r w i ζ a b x s'
  | t :: w, ⟨0, h0⟩, v, ζ, x, s' => by
    conv_lhs => rw [slice_decomp v]
    rw [kron_sum_left]
    unfold mulM
    rw [Matrix.mul_sum, Matrix.sum_apply]
    have hterm : ∀ c : SiteIdx S t,
        (mulM (B := WordSiteIdx S ((t :: w) ++ (t :: w))) (contractExcept L (t :: w) ⟨0, h0⟩)
          (siteKron (siteKron (stdV L c) (sliceV v c)) (codePt r (t :: w) ζ))) ((x, s'), ()) () =
          (if x = c.1 then 1 else 0) * ent (r t ζ.1) c.2 s' *
            ∑ a', ∑ b', sliceV v c (unitOf a' b') () * pairCoeff r w ζ.2 a' b' := by
      intro c
      rw [codePt_cons]
      unfold contractExcept mulM
      have h := step_kron (siteMul t) (pairAll L w) c (sliceV v c) (r t ζ.1)
        (entry_even (hr t) ζ.1) (codePt r w ζ.2)
      unfold mulM at h
      have h2 := pairAll_codePt hr w (sliceV v c) ζ.2
      unfold mulM at h2
      erw [h, h2, kron_out_apply]
      have h1 := siteMul_std (L := L) c (r t ζ.1) x s'
      unfold mulM at h1
      erw [h1]
      simp only [Matrix.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    unfold mulM at hterm
    rw [Finset.sum_congr rfl fun c _ => hterm c]
    rw [sum_spinIdx_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    change _ = v ((c.1, c.2), unitOf a' b') () *
      ((if x = c.1 then 1 else 0) * ent (r t ζ.1) c.2 s' * pairCoeff r w ζ.2 a' b')
    change _ * (v (c, unitOf a' b') () * _) = _
    ring
  | t :: w, ⟨i + 1, hi⟩, v, ζ, x, s' => by
    conv_lhs => rw [slice_decomp v]
    rw [kron_sum_left]
    unfold mulM
    rw [Matrix.mul_sum, Matrix.sum_apply]
    have hterm : ∀ c : SiteIdx S t,
        (mulM (B := WordSiteIdx S ((t :: w) ++ (t :: w))) (contractExcept L (t :: w) ⟨i + 1, hi⟩)
          (siteKron (siteKron (stdV L c) (sliceV v c)) (codePt r (t :: w) ζ))) ((x, s'), ()) () =
          ent (r t ζ.1) c.2 c.1 *
            ∑ a', ∑ b', sliceV v c (unitOf a' b') () *
              contractCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a' b' x s' := by
      intro c
      rw [codePt_cons]
      unfold contractExcept mulM
      have h := step_kron (pairT L t) (contractExcept L w ⟨i, Nat.lt_of_succ_lt_succ hi⟩) c
        (sliceV v c) (r t ζ.1) (entry_even (hr t) ζ.1) (codePt r w ζ.2)
      unfold mulM at h
      have h3 := pairT_std (L := L) c (r t ζ.1)
      unfold mulM at h3
      erw [h, h3, scalar_kron, Matrix.smul_apply, smul_eq_mul]
      have h1 := contract_codePt hr w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ (sliceV v c) ζ.2 x s'
      unfold mulM at h1
      erw [h1]
    unfold mulM at hterm
    rw [Finset.sum_congr rfl fun c _ => hterm c]
    rw [sum_spinIdx_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    change _ = v ((c.1, c.2), unitOf a' b') () *
      (ent (r t ζ.1) c.2 c.1 * contractCoeff r w ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ζ.2 a' b' x s')
    change _ * (v (c, unitOf a' b') () * _) = _
    ring

end Refine

end SymPlGH.Evaluation.Odd.Overlap
