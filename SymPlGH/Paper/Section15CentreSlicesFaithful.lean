module

public import SymPlGH.Paper.Section15BundlesCentreCodeIso
public import SymPlGH.Evaluation.Odd.Codes.FrobCommLiteral
public import SymPlGH.Paper.Section15CentreSlicesLaws
public import SymPlGH.Evaluation.Odd.Record.Cell.CellPadUnitNonempty
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJFineCutCard

/-!
# Faithful slices of a code: the trace form and the count

Slices `A_t` of a code `K` with projection `1` (`CodeSliceRep`: multiplicative for its product, its unit acting as
the identity) with the dagger law `A_tᴴ = Σ_c cup(t, c) A_c` are a unital `*`-representation of the code. Such a
representation is faithful when its trace form is a nonzero multiple of the counit, and this follows from one count.

* `FrobCode_cup_counit_snake`: the snake of the cup against the counit, `Σ_s cup(t, s) Σ_v conj(η_v) m(v; s, u) =
  [t = u]`;
* `codeSlice_gram_of_counit`: when `tr A_t = c conj(η_t)`, the Gram matrix of the slices is `c` times the identity,
  `tr(A_tᴴ A_u) = c [t = u]`;
* `linearIndependent_of_gram_scalar`: a family with Gram matrix `c · 1`, `c ≠ 0`, is linearly independent;
* `codeSlice_trace_eq_counit_of_count`: **the count forces the trace form**: with `q = |n|`, `F = Σ_t |tr A_t|²` and
  `N = ‖η‖²`, `N F = q²` gives `tr A_t = (F / q) conj(η_t)` (the equality case of Cauchy–Schwarz for
  `q = Σ_t η_t tr A_t`);
* `codeSliceRep_linIndep_of_counit`, `codeSliceRep_linIndep_of_trace`: **the slices are linearly independent** when
  the trace form is a nonzero multiple of the counit, and when `N F = q²`;
* `codeSliceRep_linIndep_of_count`: for a code whose unit has squared norm its dimension, when `|H| F = q²`;
* `centreBundleSlices_linIndep_of_count`: the slices `ς_t` of the labels of the bundle of the centre (Lemma 15.69),
  a unital `*`-representation of its code by (CA3), are linearly independent when `‖η‖² Σ_t |tr ς_t|² = q²`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH.Evaluation.Odd
open scoped Matrix Kronecker ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Generic

variable {K : Codes.FrobCode} {n : Type} [Fintype n] [DecidableEq n]

/-- **The snake of the cup against the counit** of a code on its whole space:
`Σ_s cup(t, s) Σ_v conj(η_v) m(v; s, u) = [t = u]`. -/
theorem FrobCode_cup_counit_snake (hP : K.P = 1) (t u : K.H) :
    ∑ s, K.cup t s * ∑ v, star (K.η v ()) * K.m v (s, u) = if t = u then 1 else 0 := by
  have hs : ∀ s, ∑ v, K.η v () * star (K.m v (s, u)) = K.cup s u := by
    intro s
    simp only [Codes.FrobCode.star_m_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ i, ∑ v, K.η v () * (K.m s (v, i) * K.cup i u)
        = ∑ i, (∑ v, K.m s (v, i) * K.η v ()) * K.cup i u := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = K.cup s u := by
          simp only [K.sum_m_mul_η_left hP, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
  have hs' : ∀ s, ∑ v, star (K.η v ()) * K.m v (s, u) = star (K.cup s u) := by
    intro s
    rw [← hs s, star_sum]
    exact Finset.sum_congr rfl fun v _ => by rw [star_mul', star_star, mul_comm]
  rw [Finset.sum_congr rfl fun s _ => by rw [hs' s]]
  exact K.sum_cup_mul_star_cup_snake hP t u

/-- **The Gram matrix of slices whose trace form is a multiple of the counit** (a unital `*`-representation of a code
on its whole space): `tr A_t = c conj(η_t)` gives `tr(A_tᴴ A_u) = c [t = u]`. -/
theorem codeSlice_gram_of_counit (hP : K.P = 1) {A : K.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hdag : ∀ t, (A t)ᴴ = ∑ c, K.cup t c • A c) (c : ℂ) (htr : ∀ t, (A t).trace = c * star (K.η t ()))
    (t u : K.H) : ((A t)ᴴ * A u).trace = if t = u then c else 0 := by
  rw [hdag t, Finset.sum_mul, Matrix.trace_sum]
  have e : ∀ s, (K.cup t s • A s * A u).trace = c * (K.cup t s * ∑ v, star (K.η v ()) * K.m v (s, u)) := by
    intro s
    rw [Matrix.smul_mul, Matrix.trace_smul, hA.1 s u, Matrix.trace_sum, smul_eq_mul]
    simp only [Matrix.trace_smul, htr, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, FrobCode_cup_counit_snake hP t u]
  split_ifs <;> simp

/-- **A family with a scalar Gram matrix is linearly independent**: `tr(A_tᴴ A_u) = c [t = u]` with `c ≠ 0`. -/
theorem linearIndependent_of_gram_scalar {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Matrix n n ℂ} {c : ℂ}
    (hc : c ≠ 0) (h : ∀ t u, ((A t)ᴴ * A u).trace = if t = u then c else 0) : LinearIndependent ℂ A := by
  rw [Fintype.linearIndependent_iff]
  intro g hg t
  have e := congrArg (fun X => ((A t)ᴴ * X).trace) hg
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h,
    Matrix.mul_zero, Matrix.trace_zero, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at e
  exact (mul_eq_zero.mp e).resolve_right hc

/-- **The count forces the trace form** (the equality case of Cauchy–Schwarz): for slices of a code with
`q = |n|`, `F = Σ_t |tr A_t|²` and `N = ‖η‖²`, `N F = q²` gives `tr A_t = (F / q) conj(η_t)`. The unit law gives
`q = Σ_t η_t tr A_t`, and `Σ_t |F η_t - q conj(tr A_t)|² = F (N F - q²) = 0`. -/
theorem codeSlice_trace_eq_counit_of_count [Nonempty n] {A : K.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hcount : (∑ t, star (K.η t ()) * K.η t ()) * (∑ t, star (A t).trace * (A t).trace) =
      (Fintype.card n : ℂ) ^ 2) (t : K.H) :
    (A t).trace = ((∑ t, star (A t).trace * (A t).trace) / (Fintype.card n : ℂ)) * star (K.η t ()) := by
  set τ : K.H → ℂ := fun t => (A t).trace with hτ
  set F : ℂ := ∑ t, star (τ t) * τ t with hF
  set N : ℂ := ∑ t, star (K.η t ()) * K.η t () with hN
  set q : ℂ := (Fintype.card n : ℂ) with hqd
  have hq0 : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq : ∑ t, K.η t () * τ t = q := by
    have e := congrArg Matrix.trace hA.2
    rw [Matrix.trace_sum, Matrix.trace_one] at e
    simpa only [Matrix.trace_smul, smul_eq_mul, hτ] using e
  have hqs : star q = q := by rw [hqd]; exact star_natCast _
  have hFs : star F = F := by
    rw [hF, star_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [star_mul', star_star, mul_comm]
  have hqs' : ∑ t, star (K.η t ()) * star (τ t) = q := by
    rw [← hqs, ← hq, star_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [star_mul']
  set w : K.H → ℂ := fun t => F * K.η t () - q * star (τ t) with hw
  have hpt : ∀ t, star (w t) * w t = F ^ 2 * (star (K.η t ()) * K.η t ()) -
      F * q * (star (K.η t ()) * star (τ t)) - q * F * (K.η t () * τ t) + q ^ 2 * (star (τ t) * τ t) := by
    intro t
    simp only [hw, star_sub, star_mul', hFs, hqs, star_star]
    ring
  have hsum : star w ⬝ᵥ w = 0 := by
    have e : star w ⬝ᵥ w = ∑ t, star (w t) * w t := rfl
    rw [e, Finset.sum_congr rfl fun t _ => hpt t]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hN, ← hF, hqs', hq]
    have h2 : N * F = q ^ 2 := hcount
    linear_combination F * h2
  have hw0 := dotProduct_star_self_eq_zero.mp hsum
  have ht := congrFun hw0 t
  simp only [hw, Pi.zero_apply, sub_eq_zero] at ht
  have hst : star (τ t) = F / q * K.η t () := by
    field_simp
    rw [ht]
    ring
  have e := congrArg star hst
  rw [star_star, star_mul', star_div₀, hFs, hqs] at e
  exact e

/-- **Slices whose trace form is a nonzero multiple of the counit are linearly independent** (a faithful
`*`-representation): the Gram matrix is `c · 1`. -/
theorem codeSliceRep_linIndep_of_counit (hP : K.P = 1) {A : K.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hdag : ∀ t, (A t)ᴴ = ∑ c, K.cup t c • A c) {c : ℂ} (hc : c ≠ 0)
    (htr : ∀ t, (A t).trace = c * star (K.η t ())) : LinearIndependent ℂ A :=
  linearIndependent_of_gram_scalar hc (codeSlice_gram_of_counit hP hA hdag c htr)

/-- **Slices of a code from the count** (Lemma 15.17(b), Lemma 15.69): slices of a code with projection `1`,
multiplicative, unital and with the dagger law, with `‖η‖² Σ_t |tr A_t|² = |n|²`, are linearly independent; their
Gram matrix is `(Σ_t |tr A_t|² / |n|) · 1`. -/
theorem codeSliceRep_linIndep_of_trace [Nonempty n] (hP : K.P = 1) {A : K.H → Matrix n n ℂ}
    (hA : CodeSliceRep K A) (hdag : ∀ t, (A t)ᴴ = ∑ c, K.cup t c • A c)
    (hcount : (∑ t, star (K.η t ()) * K.η t ()) * (∑ t, star (A t).trace * (A t).trace) =
      (Fintype.card n : ℂ) ^ 2) : LinearIndependent ℂ A := by
  have hq0 : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF0 : (∑ t, star (A t).trace * (A t).trace) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hcount
    exact pow_ne_zero 2 hq0 hcount.symm
  exact codeSliceRep_linIndep_of_counit hP hA hdag (div_ne_zero hF0 hq0)
    (codeSlice_trace_eq_counit_of_count hA hcount)

/-- **Slices of a code with the standard norm from the count of its dimension**: for a code with projection `1` whose
unit has squared norm its dimension, multiplicative, unital slices with the dagger law and with
`|H| Σ_t |tr A_t|² = |n|²` are linearly independent. -/
theorem codeSliceRep_linIndep_of_count [Nonempty n] (hP : K.P = 1)
    (hη : (K.ηᴴ * K.η) () () = Fintype.card K.H) {A : K.H → Matrix n n ℂ} (hA : CodeSliceRep K A)
    (hdag : ∀ t, (A t)ᴴ = ∑ c, K.cup t c • A c)
    (hcount : (Fintype.card K.H : ℂ) * (∑ t, star (A t).trace * (A t).trace) = (Fintype.card n : ℂ) ^ 2) :
    LinearIndependent ℂ A := by
  refine codeSliceRep_linIndep_of_trace hP hA hdag ?_
  have e : (∑ t, star (K.η t ()) * K.η t ()) = (K.ηᴴ * K.η) () () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e, hη]
  exact hcount

/-- **The squared norm of the unit of a code of a family on its whole space is its dimension** (Section 13): the
coordinates of the family count the squared norm of the unit (`Coords.card_eq`), and the slot readers of a resolution
of the regular frame, orthonormal over the places and complete at the points of the code, count the places as the
dimension; the resolution has nonzero rank, the unit of the regular frame being nonzero. -/
theorem frobFamily_unit_norm {σ : Type} [Fintype σ] [DecidableEq σ] (F : Codes.FrobCodeFamily σ) (s : σ)
    (hP : (F.code s).P = 1) : ((F.code s).ηᴴ * (F.code s).η) () () = Fintype.card (F.code s).H := by
  obtain ⟨C⟩ := F.nonempty_coords
  obtain ⟨k, ⟨R⟩⟩ := C.exists_frameResolution
  have hk : k ≠ 0 := by
    rintro rfl
    have hPz : C.frameCode.P = 0 := by
      rw [← R.range]
      ext a b
      simp [Matrix.mul_apply]
    have hη : C.frameCode.η = 0 := by rw [← C.frameCode.supp.unitSupport, hPz, Matrix.zero_mul]
    obtain ⟨h1, h2⟩ := C.frameCode_unit_norm
    rw [hη] at h1
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.zero_apply] at h1
    have h0 : (Fintype.card {u // Codes.Regular C.X C.frameWord u} : ℂ) = 0 := h1.symm
    rw [Nat.cast_eq_zero] at h0
    omega
  have h1 : ∑ x, ∑ h, Matrix.trace (R.z s h x * (R.z s h x)ᴴ) = (Fintype.card (C.X s) : ℂ) * k := by
    simp only [← Matrix.trace_sum, R.sum_z_mul_conjTranspose, ↓reduceIte, Matrix.trace_one, Fintype.card_fin,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : ∑ h, ∑ x, Matrix.trace ((R.z s h x)ᴴ * R.z s h x) = (Fintype.card (F.code s).H : ℂ) * k := by
    simp only [← Matrix.trace_sum, R.sum_conjTranspose_z_mul, hP, Matrix.one_apply_eq, one_smul, Matrix.trace_one,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e : (Fintype.card (C.X s) : ℂ) * k = (Fintype.card (F.code s).H : ℂ) * k := by
    rw [← h1, ← h2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun x _ => Matrix.trace_mul_comm _ _
  rw [← C.card_eq s]
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hk) e

end Generic

section LiftCount

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
  SymPlGH.Evaluation.Odd.Fine

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {charts : DoubleHadamardCharts D.presentation pair.rightSupport pair.leftSupport}
  {M : pair.ShoreMatrices C finite charts} {N : ℕ} {sort : Fin (N + 1) → Bool}
  {pc : CodeFamily.Tup (shoreFamily M) sort → ℂ}

/-- The trace of a partial trace over a right factor is the trace. -/
theorem trace_ptrR {X Hh : Type} [Fintype X] [Fintype Hh] (W : Matrix (X × Hh) (X × Hh) ℂ) :
    (ptrR W).trace = W.trace := by
  simp only [ptrR, Matrix.trace, Matrix.diag, Matrix.of_apply, Fintype.sum_prod_type]

/-- **The number of the labels of a lift at a place** (Lemma 15.43(iv)): `|X^♮| = |𝒩| |X|`. Both sides of the
isomorphism `ψ : X^♮ ⊗_𝒩 H → H ⊗ X` have the trace of their projections: `ψ^* ψ = bal (1 ⊗ Q)` has the trace
`m |X^♮|` (the leg `H` has the trace `m` against the actions of the basis of `𝒩`), and `ψ ψ^* = Q ⊗ 1` has the trace
`|𝒩| m |X|`, `m = |S| |T| / q ≠ 0`. -/
theorem card_placeLift_eq {Xo : Type} [Fintype Xo] [DecidableEq Xo]
    {cX : ∀ T : List Bool, Matrix ((CodeFamily.Tup (shoreFamily M) sort × strType q (padded T)) × Xo)
      (Xo × (CodeFamily.Tup (shoreFamily M) sort × strType q (padded T))) ℂ}
    (hpc : IsPlace M sort pc) (Y : PlaceLift (M := M) (sort := sort) (pc := pc) Xo cX) :
    Fintype.card Y.Λ.L = Fintype.card (CodeFamily.Tup (shoreFamily M) sort) * Fintype.card Xo := by
  have hm : legSize M ≠ 0 := shore_size_ne_zero M
  have h1 := congrArg Matrix.trace (lift_ptrR_psi hpc Y)
  rw [trace_ptrR, Matrix.trace_mul_comm, Y.Λ.ψ_range, Matrix.trace_kronecker, Matrix.trace_one, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul] at h1
  have hsum := leftAction_unit_sum sort (isLeftActionOf_adjLeft (F := shoreFamily M) (sort := sort)
    (Y := strType q [false]))
  have h2 : (legHs (shoreKindCharts M) sort pc).trace =
      (Fintype.card (CodeFamily.Tup (shoreFamily M) sort) : ℂ) * legSize M := by
    conv_lhs => rw [← Matrix.one_mul (legHs (shoreKindCharts M) sort pc), ← hsum]
    rw [Finset.sum_mul, Matrix.trace_sum]
    simp only [(isPlace_legs hpc).2.2.2.1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [h2] at h1
  have h3 : ((Fintype.card Y.Λ.L : ℕ) : ℂ) =
      ((Fintype.card (CodeFamily.Tup (shoreFamily M) sort) * Fintype.card Xo : ℕ) : ℂ) := by
    apply mul_left_cancel₀ hm
    push_cast
    rw [← h1]
    ring
  exact_mod_cast h3

end LiftCount

section Bundle

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ} (hpc : IsPlace M bundleSort pc)

/-- **The slices of the bundle of the centre from the count** (Lemma 15.69, (CA3)): the slices `ς_t` of the labels of
the bundle of the centre on the dual leg are a unital `*`-representation of its code (`centreBundleSlices_code`), so
they are linearly independent, with Gram matrix `(Σ_t |tr ς_t|² / q) · 1`, when `‖η‖² Σ_t |tr ς_t|² = q²`. -/
theorem centreBundleSlices_linIndep_of_count (lxfer : LocalToFine D period M.X hl hr)
    (hcount : (∑ t, star ((centreWithProduct M xfer roots conj keep positive d hpc).code.η t ()) *
        (centreWithProduct M xfer roots conj keep positive d hpc).code.η t ()) *
      (∑ t : (centreWithProduct M xfer roots conj keep positive d hpc).code.H,
        star (centreBundleSlices M xfer roots conj keep positive d hpc t).trace *
          (centreBundleSlices M xfer roots conj keep positive d hpc t).trace) = (q : ℂ) ^ 2) :
    LinearIndependent ℂ (centreBundleSlices M xfer roots conj keep positive d hpc) := by
  have : Nonempty (strType q [false]) := ⟨(dualLegEquiv q).symm ⟨0, positive⟩⟩
  have hc := centreBundleSlices_code M xfer roots conj keep positive d hpc lxfer
  have hcard : (Fintype.card (strType q [false]) : ℂ) = q := by
    rw [Fintype.card_congr (dualLegEquiv q), Fintype.card_fin]
  exact codeSliceRep_linIndep_of_trace (K := (centreWithProduct M xfer roots conj keep positive d hpc).code) rfl
    ⟨hc.1, hc.2.1⟩ hc.2.2 (by rw [hcard]; exact hcount)

/-- **The code of the bundle of the centre has the standard norm**: it is a code of the family of the bundles
(`bundleFamily`), on its whole space, so `‖η‖² = |X̲|`. -/
theorem centreBundleCode_unitNorm (lxfer : LocalToFine D period M.X hl hr) :
    ((centreWithProduct M xfer roots conj keep positive d hpc).code.ηᴴ *
        (centreWithProduct M xfer roots conj keep positive d hpc).code.η) () () =
      Fintype.card (centreWithProduct M xfer roots conj keep positive d hpc).code.H :=
  frobFamily_unit_norm (bundleFamily lxfer (partCFamily M xfer roots conj keep positive d hpc)) (.inr (.inl ())) rfl

/-- **The number of the labels of the bundle of the centre** (Lemma 15.43(iv)): `|X̲| = |𝒪| |Z|`, the lists times
the dimension of the centre. -/
theorem card_centreBundleCode :
    Fintype.card (centreWithProduct M xfer roots conj keep positive d hpc).code.H =
      Fintype.card ((shoreFamily M).Tup bundleSort) *
        Fintype.card (centreBundle M xfer roots conj keep positive d hpc).X.Xo :=
  card_placeLift_eq hpc (centreBundle M xfer roots conj keep positive d hpc).base

/-- **The dimension of the centre at the place is the number of the summands of the native centre** of any fine
cut: the inclusion of the centre is an isometry onto `natZ`, of trace `zDim`. -/
theorem card_centreBundle_Xo (c : FineCut d) :
    Fintype.card (centreBundle M xfer roots conj keep positive d hpc).X.Xo = Section15.FineCut.zDim c := by
  have h1 := congrArg Matrix.trace (centreInclH_iso M xfer roots conj keep positive d hpc)
  rw [Matrix.trace_mul_comm, centreInclH_proj M xfer roots conj keep positive d hpc c, Matrix.trace_one] at h1
  have hz : (Section15.FineCut.natZ c).trace = (Section15.FineCut.zDim c : ℂ) := by
    rw [← Section15.FineCut.zEmb_proj c, Matrix.trace_mul_comm, Section15.FineCut.zEmb_iso c, Matrix.trace_one,
      Fintype.card_fin]
  exact_mod_cast h1.symm.trans hz

end Bundle

section Cell

open SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed
  SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure

variable {q₀ : ℕ} {P : Presentation q₀ q₀} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S₀ : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Yc : RNatCell S₀ C finite)

/-- **The first count for the bundle of the centre at the cell, as a number** (Lemma 15.69, Section 15.12, Step 4):
`Σ_t |tr ς_t|² = n |S| |T| / (s_T s_F)`, with `n` the number of the comparison code of the cell: the first count is
the trace of the end cut of the fine cut of the cell (`centreBundle_firstCount_endCut`), which is
`d_B (n |Y| / (d_B s_T s_F))` (`cellEndMoment_hcut_cell`). -/
theorem centreBundle_firstCount_value {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc) :
    ∑ t, star (centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc t).trace *
        (centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc t).trace =
      (Yc.jCutLawInputsOf.n : ℂ) * ((pair.leftSupport.card : ℂ) * pair.rightSupport.card) /
        ((cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ)) := by
  set ς := centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc with hς
  set A := fun t => (ς t).submatrix (dualLegEquiv q₀).symm (dualLegEquiv q₀).symm with hA
  have htr : ∀ t, (A t).trace = (ς t).trace := fun t => by
    simp only [hA, Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Fintype.sum_equiv (dualLegEquiv q₀).symm _ _ fun _ => rfl
  have hmom : ∑ t, star (A t).trace * (A t).trace =
      (PassedCarrier.mat (Yc.jFineCut.cEndCutPass Yc.jEndScale)).trace := by
    simp only [htr]
    exact Section15.RNatCell.centreBundle_firstCount_endCut Yc hpc
  have hb : (Yc.hostDB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (RNatCell.hostDB_pos Yc).ne'
  have hs : (cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (cellVacScale_pos Yc.M Yc.d true).ne')
      (Nat.cast_ne_zero.mpr (cellVacScale_pos Yc.M Yc.d false).ne')
  have hk : ((Yc.jCutLawInputsOf.n : ℂ) * Fintype.card Yc.jFineCut.cHost.Y /
        ((Yc.hostDB : ℂ) * ((cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ)))) *
      ((Yc.hostDB : ℂ) * ((cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ))) =
      (Yc.jCutLawInputsOf.n : ℂ) * Fintype.card Yc.jFineCut.cHost.Y :=
    div_mul_cancel₀ _ (mul_ne_zero hb hs)
  have h := Yc.cellEndMoment_hcut_cell A _ hmom (Equiv.refl _) (fun _ _ => rfl) hk
  simp only [htr] at h
  rw [h, Yc.jFineCut_card_cHost_supports]
  push_cast
  field_simp

/-- **The slices of the bundle of the centre at the cell are linearly independent under the orbit count**
(Lemma 15.69): with `‖η‖² = |𝒪| |Z|` (`centreBundleCode_unitNorm`, `card_centreBundleCode`, `card_centreBundle_Xo`)
and the first count `n |S| |T| / (s_T s_F)` (`centreBundle_firstCount_value`), the count `‖η‖² Σ_t |tr ς_t|² = q²`
of `centreBundleSlices_linIndep_of_count` is `|𝒪| zDim n |S| |T| = q² s_T s_F`; it holds when the grades act
transitively on the summands of the centre (`zDim n = s_T s_F`) and `|𝒪| |S| |T| = q²`. -/
theorem centreBundleSlices_linIndep_of_orbitCount {pc : CodeFamily.Tup (shoreFamily Yc.M) bundleSort → ℂ}
    (hpc : IsPlace Yc.M bundleSort pc)
    (hcount : ((Fintype.card (CodeFamily.Tup (shoreFamily Yc.M) bundleSort) : ℂ) *
        (Section15.FineCut.zDim Yc.jFineCut : ℂ)) * ((Yc.jCutLawInputsOf.n : ℂ) *
          ((pair.leftSupport.card : ℂ) * pair.rightSupport.card) /
          ((cellVacScale Yc.M Yc.d true : ℂ) * (cellVacScale Yc.M Yc.d false : ℂ))) = (q₀ : ℂ) ^ 2) :
    LinearIndependent ℂ (centreBundleSlices Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc) := by
  refine centreBundleSlices_linIndep_of_count Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc
    Yc.lxfer ?_
  have e : (∑ t, star ((centreWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc).code.η t ()) * (centreWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc).code.η t ()) = ((centreWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc).code.ηᴴ * (centreWithProduct Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror
      hpc).code.η) () () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [e, centreBundleCode_unitNorm Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc Yc.lxfer,
    card_centreBundleCode Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc,
    card_centreBundle_Xo Yc.M Yc.xfer Yc.roots Yc.conj Yc.keep Yc.positive Yc.d.conjMirror hpc Yc.jFineCut]
  have hfc := centreBundle_firstCount_value Yc hpc
  erw [hfc]
  push_cast
  exact hcount

end Cell

end SymPlGH.Paper.Section15Steps
