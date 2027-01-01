module

public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowTrace
public import SymPlGH.Evaluation.Odd.Record.SpanningProof
public import SymPlGH.Evaluation.Odd.Record.RouteCompose
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerTensor

@[expose] public section

attribute [local simp] Function.swap

/-!
# The counit identity of the window, in the fibre

Lemma 15.23 (the window operator closes the outer words by the positive partial trace),
Lemma 15.17 (the letter algebras are the matrix superalgebras `End(S_a)`), Lemma 15.16 (`ω` is a faithful
`*`-functor).

The units of a word on the right, adjointed, read an operator in coordinates as its partial trace over the word
(`ω_rightCounit_comp`); the units on the left read it as the graded partial trace (`ω_leftCounit_comp`), the sign of a
diagonal entry passing the remaining word. The counit of a state is the trace of its operator (`ω_counit_comp`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteAppendEquiv WordSiteIdx sgn)
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-! ### Partial traces in coordinates -/

/-- **The units of a word on the right**: `1_A ⊗ u_C : A → A C`. -/
def rightIns (A C : List (Fin V.pieces)) : V.NMor A (A ++ C) :=
  NMor.castSrc V (List.append_nil A).symm ((NMor.id V A).tensor (V.unitState C))

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The partial trace over the word on the right** of an operator on `A C`. -/
def rptr (A C : List (Fin V.pieces)) (Z : Matrix (WordIdx V.spin (A ++ C)) (WordIdx V.spin (A ++ C)) ℂ) :
    Matrix (WordIdx V.spin A) (WordIdx V.spin A) ℂ :=
  fun s s' => ∑ c : WordIdx V.spin C,
    Z ((appendEquiv V.spin A C).symm (s, c)) ((appendEquiv V.spin A C).symm (s', c))

/-- A sum over the coordinates of a word weighted by the diagonal indicator is the sum over the diagonal. -/
theorem sum_stateDiag (C : List (Fin V.pieces)) (f : WordSiteIdx (pieceSites V.spin V.parity) C → ℂ) :
    ∑ z, (if spinorDensity.rowOf z = spinorDensity.colOf z then (1 : ℂ) else 0) * f z =
      ∑ c : WordIdx V.spin C, f (V.mkSite c c) := by
  rw [← (V.siteRC C).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  change ∑ c, (if spinorDensity.rowOf (V.mkSite r c) = spinorDensity.colOf (V.mkSite r c) then (1 : ℂ) else 0) *
    f (V.mkSite r c) = f (V.mkSite r r)
  simp only [rowOf_mkSite, colOf_mkSite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

end VerShared

namespace VerificationData
open VerShared (colOf_append colOf_mkSite opCoords rowOf_append rowOf_mkSite rptr signExp_append
  siteAppendEquiv_nil_castV stateDiag)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- **The graded partial trace over the word on the left**:
`(lptr Z)(m, m') = Σ_a (-1)^{|a| (|m| + |m'|)} Z((a, m), (a, m'))`. -/
def lptr (A C : List (Fin V.pieces)) (Z : Matrix (WordIdx V.spin (A ++ C)) (WordIdx V.spin (A ++ C)) ℂ) :
    Matrix (WordIdx V.spin C) (WordIdx V.spin C) ℂ :=
  fun m m' => ∑ a : WordIdx V.spin A, sgn ℂ (idxParity a * (idxParity m + idxParity m')) *
    Z ((appendEquiv V.spin A C).symm (a, m)) ((appendEquiv V.spin A C).symm (a, m'))

end VerShared

namespace VerificationData
open VerShared (colOf_append colOf_mkSite idxParity idxParity_append lptr opCoords opMat rowOf_append rowOf_mkSite rptr
  signExp_append stateDiag wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

namespace VerShared
open VerificationData (spinParity_eq_idxParity gapSpinor_apply star_sgn_c sgn_product_eq spinorDensity_apply'
  spinorDensity_gapSpinor gapOp gapOp_apply sgn_product_eq' opCoords_gapOp gapOp_vecMulVec gapOp_one_mul_midOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### Traces against an operator in the gap -/

omit V in
/-- Entrywise formula for the middle operation on site matrices. -/
theorem midOp_apply' {V : VerShared R laws} (Wl Wr Um : List (Fin V.pieces))
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ) (sl tl : WordIdx V.spin Wl) (sm tm : WordIdx V.spin Um)
    (sr tr : WordIdx V.spin Wr) :
    VerificationData.midOp Wl Wr Um Y
        ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (sl, sm), sr))
        ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (tl, tm), tr)) =
      (if sl = tl then 1 else 0) * Y sm tm * (if sr = tr then 1 else 0) := by
  simp only [VerificationData.midOp, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]

/-- A sum over the basis tuples of `Wl Um Wr` is the triple sum over the three parts. -/
theorem sum_append3 (Wl Um Wr : List (Fin V.pieces)) (f : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ) :
    ∑ s, f s = ∑ sl : WordIdx V.spin Wl, ∑ sm : WordIdx V.spin Um, ∑ sr : WordIdx V.spin Wr,
      f ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (sl, sm), sr)) := by
  rw [← (appendEquiv V.spin (Wl ++ Um) Wr).symm.sum_comp, Fintype.sum_prod_type,
    ← (appendEquiv V.spin Wl Um).symm.sum_comp, Fintype.sum_prod_type]

/-- **A column of the operator in the gap keeps the outer coordinates**: a sum against the column of `1 ⊗ Y ⊗ 1` at
`(l, m, r)` runs over the middle coordinates only. -/
theorem sum_mul_midOp (Wl Um Wr : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ)
    (g : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ) (l : WordIdx V.spin Wl) (m : WordIdx V.spin Um)
    (r : WordIdx V.spin Wr) :
    ∑ t, g t * VerificationData.midOp Wl Wr Um Y t
        ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, m), r)) =
      ∑ m', g ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, m'), r)) *
        Y m' m := by
  rw [V.sum_append3 Wl Um Wr, Finset.sum_eq_single l (fun l' _ hl' => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => by simp [midOp_apply', hl']) (fun h => absurd (Finset.mem_univ l) h)]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [midOp_apply', hr'])
    (fun h => absurd (Finset.mem_univ r) h)]
  simp [midOp_apply']

/-- **A row of the operator in the gap keeps the outer coordinates**: a sum against the row of `1 ⊗ Y ⊗ 1` at
`(l, m, r)` runs over the middle coordinates only. -/
theorem sum_midOp_mul (Wl Um Wr : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ)
    (g : WordIdx V.spin (Wl ++ Um ++ Wr) → ℂ) (l : WordIdx V.spin Wl) (m : WordIdx V.spin Um)
    (r : WordIdx V.spin Wr) :
    ∑ t, VerificationData.midOp Wl Wr Um Y
        ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, m), r)) t * g t =
      ∑ m', Y m m' *
        g ((appendEquiv V.spin (Wl ++ Um) Wr).symm ((appendEquiv V.spin Wl Um).symm (l, m'), r)) := by
  rw [V.sum_append3 Wl Um Wr, Finset.sum_eq_single l (fun l' _ hl' => Finset.sum_eq_zero fun m' _ =>
      Finset.sum_eq_zero fun r' _ => by simp [midOp_apply', Ne.symm hl']) (fun h => absurd (Finset.mem_univ l) h)]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_eq_single r (fun r' _ hr' => by simp [midOp_apply', Ne.symm hr'])
    (fun h => absurd (Finset.mem_univ r) h)]
  simp [midOp_apply']

/-- **The trace of an operator against an even operator in the gap is the trace of its outer partial trace against
it** (Lemma 15.23, in the fibre): the signs of the graded partial trace vanish against an even operator. -/
theorem trace_mul_midOp (Lw W Rw : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Lw ++ W ++ Rw)) (WordIdx V.spin (Lw ++ W ++ Rw)) ℂ)
    (Y : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c) :
    Matrix.trace (X * VerificationData.midOp Lw Rw W Y) = Matrix.trace (V.lptr Lw W (V.rptr (Lw ++ W) Rw X) * Y) := by
  have key : ∀ m m' : WordIdx V.spin W, V.lptr Lw W (V.rptr (Lw ++ W) Rw X) m m' * Y m' m =
      ∑ l : WordIdx V.spin Lw, ∑ r : WordIdx V.spin Rw,
        X ((appendEquiv V.spin (Lw ++ W) Rw).symm ((appendEquiv V.spin Lw W).symm (l, m), r))
          ((appendEquiv V.spin (Lw ++ W) Rw).symm ((appendEquiv V.spin Lw W).symm (l, m'), r)) * Y m' m := by
    intro m m'
    by_cases h : Y m' m = 0
    · simp [h]
    · have hp : idxParity m + idxParity m' = 0 := by
        rw [hY _ _ h]
        exact CharTwo.add_self_eq_zero _
      have hs : sgn ℂ 0 = 1 := by simp [sgn]
      simp only [lptr, rptr, hp, mul_zero, hs, one_mul, Finset.sum_mul]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [V.sum_append3 Lw W Rw, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [V.sum_mul_midOp, key]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm

/-- **The trace of two operators in the gap** is the number of basis tuples outside the gap times the trace of the
operators. -/
theorem trace_midOp_mul_midOp (Lw W Rw : List (Fin V.pieces))
    (A Y : Matrix (WordIdx V.spin W) (WordIdx V.spin W) ℂ) :
    Matrix.trace (VerificationData.midOp Lw Rw W A * VerificationData.midOp Lw Rw W Y) =
      (Fintype.card (WordIdx V.spin Lw) * Fintype.card (WordIdx V.spin Rw) : ℂ) * Matrix.trace (A * Y) := by
  have hin : ∀ l m r, ∑ t, VerificationData.midOp Lw Rw W A
        ((appendEquiv V.spin (Lw ++ W) Rw).symm ((appendEquiv V.spin Lw W).symm (l, m), r)) t *
      VerificationData.midOp Lw Rw W Y t
        ((appendEquiv V.spin (Lw ++ W) Rw).symm ((appendEquiv V.spin Lw W).symm (l, m), r)) =
      ∑ m', A m m' * Y m' m := by
    intro l m r
    rw [V.sum_mul_midOp]
    simp [midOp_apply']
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [V.sum_append3 Lw W Rw]
  simp only [hin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-! ### The middle partial trace and the purity of a state in the gap -/

/-- **The graded partial trace over the word in the middle**: `(mptr Z)((l, r), (l', r')) =
Σ_c (-1)^{|c| (|r| + |r'|)} Z((l, c, r), (l', c, r'))`. -/
def mptr (Lp Um Rp : List (Fin V.pieces))
    (Z : Matrix (WordIdx V.spin (Lp ++ Um ++ Rp)) (WordIdx V.spin (Lp ++ Um ++ Rp)) ℂ) :
    Matrix (WordIdx V.spin (Lp ++ Rp)) (WordIdx V.spin (Lp ++ Rp)) ℂ :=
  fun s s' => ∑ c : WordIdx V.spin Um,
    sgn ℂ (idxParity c * (idxParity (appendEquiv V.spin Lp Rp s).2 + idxParity (appendEquiv V.spin Lp Rp s').2)) *
      Z ((appendEquiv V.spin (Lp ++ Um) Rp).symm
          ((appendEquiv V.spin Lp Um).symm ((appendEquiv V.spin Lp Rp s).1, c), (appendEquiv V.spin Lp Rp s).2))
        ((appendEquiv V.spin (Lp ++ Um) Rp).symm
          ((appendEquiv V.spin Lp Um).symm ((appendEquiv V.spin Lp Rp s').1, c), (appendEquiv V.spin Lp Rp s').2))

/-- Entrywise formula for the middle partial trace. -/
theorem mptr_apply (Lp Um Rp : List (Fin V.pieces))
    (Z : Matrix (WordIdx V.spin (Lp ++ Um ++ Rp)) (WordIdx V.spin (Lp ++ Um ++ Rp)) ℂ) (sl tl : WordIdx V.spin Lp)
    (sr tr : WordIdx V.spin Rp) :
    V.mptr Lp Um Rp Z ((appendEquiv V.spin Lp Rp).symm (sl, sr)) ((appendEquiv V.spin Lp Rp).symm (tl, tr)) =
      ∑ c : WordIdx V.spin Um, sgn ℂ (idxParity c * (idxParity sr + idxParity tr)) *
        Z ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (sl, c), sr))
          ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (tl, c), tr)) := by
  simp only [mptr, Equiv.apply_symm_apply]


end VerShared

namespace VerificationData
open VerShared (colOf_append colOf_mkSite idxParity idxParity_append lptr opCoords opMat rowOf_append rowOf_mkSite rptr
  signExp_append stateDiag wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (midOp_apply' sum_append3 sum_mul_midOp sum_midOp_mul trace_mul_midOp trace_midOp_mul_midOp mptr
  mptr_apply)

end VerificationData

namespace VerShared
open VerificationData (spinParity_eq_idxParity gapSpinor_apply star_sgn_c sgn_product_eq spinorDensity_apply'
  spinorDensity_gapSpinor gapOp gapOp_apply sgn_product_eq' opCoords_gapOp gapOp_vecMulVec gapOp_one_mul_midOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

omit V in
/-- The scalar identity behind the purity of a state in the gap: signs that are trivial on the support of `β` drop
out of the contraction of `F` with `β` on both sides. -/
theorem sum_pure_contract {ι : Type} [Fintype ι] (β : ι → ℂ) (F : ι → ι → ℂ) (σ₀ : ℂ) (σ : ι → ℂ) (m m' : ι)
    (hσ : ∀ c, β c ≠ 0 → β m * star (β m') ≠ 0 → σ₀ * σ c = 1) :
    ∑ a, β m * star (β a) * ∑ b, F a b * (β b * star (β m')) =
      σ₀ * ((∑ c, σ c * ∑ a, β c * star (β a) * F a c) * (β m * star (β m'))) := by
  by_cases h : β m * star (β m') = 0
  · have hz : ∀ a, β m * star (β a) * ∑ b, F a b * (β b * star (β m')) = 0 := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc _ = (β m * star (β m')) * (star (β a) * F a b * β b) := by ring
        _ = 0 := by rw [h, zero_mul]
    rw [Finset.sum_eq_zero fun a _ => hz a, h, mul_zero, mul_zero]
  · calc _ = ∑ c, ∑ a, β c * star (β a) * F a c * (β m * star (β m')) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : β c = 0
          · simp [hc]
          · calc _ = (σ₀ * σ c) * ((∑ a, β c * star (β a) * F a c) * (β m * star (β m'))) := by
                  rw [hσ c hc h, one_mul, Finset.sum_mul]
              _ = _ := by ring

/-- **A pure even operator in the gap on both sides of an operator** is the middle partial trace of the operator
against it, put in the gap of it: `(1 ⊗ ββ^* ⊗ 1) X (1 ⊗ ββ^* ⊗ 1) = gapOp(mptr((1 ⊗ ββ^* ⊗ 1) X), ββ^*)`. -/
theorem midOp_mul_mul_midOp_of_pure (Lp Um Rp : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Lp ++ Um ++ Rp)) (WordIdx V.spin (Lp ++ Um ++ Rp)) ℂ) (β : WordIdx V.spin Um → ℂ)
    (hS : ∀ r c, Matrix.vecMulVec β (star β) r c ≠ 0 → idxParity r = idxParity c) :
    VerificationData.midOp Lp Rp Um (Matrix.vecMulVec β (star β)) *
      (X * VerificationData.midOp Lp Rp Um (Matrix.vecMulVec β (star β))) =
      gapOp Lp Rp Um (V.mptr Lp Um Rp (VerificationData.midOp Lp Rp Um (Matrix.vecMulVec β (star β)) * X))
        (Matrix.vecMulVec β (star β)) := by
  ext s u
  obtain ⟨⟨slm, sr⟩, rfl⟩ := (appendEquiv V.spin (Lp ++ Um) Rp).symm.surjective s
  obtain ⟨⟨sl, sm⟩, rfl⟩ := (appendEquiv V.spin Lp Um).symm.surjective slm
  obtain ⟨⟨ulm, ur⟩, rfl⟩ := (appendEquiv V.spin (Lp ++ Um) Rp).symm.surjective u
  obtain ⟨⟨ul, um⟩, rfl⟩ := (appendEquiv V.spin Lp Um).symm.surjective ulm
  rw [gapOp_apply, V.mptr_apply, Matrix.mul_apply, V.sum_midOp_mul]
  simp only [Matrix.mul_apply, V.sum_mul_midOp, V.sum_midOp_mul, Matrix.vecMulVec_apply, Pi.star_apply]
  have h2 : ∀ a b c : ZMod 2, a * b + a * c + a * (b + c) = 0 := by decide
  have hs1 : sgn ℂ 0 = 1 := by simp [sgn]
  refine sum_pure_contract β (fun a c =>
    X ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (sl, a), sr))
      ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (ul, c), ur))) _
    (fun c => sgn ℂ (idxParity c * (idxParity sr + idxParity ur))) sm um fun c hc h => ?_
  have hsu : idxParity sm = idxParity um := hS sm um (by rwa [Matrix.vecMulVec_apply])
  have hsc : idxParity sm = idxParity c := hS sm c (by
    rw [Matrix.vecMulVec_apply, Pi.star_apply]
    exact mul_ne_zero (left_ne_zero_of_mul h) (star_ne_zero.mpr hc))
  rw [← sgnC_add, ← hsu, ← hsc, h2, hs1]

end VerShared

namespace VerificationData
open VerShared (colOf_append colOf_mkSite idxParity idxParity_append lptr opCoords opMat rowOf_append rowOf_mkSite rptr
  signExp_append stateDiag wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (midOp_apply' sum_append3 sum_mul_midOp sum_midOp_mul trace_mul_midOp trace_midOp_mul_midOp mptr
  mptr_apply sum_pure_contract midOp_mul_mul_midOp_of_pure)


end VerificationData

namespace VerShared
open VerificationData (spinParity_eq_idxParity gapSpinor_apply star_sgn_c sgn_product_eq spinorDensity_apply'
  spinorDensity_gapSpinor gapOp gapOp_apply sgn_product_eq' opCoords_gapOp gapOp_vecMulVec gapOp_one_mul_midOp)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The middle closure of a pure state against a pure state -/

omit V in
/-- The scalar identity behind the contraction of a pure operator: signs that factor on the support of `β` split the
sum into the product of the two contractions. -/
theorem sum_contract_pair {ι : Type} [Fintype ι] (β A B σ : ι → ℂ) (σ₁ σ₂ : ℂ) (hσ₂ : star σ₂ = σ₂)
    (hσ : ∀ c, β c ≠ 0 → σ c = σ₁ * σ₂) :
    ∑ c, σ c * ∑ a, β c * star (β a) * (A a * star (B c)) =
      (σ₁ * ∑ a, star (β a) * A a) * star (σ₂ * ∑ c, star (β c) * B c) := by
  rw [star_mul', hσ₂, star_sum]
  simp only [star_mul', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : β c = 0
  · simp [hc]
  · rw [hσ c hc, _root_.star_star]
    ring

/-- **The contraction of a spinor of `Lp Um Rp` with a spinor of `Um` in the gap**, with the Koszul sign of carrying
the gap past the word on the right: `(l, r) ↦ (-1)^{p |r|} Σ_a conj(β a) ψ(l, a, r)`, `p` the parity of `β`. -/
def contractGap (Lp Um Rp : List (Fin V.pieces)) (β : WordIdx V.spin Um → ℂ) (p : ZMod 2)
    (ψ : WordIdx V.spin (Lp ++ Um ++ Rp) → ℂ) : WordIdx V.spin (Lp ++ Rp) → ℂ :=
  fun s => sgn ℂ (p * idxParity (appendEquiv V.spin Lp Rp s).2) * ∑ a : WordIdx V.spin Um, star (β a) *
    ψ ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm ((appendEquiv V.spin Lp Rp s).1, a),
      (appendEquiv V.spin Lp Rp s).2))

/-- **The middle closure of a pure operator against a pure homogeneous operator in the gap is pure**: the middle
partial trace of `(1 ⊗ ββ^* ⊗ 1) ψψ^*` is `φφ^*`, `φ` the contraction of `ψ` with `β`. -/
theorem mptr_midOp_vecMulVec (Lp Um Rp : List (Fin V.pieces)) (β : WordIdx V.spin Um → ℂ)
    (ψ : WordIdx V.spin (Lp ++ Um ++ Rp) → ℂ) (p : ZMod 2) (hβ : ∀ c, β c ≠ 0 → idxParity c = p) :
    V.mptr Lp Um Rp (VerificationData.midOp Lp Rp Um (Matrix.vecMulVec β (star β)) * Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec (V.contractGap Lp Um Rp β p ψ) (star (V.contractGap Lp Um Rp β p ψ)) := by
  ext s s'
  obtain ⟨⟨sl, sr⟩, rfl⟩ := (appendEquiv V.spin Lp Rp).symm.surjective s
  obtain ⟨⟨tl, tr⟩, rfl⟩ := (appendEquiv V.spin Lp Rp).symm.surjective s'
  rw [V.mptr_apply, Matrix.vecMulVec_apply]
  simp only [Matrix.mul_apply, V.sum_midOp_mul, Matrix.vecMulVec_apply, Pi.star_apply, contractGap,
    Equiv.apply_symm_apply]
  exact sum_contract_pair β _ _ _ _ _ (star_sgn_c _) fun c hc => by
    rw [hβ c hc, ← sgnC_add]
    congr 1
    ring

/-- **The contraction in the gap is adjoint to the insertion in the gap** (Lemma 15.23: the overlap with `ξ ⊗ I`
placed by graded permutation is the contraction with `ξ`): for a homogeneous `β` of parity `p`,
`Σ_s conj(gapSpinor φ β s) ψ s = Σ_t conj(φ t) (contractGap β p ψ) t`. -/
theorem sum_star_gapSpinor_mul (Lp Um Rp : List (Fin V.pieces)) (φ : WordIdx V.spin (Lp ++ Rp) → ℂ)
    (β : WordIdx V.spin Um → ℂ) (p : ZMod 2) (hβp : ∀ c, β c ≠ 0 → idxParity c = p)
    (ψ : WordIdx V.spin (Lp ++ Um ++ Rp) → ℂ) :
    ∑ s, star (gapSpinor V.parity Lp Rp Um φ β s) * ψ s =
      ∑ t, star (φ t) * V.contractGap Lp Um Rp β p ψ t := by
  rw [V.sum_append3 Lp Um Rp, ← (appendEquiv V.spin Lp Rp).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [gapSpinor_apply, contractGap, Equiv.apply_symm_apply, star_mul', star_sgn_c, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun m _ => ?_
  by_cases hm : β m = 0
  · simp [hm]
  · rw [hβp m hm]
    ring

omit V in
/-- An even pure operator is homogeneous: its spinor is supported on one parity. -/
theorem exists_parity_of_pure {V : VerShared R laws} {Um : List (Fin V.pieces)} (β : WordIdx V.spin Um → ℂ)
    (hS : ∀ r c, Matrix.vecMulVec β (star β) r c ≠ 0 → idxParity r = idxParity c) :
    ∃ p : ZMod 2, ∀ c, β c ≠ 0 → idxParity c = p := by
  by_cases h : ∃ c₀, β c₀ ≠ 0
  · obtain ⟨c₀, hc₀⟩ := h
    refine ⟨idxParity c₀, fun c hc => hS c c₀ ?_⟩
    rw [Matrix.vecMulVec_apply, Pi.star_apply]
    exact mul_ne_zero hc (star_ne_zero.mpr hc₀)
  · exact ⟨0, fun c hc => absurd ⟨c, hc⟩ h⟩

end VerShared

namespace VerificationData
open VerShared (colOf_append colOf_mkSite idxParity idxParity_append lptr opCoords opMat rowOf_append rowOf_mkSite rptr
  signExp_append stateDiag wordParity_eq_idxParity)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
open VerShared (midOp_apply' sum_append3 sum_mul_midOp sum_midOp_mul trace_mul_midOp trace_midOp_mul_midOp mptr
  mptr_apply sum_pure_contract midOp_mul_mul_midOp_of_pure sum_contract_pair contractGap mptr_midOp_vecMulVec
  sum_star_gapSpinor_mul exists_parity_of_pure)


/-! ### The counit identity -/

/-- **The outer closure of a state of `Lw W Rw`**: the counits of `Rw` and of `Lw`, a state of `W`. -/
def closeOuter (Lw W Rw : List (Fin V.pieces)) (x : V.NMor [] (Lw ++ W ++ Rw)) : V.NMor [] W :=
  ((V.unitState Lw).adj.tensor (NMor.id V W)).comp ((V.rightIns (Lw ++ W) Rw).adj.comp x)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
