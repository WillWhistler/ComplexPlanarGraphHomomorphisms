module

public import SymPlGH.Evaluation.Odd.Record.PathAdj
public import SymPlGH.Evaluation.Odd.Record.GapLaw
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowCounit

@[expose] public section

attribute [local simp] Function.swap

/-!
# The prefix laws of a reading at an atom

Theorem 15.20 and Lemma 15.23 (an operator `1 ⊗ J ⊗ 1` acts on the factors of an interval; a state
supported on a rank-one projection of a subsystem is a product across it; the balanced partial trace over a window),
Lemma 15.16 (the letter algebras are the matrix superalgebras `End(S_a)`; trace one gives rank
one), Theorem 13.32.

The middle trace of a state against a placed state, and the exterior state with the unit on the middle word, are
states at the atom (`neutralAt_midTraceP`, `neutralAt_placeExtP`): both are the unit of the middle word put in the gap,
cut by the atom, composed with states (`midTraceP_eq_gap`, `placeExtP_eq_gap`).

A reading at an atom reads every neutral state as an even operator (`AtomReading.op_even`), the unit word as the
identity (`AtomReading.omega_unitWord`), a state placed between the units as the operator `1 ⊗ Y ⊗ 1`
(`AtomReading.op_placeMidP`), the exterior state with the unit on the middle word as the operator with the identity in
the gap (`AtomReading.op_placeExtP`), and the middle trace of a state against a placed state as the graded middle
partial trace of the product of their operators (`AtomReading.op_midTraceP`): the unit of the middle word put in the
gap, adjointed, reads an operator in coordinates as its graded middle partial trace
(`VerShared.siteAdj_gapUnitSite_mul`).

A placed idempotent state `y'` of counit one compresses every state `x` at the atom, `(y' x) y' = ε(tr_M(y' x)) y'`
with `ε` the exterior state with the unit on the middle word (`AtomReading.compress_placeMidP`): the operator of the
state is an even idempotent of trace one (`AtomReading.trace_op_of_counit`), hence of rank one
(`VerShared.exists_vecMulVec_of_idem`), and a rank-one even operator in the gap on both sides of an operator is
the middle partial trace put in the gap (`VerShared.midOp_mul_mul_midOp_of_rankOne`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron siteAdj siteAppendEquiv WordSiteIdx sgn)
open RecordDatum

namespace VerShared
open VerShared (colOf_append colOf_mkSite idxParity idxParity_append opCoords opCoords_one rowOf_append rowOf_mkSite
  signExp_append stateDiag wordParity_eq_idxParity)
open VerificationData (gapOp gapOp_apply opCoords_gapOp midOp opCoordsOf)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-! ### The unit in the gap, in site coordinates -/

/-- **The unit of the middle word put in the gap**, in site coordinates: the identity on the outer words, the diagonal
indicator on the middle word. -/
def gapUnitSite (Lp Um Rp : List (Fin V.pieces)) :
    SiteMatrix ℂ (pieceSites V.spin V.parity) (Lp ++ Rp) (Lp ++ Um ++ Rp) :=
  Matrix.of fun y x =>
    if (siteAppendEquiv (pieceSites V.spin V.parity) Lp Um
          (siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp y).1).1 =
          (siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp x).1 ∧
        (siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp y).2 =
          (siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp x).2 then
      V.stateDiag Um (siteAppendEquiv (pieceSites V.spin V.parity) Lp Um
        (siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp y).1).2 ()
    else 0

/-- The gap unit site is the product of the Kronecker deltas on the three parts. -/
theorem gapUnitSite_apply (Lp Um Rp : List (Fin V.pieces)) (yl xl : WordSiteIdx (pieceSites V.spin V.parity) Lp)
    (ym : WordSiteIdx (pieceSites V.spin V.parity) Um) (yr xr : WordSiteIdx (pieceSites V.spin V.parity) Rp) :
    V.gapUnitSite Lp Um Rp
        ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (yl, ym), yr))
        ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp).symm (xl, xr)) =
      (if spinorDensity.rowOf ym = spinorDensity.colOf ym then (1 : ℂ) else 0) *
        ((if yl = xl then 1 else 0) * (if yr = xr then 1 else 0)) := by
  simp only [gapUnitSite, Matrix.of_apply, Equiv.apply_symm_apply, stateDiag]
  by_cases h1 : yl = xl <;> by_cases h2 : yr = xr <;>
    by_cases h3 : spinorDensity.rowOf ym = spinorDensity.colOf ym <;> simp [h1, h2, h3]

/-- **The unit in the gap, adjointed, reads the graded middle partial trace**: a diagonal coordinate of the middle word
passes the word on the right with the sign of its parity times that of the right word. -/
theorem siteAdj_gapUnitSite_mul (Lp Um Rp : List (Fin V.pieces))
    (Z : Matrix (WordIdx V.spin (Lp ++ Um ++ Rp)) (WordIdx V.spin (Lp ++ Um ++ Rp)) ℂ) :
    siteAdj (starRingEnd ℂ) (V.gapUnitSite Lp Um Rp) * opCoords (Lp ++ Um ++ Rp) Z =
      opCoords (Lp ++ Rp) (V.mptr Lp Um Rp Z) := by
  ext x u
  obtain ⟨⟨xl, xr⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp).symm.surjective x
  have hterm : ∀ (yl : WordSiteIdx (pieceSites V.spin V.parity) Lp) (ym : WordSiteIdx (pieceSites V.spin V.parity) Um)
      (yr : WordSiteIdx (pieceSites V.spin V.parity) Rp),
      siteAdj (starRingEnd ℂ) (V.gapUnitSite Lp Um Rp)
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp).symm (xl, xr))
          ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
            ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (yl, ym), yr)) *
        opCoords (Lp ++ Um ++ Rp) Z ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (yl, ym), yr)) u =
      (if spinorDensity.rowOf ym = spinorDensity.colOf ym then (1 : ℂ) else 0) *
          ((if yl = xl then 1 else 0) * (if yr = xr then 1 else 0)) *
        opCoords (Lp ++ Um ++ Rp) Z ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (yl, ym), yr)) u := by
    intro yl ym yr
    refine congrArg (· * _) ?_
    show starRingEnd ℂ (V.gapUnitSite Lp Um Rp
      ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
        ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (yl, ym), yr))
      ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp).symm (xl, xr))) = _
    rw [V.gapUnitSite_apply Lp Um Rp]
    by_cases h1 : yl = xl <;> by_cases h2 : yr = xr <;>
      by_cases h3 : spinorDensity.rowOf ym = spinorDensity.colOf ym <;> simp [h1, h2, h3]
  rw [Matrix.mul_apply, ← (siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm.sum_comp,
    Fintype.sum_prod_type, ← (siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm.sum_comp,
    Fintype.sum_prod_type]
  simp only [hterm]
  rw [Finset.sum_eq_single xl (fun yl _ hyl => Finset.sum_eq_zero fun ym _ => Finset.sum_eq_zero fun yr _ => by
      simp [hyl]) (fun h => absurd (Finset.mem_univ xl) h)]
  have hr : ∀ ym : WordSiteIdx (pieceSites V.spin V.parity) Um, ∑ yr : WordSiteIdx (pieceSites V.spin V.parity) Rp,
      (if spinorDensity.rowOf ym = spinorDensity.colOf ym then (1 : ℂ) else 0) *
          ((if xl = xl then 1 else 0) * (if yr = xr then 1 else 0)) *
        opCoords (Lp ++ Um ++ Rp) Z ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (xl, ym), yr)) u =
      (if spinorDensity.rowOf ym = spinorDensity.colOf ym then (1 : ℂ) else 0) *
        opCoords (Lp ++ Um ++ Rp) Z ((siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm
          ((siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm (xl, ym), xr)) u := by
    intro ym
    rw [Finset.sum_eq_single xr (fun yr _ hyr => by simp [hyr]) (fun h => absurd (Finset.mem_univ xr) h)]
    simp
  rw [Finset.sum_congr rfl fun ym _ => hr ym]
  refine (V.sum_stateDiag Um _).trans ?_
  simp only [opCoords, Matrix.of_apply]
  rw [rowOf_append, colOf_append, V.mptr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [rowOf_append, rowOf_append, colOf_append, colOf_append, rowOf_mkSite, colOf_mkSite, signExp_append,
    signExp_append, signExp_append, V.signExp_mkSite_diag, V.wordParity_mkSite_diag, colOf_append, colOf_mkSite,
    idxParity_append, wordParity_eq_idxParity, ← mul_assoc, ← sgnC_add]
  congr 2
  ring

/-- **The unit in the gap after an operator in coordinates** puts the unit of the middle word in its gap. -/
theorem gapUnitSite_mul (Lp Um Rp : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Lp ++ Rp)) (WordIdx V.spin (Lp ++ Rp)) ℂ) :
    V.gapUnitSite Lp Um Rp * opCoords (Lp ++ Rp) X = opCoords (Lp ++ Um ++ Rp) (gapOp Lp Rp Um X 1) := by
  ext y w
  obtain ⟨⟨ylm, yr⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) (Lp ++ Um) Rp).symm.surjective y
  obtain ⟨⟨yl, ym⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) Lp Um).symm.surjective ylm
  rw [Matrix.mul_apply, ← (siteAppendEquiv (pieceSites V.spin V.parity) Lp Rp).symm.sum_comp, Fintype.sum_prod_type]
  simp only [V.gapUnitSite_apply]
  rw [Finset.sum_eq_single yl (fun xl _ hxl => Finset.sum_eq_zero fun xr _ => by simp [Ne.symm hxl])
      (fun h => absurd (Finset.mem_univ yl) h),
    Finset.sum_eq_single yr (fun xr _ hxr => by simp [Ne.symm hxr]) (fun h => absurd (Finset.mem_univ yr) h)]
  rw [opCoords_gapOp Lp Rp Um X 1 (fun r c h => by
      rw [Matrix.one_apply] at h
      split_ifs at h with hrc
      · rw [hrc]
      · exact absurd rfl h), opCoords_one]
  simp [stateDiag]

/-- **The counit of a state reads as the trace of its operator.** -/
theorem siteAdj_stateDiag_mul_apply (Um : List (Fin V.pieces)) (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ)
    (x w : WordSiteIdx (pieceSites V.spin V.parity) []) :
    (siteAdj (starRingEnd ℂ) (V.stateDiag Um) * opCoords Um Y) x w = Matrix.trace Y := by
  rw [Matrix.mul_apply]
  have h : ∀ z : WordSiteIdx (pieceSites V.spin V.parity) Um,
      siteAdj (starRingEnd ℂ) (V.stateDiag Um) x z * opCoords Um Y z w =
        (if spinorDensity.rowOf z = spinorDensity.colOf z then (1 : ℂ) else 0) * opCoords Um Y z w := by
    intro z
    show starRingEnd ℂ (V.stateDiag Um z x) * _ = _
    simp only [stateDiag, Matrix.of_apply]
    split_ifs <;> simp
  simp only [h]
  refine (V.sum_stateDiag Um _).trans ?_
  simp only [opCoords, Matrix.of_apply, rowOf_mkSite, colOf_mkSite, V.signExp_mkSite_diag]
  simp [Matrix.trace, sgn]

omit V in
/-- The scalar identity behind the compression by a rank-one operator: signs that are trivial on the supports drop out
of the contraction of `F` with `β` and `δ`. -/
theorem sum_rankOne_contract {ι : Type} [Fintype ι] (β δ : ι → ℂ) (F : ι → ι → ℂ) (σ₀ : ℂ) (σ : ι → ℂ) (m m' : ι)
    (hσ : ∀ c, β c ≠ 0 → β m * δ m' ≠ 0 → σ₀ * σ c = 1) :
    ∑ a, β m * δ a * ∑ b, F a b * (β b * δ m') =
      σ₀ * ((∑ c, σ c * ∑ a, β c * δ a * F a c) * (β m * δ m')) := by
  by_cases h : β m * δ m' = 0
  · have hz : ∀ a, β m * δ a * ∑ b, F a b * (β b * δ m') = 0 := by
      intro a
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      calc _ = (β m * δ m') * (δ a * F a b * β b) := by ring
        _ = 0 := by rw [h, zero_mul]
    rw [Finset.sum_eq_zero fun a _ => hz a, h, mul_zero, mul_zero]
  · calc _ = ∑ c, ∑ a, β c * δ a * F a c * (β m * δ m') := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          ring
      _ = _ := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases hc : β c = 0
          · simp [hc]
          · calc _ = (σ₀ * σ c) * ((∑ a, β c * δ a * F a c) * (β m * δ m')) := by
                  rw [hσ c hc h, one_mul, Finset.sum_mul]
              _ = _ := by ring

/-- **A rank-one even operator in the gap on both sides of an operator** is the middle partial trace of the operator
against it, put in the gap of it: `(1 ⊗ βδ ⊗ 1) X (1 ⊗ βδ ⊗ 1) = gapOp(mptr((1 ⊗ βδ ⊗ 1) X), βδ)`. -/
theorem midOp_mul_mul_midOp_of_rankOne (Lp Um Rp : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin (Lp ++ Um ++ Rp)) (WordIdx V.spin (Lp ++ Um ++ Rp)) ℂ) (β δ : WordIdx V.spin Um → ℂ)
    (hS : ∀ r c, Matrix.vecMulVec β δ r c ≠ 0 → idxParity r = idxParity c) :
    midOp Lp Rp Um (Matrix.vecMulVec β δ) * (X * midOp Lp Rp Um (Matrix.vecMulVec β δ)) =
      gapOp Lp Rp Um (V.mptr Lp Um Rp (midOp Lp Rp Um (Matrix.vecMulVec β δ) * X)) (Matrix.vecMulVec β δ) := by
  ext s u
  obtain ⟨⟨slm, sr⟩, rfl⟩ := (appendEquiv V.spin (Lp ++ Um) Rp).symm.surjective s
  obtain ⟨⟨sl, sm⟩, rfl⟩ := (appendEquiv V.spin Lp Um).symm.surjective slm
  obtain ⟨⟨ulm, ur⟩, rfl⟩ := (appendEquiv V.spin (Lp ++ Um) Rp).symm.surjective u
  obtain ⟨⟨ul, um⟩, rfl⟩ := (appendEquiv V.spin Lp Um).symm.surjective ulm
  rw [gapOp_apply, V.mptr_apply, Matrix.mul_apply, V.sum_midOp_mul]
  simp only [Matrix.mul_apply, V.sum_mul_midOp, V.sum_midOp_mul, Matrix.vecMulVec_apply]
  have h2 : ∀ a b c : ZMod 2, a * b + a * c + a * (b + c) = 0 := by decide
  have hs1 : sgn ℂ 0 = 1 := by simp [sgn]
  refine sum_rankOne_contract β δ (fun a c =>
    X ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (sl, a), sr))
      ((appendEquiv V.spin (Lp ++ Um) Rp).symm ((appendEquiv V.spin Lp Um).symm (ul, c), ur))) _
    (fun c => sgn ℂ (idxParity c * (idxParity sr + idxParity ur))) sm um fun c hc h => ?_
  have hsu : idxParity sm = idxParity um := hS sm um (by rwa [Matrix.vecMulVec_apply])
  have hcu : idxParity c = idxParity um := hS c um (by
    rw [Matrix.vecMulVec_apply]
    exact mul_ne_zero hc (right_ne_zero_of_mul h))
  have hsc : idxParity sm = idxParity c := hsu.trans hcu.symm
  rw [← sgnC_add, ← hsu, ← hsc, h2, hs1]

omit V in
/-- **An idempotent matrix of trace one has rank one**: it is `β δᵀ` for two vectors. -/
theorem exists_vecMulVec_of_idem {ι : Type} [Fintype ι] [DecidableEq ι] (Y : Matrix ι ι ℂ) (hYY : Y * Y = Y)
    (htr : Y.trace = 1) : ∃ β δ : ι → ℂ, Y = Matrix.vecMulVec β δ := by
  have hidem : IsIdempotentElem (Matrix.toLin' Y) := by
    show Matrix.toLin' Y * Matrix.toLin' Y = Matrix.toLin' Y
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hYY]
  have hfr : Module.finrank ℂ (LinearMap.range (Matrix.toLin' Y)) = 1 := by
    have h := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace
    rw [Matrix.trace_toLin'_eq, htr] at h
    exact_mod_cast h.symm
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.mp hfr
  choose c hc using fun j : ι => hv ⟨Matrix.toLin' Y (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  have hcol : ∀ j i, (Matrix.toLin' Y (Pi.single j 1)) i = Y i j := by
    intro j i
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨(v : ι → ℂ), c, ?_⟩
  ext i j
  have h := congrArg (fun w : LinearMap.range (Matrix.toLin' Y) => (w : ι → ℂ) i) (hc j)
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] at h
  show Y i j = (v : ι → ℂ) i * c j
  exact ((hcol j i).symm.trans h.symm).trans (mul_comm _ _)

/-- The coordinates of an operator at the pieces of `V` are those at their spin dimensions and parities. -/
theorem opCoords_eq_opCoordsOf {V : VerShared R laws} (U : List (Fin V.pieces))
    (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) : opCoords U X = opCoordsOf V.parity U X := rfl

/-- **The unit states and an even operator between them**, in operator coordinates. -/
theorem siteKron_stateDiag_opCoords (Wl Um Wr : List (Fin V.pieces))
    (Y : Matrix (WordIdx V.spin Um) (WordIdx V.spin Um) ℂ)
    (hY : ∀ r c, Y r c ≠ 0 → idxParity r = idxParity c) :
    siteKron (siteKron (V.stateDiag Wl) (opCoords Um Y)) (V.stateDiag Wr) =
      opCoords (Wl ++ Um ++ Wr) (midOp Wl Wr Um Y) := by
  have h1 : ∀ (U : List (Fin V.pieces)) (r c : WordIdx V.spin U),
      (1 : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) r c ≠ 0 → idxParity r = idxParity c := by
    intro U r c h
    rw [Matrix.one_apply] at h
    split_ifs at h with hrc
    · rw [hrc]
    · exact absurd rfl h
  rw [← opCoords_one, ← opCoords_one, siteKron_opCoords Wl Um _ _ hY, siteKron_opCoords (Wl ++ Um) Wr _ _ (h1 Wr)]
  rfl

end VerShared

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The cut unit word -/

section UnitWord

variable {G : W.Gens}

/-- **The unit word cut by an atom is the unit diagram cut by the atom.** -/
theorem ocut_unitWord_eq_phys (hW : W.Laws) (hG : G.Laws) (e : W.Atom) (U : List (Fin G.pieces)) :
    ocut R e.1 (W.unitWord (U.map G.ty)) = (Diag.unitWord U).phys e.1 := by
  rw [phys_cut hW hG e.2.1 e.2.2.2.1 e.2.2.1]
  exact congrArg (ocut R e.1) (eq_of_heq (heq_phys_unitWord U)).symm

/-- **The unit diagram reads as the diagonal indicator.** -/
theorem Diag.omega_unitWord_stateDiag (V : VerShared R laws) (ty : Fin V.pieces → W.T)
    (U : List (Fin V.pieces)) : (Diag.unitWord (G := readingGens ty V.spin V.parity) U).omega = V.stateDiag U :=
  (Diag.omega_unitWord (G := readingGens ty V.spin V.parity) U).trans (V.opCoords_one U)

end UnitWord

/-! ### The unit of the middle word in the gap -/

section Gap

variable (W) in
/-- **The unit of the middle word put in the gap**: `1_L ⊗ u_M ⊗ 1_R` on the words of whole types. -/
def gapInsW (Lw M Rw : List W.T) : R.OMap (W.wword (Lw ++ Rw)) (W.wword (Lw ++ M ++ Rw)) :=
  ocast R (by simp [wword]) (by simp [wword])
    (otensor laws (otensor laws (oid laws (W.wword Lw)) (W.unitWord M)) (oid laws (W.wword Rw)))

/-- The exterior state with the unit on the middle word is the unit in the gap after the state. -/
theorem placeExt_eq_gapInsW (Lw M Rw : List W.T) (y' : R.OMap [] (W.wword (Lw ++ Rw))) :
    W.placeExt Lw M Rw y' = ocomp laws (W.gapInsW Lw M Rw) y' := rfl

variable {G : W.Gens}

/-- **The unit of the middle word in the gap**, as a diagram. -/
def Diag.gapUnit (Lw M Rw : List (Fin G.pieces)) : Diag G ((Lw ++ []) ++ Rw) ((Lw ++ M) ++ Rw) :=
  .tensor (.tensor (.id Lw) (Diag.unitWord M)) (.id Rw)

/-- The uncut reading of the diagram of the unit in the gap. -/
theorem heq_phys_gapUnit (Lw M Rw : List (Fin G.pieces)) :
    HEq ((Diag.gapUnit Lw M Rw).phys R.unit) (otensor laws (otensor laws (W.projWord (Lw.map G.ty))
      (W.unitWord (M.map G.ty))) (W.projWord (Rw.map G.ty))) := by
  simp only [Diag.gapUnit, Diag.phys]
  rw [ocut_unit laws, ocut_unit laws]
  refine (heq_ocast _ _ _).trans ?_
  exact heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword])
    ((heq_ocast _ _ _).trans (heq_otensor (by simp [wword]) (by simp [wword]) (by simp [wword]) (by simp [wword])
      HEq.rfl (heq_phys_unitWord M))) HEq.rfl

end Gap

/-- The split of a word of sites `A B` read in `A' B` along `A = A'`. -/
theorem siteAppendEquiv_cast_left {S : Overlap.SiteAlphabet} {A A' : List (Fin S.types)} (B : List (Fin S.types))
    (h : A = A') (hc : WordSiteIdx S (A ++ B) = WordSiteIdx S (A' ++ B)) (c : WordSiteIdx S (A ++ B)) :
    siteAppendEquiv S A' B (cast hc c) =
      (cast (congrArg (WordSiteIdx S) h) (siteAppendEquiv S A B c).1, (siteAppendEquiv S A B c).2) := by
  subst h
  rfl

/-! ### The readings of states at an atom -/

section States

variable (hW : W.Laws)
include hW

/-- The unit word cut by an atom is a state at the atom. -/
theorem neutralAt_cutUnit (e : W.Atom) (U : List W.T) :
    W.NeutralAt e (U := []) (ocut R e.1 (W.unitWord U)) :=
  ⟨neutralMap_ocut hW e.2.1 (neutralMap_unitWord hW U),
    (ocut_ocut laws e.1 e.1 _).trans (congrArg (fun z => ocut R z (W.unitWord U)) e.2.2.2.1)⟩

/-- **The tensor product of two states at an atom** is a state at the atom. -/
theorem neutralAt_otensor_states {p : ℕ} (ty : Fin p → W.T) {e : W.Atom} (A B : List (Fin p))
    {f : R.OMap [] (W.wword (A.map ty))} {g : R.OMap [] (W.wword (B.map ty))} (hf : W.NeutralAt e (U := []) f)
    (hg : W.NeutralAt e (U := []) g) :
    W.NeutralAt e (U := ([] ++ []).map ty) (ocast R (W.wword_map_append_ty ty [] []).symm
      (W.wword_map_append_ty ty A B).symm (otensor laws f g)) :=
  ⟨neutralMap_of_heq rfl (List.map_append ..).symm ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    (neutralMap_otensor hW hf.1 hg.1),
    (ocut_ocast _ _ _ _).trans (congrArg (ocast R _ _)
      ((otensor_ocut_left laws e.2.1.1 f g).symm.trans (congrArg (fun F => otensor laws F g) hf.2)))⟩

/-- **A placed state at an atom is the tensor product of the cut units and the state.** -/
theorem placeMidP_eq_cut {p : ℕ} (ty : Fin p → W.T) {e : W.Atom} (Lw M Rw : List (Fin p))
    {y : R.OMap [] (W.wword (M.map ty))} (hy : W.NeutralAt e (U := []) y) :
    W.placeMidP ty Lw M Rw y = ocast R (W.wword_map_append_ty ty ([] ++ []) []).symm
      (W.wword_map_append_ty ty (Lw ++ M) Rw).symm
      (otensor laws (ocast R (W.wword_map_append_ty ty [] []).symm (W.wword_map_append_ty ty Lw M).symm
        (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y)) (ocut R e.1 (W.unitWord (Rw.map ty)))) := by
  have huL := neutralAt_cutUnit hW e (Lw.map ty)
  -- the cut moves between the factors of a tensor product of states
  have hmove : ∀ {v v' : List (Fin R.letters)} (f : R.OMap [] v) (g : R.OMap [] v'), R.LeftComm laws f →
      otensor laws f (ocut R e.1 g) = otensor laws (ocut R e.1 f) g := fun f g hf =>
    (otensor_ocut_right laws e.2.1.1 (passes_trivial _) f g hf).trans (otensor_ocut_left laws e.2.1.1 f g).symm
  have hX : ocut R e.1 (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y) =
      otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y :=
    (otensor_ocut_left laws e.2.1.1 _ y).symm.trans (congrArg (fun F => otensor laws F y) huL.2)
  have h1 : otensor laws (W.unitWord (Lw.map ty)) y = otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y :=
    (congrArg (otensor laws (W.unitWord (Lw.map ty))) hy.2.symm).trans
      (hmove (W.unitWord (Lw.map ty)) y (obimod_unitWord hW _).2.1)
  have hLC : R.LeftComm laws (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y) :=
    (obimod_otensor huL.1.1 hy.1.1).2.1
  have hsh : otensor laws (otensor laws (W.unitWord (Lw.map ty)) y) (W.unitWord (Rw.map ty)) =
      otensor laws (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y) (ocut R e.1 (W.unitWord (Rw.map ty))) :=
    (congrArg (fun F => otensor laws F (W.unitWord (Rw.map ty))) (h1.trans hX.symm)).trans
      (hmove (otensor laws (ocut R e.1 (W.unitWord (Lw.map ty))) y) (W.unitWord (Rw.map ty)) hLC).symm
  apply eq_of_heq
  refine (heq_placeMidP Lw M Rw y).trans ((heq_ocast _ _ _).trans ?_)
  rw [hsh]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-- **The middle trace closes with the adjoint of the unit in the gap.** -/
theorem midTrace_eq_gapInsW (Lw M Rw : List W.T) (y : R.OMap [] (W.wword M))
    (x : R.OMap [] (W.wword (Lw ++ M ++ Rw))) :
    W.midTrace Lw M Rw y x = ocomp laws (oadj laws (W.gapInsW Lw M Rw)) (W.stateMul _ (W.placeMid Lw M Rw y) x) := by
  have hu := obimod_unitWord hW M
  unfold midTrace
  congr 1
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans (HEq.trans (heq_of_eq ?_)
    (heq_oadj (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _)).symm)
  rw [oadj_otensor laws _ _ (obimod_otensor (obimod_oid laws _) hu).2.2 (obimod_oid laws _).2.1,
    oadj_otensor laws _ _ (obimod_oid laws _).2.2 hu.2.1, oadj_oid, oadj_oid]

/-- **The unit in the gap, projected**: `P (1_L ⊗ u_M ⊗ 1_R) = P_L ⊗ u_M ⊗ P_R`. -/
theorem heq_projWord_gapInsW (Lw M Rw : List W.T) :
    HEq (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw))
      (otensor laws (otensor laws (W.projWord Lw) (W.unitWord M)) (W.projWord Rw)) := by
  have hu := obimod_unitWord hW M
  have hPu : ocomp laws (W.projWord M) (W.unitWord M) = W.unitWord M := by
    have e : ocomp laws (W.unitWord M) (W.projWord []) = W.unitWord M := ocomp_oid_right laws _
    exact (congrArg (ocomp laws (W.projWord M)) e).symm.trans (neutralMap_unitWord hW M).2.1
  have hP : HEq (W.projWord (Lw ++ M ++ Rw))
      (otensor laws (otensor laws (W.projWord Lw) (W.projWord M)) (W.projWord Rw)) :=
    (heq_projWord_append hW (Lw ++ M) Rw).trans
      (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (heq_projWord_append hW Lw M) HEq.rfl)
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) hP (heq_ocast _ _ _)).trans
    (heq_of_eq ?_)
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) hu) (obimod_projWord hW Rw),
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_projWord hW M), ocomp_oid_right,
    ocomp_oid_right, hPu]

/-- **The unit in the gap after the projection of the outer words**: `(1_L ⊗ u_M ⊗ 1_R) P = P_L ⊗ u_M ⊗ P_R`. -/
theorem heq_gapInsW_projWord (Lw M Rw : List W.T) :
    HEq (ocomp laws (W.gapInsW Lw M Rw) (W.projWord (Lw ++ Rw)))
      (otensor laws (otensor laws (W.projWord Lw) (W.unitWord M)) (W.projWord Rw)) := by
  have hu := obimod_unitWord hW M
  have hP : HEq (W.projWord (Lw ++ Rw))
      (otensor laws (otensor laws (W.projWord Lw) (oid laws [])) (W.projWord Rw)) := by
    refine (heq_projWord_append hW Lw Rw).trans
      (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl ?_ HEq.rfl)
    rw [otensor_oid_nil laws _ (obimod_projWord hW Lw).1]
    exact (heq_ocast _ _ _).symm
  refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _) hP).trans
    (heq_of_eq ?_)
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_projWord hW Lw) (obimod_oid laws _))
      (obimod_oid laws _), otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord hW Lw) hu, ocomp_oid_left laws _
      (obimod_projWord hW Lw).1, ocomp_oid_right, ocomp_oid_left laws _ (obimod_projWord hW Rw).1]

/-- **The unit in the gap closes a neutral state at an atom**: for a state `z` at `e`,
`(e P (1_L ⊗ u_M ⊗ 1_R))^† z = (1_L ⊗ u_M ⊗ 1_R)^† z`. -/
theorem oadj_cut_gapInsW_ocomp {e : W.Atom} (Lw M Rw : List W.T) {z : R.OMap [] (W.wword (Lw ++ M ++ Rw))}
    (hz : W.NeutralAt e (U := []) z) :
    ocomp laws (oadj laws (ocut R e.1 (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw)))) z =
      ocomp laws (oadj laws (W.gapInsW Lw M Rw)) z := by
  have hI : R.OBimod laws (W.gapInsW Lw M Rw) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW M)) (obimod_oid laws _))
  have hPI := obimod_ocomp (obimod_projWord hW (Lw ++ M ++ Rw)) hI
  have hIa := obimod_oadj laws hI
  have hPz : ocomp laws (W.projWord (Lw ++ M ++ Rw)) z = z := by
    have e : ocomp laws z (W.projWord []) = z := ocomp_oid_right laws _
    exact (congrArg (ocomp laws (W.projWord (Lw ++ M ++ Rw))) e).symm.trans hz.1.2.1
  calc ocomp laws (oadj laws (ocut R e.1 (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw)))) z
      = ocomp laws (ocut R e.1 (ocomp laws (oadj laws (W.gapInsW Lw M Rw)) (W.projWord (Lw ++ M ++ Rw)))) z := by
        rw [oadj_ocut laws e.2.1.1 _ hPI.2.1, e.2.2.1, oadj_ocomp, oadj_projWord hW]
    _ = ocut R e.1 (ocomp laws (oadj laws (W.gapInsW Lw M Rw)) z) := by
        rw [← ocut_ocomp, ← ocomp_assoc, hPz]
    _ = ocomp laws (oadj laws (W.gapInsW Lw M Rw)) z :=
        (ocomp_ocut_right laws e.2.1.1 _ z hIa.1 hIa.2.1).symm.trans
          (congrArg (ocomp laws (oadj laws (W.gapInsW Lw M Rw))) hz.2)

omit hW in
/-- A neutral map at an atom stays neutral at the atom along equalities of its words. -/
theorem neutralAt_of_heq' {e' : W.Atom} {U₁ U₁' U₂ U₂' : List W.T} (h1 : U₁ = U₂) (h2 : U₁' = U₂')
    {f : R.OMap (W.wword U₁) (W.wword U₁')} {g : R.OMap (W.wword U₂) (W.wword U₂')} (hfg : HEq f g)
    (hf : W.NeutralAt e' f) : W.NeutralAt e' g := by
  subst h1 h2
  cases eq_of_heq hfg
  exact hf

/-- **The unit in the gap after a neutral state at an atom**: for a state `y'` at `e`,
`e P (1_L ⊗ u_M ⊗ 1_R) y' = (1_L ⊗ u_M ⊗ 1_R) y'`. -/
theorem cut_gapInsW_ocomp {e : W.Atom} (Lw M Rw : List W.T) {y' : R.OMap [] (W.wword (Lw ++ Rw))}
    (hy' : W.NeutralAt e (U := []) y') :
    ocomp laws (ocut R e.1 (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw))) y' =
      ocomp laws (W.gapInsW Lw M Rw) y' := by
  have hI : R.OBimod laws (W.gapInsW Lw M Rw) :=
    obimod_ocast _ _ (obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW M)) (obimod_oid laws _))
  have hPI := obimod_ocomp (obimod_projWord hW (Lw ++ M ++ Rw)) hI
  have hPy : ocomp laws (W.projWord (Lw ++ Rw)) y' = y' := by
    have e0 : ocomp laws y' (W.projWord []) = y' := ocomp_oid_right laws _
    exact (congrArg (ocomp laws (W.projWord (Lw ++ Rw))) e0).symm.trans hy'.1.2.1
  have hcomm : ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw) =
      ocomp laws (W.gapInsW Lw M Rw) (W.projWord (Lw ++ Rw)) :=
    eq_of_heq ((heq_projWord_gapInsW hW Lw M Rw).trans (heq_gapInsW_projWord hW Lw M Rw).symm)
  calc ocomp laws (ocut R e.1 (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw))) y'
      = ocut R e.1 (ocomp laws (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw)) y') :=
        (ocut_ocomp laws _ _ _).symm
    _ = ocomp laws (ocomp laws (W.projWord (Lw ++ M ++ Rw)) (W.gapInsW Lw M Rw)) y' :=
        (ocomp_ocut_right laws e.2.1.1 _ _ hPI.1 hPI.2.1).symm.trans (congrArg _ hy'.2)
    _ = ocomp laws (W.gapInsW Lw M Rw) y' := by
        rw [hcomm, ← ocomp_assoc, hPy]

/-- **The unit in the gap at an atom**, as a map between the neutral words of words of pieces, is neutral at the
atom. -/
theorem neutralAt_gapUnitP {p : ℕ} (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) (e : W.Atom)
    (Lw M Rw : List (Fin p)) :
    W.NeutralAt e (U := (Lw ++ Rw).map ty) (U' := (Lw ++ M ++ Rw).map ty)
      (ocast R (congrArg (fun U => W.wword (U.map ty)) (congrArg (· ++ Rw) (List.append_nil Lw))) rfl
        ((Diag.gapUnit (G := readingGens ty sp par) Lw M Rw).phys e.1)) :=
  neutralAt_of_heq' (by simp) rfl (heq_ocast _ _ _).symm (neutralAt_phys hW _)

/-- The adjoint of the unit in the gap at an atom is neutral at the atom. -/
theorem neutralAt_oadj_gapUnitP {p : ℕ} (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2)
    (e : W.Atom) (Lw M Rw : List (Fin p)) :
    W.NeutralAt e (oadj laws (ocast R (congrArg (fun U => W.wword (U.map ty))
      (congrArg (· ++ Rw) (List.append_nil Lw))) rfl
      ((Diag.gapUnit (G := readingGens ty sp par) Lw M Rw).phys e.1))) := by
  have hG := neutralAt_gapUnitP hW ty sp par e Lw M Rw
  exact ⟨neutralMap_oadj hW hG.1, ((congrArg (oadj laws) hG.2.symm).trans ((oadj_ocut laws e.2.1.1 _ hG.1.1.2.1).trans
    (congrArg (fun z => ocut R z (oadj laws _)) e.2.2.1))).symm⟩

/-- **The product of a placed state with a state at an atom** is a state at the atom. -/
theorem neutralAt_stateMul_placeMidP {p : ℕ} (ty : Fin p → W.T) {e : W.Atom} (Lw M Rw : List (Fin p))
    {y : R.OMap [] (W.wword (M.map ty))} {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))}
    (hy : W.NeutralAt e (U := []) y) (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) := by
  have huL := neutralAt_cutUnit hW e (Lw.map ty)
  have huR := neutralAt_cutUnit hW e (Rw.map ty)
  have hT₁ := neutralAt_otensor_states hW ty Lw M huL hy
  have hpy : W.NeutralAt e (U := []) (W.placeMidP ty Lw M Rw y) := by
    rw [placeMidP_eq_cut hW ty Lw M Rw hy]
    exact neutralAt_otensor_states hW ty (Lw ++ M) Rw hT₁ huR
  exact neutralAt_stateMul hW (Lw ++ M ++ Rw) hpy hx

/-- The unit in the gap at an atom, at the words of whole types: the cut projection after the unit in the gap. -/
theorem heq_gapUnitP {p : ℕ} (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) (e : W.Atom)
    (Lw M Rw : List (Fin p)) :
    HEq (ocast R (congrArg (fun U => W.wword (U.map ty)) (congrArg (· ++ Rw) (List.append_nil Lw))) rfl
        ((Diag.gapUnit (G := readingGens ty sp par) Lw M Rw).phys e.1))
      (ocut R e.1 (ocomp laws (W.projWord (Lw.map ty ++ M.map ty ++ Rw.map ty))
        (W.gapInsW (Lw.map ty) (M.map ty) (Rw.map ty)))) :=
  (heq_ocast _ _ _).trans ((heq_of_eq (phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1 _)).trans
    (heq_ocut e.1 (by simp [wword]) (by simp [wword])
      ((heq_phys_gapUnit (G := readingGens ty sp par) Lw M Rw).trans (heq_projWord_gapInsW hW _ _ _).symm)))

/-- **The middle trace at an atom is the adjoint unit in the gap after the product with the placed state.** -/
theorem midTraceP_eq_gap {p : ℕ} (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) {e : W.Atom}
    (Lw M Rw : List (Fin p)) {y : R.OMap [] (W.wword (M.map ty))} {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))}
    (hy : W.NeutralAt e (U := []) y) (hx : W.NeutralAt e (U := []) x) :
    W.midTraceP ty Lw M Rw y x = ocomp laws (oadj laws (ocast R (congrArg (fun U => W.wword (U.map ty))
      (congrArg (· ++ Rw) (List.append_nil Lw))) rfl ((Diag.gapUnit (G := readingGens ty sp par) Lw M Rw).phys e.1)))
      (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) := by
  have hz := neutralAt_stateMul_placeMidP hW ty Lw M Rw hy hx
  have hsm : ∀ {U U' : List W.T} (_h : U = U') {a b : R.OMap [] (W.wword U)} {a' b' : R.OMap [] (W.wword U')},
      HEq a a' → HEq b b' → HEq (W.stateMul U a b) (W.stateMul U' a' b') := by
    intro U U' h a b a' b' ha hb
    subst h
    cases eq_of_heq ha
    cases eq_of_heq hb
    rfl
  obtain ⟨x', hx'⟩ : ∃ x' : R.OMap [] (W.wword (Lw.map ty ++ M.map ty ++ Rw.map ty)), HEq x x' :=
    ⟨ocast R rfl (by simp [wword]) x, (heq_ocast _ _ _).symm⟩
  have hzw : HEq (W.stateMul _ (W.placeMidP ty Lw M Rw y) x)
      (W.stateMul _ (W.placeMid (Lw.map ty) (M.map ty) (Rw.map ty) y) x') :=
    hsm (by simp) (heq_placeMidP Lw M Rw y) hx'
  have hzw' := neutralAt_of_heq' rfl (by simp) hzw hz
  apply eq_of_heq
  refine (heq_midTraceP Lw M Rw y hx').trans ?_
  rw [midTrace_eq_gapInsW hW, ← oadj_cut_gapInsW_ocomp hW _ _ _ hzw']
  exact (heq_ocomp rfl (by simp [wword]) (by simp [wword])
    (heq_oadj (by simp [wword]) (by simp [wword]) (heq_gapUnitP hW ty sp par e Lw M Rw)) hzw).symm

/-- **The middle trace of a state against a placed state at an atom** is a state at the atom. -/
theorem neutralAt_midTraceP {p : ℕ} (ty : Fin p → W.T) {e : W.Atom} (Lw M Rw : List (Fin p))
    {y : R.OMap [] (W.wword (M.map ty))} {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))}
    (hy : W.NeutralAt e (U := []) y) (hx : W.NeutralAt e (U := []) x) :
    W.NeutralAt e (U := []) (W.midTraceP ty Lw M Rw y x) := by
  rw [midTraceP_eq_gap hW ty (fun _ => 0) (fun _ _ => 0) Lw M Rw hy hx]
  have hz := neutralAt_stateMul_placeMidP hW ty Lw M Rw hy hx
  have hGa := neutralAt_oadj_gapUnitP hW ty (fun _ => 0) (fun _ _ => 0) e Lw M Rw
  exact ⟨neutralMap_ocomp hW hz.1 hGa.1, (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g _) hGa.2)⟩

/-- **The exterior state with the unit on the middle word at an atom** is the unit in the gap after the state. -/
theorem placeExtP_eq_gap {p : ℕ} (ty : Fin p → W.T) (sp : Fin p → ℕ) (par : Fin p → ℕ → ZMod 2) {e : W.Atom}
    (Lw M Rw : List (Fin p)) {y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))} (hy' : W.NeutralAt e (U := []) y') :
    W.placeExtP ty Lw M Rw y' = ocomp laws (ocast R (congrArg (fun U => W.wword (U.map ty))
      (congrArg (· ++ Rw) (List.append_nil Lw))) rfl ((Diag.gapUnit (G := readingGens ty sp par) Lw M Rw).phys e.1))
      y' := by
  obtain ⟨y'', hy''⟩ : ∃ y'' : R.OMap [] (W.wword (Lw.map ty ++ Rw.map ty)), HEq y' y'' :=
    ⟨ocast R rfl (by simp [wword]) y', (heq_ocast _ _ _).symm⟩
  have hyw := neutralAt_of_heq' rfl (by simp) hy'' hy'
  apply eq_of_heq
  refine (heq_placeExtP Lw M Rw hy'').trans ?_
  rw [placeExt_eq_gapInsW, ← cut_gapInsW_ocomp hW _ (M.map ty) _ hyw]
  exact (heq_ocomp rfl (by simp [wword]) (by simp [wword]) (heq_gapUnitP hW ty sp par e Lw M Rw) hy'').symm

/-- **The exterior state with the unit on the middle word at an atom** is a state at the atom. -/
theorem neutralAt_placeExtP {p : ℕ} (ty : Fin p → W.T) {e : W.Atom} (Lw M Rw : List (Fin p))
    {y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))} (hy' : W.NeutralAt e (U := []) y') :
    W.NeutralAt e (U := []) (W.placeExtP ty Lw M Rw y') := by
  rw [placeExtP_eq_gap hW ty (fun _ => 0) (fun _ _ => 0) Lw M Rw hy']
  have hG := neutralAt_gapUnitP hW ty (fun _ => 0) (fun _ _ => 0) e Lw M Rw
  exact ⟨neutralMap_ocomp hW hy'.1 hG.1, (ocut_ocomp laws _ _ _).trans (congrArg (fun g => ocomp laws g _) hG.2)⟩

variable {V : VerShared R laws} {ty : Fin V.pieces → W.T} {e : W.Atom}
  {ρ : W.AtomReading ty V.spin V.parity e}

/-- **The unit word cut by an atom reads as the diagonal indicator.** -/
theorem AtomReading.omega_unitWord (hρ : ρ.Laws) (U : List (Fin V.pieces)) :
    ρ.omega [] U (cplx (ocut R e.1 (W.unitWord (U.map ty)))) = V.stateDiag U := by
  have h : ocut R e.1 (W.unitWord (U.map ty)) = (Diag.unitWord (G := readingGens ty V.spin V.parity) U).phys e.1 :=
    ocut_unitWord_eq_phys hW readingGens_laws e U
  exact (congrArg (fun f => ρ.omega [] U (cplx f)) h).trans
    ((AtomReading.omega_phys hW hρ (Diag.unitWord U)).trans (Diag.omega_unitWord_stateDiag V ty U))

omit hW in
/-- **A state at an atom reads as an even operator** (for Lemma 15.23). -/
theorem AtomReading.op_even (hρ : ρ.Laws) (U : List (Fin V.pieces)) {x : R.OMap [] (W.wword (U.map ty))}
    (hx : W.NeutralAt e (U := []) x) :
    ∀ r c, ρ.op U x r c ≠ 0 → VerShared.idxParity r = VerShared.idxParity c := by
  intro r c h
  have hev : SiteEven (VerShared.opCoords U (ρ.op U x)) := by
    rw [VerShared.opCoords_eq_opCoordsOf, ρ.opCoords_op]
    exact siteEven_of_comm (hρ.omega_even (U := []) (V := U) x hx)
  exact V.heven_of_siteEven_opCoords U _ hev r c h

/-- **A state placed between the units reads as the operator `1 ⊗ Y ⊗ 1`** (for Lemma 15.23). -/
theorem AtomReading.op_placeMidP (hρ : ρ.Laws) (Lw M Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (M.map ty))}
    (hy : W.NeutralAt e (U := []) y) :
    ρ.op (Lw ++ M ++ Rw) (W.placeMidP ty Lw M Rw y) = VerificationData.midOp Lw Rw M (ρ.op M y) := by
  have huL := neutralAt_cutUnit hW e (Lw.map ty)
  have huR := neutralAt_cutUnit hW e (Rw.map ty)
  have hT₁ := neutralAt_otensor_states hW ty Lw M huL hy
  have h3 := hρ.omega_tensor (U := []) (V := Lw) (U' := []) (V' := M) _ _ huL hy
  have hω : ρ.omega [] (Lw ++ M ++ Rw) (cplx (W.placeMidP ty Lw M Rw y)) =
      siteKron (siteKron (V.stateDiag Lw) (ρ.omega [] M (cplx y))) (V.stateDiag Rw) :=
    (congrArg (fun f => ρ.omega [] (Lw ++ M ++ Rw) (cplx f)) (placeMidP_eq_cut hW ty Lw M Rw hy)).trans
      ((hρ.omega_tensor (U := [] ++ []) (V := Lw ++ M) (U' := []) (V' := Rw) _ _ hT₁ huR).trans
        (congrArg₂ siteKron (h3.trans (congrArg₂ siteKron (AtomReading.omega_unitWord hW hρ Lw) rfl))
          (AtomReading.omega_unitWord hW hρ Rw)))
  show opOf (Lw ++ M ++ Rw) (ρ.omega [] (Lw ++ M ++ Rw) (cplx (W.placeMidP ty Lw M Rw y))) = _
  rw [hω, ← ρ.opCoords_op M y, ← VerShared.opCoords_eq_opCoordsOf,
    V.siteKron_stateDiag_opCoords Lw M Rw _ (AtomReading.op_even hρ M hy), VerShared.opCoords_eq_opCoordsOf,
    opOf_opCoordsOf]

omit hW in
/-- **The reading of a map with its source rewritten** along an equality of words of pieces. -/
theorem AtomReading.omega_ocast_source {U U' Y : List (Fin V.pieces)} (h : U = U')
    (f : R.OMap (W.wword (U.map ty)) (W.wword (Y.map ty))) :
    ρ.omega U' Y (cplx (ocast R (congrArg (fun U => W.wword (U.map ty)) h) rfl f)) =
      (ρ.omega U Y (cplx f)).submatrix id
        (fun c => cast (congrArg (WordSiteIdx (pieceSites V.spin V.parity)) h.symm) c) := by
  subst h
  rfl

/-- **The unit in the gap at an atom reads as the unit in the gap in site coordinates.** -/
theorem AtomReading.omega_gapUnit (hρ : ρ.Laws) (Lw M Rw : List (Fin V.pieces)) :
    ρ.omega (Lw ++ Rw) (Lw ++ M ++ Rw) (cplx (ocast R (congrArg (fun U => W.wword (U.map ty))
      (congrArg (· ++ Rw) (List.append_nil Lw))) rfl
      ((Diag.gapUnit (G := readingGens ty V.spin V.parity) Lw M Rw).phys e.1))) = V.gapUnitSite Lw M Rw := by
  refine (AtomReading.omega_ocast_source (ρ := ρ) (congrArg (· ++ Rw) (List.append_nil Lw)) _).trans ?_
  refine (congrArg (fun A => Matrix.submatrix A id _) (AtomReading.omega_phys hW hρ _)).trans ?_
  show (siteKron (siteKron (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) Lw Lw)
      (Diag.unitWord (G := readingGens ty V.spin V.parity) M).omega)
      (1 : SiteMatrix ℂ (pieceSites V.spin V.parity) Rw Rw)).submatrix id _ = _
  rw [Diag.omega_unitWord_stateDiag V ty M]
  ext y x
  obtain ⟨⟨ylm, yr⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) (Lw ++ M) Rw).symm.surjective y
  obtain ⟨⟨yl, ym⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) Lw M).symm.surjective ylm
  obtain ⟨⟨xl, xr⟩, rfl⟩ := (siteAppendEquiv (pieceSites V.spin V.parity) Lw Rw).symm.surjective x
  rw [V.gapUnitSite_apply Lw M Rw]
  simp only [Matrix.submatrix_apply, id, siteKron, Matrix.kroneckerMap_apply, Equiv.apply_symm_apply]
  erw [siteAppendEquiv_cast_left (S := pieceSites V.spin V.parity) Rw (List.append_nil Lw).symm _ _,
    Equiv.apply_symm_apply]
  erw [siteAppendEquiv_nil_cast (S := pieceSites V.spin V.parity) Lw xl]
  simp only [VerShared.stateDiag, Matrix.of_apply, Matrix.one_apply]
  by_cases h1 : yl = xl <;> by_cases h2 : yr = xr <;>
    by_cases h3 : spinorDensity.rowOf ym = spinorDensity.colOf ym <;> simp [h1, h2, h3]

/-- **The middle trace reads as the graded middle partial trace** (for Lemma 15.23): at an atom, the
operator of the middle
trace of a state against a placed state is the graded middle partial trace of the product of `1 ⊗ Y ⊗ 1` with the
operator of the state. -/
theorem AtomReading.op_midTraceP (hρ : ρ.Laws) (Lw M Rw : List (Fin V.pieces)) {y : R.OMap [] (W.wword (M.map ty))}
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))} (hy : W.NeutralAt e (U := []) y)
    (hx : W.NeutralAt e (U := []) x) :
    ρ.op (Lw ++ Rw) (W.midTraceP ty Lw M Rw y x) =
      V.mptr Lw M Rw (VerificationData.midOp Lw Rw M (ρ.op M y) * ρ.op (Lw ++ M ++ Rw) x) := by
  have hz := neutralAt_stateMul_placeMidP hW ty Lw M Rw hy hx
  have hG := neutralAt_gapUnitP hW ty V.spin V.parity e Lw M Rw
  have hGa := neutralAt_oadj_gapUnitP hW ty V.spin V.parity e Lw M Rw
  have hpy : W.NeutralAt e (U := []) (W.placeMidP ty Lw M Rw y) := by
    rw [placeMidP_eq_cut hW ty Lw M Rw hy]
    exact neutralAt_otensor_states hW ty (Lw ++ M) Rw
      (neutralAt_otensor_states hW ty Lw M (neutralAt_cutUnit hW e (Lw.map ty)) hy)
      (neutralAt_cutUnit hW e (Rw.map ty))
  have hω : ρ.omega [] (Lw ++ Rw) (cplx (W.midTraceP ty Lw M Rw y x)) = VerShared.opCoords (Lw ++ Rw)
      (V.mptr Lw M Rw (VerificationData.midOp Lw Rw M (ρ.op M y) * ρ.op (Lw ++ M ++ Rw) x)) := by
    refine (congrArg (fun f => ρ.omega [] (Lw ++ Rw) (cplx f))
      (midTraceP_eq_gap hW ty V.spin V.parity Lw M Rw hy hx)).trans ?_
    refine (hρ.omega_comp (U := []) (V := Lw ++ M ++ Rw) (X := Lw ++ Rw) _ _ hz hGa).trans ?_
    refine (congrArg₂ (· * ·) ((hρ.omega_adj (U := Lw ++ Rw) (V := Lw ++ M ++ Rw) _ hG).trans
      (congrArg (siteAdj (starRingEnd ℂ)) (AtomReading.omega_gapUnit hW hρ Lw M Rw)))
      (ρ.opCoords_op (Lw ++ M ++ Rw) (W.stateMul _ (W.placeMidP ty Lw M Rw y) x)).symm).trans ?_
    rw [AtomReading.op_stateMul hW hρ _ hpy hx, AtomReading.op_placeMidP hW hρ Lw M Rw hy]
    exact V.siteAdj_gapUnitSite_mul Lw M Rw _
  show opOf (Lw ++ Rw) (ρ.omega [] (Lw ++ Rw) (cplx (W.midTraceP ty Lw M Rw y x))) = _
  rw [hω, VerShared.opCoords_eq_opCoordsOf, opOf_opCoordsOf]

/-- **The exterior state with the unit on the middle word reads as its operator with the identity in the gap**
(for Lemma 15.23). -/
theorem AtomReading.op_placeExtP (hρ : ρ.Laws) (Lw M Rw : List (Fin V.pieces))
    {y' : R.OMap [] (W.wword ((Lw ++ Rw).map ty))} (hy' : W.NeutralAt e (U := []) y') :
    ρ.op (Lw ++ M ++ Rw) (W.placeExtP ty Lw M Rw y') = VerificationData.gapOp Lw Rw M (ρ.op (Lw ++ Rw) y') 1 := by
  have hG := neutralAt_gapUnitP hW ty V.spin V.parity e Lw M Rw
  have hω : ρ.omega [] (Lw ++ M ++ Rw) (cplx (W.placeExtP ty Lw M Rw y')) = VerShared.opCoords (Lw ++ M ++ Rw)
      (VerificationData.gapOp Lw Rw M (ρ.op (Lw ++ Rw) y') 1) := by
    refine (congrArg (fun f => ρ.omega [] (Lw ++ M ++ Rw) (cplx f))
      (placeExtP_eq_gap hW ty V.spin V.parity Lw M Rw hy')).trans ?_
    refine (hρ.omega_comp (U := []) (V := Lw ++ Rw) (X := Lw ++ M ++ Rw) _ _ hy' hG).trans ?_
    refine (congrArg₂ (· * ·) (AtomReading.omega_gapUnit hW hρ Lw M Rw) (ρ.opCoords_op (Lw ++ Rw) y').symm).trans ?_
    exact V.gapUnitSite_mul Lw M Rw _
  show opOf (Lw ++ M ++ Rw) (ρ.omega [] (Lw ++ M ++ Rw) (cplx (W.placeExtP ty Lw M Rw y'))) = _
  rw [hω, VerShared.opCoords_eq_opCoordsOf, opOf_opCoordsOf]

/-- **A state at an atom whose counit is the atom reads as an operator of trace one** (for Lemma 15.23). -/
theorem AtomReading.trace_op_of_counit (hρ : ρ.Laws) (M : List (Fin V.pieces)) {y : R.OMap [] (W.wword (M.map ty))}
    (hy : W.NeutralAt e (U := []) y)
    (hyt : ocomp laws (oadj laws (W.unitWord (M.map ty))) y = ocut R e.1 (oid laws [])) :
    Matrix.trace (ρ.op M y) = 1 := by
  have huM := neutralAt_cutUnit hW e (M.map ty)
  have hadj : oadj laws (ocut R e.1 (W.unitWord (M.map ty))) = ocut R e.1 (oadj laws (W.unitWord (M.map ty))) :=
    (oadj_ocut laws e.2.1.1 _ (obimod_unitWord hW _).2.1).trans
      (congrArg (fun z => ocut R z (oadj laws (W.unitWord (M.map ty)))) e.2.2.1)
  have hua : W.NeutralAt e (U := M.map ty) (U' := []) (oadj laws (ocut R e.1 (W.unitWord (M.map ty)))) :=
    ⟨neutralMap_oadj hW huM.1, ((congrArg (oadj laws) huM.2.symm).trans ((oadj_ocut laws e.2.1.1 _ huM.1.1.2.1).trans
      (congrArg (fun z => ocut R z (oadj laws _)) e.2.2.1))).symm⟩
  have hc : ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map ty)))) y = ocut R e.1 (oid laws []) :=
    (congrArg (fun g => ocomp laws g y) hadj).trans ((ocut_ocomp laws _ _ _).symm.trans
      ((congrArg (ocut R e.1) hyt).trans ((ocut_ocut laws e.1 e.1 _).trans
        (congrArg (fun z => ocut R z (oid laws [])) e.2.2.2.1))))
  have hω : ρ.omega [] [] (cplx (ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map ty)))) y)) =
      siteAdj (starRingEnd ℂ) (V.stateDiag M) * VerShared.opCoords M (ρ.op M y) := by
    refine (hρ.omega_comp (U := []) (V := M) (X := []) _ _ hy hua).trans ?_
    refine congrArg₂ (· * ·) ?_ (ρ.opCoords_op M y).symm
    exact (hρ.omega_adj (U := []) (V := M) _ huM).trans
      (congrArg (siteAdj (starRingEnd ℂ)) (AtomReading.omega_unitWord hW hρ M))
  have hid : ρ.omega [] [] (cplx (ocut R e.1 (W.projWord (([] : List (Fin V.pieces)).map ty)))) = 1 :=
    hρ.omega_id []
  have hP : W.projWord (([] : List (Fin V.pieces)).map ty) = oid laws [] := rfl
  have hc' : ocomp laws (oadj laws (ocut R e.1 (W.unitWord (M.map ty)))) y =
      ocut R e.1 (W.projWord (([] : List (Fin V.pieces)).map ty)) := hc.trans (congrArg (ocut R e.1) hP.symm)
  have h1 : siteAdj (starRingEnd ℂ) (V.stateDiag M) * VerShared.opCoords M (ρ.op M y) = 1 :=
    hω.symm.trans ((congrArg (fun f => ρ.omega [] [] (cplx f)) hc').trans hid)
  have h2 : (siteAdj (starRingEnd ℂ) (V.stateDiag M) * VerShared.opCoords M (ρ.op M y)) () () = 1 := by
    rw [h1]
    rfl
  exact (V.siteAdj_stateDiag_mul_apply M (ρ.op M y) () ()).symm.trans h2

/-- **A placed idempotent state of counit one compresses a state at an atom** (for Lemma 15.23): for a state `y` at `e`
with `y y = y` and counit `e`, and a state `x` at `e`, `(y' x) y' = ε(tr_M(y' x)) y'`, with `y'` the placed `y` and `ε`
the exterior state with the unit on the middle word. The operator of `y` is an even idempotent of trace one, of rank
one (Section 15), and a state compressed by a rank-one projection of a subsystem is a product across it. -/
theorem AtomReading.compress_placeMidP (hρ : ρ.Laws) (Lw M Rw : List (Fin V.pieces))
    {y : R.OMap [] (W.wword (M.map ty))} (hy : W.NeutralAt e (U := []) y) (hyy : W.stateMul _ y y = y)
    (hyt : ocomp laws (oadj laws (W.unitWord (M.map ty))) y = ocut R e.1 (oid laws []))
    {x : R.OMap [] (W.wword ((Lw ++ M ++ Rw).map ty))} (hx : W.NeutralAt e (U := []) x) :
    W.stateMul _ (W.stateMul _ (W.placeMidP ty Lw M Rw y) x) (W.placeMidP ty Lw M Rw y) =
      W.stateMul _ (W.placeExtP ty Lw M Rw (W.midTraceP ty Lw M Rw y x)) (W.placeMidP ty Lw M Rw y) := by
  have hpy : W.NeutralAt e (U := []) (W.placeMidP ty Lw M Rw y) := by
    rw [placeMidP_eq_cut hW ty Lw M Rw hy]
    exact neutralAt_otensor_states hW ty (Lw ++ M) Rw
      (neutralAt_otensor_states hW ty Lw M (neutralAt_cutUnit hW e (Lw.map ty)) hy)
      (neutralAt_cutUnit hW e (Rw.map ty))
  have hz := neutralAt_stateMul_placeMidP hW ty Lw M Rw hy hx
  have ht := neutralAt_midTraceP hW ty Lw M Rw hy hx
  have hE := neutralAt_placeExtP hW ty Lw M Rw ht
  have hYY : ρ.op M y * ρ.op M y = ρ.op M y :=
    (AtomReading.op_stateMul hW hρ M hy hy).symm.trans (congrArg (ρ.op M) hyy)
  have hYe := AtomReading.op_even hρ M hy
  obtain ⟨β, δ, hβδ⟩ :=
    VerShared.exists_vecMulVec_of_idem _ hYY (AtomReading.trace_op_of_counit hW hρ M hy hyt)
  refine AtomReading.op_injective hρ (Lw ++ M ++ Rw) (neutralAt_stateMul hW (Lw ++ M ++ Rw) hz hpy)
    (neutralAt_stateMul hW (Lw ++ M ++ Rw) hE hpy) ?_
  rw [AtomReading.op_stateMul hW hρ (Lw ++ M ++ Rw) hz hpy, AtomReading.op_stateMul hW hρ (Lw ++ M ++ Rw) hpy hx,
    AtomReading.op_stateMul hW hρ (Lw ++ M ++ Rw) hE hpy, AtomReading.op_placeExtP hW hρ Lw M Rw ht,
    AtomReading.op_midTraceP hW hρ Lw M Rw hy hx, AtomReading.op_placeMidP hW hρ Lw M Rw hy,
    VerificationData.gapOp_one_mul_midOp Lw Rw M _ _ hYe, Matrix.mul_assoc, hβδ]
  exact V.midOp_mul_mul_midOp_of_rankOne Lw M Rw _ β δ fun r c h => hYe r c (by rwa [hβδ])

end States

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
