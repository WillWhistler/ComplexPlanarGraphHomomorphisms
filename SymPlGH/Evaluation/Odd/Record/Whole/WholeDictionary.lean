module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsFinite
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeStructural
public import SymPlGH.Evaluation.Odd.Record.PathAction
public import SymPlGH.Evaluation.Odd.Record.ScalarInput
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeSyntax
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeGenData

@[expose] public section

attribute [local simp] Function.swap

/-!
# Rank-one projections, and the normalized actual states of whole words

Theorem 15.20 (each block density is an actual neutral state up to a scalar, on one of finitely
many rays), Theorem 15.22 (the block spinors), Lemma 15.24 (finite tables of
algebraic constants), Lemma 17.24 (finitely many rays at a fixed boundary).

An idempotent complex matrix of unit trace and unit Hilbert–Schmidt norm is self-adjoint (`conjTranspose_eq_of_idem`),
so it is the projection on its column at the first index with a nonzero diagonal entry, divided by the square root of
that entry (`projCol`, `eq_vecMulVec_projCol`), a unit vector; when the matrix keeps a parity, the column is homogeneous
(`projCol_homogeneous`).

The members of whole lifts are finitely many (`finite_atom`). The readers of a word of pieces, the nested cups and the
chart of a path are physical with their adjoints (`opinAdj_readerWord`, `opinAdj_cupWord`, `opinAdj_pathChart`), so the
bend of a physical endomorphism of a path is physical (`opinHolds_bend`). The actual neutral states of a whole word at a
member with unit trace are finitely many (`normTrace_finite`): they lie on finitely many rays, and a ray carries at most
one of them.

The span of the readings of the diagrams of generators is spanned by finitely many linearly independent readings
(`actGens`, `actGens_subset`, `span_actGens`, `linearIndependent_actGens`). Finitely many states on words of pieces give
generators read by the densities of their coefficients (`genDataOf`), and at one member, for states tagged by members,
generators extended by zero to the other members (`genDataAtOf`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Rank-one projections -/

section RankOne

variable {ι : Type} [Fintype ι]

/-- A complex matrix with `tr (A^† A) = 0` is zero. -/
theorem eq_zero_of_trace_conjTranspose_mul_self {m : Type} [Fintype m] {A : Matrix m ι ℂ}
    (h : (Aᴴ * A).trace = 0) : A = 0 := by
  have hsum : ∑ i, ∑ j, Complex.normSq (A j i) = 0 := by
    have h' := congrArg Complex.re h
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.zero_re] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_) h'
    rw [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  ext j i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Complex.normSq_nonneg (A j i)).mp hsum i (Finset.mem_univ _)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (A j i)).mp hi j (Finset.mem_univ _)
  exact Complex.normSq_eq_zero.mp hj

/-- **An idempotent of unit trace and unit norm is self-adjoint**: `‖P - P^†‖² = 2 ‖P‖² - tr P - conj (tr P) = 0`. -/
theorem conjTranspose_eq_of_idem {P : Matrix ι ι ℂ} (hPP : P * P = P) (htr : P.trace = 1)
    (hhs : (Pᴴ * P).trace = 1) : Pᴴ = P := by
  have e : (P - Pᴴ)ᴴ * (P - Pᴴ) = Pᴴ * P - Pᴴ * Pᴴ - (P * P - P * Pᴴ) := by
    rw [conjTranspose_sub, conjTranspose_conjTranspose, sub_mul, mul_sub, mul_sub]
  have h2 : (Pᴴ * Pᴴ).trace = 1 := by
    rw [← conjTranspose_mul, hPP, trace_conjTranspose, htr, star_one]
  have h3 : (P * Pᴴ).trace = 1 := by rw [trace_mul_comm, hhs]
  have key : ((P - Pᴴ)ᴴ * (P - Pᴴ)).trace = 0 := by
    rw [e, trace_sub, trace_sub, trace_sub, hhs, h2, hPP, htr, h3]
    ring
  exact (sub_eq_zero.mp (eq_zero_of_trace_conjTranspose_mul_self key)).symm

open Classical in
/-- The indices with a nonzero diagonal entry, numbered by `Fintype.equivFin`. -/
def diagSupportFin (P : Matrix ι ι ℂ) : Finset (Fin (Fintype.card ι)) :=
  Finset.univ.filter fun i => P ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm i) ≠ 0

/-- An index is in the diagonal support exactly when the diagonal entry there is nonzero. -/
theorem mem_diagSupportFin {P : Matrix ι ι ℂ} {i : Fin (Fintype.card ι)} :
    i ∈ diagSupportFin P ↔ P ((Fintype.equivFin ι).symm i) ((Fintype.equivFin ι).symm i) ≠ 0 := by
  classical
  unfold diagSupportFin
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- **The first index with a nonzero diagonal entry**, in the order of `Fintype.equivFin`. -/
def projColIdx (P : Matrix ι ι ℂ) (h : ∃ s, P s s ≠ 0) : ι :=
  (Fintype.equivFin ι).symm ((diagSupportFin P).min'
    ⟨Fintype.equivFin ι h.choose, mem_diagSupportFin.mpr (by simpa using h.choose_spec)⟩)

/-- The diagonal entry of the projection at its chosen column index is nonzero. -/
theorem projColIdx_ne (P : Matrix ι ι ℂ) (h : ∃ s, P s s ≠ 0) : P (projColIdx P h) (projColIdx P h) ≠ 0 :=
  mem_diagSupportFin.mp (Finset.min'_mem _ _)

open Classical in
/-- **The stored column of a square matrix** (Theorem 15.20: the block spinor of a rank-one density, its phase fixed):
the column at the first index with a nonzero diagonal entry, divided by the square root of the real part of that
entry; zero when the diagonal vanishes. -/
def projCol (P : Matrix ι ι ℂ) : ι → ℂ :=
  if h : ∃ s, P s s ≠ 0 then
    fun s => P s (projColIdx P h) / ((Real.sqrt (P (projColIdx P h) (projColIdx P h)).re : ℝ) : ℂ)
  else 0

/-- The chosen column of a projection with a nonzero diagonal entry is normalized by that entry. -/
theorem projCol_of_ne {P : Matrix ι ι ℂ} (h : ∃ s, P s s ≠ 0) :
    projCol P = fun s => P s (projColIdx P h) / ((Real.sqrt (P (projColIdx P h) (projColIdx P h)).re : ℝ) : ℂ) := by
  unfold projCol
  exact dite_eq_left h

/-- **An idempotent of unit trace and unit norm is the projection on its stored column**, a unit vector. -/
theorem eq_vecMulVec_projCol {P : Matrix ι ι ℂ} (hPP : P * P = P) (htr : P.trace = 1)
    (hhs : (Pᴴ * P).trace = 1) :
    P = vecMulVec (projCol P) (star (projCol P)) ∧ ∑ s, star (projCol P s) * projCol P s = 1 := by
  have hsa := conjTranspose_eq_of_idem hPP htr hhs
  have hP2 : ∀ s t, ∑ j, P s j * P j t = P s t := fun s t => by
    rw [← Matrix.mul_apply, hPP]
  have hstar : ∀ s t, star (P s t) = P t s := fun s t => by
    rw [← Matrix.conjTranspose_apply, hsa]
  have hex : ∃ s, P s s ≠ 0 := by
    by_contra hne
    have h0 : P.trace = 0 := Finset.sum_eq_zero fun s _ => not_not.mp fun h => hne ⟨s, h⟩
    exact one_ne_zero (htr.symm.trans h0)
  set s₀ := projColIdx P hex with hs₀
  set D := P s₀ s₀ with hD
  have hDne : D ≠ 0 := projColIdx_ne P hex
  -- the diagonal entry is the sum of the squared moduli of its column
  have hDsum : D = ((∑ j, Complex.normSq (P j s₀) : ℝ) : ℂ) := by
    rw [hD, ← hP2 s₀ s₀, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hstar j s₀, Complex.normSq_eq_conj_mul_self]
    rfl
  set d : ℝ := ∑ j, Complex.normSq (P j s₀) with hd
  have hdne : d ≠ 0 := fun h0 => hDne (by rw [hDsum, h0, Complex.ofReal_zero])
  have hdpos : 0 < d := lt_of_le_of_ne (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _) (Ne.symm hdne)
  have hDre : D.re = d := by rw [hDsum, Complex.ofReal_re]
  have hsq : ((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ) = D := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdpos.le, hDsum]
  have hsqne : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (Real.sqrt_pos.mpr hdpos).ne'
  have hsqstar : star ((Real.sqrt d : ℝ) : ℂ) = ((Real.sqrt d : ℝ) : ℂ) := Complex.conj_ofReal _
  have hcol : projCol P = fun s => P s s₀ / ((Real.sqrt d : ℝ) : ℂ) := by
    rw [projCol_of_ne hex, ← hs₀, ← hD, hDre]
  -- the projection on the column of `s₀`
  set B : Matrix ι ι ℂ := Matrix.of fun s t => P s s₀ * P s₀ t * D⁻¹ with hB
  have hPB : P * B = B := by
    ext s t
    simp only [hB, Matrix.mul_apply, Matrix.of_apply]
    rw [← hP2 s s₀, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBP : B * P = B := by
    ext s t
    simp only [hB, Matrix.mul_apply, Matrix.of_apply]
    rw [← hP2 s₀ t]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hBB : B * B = B := by
    ext s t
    simp only [hB, Matrix.mul_apply, Matrix.of_apply]
    have hs : ∑ j, P s₀ j * P j s₀ = D := hP2 s₀ s₀
    calc ∑ j, P s s₀ * P s₀ j * D⁻¹ * (P j s₀ * P s₀ t * D⁻¹)
        = P s s₀ * P s₀ t * D⁻¹ * D⁻¹ * ∑ j, P s₀ j * P j s₀ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = P s s₀ * P s₀ t * D⁻¹ := by rw [hs, mul_assoc _ D⁻¹ D, inv_mul_cancel₀ hDne, mul_one]
  have hDstar : star D = D := hstar s₀ s₀
  have hBsa : Bᴴ = B := by
    ext s t
    simp only [hB, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_inv₀, hstar, hDstar]
    ring
  have htrB : B.trace = 1 := by
    simp only [hB, Matrix.trace, Matrix.diag, Matrix.of_apply]
    rw [← Finset.sum_mul]
    have hs : ∑ s, P s s₀ * P s₀ s = D := by
      rw [hD, ← hP2 s₀ s₀]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hs, mul_inv_cancel₀ hDne]
  have hPeq : P = B := by
    have hN : ((P - B)ᴴ * (P - B)).trace = 0 := by
      have e : (P - B)ᴴ * (P - B) = P * P - P * B - (B * P - B * B) := by
        rw [conjTranspose_sub, hsa, hBsa, sub_mul, mul_sub, mul_sub]
      rw [e, hPP, hPB, hBP, hBB, sub_self, sub_zero, trace_sub, htr, htrB, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_trace_conjTranspose_mul_self hN)
  refine ⟨?_, ?_⟩
  · rw [hcol]
    refine hPeq.trans (Matrix.ext fun s t => ?_)
    simp only [hB, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_div₀, hsqstar, hstar]
    rw [← hsq]
    field_simp
  · rw [hcol]
    have hs : ∑ s, P s₀ s * P s s₀ = D := hP2 s₀ s₀
    calc ∑ s, star (P s s₀ / ((Real.sqrt d : ℝ) : ℂ)) * (P s s₀ / ((Real.sqrt d : ℝ) : ℂ))
        = (∑ s, P s₀ s * P s s₀) / (((Real.sqrt d : ℝ) : ℂ) * ((Real.sqrt d : ℝ) : ℂ)) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [star_div₀, hsqstar, hstar]
          field_simp
      _ = 1 := by rw [hs, hsq, div_self hDne]

/-- **The stored column of a matrix keeping a parity is homogeneous**: its nonzero entries sit in the column of one
index, whose nonzero entries all have its parity. -/
theorem projCol_homogeneous {P : Matrix ι ι ℂ} (par : ι → ZMod 2) (heven : ∀ s s', P s s' ≠ 0 → par s = par s') :
    ∃ e : ZMod 2, ∀ s, projCol P s ≠ 0 → par s = e := by
  by_cases hex : ∃ s, P s s ≠ 0
  · refine ⟨par (projColIdx P hex), fun s hs => heven _ _ fun h0 => hs ?_⟩
    rw [projCol_of_ne hex]
    simp only [h0, zero_div]
  · refine ⟨0, fun s hs => absurd ?_ hs⟩
    unfold projCol
    rw [dite_eq_right hex]
    rfl

end RankOne

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (W : R.WholeLifts laws) {q : ℕ}
  {CL : RecordCodeLegs R laws q} {X : LegGens R q} {p : ℕ} {base : Fin p → Fin R.letters}
  {rd : R.PieceReaders base} {Ch : W.LocalCharts rd}

/-! ## The members are finitely many -/

/-- **The members of whole lifts are finitely many** (the atoms of the scalar algebra are orthogonal idempotents of the
regular part). -/
theorem finite_atom : Finite W.Atom :=
  W.availSet_finite.to_subtype

/-! ## Physical bends -/

/-- The zero map is physical together with its adjoint. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.OPinAdj.zero {u v : List (Fin R.letters)} :
    OPinAdj CL X (0 : R.OMap u v) :=
  ⟨opinHolds_zero, by rw [oadj_zero]; exact opinHolds_zero⟩

/-- The nested cup of a word is physical with its adjoint. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.opinAdj_cupWord :
    ∀ w : List (Fin R.letters), OPinAdj CL X (cupWord laws w)
  | [] => OPinAdj.oid []
  | a :: w => OPinAdj.ocast rfl _ (OPinAdj.ocomp (OPinAdj.otensor (OPinAdj.oid _)
      (OPinAdj.otensor (opinAdj_cupWord w) (OPinAdj.oid _) (obimod_cupWord laws w) (obimod_oid laws _))
      (obimod_oid laws _) (obimod_otensor (obimod_cupWord laws w) (obimod_oid laws _))) (OPinAdj.ocup CL X a))

/-- The unbending of a physical bimodule endomorphism is physical with its adjoint. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.opinAdj_unbendMap (T : List (Fin R.letters)) {Y : R.OMap T T}
    (hY : OPinAdj CL X Y) (hYb : R.OBimod laws Y) : OPinAdj CL X (unbendMap laws T Y) :=
  (OPinAdj.otensor hY (OPinAdj.oid _) hYb (obimod_oid laws _)).ocomp (opinAdj_cupWord T)

/-- The readers of a word of pieces are physical with their adjoint. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.opinAdj_readerWord (hrb : ∀ a, R.OBimod laws (rd a))
    (hr : ∀ a, OPinAdj CL X (rd a)) : ∀ U : List (Fin p), OPinAdj CL X (readerWord laws rd U)
  | [] => OPinAdj.oid []
  | a :: U => OPinAdj.otensor (hr a) (opinAdj_readerWord hrb hr U) (hrb a) (obimod_readerWord_of laws hrb U)

variable {W}

/-! ## Normalized actual states -/

variable (W CL X) in
/-- **The actual neutral states of a whole word at a member with unit trace are finitely many**
(Lemma 13.28 and Theorem 15.20): they lie on finitely many rays, and on a ray `u^† (c x) = c u^† x` fixes `c = 1`. -/
theorem normTrace_finite {PF : PhysicalFrame R q} (C : PhysicalClosure PF laws CL) (top : TopWiring PF)
    (finite : ∀ (s t : Shape R.letters) (a : PF.Attach s) (b : PF.Attach t),
      (projectiveRay ℂ '' Set.range (PF.B.read' : Diagram PF.B.Gen (PF.physWord s a) (PF.physWord t b) → _)).Finite)
    (hX : PhysicalGens PF X) (e : W.Atom) (U : List W.T) :
    {x : R.OMap [] (W.wword U) | x ∈ W.actDiag CL X e.1 [] U ∧
      ocomp laws (oadj laws (W.unitWord U)) x = ocut R e.1 (oid laws [])}.Finite := by
  refine Set.Finite.of_finite_image (f := fun x : R.OMap [] (W.wword U) => projectiveRay ℂ (cplx x))
    ((W.rays_finite_actDiag C top finite hX e.1 [] U).subset ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨cplx x, ⟨x, hx.1, rfl⟩, rfl⟩
  · intro x hx x' hx' h
    obtain ⟨c, -, hc⟩ := exists_eq_smul_of_projectiveRay h
    have h1 := hx'.2
    rw [hc, ocomp_smul_right, hx.2] at h1
    have hne : ocut R e.1 (oid laws []) ≠ 0 := VerificationInput.ocut_oid_nil_ne_zero (laws := laws) e.2.2.2.2.1
    have hc1 : c = 1 := by
      have h2 : (c - 1) • ocut R e.1 (oid laws []) = 0 := by rw [sub_smul, one_smul, h1, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hne)
    rw [hc, hc1, one_smul]

/-! ## Generating diagram readings of the actual maps -/

variable {G : W.Gens}

/-! ## Generators from finitely many states -/

section GenDataOf

open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix)

variable {S : VerShared R laws} {rd' : R.PieceReaders S.base} (Ch' : W.LocalCharts rd') (n : ℕ)
  (sites : Fin n → List (Fin S.pieces)) (state : ∀ b, R.OMap [] (W.wword ((sites b).map Ch'.ty)))
  (coeff : Fin n → List ℕ → ℂ)

/-- **Generators from finitely many states** (Section 15): states on words of pieces, each read by the
density `ψ ψ^*` of its coefficients, `ψ(s) = coeff (indices of s)`. -/
def genDataOf : GenData Ch' where
  idx := Fin n
  src _ := []
  tgt := sites
  val := state
  wval b := spinorDensity (sites b) fun s : WordIdx S.spin (sites b) => coeff b (wordIdxNats s)

instance : Fintype (genDataOf Ch' n sites state coeff).idx := inferInstanceAs (Fintype (Fin n))

open Classical in
/-- **Generators from finitely many states tagged by members, at one member** (Lemma 15.24: a generator tagged by
its member is extended by zero to the other members): the density of the coefficients at the states of the member `e`,
zero at the others. -/
def genDataAtOf (member : Fin n → W.Atom) (e : W.Atom) : GenData Ch' where
  idx := Fin n
  src _ := []
  tgt := sites
  val := state
  wval b := if member b = e then spinorDensity (sites b) (fun s : WordIdx S.spin (sites b) => coeff b (wordIdxNats s))
    else 0

instance (member : Fin n → W.Atom) (e : W.Atom) : Fintype (genDataAtOf Ch' n sites state coeff member e).idx :=
  inferInstanceAs (Fintype (Fin n))

/-- The generators at a member from neutral states satisfy the laws of the generators. -/
theorem genDataAtOf_laws (member : Fin n → W.Atom) (e : W.Atom) (h : ∀ b, W.NeutralMap (U := []) (state b)) :
    (genDataAtOf Ch' n sites state coeff member e).gens.Laws :=
  ⟨h⟩

end GenDataOf

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
