module

public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.LinesC
public import SymPlGH.Evaluation.Odd.Overlap.PairClaim.SiteTrace
public import SymPlGH.Evaluation.Odd.Matching.LineSummands

/-!
# (Lemma 15.21): the matching decomposition of the split flattening

See Lemma 15.21.

The range projection `E` of the split flattening (`line_setup`) satisfies the hypotheses of the
matching decomposition by `actual_coefficients` and `actual_gram`, so `E = Σ_Q P_Q ⊗ Q`
(`actual_summands`). The summand through `1 ⊗ 1` is the line of the unit (the contraction with the
unit of the word is scalar, `isoM_contract`); the partial traces over the word and over the site are
actual, so by Lemma 13.1 every summand has rank one and their sum is an actual projection of the site
(`stage_traces`); the summands are invariant under the projection onto the factor and commute with
the parity (`line_stage`, collected in `LineData`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace PairWord

open Matrix
open scoped ComplexOrder Kronecker
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx tot)
open _root_.SymPlGH.Evaluation.Odd.Overlap.Structure
open Algebra.Super (IsHom dens ntr IsScalar)
open Matching (legA legB Summands)

attribute [local instance high] SymPlGH.Evaluation.Odd.Overlap.Structure.instDecidableEqSpinIdx

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
  {C : ActualCollection L S conj}

/-- **The matching decomposition of an actual projection on a site and a word fixing `1 ⊗ 1`.** -/
theorem actual_summands {t : Fin S.types} {w : List (Fin S.types)}
    {E : Matrix (WordSiteIdx S (t :: w)) (WordSiteIdx S (t :: w)) ℂ}
    (hE : E ∈ CActual C (t :: w) (t :: w)) (idem : E * E = E) (herm : Eᴴ = E)
    {x0 : SiteIdx S t → ℂ} {y0 : WordSiteIdx S w → ℂ} (hx0 : x0 ≠ 0) (hy0 : y0 ≠ 0)
    (hpx : ∀ x, x0 x ≠ 0 → siteParity S x = 0)
    (fix : E *ᵥ (fun b : SiteIdx S t × WordSiteIdx S w => x0 b.1 * y0 b.2) = fun b => x0 b.1 * y0 b.2) :
    (∀ (x x' : SiteIdx S t) (y y' : WordSiteIdx S w), siteParity S x ≠ siteParity S x' →
      E (x, y) (x', y') = 0) ∧
    ∃ (SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ))
      (PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S t) (SiteIdx S t) ℂ),
      Summands (X := SiteIdx S t) (Y := WordSiteIdx S w) E SQ PQ := by
  obtain ⟨hpar, commY, commX⟩ := actual_coefficients C hE idem herm hx0 hy0 hpx fix
  have commAB : legA (X := SiteIdx S t) (Y := WordSiteIdx S w) E * legB (siteParity S) E =
      legB (siteParity S) E * legA E :=
    cactual_commute (X := t :: t :: w) C (legA_mem C hE) (legB_mem C hE) (Matching.legA_idem idem)
      (Matching.legB_idem _ idem) (Matching.legA_herm herm) (Matching.legB_herm _ herm)
      (vec3_ne_zero hx0 hx0 hy0) (Matching.legA_fix fix) (Matching.legB_fix _ hpx fix)
  refine ⟨hpar, ?_⟩
  obtain ⟨SQ, PQ, form, projQ, orthQ, proj_p, orthP⟩ :=
    Matching.exists_matchingDecomposition (X := SiteIdx S t) (Y := WordSiteIdx S w) idem herm
      commX commY (actual_gram C hE idem herm hpar commAB)
  exact ⟨SQ, PQ, ⟨form, projQ, orthQ, proj_p, orthP⟩⟩

/-- The coordinates of a site as those of the word `[t] ++ []`. -/
def siteE1 (t : Fin S.types) : SiteIdx S t ≃ WordSiteIdx S ([t] ++ []) := (Equiv.prodPUnit _).symm

/-- Partial trace over `w` of a matrix on `[t] ++ w`, written in site form. -/
theorem ptraceW_site (t : Fin S.types) (w : List (Fin S.types))
    (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) :
    (ptraceW (L := L) [t] w E).submatrix (siteE1 t) (siteE1 t) =
      Matrix.of fun x x' : SiteIdx S t => ∑ y : WordSiteIdx S w,
        E ((x, y) : WordSiteIdx S (t :: w)) ((x', y) : WordSiteIdx S (t :: w)) := by
  ext x x'
  rw [submatrix_apply, ptraceW_apply, Matrix.of_apply]
  rfl

/-- A matrix on the coordinates of a site as an endomorphism of the site word. -/
def toSite {t : Fin S.types} (M : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) : SiteMatrix ℂ S [t] [t] :=
  M.submatrix Prod.fst Prod.fst

/-- Converting to a site matrix is reindexing. -/
theorem toSite_eq_submatrix {t : Fin S.types} (M : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) :
    toSite M = M.submatrix (siteE1 t).symm (siteE1 t).symm := rfl

/-- Reading as a site matrix is multiplicative. -/
theorem toSite_mul {t : Fin S.types} (M N : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) :
    toSite (M * N) = toSite M * toSite N := by
  rw [toSite_eq_submatrix, toSite_eq_submatrix, toSite_eq_submatrix, submatrix_mul_equiv]

/-- Reading as a site matrix commutes with adjoints. -/
theorem toSite_conjTranspose {t : Fin S.types} (M : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) :
    toSite Mᴴ = (toSite M)ᴴ := by
  rw [toSite_eq_submatrix, toSite_eq_submatrix, conjTranspose_submatrix]

/-- A site endomorphism on the coordinates of the site. -/
def ofSite {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : Matrix (SiteIdx S t) (SiteIdx S t) ℂ :=
  Matrix.of fun a b => Q (a, ()) (b, ())

/-- Reading back a site matrix returns it. -/
theorem toSite_ofSite {t : Fin S.types} (Q : SiteMatrix ℂ S [t] [t]) : toSite (ofSite Q) = Q := by
  ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩; rfl

/-- The action of a site matrix read from `M`, in coordinates. -/
theorem actOn_toSite_mulVec {t : Fin S.types} (M : Matrix (SiteIdx S t) (SiteIdx S t) ℂ) (x : SiteMat S t)
    (a : SiteIdx S t) : vecOf (actOn (toSite M) x) (a, ()) = (M *ᵥ fun b => x b.1 b.2) a := by
  simp only [actOn, vecOf, Matrix.of_apply, toSite, submatrix_apply, mulVec, dotProduct]
  exact Fintype.sum_equiv (Equiv.prodPUnit _) _ _ (fun _ => rfl)

/-- For an idempotent `Q` at slot `p`, the word product with `Q` placed at `p` absorbs `Q` on the
    left. -/
theorem isoM_left (w : List (Fin S.types)) (p : Fin w.length) {Q : SiteMatrix ℂ S [w[p]] [w[p]]}
    (hQQ : Q * Q = Q) (PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) :
    mulW (B := WordSiteIdx S ([w[p]] ++ w)) (siteKron Q (1 : SiteMatrix ℂ S w w))
      (isoM (L := L) w p Q PC) = isoM (L := L) w p Q PC := by
  have h := siteKron_mul (S := S) Q Q (1 : SiteMatrix ℂ S w w) PC
  unfold mulW at h
  rw [hQQ, Matrix.one_mul] at h
  rw [isoM]
  unfold mulW
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]

/-- The site Kronecker product with the identity is the ordinary Kronecker product. -/
theorem siteKron_eq_kron {t : Fin S.types} {w : List (Fin S.types)} (Q : SiteMatrix ℂ S [t] [t]) :
    (siteKron Q (1 : SiteMatrix ℂ S w w) : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ) =
      ofSite Q ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ) := by
  ext ⟨a, y⟩ ⟨b, y'⟩
  rfl

/-- The parity operator of a site in coordinates. -/
def parX (t : Fin S.types) : Matrix (SiteIdx S t) (SiteIdx S t) ℂ :=
  Matrix.diagonal fun x => sgn ℂ (siteParity S x)

/-- A matrix with no entries between parities commutes with the parity operator on the first
    factor. -/
theorem parX_comm {t : Fin S.types} {w : List (Fin S.types)}
    {E : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ}
    (hpar : ∀ (x x' : SiteIdx S t) (y y' : WordSiteIdx S w), siteParity S x ≠ siteParity S x' →
      E (x, y) (x', y') = 0) :
    (parX t ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)) * E =
      E * (parX t ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  have hk : ∀ (a : SiteIdx S t) (z : WordSiteIdx S w) (b : SiteIdx S t × WordSiteIdx S w),
      (parX t ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)) (a, z) b =
        if b = (a, z) then sgn ℂ (siteParity S a) else 0 := by
    intro a z b
    obtain ⟨b1, b2⟩ := b
    simp only [kroneckerMap_apply, parX, diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : a = b1 <;> by_cases h2 : z = b2 <;> simp [h1, h2, eq_comm]
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (x, y), Finset.sum_eq_single (x', y')]
  · rw [hk, hk]
    simp only [↓reduceIte]
    by_cases h : siteParity S x = siteParity S x'
    · rw [h]; ring
    · rw [hpar x x' y y' h]; ring
  · intro b _ hb
    obtain ⟨b1, b2⟩ := b
    rw [hk]; split_ifs with hh
    · exact absurd hh.symm hb
    · ring
  · simp
  · intro b _ hb
    rw [hk]; split_ifs with hh
    · exact absurd hh hb
    · ring
  · simp

/-- The facts on the summands of the split flattening used for the lines. -/
structure LineData {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : Matrix (X × Y) (X × Y) ℂ) (SQ : Finset (Matrix Y Y ℂ)) (PQ : Matrix Y Y ℂ → Matrix X X ℂ)
    (x0 : X → ℂ) (A' Γ : Matrix X X ℂ) : Prop where
  summ : Summands E SQ PQ
  base : ∃ Q0 ∈ SQ, Q0 ≠ 0 ∧ PQ Q0 = Matching.lineProj x0
  rank : ∀ Q ∈ SQ, Q ≠ 0 → PQ Q ≠ 0 → (PQ Q).trace = 1
  left : A' * Matching.psum SQ PQ = Matching.psum SQ PQ
  fix : Matching.psum SQ PQ *ᵥ x0 = x0
  par : ∀ Q ∈ SQ, Q ≠ 0 → Γ * PQ Q = PQ Q * Γ

variable (F : ∀ t, SiteFactorization C t)

/-- **The weights of the summands** (Lemma 15.21): every summand has rank one, and the sum of the
summands is an actual projection of the site. -/
theorem stage_traces {t : Fin S.types} {w : List (Fin S.types)}
    {E : Matrix (SiteIdx S t × WordSiteIdx S w) (SiteIdx S t × WordSiteIdx S w) ℂ}
    (hEmem : E ∈ CActual C (t :: w) (t :: w)) (hEE : E * E = E) (hEh : Eᴴ = E)
    {SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)}
    {PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S t) (SiteIdx S t) ℂ}
    (hsum : Summands E SQ PQ) {Q0 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hQ0S : Q0 ∈ SQ)
    (hQ0ne : Q0 ≠ 0) (hP0 : PQ Q0 = Matching.lineProj (unitX t)) (hx0 : unitX t ≠ 0) :
    (∀ Q ∈ SQ, Q ≠ 0 → PQ Q ≠ 0 → (PQ Q).trace = 1) ∧
      toSite (Matching.psum SQ PQ) ∈ CActual C [t] [t] := by
  have hP0ne : PQ Q0 ≠ 0 := by
    rw [hP0]; intro h0
    have := Matching.lineProj_mulVec_self hx0
    rw [h0, zero_mulVec] at this; exact hx0 this.symm
  have hEmem' : (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ) ∈
      CActual C ([t] ++ w) ([t] ++ w) := hEmem
  have hEpsd : (E : Matrix (WordSiteIdx S ([t] ++ w)) (WordSiteIdx S ([t] ++ w)) ℂ).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self E; rwa [hEh, hEE] at this
  -- the partial trace over the word
  have hTYmem : ptraceW (L := L) [t] w E ∈ CActual C ([t] ++ []) ([t] ++ []) := ptraceW_mem C [t] w hEmem'
  have hTYpsd : (ptraceW (L := L) [t] w E).PosSemidef := ptraceW_posSemidef (L := L) [t] w hEpsd
  obtain ⟨c1, R1, -, hR1, -, hTY⟩ := CActual.r1 C hTYmem hTYpsd
  have hTYs : (Matrix.of fun x x' : SiteIdx S t => ∑ y, E (x, y) (x', y)) =
      (c1 : ℂ) • R1.submatrix (siteE1 t) (siteE1 t) := by
    rw [← ptraceW_site (L := L), hTY]; rfl
  have hR1' : R1.submatrix (siteE1 t) (siteE1 t) * R1.submatrix (siteE1 t) (siteE1 t) =
      R1.submatrix (siteE1 t) (siteE1 t) := by rw [submatrix_mul_equiv, hR1]
  have hwY := Matching.trY_weights hsum hR1' hTYs
  have hc1ne : (c1 : ℂ) ≠ 0 := by
    rw [← hwY Q0 hQ0S hQ0ne hP0ne]
    exact Matching.trace_ne_zero_of_proj (hsum.projQ Q0 hQ0S).1 (hsum.projQ Q0 hQ0S).2 hQ0ne
  have hpsY := Matching.trY_eq_psum hsum hwY
  have hpsum_mem : toSite (Matching.psum SQ PQ) ∈ CActual C [t] [t] := by
    have e : toSite (Matching.psum SQ PQ) = (c1 : ℂ)⁻¹ • ptraceW (L := L) [t] w E := by
      have h1 : Matching.psum SQ PQ =
          (c1 : ℂ)⁻¹ • (Matrix.of fun x x' : SiteIdx S t => ∑ y, E (x, y) (x', y)) := by
        rw [hpsY, smul_smul, inv_mul_cancel₀ hc1ne, one_smul]
      rw [h1, ← ptraceW_site (L := L)]
      ext a b
      rfl
    rw [e]
    exact CActual.smul_mem C hTYmem (inv_ne_zero hc1ne)
  -- the partial trace over the site
  have hTXmem : ptraceS t w E ∈ CActual C w w := ptraceS_mem C t w hEmem'
  have hTXpsd : (ptraceS t w E).PosSemidef := ptraceS_posSemidef t w hEE hEh
  obtain ⟨c2, R2, -, hR2, -, hTX⟩ := CActual.r1 C hTXmem hTXpsd
  have hTXs : (Matrix.of fun y y' : WordSiteIdx S w => ∑ x, E (x, y) (x, y')) = (c2 : ℂ) • R2 := by
    rw [← hTX]; ext y y'; rw [ptraceS_apply]; rfl
  have hwX := Matching.trX_weights hsum hR2 hTXs
  have hc2 : (c2 : ℂ) = 1 := by
    rw [← hwX Q0 hQ0S hQ0ne hP0ne, hP0, Matching.lineProj, trace_smul, trace_vecMulVec, smul_eq_mul,
      dotProduct_comm (unitX t), inv_mul_cancel₀ (Matching.star_dot_ne_zero hx0)]
  exact ⟨fun Q' hQ' h1 h2 => by rw [hwX Q' hQ' h1 h2, hc2], hpsum_mem⟩

/-- **The summands of the split flattening** (Lemma 15.21 via (b)). -/
theorem line_stage (w : List (Fin S.types)) [Nonempty (SpinIdx S w)] (ψ : SpinIdx S w → ℂ)
    (hψ : ψ ≠ 0) (hcol : colOf w (vecOfC (dens ψ)) ∈ CActual C [] w)
    {j i0 : Fin (wordFact F w).m} (hji : j ≠ i0) {M : Finset (Fin (wordFact F w).m)} (hjM : j ∈ M)
    (hMs : IsScalar ((wordFact F w).marg ψ M)) (hpair : IsScalar ((wordFact F w).marg ψ {j, i0}))
    {p : Fin w.length} {i : Fin (F w[p]).m} (hs : slotEquiv F w j = ⟨p, i⟩)
    {p0 : Fin w.length} {k0 : Fin (F w[p0]).m} (hs0 : slotEquiv F w i0 = ⟨p0, k0⟩)
    {Q : SiteMatrix ℂ S [w[p]] [w[p]]} (hQmem : Q ∈ CActual C [w[p]] [w[p]])
    (hQ : ProjectsOnto Q (Subalgebra.toSubmodule ((F w[p]).factor i).carrier))
    {Q0 : SiteMatrix ℂ S [w[p0]] [w[p0]]} (hQ0mem : Q0 ∈ CActual C [w[p0]] [w[p0]])
    (hQ0 : ProjectsOnto Q0 (Subalgebra.toSubmodule ((F w[p0]).factor k0).carrier))
    {PB : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hPBmem : PB ∈ CActual C w w)
    (hPB : ∀ v, PB *ᵥ v = vecOfC ((wordFact F w).expect M (opOf v)))
    {PC : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ} (hPCmem : PC ∈ CActual C w w)
    (hPC : ∀ v, PC *ᵥ v = vecOfC ((wordFact F w).expect (Finset.univ.erase j) (opOf v))) :
    ∃ (E : Matrix (SiteIdx S w[p] × WordSiteIdx S w) (SiteIdx S w[p] × WordSiteIdx S w) ℂ)
      (SQ : Finset (Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ))
      (PQ : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ → Matrix (SiteIdx S w[p]) (SiteIdx S w[p]) ℂ),
      LineData E SQ PQ (unitX w[p]) (ofSite Q) (parX w[p]) ∧
      toSite (Matching.psum SQ PQ) ∈ CActual C [w[p]] [w[p]] ∧
      E ∈ CActual C (w[p] :: w) (w[p] :: w) ∧ E * E = E ∧
      ∀ v : WordSiteIdx S [w[p0]] → ℂ, E *ᵥ (isoM (L := L) w p Q PC *ᵥ (flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ v)) =
        isoM (L := L) w p Q PC *ᵥ (flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ v) := by
  obtain ⟨c, E, hc, hWW, hEmem, hEE, hEh, hEWW, hfix⟩ := line_setup F w ψ hψ hcol j hMs hs hQmem hQ
    hQ0mem hQ0 hPBmem hPB hPCmem hPC
  -- the abstract coordinates
  obtain ⟨E2, hE2⟩ : ∃ E2 : Matrix (SiteIdx S w[p] × WordSiteIdx S w) (SiteIdx S w[p] × WordSiteIdx S w) ℂ,
      E2 = E := ⟨E, rfl⟩
  have hE2mem : E2 ∈ CActual C (w[p] :: w) (w[p] :: w) := by rw [hE2]; exact hEmem
  have hE2E : E2 * E2 = E2 := by rw [hE2]; exact hEE
  have hE2h : E2ᴴ = E2 := by rw [hE2]; exact hEh
  have hfix2 : E2 *ᵥ (fun b : SiteIdx S w[p] × WordSiteIdx S w =>
      unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2) =
      fun b => unitX w[p] b.1 * vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) b.2 := by
    rw [hE2]; exact hfix
  have a0 : SpinIdx S w := Classical.arbitrary _
  have hx0 : unitX w[p] ≠ 0 := by
    intro h0
    have a1 : Fin (S.spin w[p]) := spinComp w a0 p
    have := congrFun h0 (a1, a1)
    simp [unitX] at this
  have hy0 : vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ) ≠ 0 := by
    intro h0
    have := congrFun h0 (GradedDensity.unitOf a0 a0)
    simp only [vecOfC, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf,
      WordAlgebra.tauI_self, Algebra.Super.sgn_zero, one_mul, Pi.zero_apply] at this
    simp [Matrix.one_apply, GradedDensity.rowsOf_unitOf, GradedDensity.colsOf_unitOf] at this
  have hpx : ∀ x, unitX w[p] x ≠ 0 → siteParity S x = 0 := by
    intro x hx
    simp only [unitX, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hx
    simp only [siteParity, hx]
    generalize S.parity w[p] x.2.val = a
    have : ∀ b : ZMod 2, b + b = 0 := by decide
    exact this a
  obtain ⟨hpar, SQ, PQ, hsum⟩ := actual_summands hE2mem hE2E hE2h hx0 hy0 hpx hfix2
  -- the range of `E` lies in the range of the split flattening
  have hEW : E = c⁻¹ • (isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ) *
      (isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ))ᴴ) := by
    rw [hWW, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hEv : ∀ v : SiteIdx S w[p] × WordSiteIdx S w → ℂ, E2 *ᵥ v =
      isoM (L := L) w p Q PC *ᵥ (flatMat (L := L) w p0 Q0 PB (dens ψ) *ᵥ
        (c⁻¹ • ((isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ))ᴴ *ᵥ v))) := by
    intro v
    rw [hE2, hEW]
    simp only [smul_mulVec, mulVec_smul, ← mulVec_mulVec]
  -- the contraction with the unit of the word is a multiple of the unit of the site
  obtain ⟨κ2, hκ2⟩ := hpair
  have hkill : ((1 - Matching.lineProj (unitX w[p])) ⊗ₖ
      Matching.lineProj (vecOfC (1 : Matrix (SpinIdx S w) (SpinIdx S w) ℂ))) * E2 = 0 := by
    apply Matching.eq_of_mulVec
    intro v
    rw [← mulVec_mulVec, hEv, zero_mulVec, flatMat_mulVec F w p0 Q0 M hPB]
    apply Matching.kill_of_contract hx0
    set x' := actOn Q0 (matOf (c⁻¹ • ((isoM (L := L) w p Q PC * flatMat (L := L) w p0 Q0 PB (dens ψ))ᴴ *ᵥ v)))
    have hx' : embedAt w p0 x' ∈ ((wordFact F w).factor i0).carrier :=
      (mem_factor_iff F w i0 hs0 _).2 ⟨x', hQ0.2.2.1 _, rfl⟩
    have hZ := expect_single_flat F w ψ hji hjM hκ2 hx'
    refine ⟨κ2 * ntr (embedAt w p0 x') * ((Fintype.card (SpinIdx S w) : ℂ) /
      Fintype.card (Fin (S.spin w[p]))), fun x => ?_⟩
    have := isoM_contract (L := L) F w j hs hQ hPC hZ x
    rw [this]
    rfl
  obtain ⟨Q0', hQ0'S, hQ0'ne, -, hP0⟩ := Matching.base_line hsum hx0 hy0 hfix2 hkill
  obtain ⟨hrank, hpsum_mem⟩ := stage_traces (L := L) hE2mem hE2E hE2h hsum hQ0'S hQ0'ne hP0 hx0
  -- invariance under the projection onto the factor
  have hl : ∀ z, siteKron Q (1 : SiteMatrix ℂ S w w) *ᵥ (isoM (L := L) w p Q PC *ᵥ z) =
      isoM (L := L) w p Q PC *ᵥ z := by
    intro z
    have := congrArg (fun M => M *ᵥ z) (isoM_left (L := L) w p hQ.1 PC)
    unfold mulW at this
    rwa [← mulVec_mulVec] at this
  have hleftE : (ofSite Q ⊗ₖ (1 : Matrix (WordSiteIdx S w) (WordSiteIdx S w) ℂ)) * E2 = E2 := by
    apply Matching.eq_of_mulVec
    intro v
    rw [← mulVec_mulVec, hEv, ← siteKron_eq_kron]
    exact hl _
  refine ⟨E2, SQ, PQ, ⟨hsum, ⟨Q0', hQ0'S, hQ0'ne, hP0⟩, hrank,
    Matching.psum_left hsum hleftE, Matching.psum_fix hsum hx0 hQ0'S hQ0'ne hP0,
    fun Q' hQ' h1 => Matching.comm_summand hsum (parX_comm hpar) hQ' h1⟩, hpsum_mem, hE2mem, hE2E, ?_⟩
  intro v
  have h1 := congrArg (fun M => M *ᵥ v) hEWW
  rw [← mulVec_mulVec, ← mulVec_mulVec] at h1
  rw [hE2]
  exact h1

end PairWord

end SymPlGH.Evaluation.Odd.Overlap
