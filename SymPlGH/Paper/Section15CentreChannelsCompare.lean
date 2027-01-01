module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellTurnClosureCentre
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentAssembly
public import SymPlGH.Evaluation.Odd.Record.Cell.CellWvPinSlide
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentCount
public import SymPlGH.Evaluation.Odd.Record.Cell.CellFineStrandGram
public import SymPlGH.Evaluation.Odd.Record.Cell.CellEndMomentK
public import SymPlGH.Paper.Section15CentreBundleFirstCount

/-!
# Lemmas 15.17 and 15.69: the channels of the two actions of the centre on every matrix of the leg

Both the slices `A_z` of the centre of the cell (Lemma 15.17(b)) and the slices `ς_t` of the labels of the bundle of
the centre (Lemma 15.69) are Kraus families of the end cut. This file states both channels on **every** matrix of the
leg, in the same form: an orthonormal frame `ℓ` of matrices of the leg and a matrix `T` with

  `Σ_z A_z X A_zᴴ = Σ_{y, y'} T(y, y') tr(ℓ_{y'}ᴴ X) ℓ_y`.

* `EndMoment.channel_pinCut`: the channel of a family whose blocks absorb a pin resolution reads only the
  pin-diagonal part `Σ_r Q_r X Q_r` of its argument;
* `EndMoment.channel_eq_of_chart`: on a chart of the pin commutant whose dimension is the sum of the squared pin
  traces, a channel with pin-commuting range that reads only the pin-diagonal part is the frame form of its
  matrix on the chart;
* `RNatCell.cellCentreSlices_channel_all`: **the channel of the slices of the centre of the cell on every matrix**,
  the centre acting through its code on its range, `ℓ` the right legs of the labels of the fine host and
  `T = U₀ᴴ D_W U₀` the end cut on the wire twin compressed to the labels; `RNatCell.cellCentre_channel_all` is the
  same for the code of the centre at the codes of the cell at the sorts;
* `centreBundleSlices_channel_all`: **the channel of the bundle slices on every matrix**, `ℓ'_h = √f ĥᵀ` and `T` the
  end cut on the carrier of the host;
* `channel_eq_of_frames`: two channels in frame form are equal when the first frame is carried to the second by a
  matrix `W` with `W T Wᴴ = T'`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Evaluation.Odd.Codes.EndMoment

open Matrix
open scoped Kronecker

section Generic

variable {V Z P B H : Type} [Fintype V] [DecidableEq V] [Fintype Z] [Fintype P] [DecidableEq P] [Fintype B]
  [DecidableEq B] [Fintype H] [DecidableEq H]

/-- A pin resolution with orthogonal blocks sandwiches `1 ⊗ X` to its pin-diagonal blocks. -/
theorem sandwich_pinCut (C : P → Matrix B B ℂ) (Q : P → Matrix V V ℂ) (hC : ∀ s, (C s)ᴴ = C s)
    (hCC : ∀ s s', C s * C s' = if s = s' then C s else 0) (hQ : ∀ s, (Q s)ᴴ = Q s) (X : Matrix V V ℂ) :
    (∑ s, C s ⊗ₖ Q s) * ((1 : Matrix B B ℂ) ⊗ₖ X) * (∑ s, C s ⊗ₖ Q s)ᴴ =
      ∑ s, C s ⊗ₖ (Q s * X * Q s) := by
  have e : ∀ s s', (C s ⊗ₖ Q s) * ((1 : Matrix B B ℂ) ⊗ₖ X) * (C s' ⊗ₖ Q s') = (C s * C s') ⊗ₖ (Q s * X * Q s') := by
    intro s s'
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker, hC, hQ, Finset.sum_mul, Finset.mul_sum, e]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s (fun s' _ h => by rw [hCC, if_neg h, Matrix.zero_kronecker])
    (fun h => absurd (Finset.mem_univ s) h), hCC, if_pos rfl]

/-- **The channel of a family whose blocks absorb a pin resolution reads only the pin-diagonal part of its
argument**: if `A_t (Σ_s C_(s t) ⊗ Q_s) = A_t`, the `C_(s t)` of one `t` are orthogonal projections and the `Q_s` are
orthogonal projections, the channel of the compressed raw columns takes the same value at `X` and at
`Σ_r Q_r X Q_r`. -/
theorem channel_pinCut (A : P → Matrix V (B × V) ℂ) (E : Matrix (P × B) Z ℂ) (Q : P → Matrix V V ℂ)
    (C : P → P → Matrix B B ℂ) (ha : ∀ t, A t * (∑ s, C s t ⊗ₖ Q s) = A t)
    (hs : ∀ i, ∑ j : P × B, (E * Eᴴ) j i • rawCol (A j.1) j.2 = rawCol (A i.1) i.2)
    (hC : ∀ s t, (C s t)ᴴ = C s t) (hCC : ∀ s s' t, C s t * C s' t = if s = s' then C s t else 0)
    (hQ : ∀ s, (Q s)ᴴ = Q s) (hQQ : ∀ s r, Q s * Q r = if s = r then Q s else 0) (X : Matrix V V ℂ) :
    channel (fun z => ∑ j : P × B, E j z • rawCol (A j.1) j.2) X =
      channel (fun z => ∑ j : P × B, E j z • rawCol (A j.1) j.2) (∑ r, Q r * X * Q r) := by
  have key : ∀ Y : Matrix V V ℂ, channel (fun z => ∑ j : P × B, E j z • rawCol (A j.1) j.2) Y =
      ∑ t, A t * (∑ s, C s t ⊗ₖ (Q s * Y * Q s)) * (A t)ᴴ := by
    intro Y
    rw [compress_channel (fun j : P × B => rawCol (A j.1) j.2) E hs]
    have hsplit : channel (fun j : P × B => rawCol (A j.1) j.2) Y = ∑ t, channel (rawCol (A t)) Y := by
      unfold channel
      rw [Fintype.sum_prod_type]
    rw [hsplit]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← sandwich_columns]
    calc A t * ((1 : Matrix B B ℂ) ⊗ₖ Y) * (A t)ᴴ
        = A t * (∑ s, C s t ⊗ₖ Q s) * ((1 : Matrix B B ℂ) ⊗ₖ Y) * (A t * (∑ s, C s t ⊗ₖ Q s))ᴴ := by
          rw [ha t]
      _ = A t * ((∑ s, C s t ⊗ₖ Q s) * ((1 : Matrix B B ℂ) ⊗ₖ Y) * (∑ s, C s t ⊗ₖ Q s)ᴴ) * (A t)ᴴ := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = A t * (∑ s, C s t ⊗ₖ (Q s * Y * Q s)) * (A t)ᴴ := by
          rw [sandwich_pinCut (fun s => C s t) Q (fun s => hC s t) (fun s s' => hCC s s' t) hQ Y]
  have hP : ∀ s, Q s * (∑ r, Q r * X * Q r) * Q s = Q s * X * Q s := by
    intro s
    have e : ∀ r, Q s * (Q r * X * Q r) * Q s = if r = s then Q s * X * Q s else 0 := by
      intro r
      have h1 : Q s * (Q r * X * Q r) * Q s = (Q s * Q r) * X * (Q r * Q s) := by simp only [Matrix.mul_assoc]
      rw [h1]
      by_cases h : r = s
      · subst h
        rw [hQQ, if_pos rfl, if_pos rfl]
      · rw [hQQ s r, if_neg (Ne.symm h), if_neg h, Matrix.zero_mul, Matrix.zero_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [key, key]
  simp only [hP]

/-- The superoperator matrix of the pins is Hermitian. -/
theorem superMat_pins_herm (Q : P → Matrix V V ℂ) (hq : ∀ p, (Q p)ᴴ = Q p) : (superMat Q)ᴴ = superMat Q := by
  unfold superMat
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_kronecker, hq p]
  congr 1
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have e := congrFun (congrFun (hq p) i) j
  rw [Matrix.conjTranspose_apply] at e
  rw [← e, star_star]

/-- **The channel in frame form on a chart of the pin commutant** (Section 15): on a chart `R U` with `Uᴴ U = 1` and
`Rᴴ R U = U` whose columns `X_h` commute with the pins, and whose dimension is the sum of the squared pin traces, a
channel whose range commutes with the pins, which reads only the pin-diagonal part of its argument and which acts on
the chart by `R D U`, is `B ↦ Σ_{h, h'} (Uᴴ D U)(h, h') tr(X_{h'}ᴴ B) X_h` on every matrix `B`. -/
theorem channel_eq_of_chart {J : Type} [Fintype J] (A : Z → Matrix V V ℂ) (Q : P → Matrix V V ℂ)
    (hq : ∀ p, (Q p)ᴴ = Q p) (hs : ∑ p, Q p = 1)
    (hi : ∀ p, Q p * Q p = Q p) (ho : ∀ p r, p ≠ r → Q p * Q r = 0)
    (R : Matrix (V × V) J ℂ) (U : Matrix J H ℂ) (D : Matrix J J ℂ)
    (hU : Uᴴ * U = 1) (hR : Rᴴ * R * U = U)
    (ht : ∑ p, star (Q p).trace * (Q p).trace = (Fintype.card H : ℂ))
    (X : H → Matrix V V ℂ) (hv : ∀ h, (R * U).col h = (X h).vec)
    (hp : ∀ h p, Q p * X h = X h * Q p)
    (hc : ∀ B p, Q p * channel A B = channel A B * Q p)
    (hD : superMat A * (R * U) = R * D * U)
    (hin : ∀ B, channel A B = channel A (∑ p, Q p * B * Q p)) (B : Matrix V V ℂ) :
    channel A B = ∑ h, ∑ h', ((Uᴴ * D * U) h h' * ((X h')ᴴ * B).trace) • X h := by
  set N := R * U with hN
  have hw : Uᴴ * Rᴴ * R = Uᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      using congrArg Matrix.conjTranspose hR
  have hwu : Uᴴ * Rᴴ * N = 1 := by rw [hN, ← Matrix.mul_assoc, hw, hU]
  have hNh : Nᴴ = Uᴴ * Rᴴ := by rw [hN, Matrix.conjTranspose_mul]
  have hNN : Nᴴ * N = 1 := by rw [hNh, hwu]
  -- the pin projection on vectorized matrices fixes the chart
  have hEN : superMat Q * N = N := by
    apply Matrix.ext_of_mulVec_single
    intro h
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hv, super_apply, super_fix Q hq hs hi _ (hp h)]
  -- the range of the pin projection and of the channel lie in the chart
  have hPE : N * (Uᴴ * Rᴴ) * superMat Q = superMat Q :=
    range_on_chart _ _ (superMat Q) _ hwu (super_idem Q hq hi ho) hEN ((super_trace Q).trans ht)
      (super_idem Q hq hi ho)
  have hPA : N * (Uᴴ * Rᴴ) * superMat A = superMat A := by
    refine range_on_chart _ _ (superMat Q) _ hwu (super_idem Q hq hi ho) hEN ((super_trace Q).trans ht) ?_
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨B, rfl⟩ := (Matrix.vec_bijective (m := V) (n := V) (R := ℂ)).2 v
    rw [← Matrix.mulVec_mulVec, super_apply, super_apply, super_fix Q hq hs hi _ (hc B)]
  -- the pin projection is the projection onto the chart
  have hEP : superMat Q = N * Nᴴ := by
    have h1 : superMat Q = superMat Q * (N * Nᴴ) := by
      have e := congrArg Matrix.conjTranspose hPE
      rw [Matrix.conjTranspose_mul, superMat_pins_herm Q hq, ← hNh, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at e
      exact e.symm
    rw [h1, ← Matrix.mul_assoc, hEN]
  -- the channel reads only the pin-diagonal part
  have hAE : superMat A * superMat Q = superMat A := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨B, rfl⟩ := (Matrix.vec_bijective (m := V) (n := V) (R := ℂ)).2 v
    have hQB : channel Q B = ∑ p, Q p * B * Q p := Finset.sum_congr rfl fun p _ => by rw [hq p]
    rw [← Matrix.mulVec_mulVec, super_apply, super_apply, super_apply, hQB, ← hin B]
  have hS : superMat A = N * (Uᴴ * D * U) * Nᴴ := by
    have h1 : superMat A = R * D * U * Nᴴ := by
      calc superMat A = superMat A * superMat Q := hAE.symm
        _ = superMat A * (N * Nᴴ) := by rw [hEP]
        _ = superMat A * N * Nᴴ := (Matrix.mul_assoc _ _ _).symm
        _ = R * D * U * Nᴴ := by rw [hD]
    have h2 : R * D * U = N * (Uᴴ * D * U) := by
      calc R * D * U = superMat A * N := hD.symm
        _ = N * (Uᴴ * Rᴴ) * superMat A * N := by rw [hPA]
        _ = N * (Uᴴ * Rᴴ) * (R * D * U) := by rw [Matrix.mul_assoc _ (superMat A), hD]
        _ = N * (Uᴴ * D * U) := by
            rw [Matrix.mul_assoc N, show Uᴴ * Rᴴ * (R * D * U) = Uᴴ * Rᴴ * R * D * U by
              simp only [Matrix.mul_assoc], hw]
    rw [h1, h2]
  -- read the frame form on vectorized matrices
  apply (Matrix.vec_bijective (m := V) (n := V) (R := ℂ)).1
  rw [← super_apply, hS, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hc' : Nᴴ *ᵥ B.vec = fun h' => ((X h')ᴴ * B).trace := by
    funext h'
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    have e : ∀ v, N v h' = (X h').vec v := fun v => congrFun (hv h') v
    simp only [e]
    simp only [Matrix.vec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type]
  rw [hc']
  funext v
  simp only [Matrix.mulVec, dotProduct]
  have e : ∀ h, N v h = (X h).vec v := fun h => congrFun (hv h) v
  simp only [e]
  rw [Matrix.vec_sum]
  simp only [Finset.sum_apply, Matrix.vec_sum, Matrix.vec_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  ring

end Generic

end SymPlGH.Evaluation.Odd.Codes.EndMoment

/-! ### The channel of the centre of the cell on every matrix of the leg -/

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Codes SymPlGH.Evaluation.Odd.Detectors
open scoped Kronecker

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.LObjY Notation.EActY Notation.EDagY Notation.AWY Notation.endW Notation.HostY
  Notation.CBaseY Notation.FPY

omit [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] in
/-- The pin kernel of a passage at equal pins is the Gram matrix of the block of the passage. -/
theorem pinKernel_eq_gram {Zt Xt : Type} [Fintype Zt] (c : Matrix (Zt × Xt) (Xt × Zt) ℂ) (p x : Xt) :
    pinKernel c p p x = (passageBlock c x p)ᴴ * passageBlock c x p := by
  ext a a₁
  simp only [pinKernel, Matrix.mul_apply, Matrix.conjTranspose_apply, passageBlock]

set_option maxHeartbeats 1600000 in
/-- The pin kernel of the passage of the pins through the host word is the block of the passage. -/
theorem hostKer_eq (t s : oneSlotPt S) :
    hostKer Y t s = (passageBlock (cellPairPassMat Y (HostY).obj) s t).submatrix (cellKeptEquiv Y (HostY).obj)
      (cellKeptEquiv Y (HostY).obj) := by
  have hc := cellPairPassMat_magic Y (HostY).obj
  have hh := (hc.hermitian s t).eq
  have hi := hc.rowProduct s t t
  rw [if_pos rfl] at hi
  have e : hostKer Y t s = (pinKernel (cellPairPassMat Y (HostY).obj) t t s).submatrix (cellKeptEquiv Y (HostY).obj)
      (cellKeptEquiv Y (HostY).obj) := rfl
  rw [e, pinKernel_eq_gram, hh, hi]

set_option maxHeartbeats 1600000 in
/-- The pin kernels of one pin are Hermitian. -/
theorem hostKer_herm (t s : oneSlotPt S) : (hostKer Y t s)ᴴ = hostKer Y t s := by
  rw [hostKer_eq, Matrix.conjTranspose_submatrix, ((cellPairPassMat_magic Y (HostY).obj).hermitian s t).eq]

set_option maxHeartbeats 1600000 in
/-- The pin kernels of one pin are orthogonal projections. -/
theorem hostKer_mul (t s s' : oneSlotPt S) :
    hostKer Y t s * hostKer Y t s' = if s = s' then hostKer Y t s else 0 := by
  rw [hostKer_eq, hostKer_eq, Matrix.submatrix_mul_equiv,
    (cellPairPassMat_magic Y (HostY).obj).columnProduct t s s']
  split_ifs <;> rfl

/-- The pins of `Wᵛ` at the copied pin are orthogonal idempotents, as pin blocks. -/
theorem cellWvPinBlock_mul (s r : oneSlotPt S) :
    cellWvPinBlock Y (cellPairPt S) s * cellWvPinBlock Y (cellPairPt S) r =
      if s = r then cellWvPinBlock Y (cellPairPt S) s else 0 := by
  rw [← wvPin_eq_pinBlock, ← wvPin_eq_pinBlock]
  exact Y.wvPin_mul_ite s r

/-- **The channel of the compressed coordinates of the turned centre reads only the pin-diagonal part of its
argument** (Section 15): `Σ_z A_z X A_zᴴ = Σ_z A_z (Σ_r D_r X D_r) A_zᴴ`, `D_r` the pins of `Wᵛ`. -/
theorem centreTurn_channel_pinCut {e : (HostY).obj ⟶ (HostY).obj} (he : e.hom ∈ (EActY).actual) (κ : ℂ)
    {Z : Type} [Fintype Z] (E : Matrix (openedIdx S (keptWord Y (HostY).obj)) Z ℂ)
    (hE : ∀ i, ∑ j, (E * Eᴴ) j i • centreTurnAct Y κ e j = centreTurnAct Y κ e i) (X : Matrix (Fin q) (Fin q) ℂ) :
    EndMoment.channel (fun z => ∑ j, E j z • centreTurnAct Y κ e j) X =
      EndMoment.channel (fun z => ∑ j, E j z • centreTurnAct Y κ e j) (∑ r, Y.wvPin r * X * Y.wvPin r) := by
  simp only [wvPin_eq_pinBlock]
  exact EndMoment.channel_pinCut (centreTurnBlock Y κ e) E (fun s => cellWvPinBlock Y (cellPairPt S) s)
    (fun s t => hostKer Y t s) (centreTurnBlock_absorb Y he κ) hE (fun s t => hostKer_herm Y t s)
    (fun s s' t => hostKer_mul Y t s s') (fun s => (wvPin_eq_pinBlock Y s) ▸ Y.wvPin_herm s)
    (cellWvPinBlock_mul Y) X

/-- **The right leg of a label of the fine host on `Wᵛ`**: `ℓ_y = Σ_a U₀(a, y) X_a`, `U₀` the reading of the realized
fine host at the copied point pair. -/
abbrev cellLabelLeg (y : Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) : Matrix (Fin q) (Fin q) ℂ :=
  Y.labelLegR (fineChartRd Y) y

/-- **The end cut on the wire twin compressed to the labels of the fine host**: `T = U₀ᴴ D_W U₀`, `D_W` the reading at
the copied point pair of `I† ≫ cellEndCutPass ≫ I`. -/
abbrev cellLabelEnd : Matrix (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY)))
    (Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) ℂ :=
  (fineChartRd Y)ᴴ * Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) * fineChartRd Y

/-- **The right legs of the labels of the fine host are orthonormal**: `tr(ℓ_yᴴ ℓ_y') = δ(y, y')`. -/
theorem cellLabelLeg_orth (y y' : Fine.wordTy (YB) (ReadWords.ProjLetter.base (FPY))) :
    ((Y.cellLabelLeg y)ᴴ * Y.cellLabelLeg y').trace = if y = y' then 1 else 0 := by
  have hg : (Y.rawLegVec * fineChartRd Y)ᴴ * (Y.rawLegVec * fineChartRd Y) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Y.rawLegVec)ᴴ, Y.rawLegVec_gram,
      Y.strandGram_fineChartRd, fineChartRd_gram]
  have e := congrFun (congrFun hg y) y'
  rw [Matrix.mul_apply, Matrix.one_apply] at e
  rw [← e, ← sum_star_vec_mul_vec]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Matrix.conjTranspose_apply]
  have h1 := congrFun (Y.rawLegVec_mul_col (fineChartRd Y) y) v
  have h2 := congrFun (Y.rawLegVec_mul_col (fineChartRd Y) y') v
  simp only [Matrix.col_apply] at h1 h2
  rw [h1, h2]

open scoped Notation.CentreY in
/-- **The channel of the slices of the centre of the cell on every matrix of the leg** (Lemma 15.17(b); Section 15.12,
Step 4): the slices `A_a = Σ_w ι(w, a) A_w` of the centre through the code of the centre on its range satisfy, for
every matrix `X` of the leg, `Σ_a A_a X A_aᴴ = Σ_{y, y'} T(y, y') tr(ℓ_{y'}ᴴ X) ℓ_y`, with `ℓ` the orthonormal right
legs of the labels of the fine host and `T = U₀ᴴ D_W U₀` the end cut on the wire twin compressed to the labels. -/
theorem cellCentreSlices_channel_all (X : Matrix (Fin q) (Fin q) ℂ) :
    EndMoment.channel (fun a : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) X =
      ∑ y, ∑ y', (Y.cellLabelEnd y y' * ((Y.cellLabelLeg y')ᴴ * X).trace) • Y.cellLabelLeg y := by
  have hrange : ∀ v, ∑ w, ((zWordCode Y).embR * ((zWordCode Y).embR)ᴴ) w v •
      centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w = centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf v :=
    centreTurnAct_range (zWordCode Y) (centreKappa Y)
  have hin : ∀ B, EndMoment.channel (fun a : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) B =
      EndMoment.channel (fun a : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w)
        (∑ r, Y.wvPin r * B * Y.wvPin r) := fun B =>
    Y.centreTurn_channel_pinCut (zWordCode Y).he (centreKappa Y) (zWordCode Y).embR hrange B
  have hL : ∀ a, EndMoment.channel (fun z : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w z • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w)
        (cellLegRChart Y Y.jHostChartW a) =
      cellLegRChart Y (((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW) ≫ Y.jHostChartW) a := fun a =>
    Y.channel_legR_of_turnClosure (zWordCode Y).he (centreKappa Y) (zWordCode Y).embR hrange _
      (Y.endOnWireMap_actual) (Y.turn_cellEndCutPass) a
  have hR : (Y.rawLegVec)ᴴ * Y.rawLegVec * fineChartRd Y = fineChartRd Y := by
    rw [Y.rawLegVec_gram, Y.strandGram_fineChartRd]
  have hm : ∀ s (z : (zWordCode Y).codeR.H), Y.wvPin s *
      (∑ w, (zWordCode Y).embR w z • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) =
      ∑ w, pinCutCoeff (K := (zWordCode Y).codeR) (zWordCode Y).embR s w z •
        (∑ w', (zWordCode Y).embR w' w • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w') := fun s z =>
    pin_slide_of_range (K := (zWordCode Y).codeR) Y.wvPin (Y.wvPin_mul_ite)
      (centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf)
      (fun p v => (congrArg (· * centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf (p, v))
        (Y.wvPin_eq_pinBlock p)).trans (centreTurnAct_out Y (zWordCode Y).he (centreKappa Y) p v))
      (zWordCode Y).embR hrange s z
  have hc : ∀ (B : Matrix (Fin q) (Fin q) ℂ) s, Y.wvPin s *
      EndMoment.channel (fun a : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) B =
      EndMoment.channel (fun a : (zWordCode Y).codeR.H =>
        ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) B * Y.wvPin s :=
    fun B s => EndMoment.pin_slide _ (Y.wvPin s) (pinCutCoeff (K := (zWordCode Y).codeR) (zWordCode Y).embR s)
      (Y.wvPin_herm s) (pinCutCoeff_herm _ s) (hm s) B
  have hD := EndMoment.channel_columns
    (fun a : (zWordCode Y).codeR.H =>
      ∑ w, (zWordCode Y).embR w a • centreTurnAct Y (centreKappa Y) (zWordCode Y).eOf w) (fun a => (Y.strandLeg a)ᵀ)
    (Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW)) (fineChartRd Y) Y.rawLegVec
    (fun a => by funext v; rfl) (Y.channel_wire_of_closure _ _ (Y.endOnWireMap_actual) hL)
  have ht := (Y.wvPin_trace_sq).trans Y.fineLabel_card.symm
  have key := EndMoment.channel_eq_of_chart _ Y.wvPin Y.wvPin_herm Y.wvPin_sum Y.wvPin_idem Y.wvPin_orth
    Y.rawLegVec (fineChartRd Y) _ (fineChartRd_gram Y) hR ht
    (Y.labelLegR (fineChartRd Y)) (Y.rawLegVec_mul_col (fineChartRd Y)) (fun y s => Y.wvPin_comm (fineChartRd Y) s y)
    hc hD hin X
  rw [key]

variable (hper : 2 < period) (Hg : CellLetterData Y Y.gradeWordCode Y.gradeLetterPasses)
  (Hz : CellLetterData Y (zWordCode Y) (centreLetterPasses Y)) (comp : Fin 2 → CellSortCode Y) (kc : Fin 2 → ℕ)
  (Dd : ∀ j, CellDiagData Y (Y.cellSorts Hg Hz comp (.comp j)).K (Y.cellSorts Hg Hz comp (.comp j)).Pw (kc j))

open scoped Notation.DtS Notation.AH Notation.KZ

/-- **The channel of the centre of the cell on every matrix of the leg** (Lemma 15.17(b); Section 15.12, Step 4): the
slices `A_z` of the centre on the first head letter satisfy, for every matrix `X` of the leg,
`Σ_z A_z X A_zᴴ = Σ_{y, y'} T(y, y') tr(ℓ_{y'}ᴴ X) ℓ_y`, with `ℓ` the orthonormal right legs of the labels of the
fine host and `T = U₀ᴴ D_W U₀` the end cut on the wire twin compressed to the labels. -/
theorem cellCentre_channel_all (L : CrossLaws (DtS)) (X : Matrix (Fin q) (Fin q) ℂ) :
    EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z) X =
      ∑ y, ∑ y', (Y.cellLabelEnd y y' * ((Y.cellLabelLeg y')ᴴ * X).trace) • Y.cellLabelLeg y := by
  have hin : ∀ B, EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z) B =
      EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z)
        (∑ r, Y.wvPin r * B * Y.wvPin r) := fun B =>
    Y.centreTurn_channel_pinCut (zWordCode Y).he (centreKappa Y) (DtS RNatSort.centre).emb
      (centreHeadAct_sortsD_range0 Y hper Hg Hz comp kc Dd) B
  have hL := fun a => Y.centreHead_channel_endOnWire hper Hg Hz comp kc Dd L a
  have hR : (Y.rawLegVec)ᴴ * Y.rawLegVec * fineChartRd Y = fineChartRd Y := by
    rw [Y.rawLegVec_gram, Y.strandGram_fineChartRd]
  have hc : ∀ (B : Matrix (Fin q) (Fin q) ℂ) s, Y.wvPin s *
      EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z) B =
      EndMoment.channel (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z) B * Y.wvPin s :=
    fun B s => EndMoment.pin_slide _ (Y.wvPin s) (wvPinSlideCoeff Y hper Hg Hz comp kc Dd L s) (Y.wvPin_herm s)
      (wvPin_slideCoeff_herm Y hper Hg Hz comp kc Dd L s) (wvPin_slide_centreHead Y hper Hg Hz comp kc Dd L s) B
  have hD := EndMoment.channel_columns
    (fun z => Codes.openedVec (K := KZ) (DtS RNatSort.centre).emb ((AH) 0) z) (fun a => (Y.strandLeg a)ᵀ)
    (Y.wireEndMat ((AWY).adjoint Y.probeRealW ≫ (endW) ≫ Y.probeRealW)) (fineChartRd Y) Y.rawLegVec
    (fun a => by funext v; rfl) (Y.channel_wire_of_closure _ _ (Y.endOnWireMap_actual) hL)
  have ht := (Y.wvPin_trace_sq).trans Y.fineLabel_card.symm
  have key := EndMoment.channel_eq_of_chart _ Y.wvPin Y.wvPin_herm Y.wvPin_sum Y.wvPin_idem Y.wvPin_orth
    Y.rawLegVec (fineChartRd Y) _ (fineChartRd_gram Y) hR ht
    (Y.labelLegR (fineChartRd Y)) (Y.rawLegVec_mul_col (fineChartRd Y)) (fun y s => Y.wvPin_comm (fineChartRd Y) s y)
    hc hD hin X
  rw [key]

end RNatCell

end SymPlGH.Evaluation.Odd.Record

/-! ### The channel of the slices of the bundle of the centre on every matrix of the leg -/

namespace SymPlGH.Paper.Section15Steps

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Fine
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Frames

variable {ι κ n Z Z' : Type} [Fintype ι] [Fintype κ] [Fintype n] [Fintype Z] [Fintype Z']

/-- **Two channels in frame form are equal** when the first frame is carried to the second by `W`,
`ℓ_y = Σ_h W(h, y) ℓ'_h`, and `W T Wᴴ = T'`. -/
theorem channel_eq_of_frames (A : Z → Matrix n n ℂ) (B : Z' → Matrix n n ℂ) (ℓ : ι → Matrix n n ℂ)
    (ℓ' : κ → Matrix n n ℂ) (T : Matrix ι ι ℂ) (T' : Matrix κ κ ℂ)
    (hA : ∀ X, ∑ z, A z * X * (A z)ᴴ = ∑ y, ∑ y', (T y y' * ((ℓ y')ᴴ * X).trace) • ℓ y)
    (hB : ∀ X, ∑ t, B t * X * (B t)ᴴ = ∑ h, ∑ h', (T' h h' * ((ℓ' h')ᴴ * X).trace) • ℓ' h)
    (W : Matrix κ ι ℂ) (hW : ∀ y, ℓ y = ∑ h, W h y • ℓ' h) (hT : W * T * Wᴴ = T') (X : Matrix n n ℂ) :
    ∑ z, A z * X * (A z)ᴴ = ∑ t, B t * X * (B t)ᴴ := by
  rw [hA, hB, ← hT]
  set c' : κ → ℂ := fun h' => ((ℓ' h')ᴴ * X).trace with hc'
  have hc : ∀ y', ((ℓ y')ᴴ * X).trace = ∑ h', star (W h' y') * c' h' := by
    intro y'
    rw [hW y', Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hterm : ∀ y y', (T y y' * ((ℓ y')ᴴ * X).trace) • ℓ y =
      ∑ h, ∑ h', (W h y * T y y' * star (W h' y') * c' h') • ℓ' h := by
    intro y y'
    rw [hc y', hW y, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [smul_smul, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    congr 1
    ring
  simp only [hterm]
  have hswap : ∀ (F : ι → ι → κ → κ → Matrix n n ℂ),
      ∑ y, ∑ y', ∑ h, ∑ h', F y y' h h' = ∑ h, ∑ h', ∑ y, ∑ y', F y y' h h' := by
    intro F
    calc ∑ y, ∑ y', ∑ h, ∑ h', F y y' h h' = ∑ y, ∑ h, ∑ y', ∑ h', F y y' h h' :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ h, ∑ y, ∑ y', ∑ h', F y y' h h' := Finset.sum_comm
      _ = ∑ h, ∑ y, ∑ h', ∑ y', F y y' h h' :=
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ h, ∑ h', ∑ y, ∑ y', F y y' h h' := Finset.sum_congr rfl fun h _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  rw [show (∑ y, ∑ y', (W h y * T y y' * star (W h' y') * c' h') • ℓ' h) =
      (∑ y, ∑ y', W h y * T y y' * star (W h' y') * c' h') • ℓ' h by simp only [Finset.sum_smul]]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  exact Finset.sum_comm

end Frames

section Bundle

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Structure

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (M : pair.ShoreMatrices C finite S.charts)
  {hl : (FramedCyclicPresentation.localPalette D period).leftOrder ∣ M.X.palette.leftOrder}
  {hr : (FramedCyclicPresentation.localPalette D period).rightOrder ∣ M.X.palette.rightOrder}
  (xfer : SymPlGH.Evaluation.Odd.Record.FineToLocal D period M.X hl hr)
  (roots : ∀ n ≤ q, ∃ root : D.presentation.field.K,
    D.presentation.field.complexEmbedding root = balancedCopyScale n)
  (conj : D.presentation.field.K →+* D.presentation.field.K)
  (keep : ∀ a, D.presentation.field.complexEmbedding (conj a) = star (D.presentation.field.complexEmbedding a))
  (positive : 0 < q) (d : FineCodeData M.X S.charts.right S.charts.left)
  {pc : (shoreFamily M).Tup bundleSort → ℂ}

/-- **The leg of a coordinate of the host on the dual leg**: `ℓ'_h = √f ĥᵀ`, read on `strType q [false]`. -/
def bundleHostLeg (h : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    Matrix (strType q [false]) (strType q [false]) ℂ :=
  ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) • legRead (lhH d h)ᵀ

/-- The pairing with the leg of a coordinate of the host is the coordinate of the transposed matrix of `V`. -/
theorem trace_bundleHostLeg_mul (h : FineCodeData.HostLabel pair.rightSupport pair.leftSupport)
    (K : Matrix (strType q [false]) (strType q [false]) ℂ) :
    ((bundleHostLeg M d h)ᴴ * K).trace =
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) * ((lhH d h)ᴴ * (vdMat K)ᵀ).trace := by
  rw [bundleHostLeg, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  congr 1
  conv_lhs => rw [← legRead_vdMat K]
  rw [legRead_conjTranspose, legRead_mul, trace_legRead]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- **The legs of the coordinates of the host are orthonormal**: `tr(ℓ'_hᴴ ℓ'_h') = δ(h, h')`. -/
theorem bundleHostLeg_orth (h h' : FineCodeData.HostLabel pair.rightSupport pair.leftSupport) :
    ((bundleHostLeg M d h)ᴴ * bundleHostLeg M d h').trace = if h = h' then 1 else 0 := by
  have hf := fnum_pos S.charts.right S.charts.left
  have hs : (((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ)) *
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) = fC pair := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hf.le]
  rw [bundleHostLeg, bundleHostLeg, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hs,
    legRead_conjTranspose, legRead_mul, trace_legRead]
  have e : (((lhH d h)ᵀ)ᴴ * (lhH d h')ᵀ).trace = ((lhH d h)ᴴ * lhH d h').trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact Finset.sum_comm
  rw [e, lhH_orth (S := S) d h h']
  split_ifs
  all_goals first | exact mul_inv_cancel₀ (fC_ne (S := S)) | simp

/-- **The channel of the slices of the labels of the bundle of the centre on every matrix of the dual leg**
(Lemma 15.69; Section 15.12, Step 4): `Σ_t ς_t K ς_tᴴ = Σ_{h, h'} E(h, h') tr(ℓ'_{h'}ᴴ K) ℓ'_h`, with `ℓ'_h = √f ĥᵀ`
the orthonormal legs of the coordinates of the host and `E` the end cut on the carrier of the host at the scale
`k² d_B`. -/
theorem centreBundleSlices_channel_all (lxfer : LocalToFine D period M.X hl hr) (hpc : IsPlace M bundleSort pc)
    (c : FineCut d) (K : Matrix (strType q [false]) (strType q [false]) ℂ) :
    ∑ t, centreBundleSlices M xfer roots conj keep positive d hpc t * K *
        (centreBundleSlices M xfer roots conj keep positive d hpc t)ᴴ =
      ∑ h, ∑ h', (PassedCarrier.mat (c.cEndCutPass (((c.vacuum.k : ℂ)) ^ 2 * (c.vacuum.V.dB : ℂ))) h h' *
        ((bundleHostLeg M d h')ᴴ * K).trace) • bundleHostLeg M d h := by
  set α : ℂ := ((Real.sqrt (centreScale M xfer roots conj keep positive d hpc) : ℝ) : ℂ)⁻¹ with hα
  have hs : α * star α = ((c.vacuum.k : ℂ)) ^ 2 * (c.vacuum.V.dB : ℂ) := by
    rw [← centreScale_inv_eq M xfer roots conj keep positive d hpc c]
    have hpos := centreScale_pos M xfer roots conj keep positive d hpc
    rw [hα, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le]
  rw [← hs]
  set σ := centreBundleSlices M xfer roots conj keep positive d hpc with hσ
  have hΦ : (∑ t, σ t * K * (σ t)ᴴ)ᵀ =
      legRead (hatV (lhH d) (PassedCarrier.mat (c.cEndCutPass (α * star α)) *ᵥ
        coefV (lhH d) (fC pair) (vdMat K)ᵀ)) := by
    have h1 := liftDualSlices_channel_closed_transpose hpc (centreBundle M xfer roots conj keep positive d hpc).base
      (longerHostHyps M xfer roots conj keep positive d bundleSort hpc
        (centreBundle M xfer roots conj keep positive d hpc).X) α
      (centreHat M xfer roots conj keep positive d hpc) K
    rw [hσ]
    unfold centreBundleSlices
    rw [h1]
    refine congrArg legRead ?_
    simp only [hostLegMat_block_dualLeg xfer roots conj keep positive lxfer hpc
      (centreBundle M xfer roots conj keep positive d hpc).X K,
      centre_block_hat M xfer roots conj keep positive d hpc c, centreHat_eq M xfer roots conj keep positive d hpc]
    exact (hatV_cEndCutPass (S := S) c (α * star α) (centreInclH M xfer roots conj keep positive d hpc)
      (centreInclH_iso M xfer roots conj keep positive d hpc)
      (centreInclH_proj M xfer roots conj keep positive d hpc c) _).symm
  have hf := fnum_pos S.charts.right S.charts.left
  have hsq : (((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ)) *
      ((Real.sqrt (fnum pair.rightSupport pair.leftSupport) : ℝ) : ℂ) = fC pair := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hf.le]
  rw [← Matrix.transpose_transpose (∑ t, σ t * K * (σ t)ᴴ), hΦ, legRead_transpose]
  simp only [trace_bundleHostLeg_mul]
  simp only [hatV, Matrix.transpose_sum, Matrix.transpose_smul, ← legRead_sum, ← legRead_smul, Matrix.mulVec,
    dotProduct, coefV, bundleHostLeg, Finset.sum_smul, smul_smul]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
  congr 1
  rw [← hsq]
  ring

end Bundle

end SymPlGH.Paper.Section15Steps
