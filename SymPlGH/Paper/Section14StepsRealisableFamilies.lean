module

public import SymPlGH.Paper.Section14StepsRealisableParts
public import SymPlGH.Paper.Section14StepsDisplacementChannel

/-!
# The expectation of a side is a channel (Section 14.6, Lemma 14.17, the channel `Φ ∘ E_s`)

The least realisable expectation `E_s(X) = ∑_g E_g X E_g` of the colour wire of a side is a channel: its Choi
operator `Ch` is realisable and equal to `t Q` for an orthogonal projection `Q` (Lemma 13.1), so the
matrices `H_k(z, x) = Ch(k, (z, x)) / √t` are a Kraus expression of `E_s` (they have the same Choi operator,
`kraus_eq_of_choi`), and their Stinespring map is `Ch` with one leg bent by a cup (`isChannel_sideE`). With
`IsChannel.comp`, `Φ ∘ E_s` (the Kraus family `compFamily`) is a channel for every channel `Φ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsFiveWire

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannelBridge
open scoped Kronecker ComplexOrder ComplexConjugate

/-- **Two Kraus families with one Choi operator express one map.** -/
theorem kraus_eq_of_choi {ι M N : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Fintype N]
    [DecidableEq N] {H : M → Matrix ι ι ℂ} {K : N → Matrix ι ι ℂ} (h : choi H = choi K) (X : Matrix ι ι ℂ) :
    kraus H X = kraus K X := by
  have form : ∀ {J : Type} [Fintype J] [DecidableEq J] (F : J → Matrix ι ι ℂ) (a b : ι),
      kraus F X a b = ∑ e, ∑ c, choi F (a, c) (b, e) * X c e := by
    intro J _ _ F a b
    simp only [kraus, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, choi, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  ext a b
  rw [form, form, h]

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)
variable {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
  (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)

/-- **The expectation of the side is a channel.** -/
theorem isChannel_sideE [Nonempty (Fin q)] (finite : FiniteAt D (neutralChannelWord side)) {r d : ℕ} [NeZero r]
    (A : SideAlgebra (Fin q) r d) {E : Matrix (Fin q × Fin q) (Fin q × Fin q) ℂ}
    (hE : SupportedAnchoredExpectation (I := Fin q) D.residuePalette (neutralChannelWord side) 0
      (orderedProductChart (controlWire D c).chart (controlWire D c).chart) E) (hsop : sop A.E = E) :
    IsChannel D (controlWire D c) A.E := by
  classical
  set V := controlWire D c
  have Eh : ∀ g, (A.E g)ᴴ = A.E g := fun g => StepsCommutant.E_herm A g
  have iso := V.iso
  have cup := wireCup_mem_bank_of_copy iso (controlWire_copy_current D c) (controlWire_ones_current D c)
  have cap := wireCap_mem_bank_of_copyAdj V.chart iso (controlWire_copyAdj_current D c)
  have chM := adjacentChoi_mem_bank_of_wireCup V.chart iso (controlWire_wire_current D c) cup cap hE.placed
  have pos : (adjacentChoiOperator E).PosSemidef := by
    obtain ⟨Z, _, U, m, _, read⟩ := hE.kraus
    rw [read]; exact adjacentChoiOperator_normalizedGramChannel_posSemidef U m
  have nz : adjacentChoiOperator E ≠ 0 := by
    intro h0
    have hz : E = 0 := by
      ext p q'
      have := congrFun (congrFun h0 (p.2, q'.2)) (p.1, q'.1)
      simpa [adjacentChoiOperator] using this
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (Fin q))
    have := congrFun hE.identity (x₀, x₀)
    rw [hz, zero_mulVec] at this
    simp [SymPlGH.ChannelProjection.entries] at this
  have pairIso := orderedProductChart_isometry _ _ iso iso
  obtain ⟨t, ht, Q, Qh, Qi, -, hQ, -⟩ := D.residuePalette.exists_supportedPsdProjection
    (orderedProductChart V.chart V.chart) (by convert pairIso) _ pos nz chM finite
  set Ch := adjacentChoiOperator E with hChdef
  set s : ℂ := (((Real.sqrt t)⁻¹ : ℝ) : ℂ) with hs
  let H : Fin q × Fin q → Matrix (Fin q) (Fin q) ℂ := fun k => Matrix.of fun z x => s * Ch k (z, x)
  -- the Kraus expression
  have Chh : Chᴴ = Ch := by rw [hQ, conjTranspose_smul, Qh.eq, Complex.star_def, Complex.conj_ofReal]
  have ChCh : Ch * Ch = (t : ℂ) • Ch := by
    rw [hQ, Matrix.smul_mul, Matrix.mul_smul, Qi.eq, smul_smul]
  have ss : s * star s * (t : ℂ) = 1 := by
    rw [hs, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_one]
    congr 1
    have h1 := Real.mul_self_sqrt ht.le
    have h2 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
    field_simp; linarith
  have choiH : choi H = choi A.E := by
    ext p p'
    have e1 : choi A.E p p' = Ch p' p := by
      rw [hChdef, ← hsop]
      simp only [choi, adjacentChoiOperator, sop, Matrix.of_apply, Complex.star_def]
    rw [e1]
    have e2 := congrFun (congrFun ChCh p') p
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at e2
    simp only [choi, H, Matrix.of_apply, star_mul']
    have e3 : ∀ k, star (Ch k p') = Ch p' k := by
      intro k
      have := congrFun (congrFun Chh p') k
      rw [conjTranspose_apply] at this; exact this
    simp only [e3]
    calc ∑ k, s * Ch k (p.1, p.2) * (star s * Ch p' k) = (s * star s) * ∑ k, Ch p' k * Ch k p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = Ch p' p := by rw [e2, ← mul_assoc, ss, one_mul]
  -- the Stinespring map
  have cupV := V.cupS_holds
  unfold FramedWire.cupS at cupV
  rw [controlWire_dualChart] at cupV
  have U1 := D.neutralCodeMapBank_parallel cupV V.unit
  have U2 := D.neutralCodeMapBank_assocOutputRight U1
  have U3 := D.neutralCodeMapBank_parallel V.unit (neutral_of_current D chM)
  have mid : (orderedProductChart V.chart (orderedProductChart V.chart V.chart))ᴴ *
      orderedProductChart V.chart (orderedProductChart V.chart V.chart) = 1 :=
    orderedProductChart_isometry _ _ iso pairIso
  have U4 := D.neutralCodeMapBank_series (by convert mid) U2 U3
  have U5 := bank_recast U4 (show V.len = 0 + V.len by omega) rfl ?_ rfl
    ⟨fun x : Fin q => ((), x), fun p => p.2, fun _ => rfl, fun _ => rfl⟩ (Equiv.refl _) ?_ ?_
    (u' := V.word) (A' := V.chart) (v' := (V.prodWire (V.prodWire V)).word)
    (B' := (V.prodWire (V.prodWire V)).chart)
  · have s0 : s ≠ 0 := by
      rw [hs, Complex.ofReal_ne_zero]; exact inv_ne_zero (Real.sqrt_pos.mpr ht).ne'
    have U6 := D.neutralCodeMapBank_smul U5 s s0
    refine ⟨⟨Fin q × Fin q, inferInstance, inferInstance, H, V.prodWire V, ?_, kraus_eq_of_choi choiH⟩, ?_, ?_, ?_⟩
    · have e : s • (((1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ Ch) * ((coordCup : Matrix (Fin q × Fin q) Unit ℂ) ⊗ₖ
          (1 : Matrix (Fin q) (Fin q) ℂ)).submatrix (Equiv.prodAssoc (Fin q) (Fin q) (Fin q)).symm id).submatrix
          (Equiv.refl _) (fun x : Fin q => ((), x)) = stinespring H := by
        ext ⟨z, k⟩ x
        simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.refl_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, coordCup, Matrix.of_apply,
          Equiv.prodAssoc_symm_apply, id, stinespring, H, smul_eq_mul, Fintype.sum_unique]
        simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
      rw [← e]; exact U6
    · simp only [Eh, A.orth, if_pos rfl]; simpa using A.sum_one
    · simp only [Eh, A.orth, if_pos rfl]; simpa using A.sum_one
    · have sand : ∀ M : Matrix (Fin q) (Fin q) ℂ, ∀ x y,
          (M * (StepsChannel.ones : Matrix (Fin q) (Fin q) ℂ) * Mᴴ : Matrix (Fin q) (Fin q) ℂ) x y = (M *ᵥ fun _ => (1 : ℂ)) x * star ((M *ᵥ fun _ => (1 : ℂ)) y) := by
        intro M x y
        simp only [Matrix.mul_apply, StepsChannel.ones, Matrix.of_apply, mul_one, conjTranspose_apply, mulVec, dotProduct,
          Finset.sum_mul, star_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      ext x y
      simp only [kraus, Matrix.sum_apply, sand, StepsDisplacement.E_mulVec_one (A := A)]
      simp only [StepsChannel.ones, Matrix.of_apply]
      rw [Finset.sum_eq_single 0 (fun g _ hg => by simp [hg]) (by simp)]
      simp
  · funext i; simp
  · ext pins x
    simp only [Matrix.submatrix_apply, Equiv.coe_fn_mk, oPC_apply, emptyPacketChart, Matrix.of_apply, one_mul]
    congr 1; funext k; show pins (Fin.cast _ (Fin.natAdd 0 k)) = pins k; congr 1; apply Fin.ext; simp
  · ext pins x; rfl


/-- **`Φ ∘ E_s` is a channel** (the Kraus family `compFamily`). -/
theorem isChannel_compFamily {ι : Type} [Fintype ι] [DecidableEq ι] {l' r' : ℕ} {P' : Presentation l' r'}
    {R' : ResiduePalette P'} {D' : FramedProductData P' R'} {V : FramedWire D' ι} {r d : ℕ} [NeZero r]
    (A : SideAlgebra ι r d) (hE : IsChannel D' V A.E) {L : Type} [Fintype L] [DecidableEq L]
    {G : L → Matrix ι ι ℂ} (hG : IsChannel D' V G) : IsChannel D' V (StepsCommutant.compFamily A G) :=
  hG.comp hE

end SymPlGH.Paper.StepsFiveWire
