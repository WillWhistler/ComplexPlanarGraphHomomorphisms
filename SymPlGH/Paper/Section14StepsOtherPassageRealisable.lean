module

public import SymPlGH.Paper.Section14StepsOtherPassageChannel
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire
public import SymPlGH.Paper.Section14StepsFiveWireSourceCrossing
public import SymPlGH.Paper.Section14StepsWeightRealisable
public import SymPlGH.Paper.Section14StepsChannelWire

@[expose] public section

attribute [local simp] Function.swap

/-!
# The map `Ψ` of the passage of the other colour is a channel (Section 14.6, Lemma 14.17 (f))

For a wire `V` passed by a wire `𝕐` through realisable passages `f₁`, `f₂` (with `f₁^*` realisable), and a
realisable Stinespring isometry `S` of a family `H` on `V` with the auxiliary wire `K`:

* `stinespring_passage_bank` : the map `V → V ⊗ (𝕐 ⊗ (K ⊗ 𝕐^∨))` that inserts the cup `s` of `𝕐` after `V`,
  passes `𝕐` back through `V` by `f₁^*`, applies `S` and passes `𝕐` through `V` by `f₂` is realisable; it is the
  Stinespring isometry of the family `∑_{y'} P_{yy'}[f₂] H_k P_{ŷy'}[f₁]^*`.
* `isChannel_kapFamilyW` (**Lemma 14.17 (f)**, the channel `Ψ`): at the datum, with the left colour wire `V`,
  the right colour wire passing it by the crossings of `C^{∘(-u)}` and `C^{∘(-u')}`, and a channel whose map is
  that of the family `W E_g` of a displacement wire `𝕄`, the family `n^{-1/2} κ_{ŷy}(W E_g)` is a channel.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsOtherPassageRealisable

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannel
  SymPlGH.Paper.StepsOtherColour SymPlGH.Paper.StepsRuns SymPlGH.Paper.StepsOtherPassageChannel
open scoped Kronecker ComplexConjugate

section Generic

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {X : Type} [Fintype X] [DecidableEq X] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The Stinespring isometry of the sandwiched family is realisable.** -/
theorem stinespring_passage_bank (V : FramedWire D X) (Vr : FramedWire D Y) {f₁ f₂ : Matrix (X × Y) (Y × X) ℂ}
    (h₁ : f₁ᴴ ∈ D.neutralCodeMapBank (Fin.append V.word Vr.word) (Fin.append Vr.word V.word)
      (orderedProductChart V.chart Vr.chart) (orderedProductChart Vr.chart V.chart))
    (h₂ : RealisablePassage Vr V f₂) {Mk : Type} [Fintype Mk] [DecidableEq Mk] {H : Mk → Matrix X X ℂ}
    (K : FramedWire D Mk) (hS : Realisable V (V.prodWire K) (stinespring H)) :
    Realisable V (V.prodWire (Vr.prodWire (K.prodWire Vr.dual)))
      (stinespring (fun p : Y × (Mk × Y) => ∑ y', passageBlock f₂ p.1 y' * H p.2.1 * (passageBlock f₁ p.2.2 y')ᴴ)) := by
  -- the cup of `𝕐` after `V`
  have cup := Vr.cupS_holds
  unfold FramedWire.cupS at cup
  have cup' : (Matrix.of fun μ (_ : Unit) => (coordCup : Matrix (Y × Y) Unit ℂ) μ ()) ∈
      D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Vr.matrices.word emptyPacketChart Vr.matrices.chart := by
    exact cup
  have S1 := SymPlGH.Paper.StepsBaseVectorMap.insert_bank V Vr.matrices cup'
  have S1' := bank_assocOutputLeft S1
  -- the passage `f₁^*`
  have S2 := D.neutralCodeMapBank_parallel h₁ Vr.dual.unit
  have T2 := D.neutralCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ V.iso Vr.iso) (show Vr.dualChartᴴ * Vr.dualChart = 1 from Vr.dual.iso)]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h])
    S1' S2
  -- the Stinespring isometry of `H`
  have S3 := D.neutralCodeMapBank_parallel (bank_assocOutputLeft (D.neutralCodeMapBank_parallel Vr.unit hS))
    Vr.dual.unit
  have T3 := D.neutralCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _ Vr.iso V.iso) Vr.dual.iso]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h])
    T2 S3
  -- the passage `f₂`
  have S4 := D.neutralCodeMapBank_parallel (D.neutralCodeMapBank_parallel h₂ K.unit) Vr.dual.unit
  have T4 := D.neutralCodeMapBank_series
    (by rw [orderedProductChart_isometry _ _ (orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ Vr.iso V.iso) K.iso) Vr.dual.iso]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h])
    T3 S4
  have T5 := D.neutralCodeMapBank_assocOutputRight (D.neutralCodeMapBank_assocOutputRight T4)
  unfold Realisable
  convert T5 using 1
  · rfl
  ext ⟨x', y, k, yh⟩ x
  simp only [stinespring, Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, id, conjTranspose_apply, passageBlock, coordCup]
  simp only [mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Generic

section Datum

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The blocks of the crossing of `C^{∘(-a)}`**: `P_{yy'}[c_{-a}] = P'^{(a)}_{y'y}`, for entries of absolute
value one. -/
theorem passageBlock_crossing_neg {C : Matrix ι ι ℂ} {a : ℤ} (hneg : ∀ x y, pw C (-a) x y = star (pw C a x y))
    (y y' : ι) : passageBlock (crossing C (-a)) y y' = Pp C a a y' y := by
  ext ξ ξ'
  simp only [passageBlock, crossing, coef, Pp, sig, Matrix.of_apply, hneg, map_mul, map_inv₀, map_natCast]
  simp only [Complex.star_def, Complex.conj_conj]
  ring

/-- **The blocks of the adjoint of the crossing of `C^{∘a}`**, the passage of the left colour through the right
colour wire: `P_{xx'}[c_a^*] = P'^{(a)}_{x'x}` formed with `Cᵀ`. -/
theorem passageBlock_crossing_adj (C : Matrix ι ι ℂ) (a : ℤ) (x x' : ι) :
    passageBlock (crossing C a)ᴴ x x' = Pp Cᵀ a a x' x := by
  ext ξ ξ'
  simp only [passageBlock, conjTranspose_apply, crossing, coef, Pp, sig, Matrix.of_apply, pw_transpose,
    Matrix.transpose_apply, star_mul', star_inv₀, Complex.star_def, Complex.conj_conj, Complex.conj_natCast]
  simp only [map_mul, Complex.conj_conj]
  ring

theorem kraus_comp_equiv {J J' : Type} [Fintype J] [Fintype J'] (e : J ≃ J') (F : J' → Matrix ι ι ℂ)
    (X : Matrix ι ι ℂ) : kraus (F ∘ e) X = kraus F X := by
  simp only [kraus]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The family `c • κ_{ŷy}(F_k)`, indexed by `((ŷ, y), k)`, as a sandwiched family. -/
theorem kap_sandwich {L : Type} (C : Matrix ι ι ℂ) (u u' : ℤ) (c : ℂ) (F : L → Matrix ι ι ℂ) :
    (fun p : (ι × ι) × L => c • kap C u u' p.1.1 p.1.2 (F p.2)) =
      fun p => ∑ m, (c • Pp C u u m p.1.2) * F p.2 * Pp C u' u' m p.1.1 := by
  funext p
  simp only [kap, Finset.smul_sum, Matrix.smul_mul]

end Datum

section Channel

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} (D : FramedProductData P R)

local notation "emb" => D.presentation.field.complexEmbedding

/-- **Lemma 14.17 (f), the channel `Ψ`**: for a displacement wire `𝕄 = W 𝒜` of the left side, read off a channel
on the left colour wire whose map is that of the family `W E_g`, and odd `u, u'`, the family
`n^{-1/2} κ_{ŷy}(W E_g)` is a channel on the left colour wire: its Stinespring isometry passes the right colour
back through the colour wire by the crossing of `C^{∘(-u')}`, applies the channel of `𝕄` and passes it through by
the crossing of `C^{∘(-u)}`. -/
theorem isChannel_kapFamilyW (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (had : (blockMatrix D).IsHadamard) {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod)
    (hu' : u'.natAbs.Coprime phasePeriod) (hU : (pw (blockMatrix D) u).IsHadamard)
    (hU' : (pw (blockMatrix D) u').IsHadamard) {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D lc) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    IsChannel D (controlWire D lc) (kapFamilyW M (blockMatrix D) u u') := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨Mk, _, _, H, K, hS, hkH⟩ := hG.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have c1 := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had (a := -u') (by rwa [Int.natAbs_neg])
  have c1a := D.neutralCodeMapBank_adjoint mirror edges left right c1
  have c2 := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had (a := -u) (by rwa [Int.natAbs_neg])
  have T := stinespring_passage_bank (controlWire D lc) (controlWire D rc) c1a c2 K hS
  set c : ℂ := (sqd (Fintype.card (Fin q)))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (sqd_ne_zero' Fintype.card_ne_zero)
  have T' := D.neutralCodeMapBank_smul T c hc
  have hb2 : ∀ y y', passageBlock (crossing (blockMatrix D) (-u)) y y' = Pp (blockMatrix D) u u y' y :=
    passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u)
  have hb1 : ∀ yh y', (passageBlock (crossing (blockMatrix D) (-u')) yh y')ᴴ = Pp (blockMatrix D) u' u' y' yh :=
    fun yh y' => by rw [passageBlock_crossing_neg (StepsWeightRealisable.pw_neg D had u'), StepsBaseVector.Pp_herm]
  refine ⟨⟨_, inferInstance, inferInstance, fun p => c • ∑ y', passageBlock (crossing (blockMatrix D) (-u)) p.1 y' *
    H p.2.1 * (passageBlock (crossing (blockMatrix D) (-u')) p.2.2 y')ᴴ,
    (controlWire D rc).prodWire (K.prodWire (controlWire D rc).dual), ?_, ?_⟩,
    kapFamilyW_unital M hU hU', kapFamilyW_tp M hU hU', kapFamilyW_ones M hU hU'⟩
  · unfold Realisable at T' ⊢
    convert T' using 1
    ext p x
    simp [stinespring]
  · intro X
    let e : ((Fin q) × (Fin q)) × Mk ≃ (Fin q) × (Mk × (Fin q)) :=
      ⟨fun p => (p.1.2, (p.2, p.1.1)), fun p => ((p.2.2, p.1), p.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← kraus_comp_equiv e]
    have h1 : (fun p : (Fin q) × (Mk × (Fin q)) => c • ∑ y', passageBlock (crossing (blockMatrix D) (-u)) p.1 y' *
        H p.2.1 * (passageBlock (crossing (blockMatrix D) (-u')) p.2.2 y')ᴴ) ∘ e =
        fun p => c • kap (blockMatrix D) u u' p.1.1 p.1.2 (H p.2) := by
      funext p
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hb1, hb2, kap]
    rw [h1, kap_sandwich]
    rw [← kraus_comp_equiv (Equiv.prodAssoc (Fin q) (Fin q) (Fin r)) (kapFamilyW M (blockMatrix D) u u')]
    have h2 : kapFamilyW M (blockMatrix D) u u' ∘ Equiv.prodAssoc (Fin q) (Fin q) (Fin r) =
        fun p => c • kap (blockMatrix D) u u' p.1.1 p.1.2 (M.W * A.E p.2) := rfl
    rw [h2, kap_sandwich (blockMatrix D) u u' c (fun g => M.W * A.E g)]
    have hFG : ∀ Y, kraus H Y = kraus (fun g => M.W * A.E g) Y := fun Y => (hkH Y).trans (hk Y)
    have hs := kraus_sandwich (J := Fin q × Fin q) (Q := Fin q) (fun j m => c • Pp (blockMatrix D) u u m j.2)
      (fun j m => Pp (blockMatrix D) u' u' m j.1) hFG X
    exact hs

/-- **Lemma 14.17 (f), the passage of the other colour, for the left side**: at finite type at the four legs of
the left colour wire, for the algebra `𝒜` of the side and a displacement wire `𝕄` read off a channel whose map is
that of `W E_g`, the maps `κ^{(u,u')}_{ŷy}` carry `𝕄` into itself. -/
theorem kap_mem_left (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (had : (blockMatrix D).IsHadamard) (finite : FiniteAt D (controlWire D lc).matricesWord) {u u' : ℤ}
    (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (pw (blockMatrix D) u).IsHadamard) (hU' : (pw (blockMatrix D) u').IsHadamard) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (hA : SymPlGH.Paper.StepsChannelWire.IsSideAlgebra D (controlWire D lc) A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D lc) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X)
    (yh y : Fin q) (g : Fin r) :
    kap (blockMatrix D) u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hK := isChannel_kapFamilyW D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides torsion
    phaseTorsion had hu hu' hU hU' M hG hk
  exact kap_mem_of_normal M hU hU' (hK.finitePowerRays_psi period periodPositive torsion finite)
    (hA.1 _ _ hK) yh y g

/-- **Lemma 14.17 (f), the channel `Ψ`, for the right side**: for a displacement wire `𝕄 = W 𝒜` of the right
side, read off a channel on the right colour wire whose map is that of `W E_g`, and odd `u, u'`, the family
`n^{-1/2} κ_{x̂x}(W E_g)` formed with `Cᵀ` is a channel on the right colour wire: its Stinespring isometry passes
the left colour back through the colour wire by the crossing of `C^{∘u'}`, applies the channel of `𝕄` and passes
it through by the adjoint of the crossing of `C^{∘u}`. -/
theorem isChannel_kapFamilyW_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (had : (blockMatrix D).IsHadamard) {u u' : ℤ} (hu : u.natAbs.Coprime phasePeriod)
    (hu' : u'.natAbs.Coprime phasePeriod) (hU : (pw (blockMatrix D)ᵀ u).IsHadamard)
    (hU' : (pw (blockMatrix D)ᵀ u').IsHadamard) {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D rc) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X) :
    IsChannel D (controlWire D rc) (kapFamilyW M (blockMatrix D)ᵀ u u') := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  obtain ⟨Mk, _, _, H, K, hS, hkH⟩ := hG.aux
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement period periodPositive torsion
  have c1 := realisablePassage_crossing' D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had (a := u') hu'
  have c1a := c1
  unfold RealisablePassage at c1a
  rw [← conjTranspose_conjTranspose (crossing (blockMatrix D) u')] at c1a
  have c2 := D.neutralCodeMapBank_adjoint mirror edges left right (realisablePassage_crossing' D positive lc rc
    periodPositive phasePositive dvd leftDivides rightDivides torsion phaseTorsion had (a := u) hu)
  have T := stinespring_passage_bank (controlWire D rc) (controlWire D lc) c1a c2 K hS
  set c : ℂ := (sqd (Fintype.card (Fin q)))⁻¹ with hcdef
  have hc : c ≠ 0 := inv_ne_zero (sqd_ne_zero' Fintype.card_ne_zero)
  have T' := D.neutralCodeMapBank_smul T c hc
  have hb2 : ∀ y y', passageBlock (crossing (blockMatrix D) u)ᴴ y y' = Pp (blockMatrix D)ᵀ u u y' y :=
    passageBlock_crossing_adj _ u
  have hb1 : ∀ yh y', (passageBlock (crossing (blockMatrix D) u')ᴴ yh y')ᴴ = Pp (blockMatrix D)ᵀ u' u' y' yh :=
    fun yh y' => by rw [passageBlock_crossing_adj, StepsBaseVector.Pp_herm]
  refine ⟨⟨_, inferInstance, inferInstance, fun p => c • ∑ y', passageBlock (crossing (blockMatrix D) u)ᴴ p.1 y' *
    H p.2.1 * (passageBlock (crossing (blockMatrix D) u')ᴴ p.2.2 y')ᴴ,
    (controlWire D lc).prodWire (K.prodWire (controlWire D lc).dual), ?_, ?_⟩,
    kapFamilyW_unital M hU hU', kapFamilyW_tp M hU hU', kapFamilyW_ones M hU hU'⟩
  · unfold Realisable at T' ⊢
    convert T' using 1
    ext p x
    simp [stinespring]
  · intro X
    let e : ((Fin q) × (Fin q)) × Mk ≃ (Fin q) × (Mk × (Fin q)) :=
      ⟨fun p => (p.1.2, (p.2, p.1.1)), fun p => ((p.2.2, p.1), p.2.1), fun _ => rfl, fun _ => rfl⟩
    rw [← kraus_comp_equiv e]
    have h1 : (fun p : (Fin q) × (Mk × (Fin q)) => c • ∑ y', passageBlock (crossing (blockMatrix D) u)ᴴ p.1 y' *
        H p.2.1 * (passageBlock (crossing (blockMatrix D) u')ᴴ p.2.2 y')ᴴ) ∘ e =
        fun p => c • kap (blockMatrix D)ᵀ u u' p.1.1 p.1.2 (H p.2) := by
      funext p
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, hb1, hb2, kap]
    rw [h1, kap_sandwich]
    rw [← kraus_comp_equiv (Equiv.prodAssoc (Fin q) (Fin q) (Fin r)) (kapFamilyW M (blockMatrix D)ᵀ u u')]
    have h2 : kapFamilyW M (blockMatrix D)ᵀ u u' ∘ Equiv.prodAssoc (Fin q) (Fin q) (Fin r) =
        fun p => c • kap (blockMatrix D)ᵀ u u' p.1.1 p.1.2 (M.W * A.E p.2) := rfl
    rw [h2, kap_sandwich (blockMatrix D)ᵀ u u' c (fun g => M.W * A.E g)]
    have hFG : ∀ Y, kraus H Y = kraus (fun g => M.W * A.E g) Y := fun Y => (hkH Y).trans (hk Y)
    have hs := kraus_sandwich (J := Fin q × Fin q) (Q := Fin q) (fun j m => c • Pp (blockMatrix D)ᵀ u u m j.2)
      (fun j m => Pp (blockMatrix D)ᵀ u' u' m j.1) hFG X
    exact hs

/-- **Lemma 14.17 (f), the passage of the other colour, for the right side**: the maps `κ^{(u,u')}_{x̂x}` formed
with `Cᵀ` carry a displacement wire of the right side, read off a channel whose map is that of `W E_g`, into
itself. -/
theorem kap_mem_right (positive : 0 < q)
    (lc : CheckerboardEncoderControl D.residuePalette false ⟨Sum.inl, Sum.inl_injective⟩ emb)
    (rc : CheckerboardEncoderControl D.residuePalette true (FieldReaderCycle.rightCarryColour q q) emb)
    {period phasePeriod : ℕ} (periodPositive : 0 < period) (phasePositive : 0 < phasePeriod)
    (dvd : phasePeriod ∣ period)
    (leftDivides : D.residuePalette.leftOrder ∣ period) (rightDivides : D.residuePalette.rightOrder ∣ period)
    (torsion : ∀ i j, D.presentation.block i j ^ period = 1)
    (phaseTorsion : ∀ i j, D.presentation.block i j ^ phasePeriod = 1)
    (had : (blockMatrix D).IsHadamard) (finite : FiniteAt D (controlWire D rc).matricesWord) {u u' : ℤ}
    (hu : u.natAbs.Coprime phasePeriod) (hu' : u'.natAbs.Coprime phasePeriod)
    (hU : (pw (blockMatrix D)ᵀ u).IsHadamard) (hU' : (pw (blockMatrix D)ᵀ u').IsHadamard) {r d : ℕ} [NeZero r]
    {A : SideAlgebra (Fin q) r d} (hA : SymPlGH.Paper.StepsChannelWire.IsSideAlgebra D (controlWire D rc) A)
    (M : DisplacementWire A) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix (Fin q) (Fin q) ℂ}
    (hG : IsChannel D (controlWire D rc) G) (hk : ∀ X, kraus G X = kraus (fun g => M.W * A.E g) X)
    (yh y : Fin q) (g : Fin r) :
    kap (blockMatrix D)ᵀ u u' yh y (basis M g) ∈ Submodule.span ℂ (Set.range (basis M)) := by
  have : Nonempty (Fin q) := ⟨⟨0, positive⟩⟩
  have hK := isChannel_kapFamilyW_right D positive lc rc periodPositive phasePositive dvd leftDivides rightDivides
    torsion phaseTorsion had hu hu' hU hU' M hG hk
  exact kap_mem_of_normal M hU hU' (hK.finitePowerRays_psi period periodPositive torsion finite)
    (hA.1 _ _ hK) yh y g

end Channel

end SymPlGH.Paper.StepsOtherPassageRealisable
