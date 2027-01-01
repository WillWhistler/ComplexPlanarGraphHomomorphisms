module

public import SymPlGH.Paper.Section14StepsTransportChannel
public import SymPlGH.Paper.Section14StepsOtherPassageRealisable
public import SymPlGH.Paper.Section14StepsChannelConj
public import SymPlGH.Paper.Section14StepsTransportRight

/-!
# The target wire of the transport (Section 14.6, "Carrying a base vector past a wire", `The wire 𝕹')

Let the colour of a side pass a string `𝕏` by a realisable passage `f` with blocks `L_{xz} = P_{xz}[f]`, and let
`𝕄 = W 𝒜` be a displacement wire, read off a channel. The conjugate family `conj(W E_g)` is a channel on the same
side (`isChannel_conjWE`, Lemma 6.6). Letting `𝕏` pass round it gives the channel with the matrices
`|𝕏|^{-1/2} ∑_{μ'} P_{μμ'}[f^*] conj(W E_g) P_{μ''μ'}[f^*]^*` (`isChannel_sandwich`); they are the conjugates of
the matrices of `π(e_μ ⊗ W E_g)`, up to the factor `|𝕏|^{-1/2}`. The criterion on parts holds for this family
(`sandwich_crit_nonneg`, `sandwich_crit_vanish`), so its displacement wire `𝕹₁` exists, and the conjugates of the
matrix factors of `π(e_ν ⊗ X_g)` lie in `𝕹₁` (`exists_transport_target`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsChannelWire SymPlGH.Paper.StepsOtherPassageChannel SymPlGH.Paper.StepsOtherPassageRealisable
open scoped Kronecker ComplexConjugate ComplexOrder

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Proj

variable {Y : Type} [Fintype Y] [DecidableEq Y]

theorem trace_proj_mul {P Q : Matrix Y Y ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q) :
    trace (P * Q) = trace ((Q * P)ᴴ * (Q * P)) := by
  rw [conjTranspose_mul, hP, hQ, show P * Q * (Q * P) = P * (Q * Q) * P by simp only [Matrix.mul_assoc], hQ2,
    Matrix.trace_mul_cycle, hP2]

theorem trace_proj_mul_nonneg {P Q : Matrix Y Y ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (hQ : Qᴴ = Q)
    (hQ2 : Q * Q = Q) : 0 ≤ trace (P * Q) := by
  rw [trace_proj_mul hP hP2 hQ hQ2]
  exact (posSemidef_conjTranspose_mul_self _).trace_nonneg

theorem proj_mul_eq_zero {P Q : Matrix Y Y ℂ} (hP : Pᴴ = P) (hP2 : P * P = P) (hQ : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (h : trace (P * Q) = 0) : P * Q = 0 := by
  rw [trace_proj_mul hP hP2 hQ hQ2, trace_conjTranspose_mul_self_eq_zero_iff] at h
  rw [← hP, ← hQ, ← conjTranspose_mul, h, conjTranspose_zero]

end Proj

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
variable {f : Matrix (X × ι) (ι × X) ℂ} {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem conj_cX : conj (cX X) = cX X := Complex.conj_ofReal _

theorem cX_nonneg : 0 ≤ cX X := Complex.zero_le_real.mpr (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem cX_ne_zero [Nonempty X] : cX X ≠ 0 := by
  intro h
  have := cX_sq (X := X)
  rw [h, zero_mul, zero_mul] at this
  exact zero_ne_one this

/-- The vector of the criterion of the sandwiched family: `v_{(μ, g, μ'')} = |𝕏|^{-1/2} [g = 0] [μ = μ'']`. -/
def sandwichV (X : Type) [Fintype X] [DecidableEq X] (r : ℕ) [NeZero r] : X × (Fin r × X) → ℂ :=
  fun p => if p.2.1 = 0 ∧ p.1 = p.2.2 then cX X else 0

theorem sandwich_adj_mulVec_one (hb : CheckerboardBlockProjections f) (M : DisplacementWire A)
    (p : X × (Fin r × X)) :
    (sandwichFamily f (conjWE M) p)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (sandwichV X r p) • fun _ => (1 : ℂ) := by
  obtain ⟨μ, g, μ''⟩ := p
  rw [sandwich_adj, sandwich_mulVec_one hb (conjWE_adj_mulVec_one M)]
  simp only [sandwichV]
  by_cases hg : g = 0 <;> by_cases hm : μ = μ''
  · subst hm; simp [hg, conj_cX]
  · simp [hg, hm, Ne.symm hm]
  · simp [hg]
  · simp [hg]

theorem sandwich_crit_apply (hb : CheckerboardBlockProjections f) (M : DisplacementWire A) (x z : ι) :
    critMat (sandwichFamily f (conjWE M)) (sandwichV X r) x z =
      cX X * cX X * ∑ a, ∑ b, conjWE M 0 a b * trace (passageBlock f a x * passageBlock f b z) := by
  have inner : ∀ μ : X, (∑ g : Fin r, ∑ μ'' : X, conj (sandwichV X r (μ, g, μ'')) *
      sandwichFamily f (conjWE M) (μ, g, μ'') x z) = cX X * sandwichFamily f (conjWE M) (μ, 0, μ) x z := by
    intro μ
    rw [Fintype.sum_eq_single (0 : Fin r) (fun g hg => Finset.sum_eq_zero fun _ _ => by simp [sandwichV, hg])]
    rw [Fintype.sum_eq_single μ (fun μ'' hm => by simp [sandwichV, Ne.symm hm])]
    simp [sandwichV, conj_cX]
  simp only [critMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun μ _ => inner μ]
  simp only [sandwich_apply hb, Matrix.trace, Matrix.diag, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun μ _ => ?_
  ring

theorem conjWE_zero_apply (M : DisplacementWire A) (a b : ι) :
    conjWE M 0 a b = if A.part a = M.τ (A.part b) then (r : ℂ)⁻¹ else 0 := by
  rw [conjWE, Matrix.map_apply, WE_zero]
  split_ifs <;> simp

theorem conjWE_zero_nonneg (M : DisplacementWire A) (a b : ι) : 0 ≤ conjWE M 0 a b := by
  rw [conjWE_zero_apply]
  split_ifs
  · rw [show ((r : ℂ))⁻¹ = (((r : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg r))
  · exact le_rfl

theorem passageBlock_herm_eq (hb : CheckerboardBlockProjections f) (a x : ι) : (passageBlock f a x)ᴴ = passageBlock f a x :=
  (hb.hermitian a x).eq

theorem passageBlock_idem (hb : CheckerboardBlockProjections f) (a x : ι) :
    passageBlock f a x * passageBlock f a x = passageBlock f a x := by
  rw [hb.rowProduct, if_pos rfl]

theorem sandwich_crit_nonneg (hb : CheckerboardBlockProjections f) (M : DisplacementWire A) (x z : ι) :
    0 ≤ critMat (sandwichFamily f (conjWE M)) (sandwichV X r) x z := by
  rw [sandwich_crit_apply hb]
  refine mul_nonneg (mul_nonneg cX_nonneg cX_nonneg) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (conjWE_zero_nonneg M a b) ?_)
  exact trace_proj_mul_nonneg (passageBlock_herm_eq hb a x) (passageBlock_idem hb a x) (passageBlock_herm_eq hb b z) (passageBlock_idem hb b z)

theorem sandwich_crit_vanish [Nonempty X] (hb : CheckerboardBlockProjections f) (M : DisplacementWire A) (x z : ι)
    (h : critMat (sandwichFamily f (conjWE M)) (sandwichV X r) x z = 0) (p : X × (Fin r × X)) :
    sandwichFamily f (conjWE M) p x z = 0 := by
  rw [sandwich_crit_apply hb] at h
  have c0 : cX X * cX X ≠ 0 := mul_ne_zero cX_ne_zero cX_ne_zero
  have hs := (mul_eq_zero.mp h).resolve_left c0
  have nn : ∀ a b, 0 ≤ conjWE M 0 a b * trace (passageBlock f a x * passageBlock f b z) := fun a b =>
    mul_nonneg (conjWE_zero_nonneg M a b)
      (trace_proj_mul_nonneg (passageBlock_herm_eq hb a x) (passageBlock_idem hb a x) (passageBlock_herm_eq hb b z) (passageBlock_idem hb b z))
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => nn a b).mp hs
  rw [sandwich_apply hb]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_)
  by_cases hp : A.part a = M.τ (A.part b)
  · have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => nn a b).mp (h1 a (Finset.mem_univ _)) b
      (Finset.mem_univ _)
    rw [conjWE_zero_apply, if_pos hp] at h2
    have rn : ((r : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne r))
    have ht := (mul_eq_zero.mp h2).resolve_left rn
    rw [proj_mul_eq_zero (passageBlock_herm_eq hb a x) (passageBlock_idem hb a x) (passageBlock_herm_eq hb b z) (passageBlock_idem hb b z) ht]
    simp
  · rw [conjWE, Matrix.map_apply, WE_vanish M _ _ _ hp]
    simp

theorem kraus_sandwichFamily_congr {K K' : Type} [Fintype K] [Fintype K'] (H : K → Matrix ι ι ℂ)
    (H' : K' → Matrix ι ι ℂ) (h : ∀ Y, kraus H Y = kraus H' Y) (Y : Matrix ι ι ℂ) :
    kraus (sandwichFamily f H) Y = kraus (sandwichFamily f H') Y := by
  have key : ∀ {K : Type} [Fintype K] (H : K → Matrix ι ι ℂ), kraus (sandwichFamily f H) Y =
      kraus (fun q : (X × X) × K => ∑ m, (cX X • passageBlock fᴴ q.1.1 m) * H q.2 *
        (passageBlock fᴴ q.1.2 m)ᴴ) Y := by
    intro K _ H
    let e : (X × X) × K ≃ X × (K × X) :=
      ⟨fun q => (q.1.1, (q.2, q.1.2)), fun p => ((p.1, p.2.2), p.2.1), fun _ => rfl, fun _ => rfl⟩
    have h1 : sandwichFamily f H ∘ e = fun q : (X × X) × K => ∑ m, (cX X • passageBlock fᴴ q.1.1 m) * H q.2 *
        (passageBlock fᴴ q.1.2 m)ᴴ := by
      funext q
      simp only [Function.comp_apply, e, Equiv.coe_fn_mk, sandwichFamily, Finset.smul_sum, Matrix.smul_mul]
    rw [← kraus_comp_equiv e, h1]
  rw [key H, key H']
  exact kraus_sandwich (J := X × X) (L := K) (M := K') (Q := X) (fun j m => cX X • passageBlock fᴴ j.1 m)
    (fun j m => (passageBlock fᴴ j.2 m)ᴴ) (F := H) (G := H') h Y

section Channel

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The channel `conj Γ`** of the conjugate family `conj(W E_g)` of a displacement wire, on the same side
(Lemma 6.6), for a colour wire with a real chart. -/
theorem isChannel_conjWE {V : FramedWire D ι} (hV : V.chart.map star = V.chart) (hE : IsChannel D V A.E)
    {M : DisplacementWire A} (hM : IsDisplacementWire D V M) : IsChannel D V (conjWE M) := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  obtain ⟨L, _, _, G, hG, hform⟩ := hM
  have hC := (hG.comp hE).conjSame mirror edges left right hV
  have hk : ∀ Y, kraus (fun p : L × Fin r => (G p.1 * A.E p.2).map star) Y = kraus (conjWE M) Y := fun Y => by
    rw [show conjWE M = fun g => (M.W * A.E g).map star from rfl, kraus_map_star, kraus_map_star]
    congr 1
    exact kraus_compFamily_eq A G _ hform _
  obtain ⟨Mk, _, _, H, K, hS, hkH⟩ := hC.aux
  refine ⟨⟨Mk, inferInstance, inferInstance, H, K, hS, fun Y => (hkH Y).trans (hk Y)⟩,
    unital_map_star (WE_sum_adj M), tp_map_star (WE_adj_sum M), ?_⟩
  rw [← hk]
  exact hC.ones

include positive periodic in
/-- **The channel of `𝕏` carried round `conj Γ`**: the string `𝕏` passes the colour wire before the channel and
back after it, and is closed with the factor `|𝕏|^{-1}`; its matrices are the sandwiched family of
`conj(W E_g)`. -/
theorem isChannel_sandwich [Nonempty X] {V : FramedWire D ι} (hV : V.chart.map star = V.chart)
    (hE : IsChannel D V A.E) {M : DisplacementWire A} (hM : IsDisplacementWire D V M) (Vx : FramedWire D X)
    (hf : RealisablePassage V Vx f) (hb : CheckerboardBlockProjections f) :
    IsChannel D V (sandwichFamily f (conjWE M)) := by
  obtain ⟨mirror, edges, left, right⟩ := D.exists_markedConjugatePlacement entryPeriod positive periodic
  have hC := isChannel_conjWE entryPeriod positive periodic hV hE hM
  obtain ⟨Mk, _, _, H, K, hS, hk⟩ := hC.aux
  have h₁ : (fᴴ)ᴴ ∈ D.neutralCodeMapBank (Fin.append V.word Vx.word) (Fin.append Vx.word V.word)
      (orderedProductChart V.chart Vx.chart) (orderedProductChart Vx.chart V.chart) := by
    rw [conjTranspose_conjTranspose]; exact hf
  have h₂ : RealisablePassage Vx V fᴴ := D.neutralCodeMapBank_adjoint mirror edges left right hf
  have T := stinespring_passage_bank V Vx h₁ h₂ K hS
  have T' := D.neutralCodeMapBank_smul T (cX X) cX_ne_zero
  refine ⟨⟨_, inferInstance, inferInstance, sandwichFamily f H, Vx.prodWire (K.prodWire Vx.dual), ?_, ?_⟩,
    sandwich_unital hb (unital_map_star (WE_sum_adj M)), sandwich_tp hb (tp_map_star (WE_adj_sum M)),
    sandwich_ones hb (conjWE_mulVec_one M)⟩
  · unfold Realisable at T' ⊢
    convert T' using 1
    ext p x
    simp [stinespring, sandwichFamily]
  · exact kraus_sandwichFamily_congr H (conjWE M) hk

include positive periodic in
/-- **The wire `𝕹`** (Section 14.6, "Carrying a base vector past a wire"): at finite type at the four legs of the
colour wire, for a displacement wire `𝕄` read off a channel and a realisable passage `f` of the colour through
a string `𝕏`, there is a displacement wire `𝕹₁` read off a channel such that the conjugates of the matrix factors
of `π(e_ν ⊗ X_g)` all lie in `𝕹₁`. -/
theorem exists_transport_target [Nonempty X] [Nonempty ι] {V : FramedWire D ι} (hA : IsSideAlgebra D V A)
    (hE : IsChannel D V A.E) (finite : FiniteAt D V.matricesWord) (hV : V.chart.map star = V.chart)
    {M : DisplacementWire A} (hM : IsDisplacementWire D V M) (Vx : FramedWire D X)
    (hf : RealisablePassage V Vx f) (hb : CheckerboardBlockProjections f) :
    ∃ N₁ : DisplacementWire A, IsDisplacementWire D V N₁ ∧
      ∀ g ν μ, (ymat (passageBlock f) (basis M g) ν μ).map star ∈ Submodule.span ℂ (Set.range (basis N₁)) := by
  have hG := isChannel_sandwich entryPeriod positive periodic hV hE hM Vx hf hb
  obtain ⟨N₁, hN₁, -, hmem⟩ := displacementWire_of_channel entryPeriod positive periodic hA hE finite hG
    (sandwichV X r) (sandwich_adj_mulVec_one hb M) (sandwich_crit_nonneg hb M)
    (fun x z h p => sandwich_crit_vanish hb M x z h p)
  refine ⟨N₁, hN₁, fun g ν μ => ?_⟩
  have hy : ymat (passageBlock f) (basis M g) ν μ = (sqd d)⁻¹ • ymat (passageBlock f) (M.W * A.E g) ν μ := by
    have := ymat_linear (L := passageBlock f) (fun _ : Unit => (sqd d)⁻¹) (fun _ => M.W * A.E g) ν μ
    simpa [basis] using this
  have h := sandwich_map_star hb (fun g => M.W * A.E g) ν g μ
  have hy2 : ymat (passageBlock f) (M.W * A.E g) ν μ =
      (cX X)⁻¹ • (sandwichFamily f (conjWE M) (ν, g, μ)).map star := by
    rw [show conjWE M = fun g => (M.W * A.E g).map star from rfl, h, smul_smul, inv_mul_cancel₀ cX_ne_zero, one_smul]
  have e : (ymat (passageBlock f) (basis M g) ν μ).map star =
      (star (sqd d)⁻¹ * (cX X)⁻¹) • sandwichFamily f (conjWE M) (ν, g, μ) := by
    rw [hy, hy2]
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star, star_inv₀, star_cX]
    ring
  rw [e, ← SymPlGH.Paper.StepsWeight.span_WE_eq N₁]
  exact Submodule.smul_mem _ _ (hmem _)

end Channel

end SymPlGH.Paper.StepsTransport
