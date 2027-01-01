module

public import SymPlGH.Paper.Section14StepsRealisable
public import SymPlGH.Paper.Section14StepsWeightLemma

@[expose] public section

attribute [local simp] Function.swap

/-!
# Channels at the datum give displacement wires (Section 14.6, Lemma 14.17)

At a framed product datum `D`, with the colour wire `V` of a side:

* `IsSideAlgebra D V A`: `A` is the algebra of the side, in the form in which the normal form uses it: for every
  channel `G` (`IsChannel`) the commutant of the range of `Ψ = Φ^*Φ` lies in `𝒜`, and `conj 𝒜 = 𝒜`.
* `IsDisplacementWire D V A M`: `M = W 𝒜` for the unitary `W` of a normal form of a channel.
* `normal_form_of_channel` : at finite type at the four legs of `V`, every channel has a normal form.
* `exists_displacementWire_of_vector` (**the matrices of a vector**): for a realisable passage of the colour
  through a wire `𝕐` and a realisable nonzero vector `ψ` on `𝕐`, the matrices of `ψ` lie in one displacement
  wire.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsChannelWire

open Matrix SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsCommutant
  SymPlGH.Paper.StepsFiveWire SymPlGH.Paper.StepsChannelBridge SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped ComplexConjugate ComplexOrder

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r d : ℕ} [NeZero r]

/-- **The algebra of a side** at the colour wire `V`: for every channel the commutant of the range of
`Φ^*Φ` lies in `𝒜`; and `conj 𝒜 = 𝒜`, the conjugate of every minimal projection being a minimal projection. -/
def IsSideAlgebra (D : FramedProductData P R) (V : FramedWire D ι) (A : SideAlgebra ι r d) : Prop :=
  (∀ (L : Type) [Fintype L] [DecidableEq L] (G : L → Matrix ι ι ℂ), IsChannel D V G →
    ∀ Y ∈ comm {X | psi G X = X}, ∃ c, Y = comb A c) ∧
  ∀ g, ∃ h, (A.E g).map star = A.E h

/-- **A displacement wire** of the side: `M = W 𝒜` with `W` the unitary of a normal form of a channel. -/
def IsDisplacementWire (D : FramedProductData P R) (V : FramedWire D ι) {A : SideAlgebra ι r d}
    (M : DisplacementWire A) : Prop :=
  ∃ (L : Type) (_ : Fintype L) (_ : DecidableEq L) (G : L → Matrix ι ι ℂ), IsChannel D V G ∧
    ∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
      M.W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * M.Wᴴ

variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic

/-- **The normal form of a channel** at finite type. -/
theorem normal_form_of_channel {V : FramedWire D ι} {A : SideAlgebra ι r d} (hA : IsSideAlgebra D V A)
    (finite : FiniteAt D V.matricesWord) {L : Type} [Fintype L] [DecidableEq L] {G : L → Matrix ι ι ℂ}
    (hG : IsChannel D V G) :
    ∃ W : Matrix ι ι ℂ, W * Wᴴ = 1 ∧ W *ᵥ (fun _ => (1 : ℂ)) = (fun _ => 1) ∧
      ∀ X, kraus G X = ∑ k : Cls A {X | psi G X = X},
        W * Ep A {X | psi G X = X} k * X * Ep A {X | psi G X = X} k * Wᴴ :=
  normal_form A G hG.tp hG.unital (hG.finitePowerRays_psi entryPeriod positive periodic finite) hG.ones
    (hA.1 L G hG)

/-- **The displacement wire of a channel** at the datum, given the criterion on parts for its family. -/
theorem displacementWire_of_channel {V : FramedWire D ι} {A : SideAlgebra ι r d} (hA : IsSideAlgebra D V A)
    (hE : IsChannel D V A.E) (finite : FiniteAt D V.matricesWord) {L : Type} [Fintype L] [DecidableEq L]
    {G : L → Matrix ι ι ℂ} (hG : IsChannel D V G) (v : L → ℂ)
    (hv' : ∀ l, (G l)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (v l) • fun _ => (1 : ℂ))
    (hnn : ∀ x z, 0 ≤ critMat G v x z) (hvan : ∀ x z, critMat G v x z = 0 → ∀ l, G l x z = 0) :
    ∃ M : DisplacementWire A, IsDisplacementWire D V M ∧
      Submodule.span ℂ (Set.range (compFamily A G)) = Submodule.span ℂ (Set.range fun g => M.W * A.E g) ∧
      ∀ l, G l ∈ Submodule.span ℂ (Set.range fun g => M.W * A.E g) := by
  have hGE : IsChannel D V (fun p => (compFamily A G p)ᴴ) :=
    (hG.comp hE).adj entryPeriod positive periodic
  obtain ⟨M, hform, hspan, hmem⟩ := exists_displacementWire A G hG.tp hG.unital
    (hG.finitePowerRays_psi entryPeriod positive periodic finite) hG.ones (hA.1 L G hG)
    (hA.1 _ _ hGE) v hv' hnn hvan
  exact ⟨M, ⟨L, inferInstance, inferInstance, G, hG, hform⟩, hspan, hmem⟩

/-- **The matrices of a vector lie in one displacement wire** (Lemma 14.17, the part `The matrices of a
vector'): for a realisable passage `f` of the colour through a wire `𝕐` and a realisable vector `ψ ≠ 0` on
`𝕐`, the matrices `G_μ(z, x) = ⟨μ, P_{zx} ψ⟩` of `ψ`, with the entries of the passage read as in
`isChannel_vecChannel`, lie in the displacement wire of the channel `Φ_ψ`. -/
theorem exists_displacementWire_of_vector [Nonempty ι] {V : FramedWire D ι} {A : SideAlgebra ι r d}
    (hA : IsSideAlgebra D V A) (hE : IsChannel D V A.E) (finite : FiniteAt D V.matricesWord)
    {Y : Type} [Fintype Y] [DecidableEq Y] (W : FramedWire D Y) {f : Matrix (Y × ι) (ι × Y) ℂ}
    (hf : RealisablePassage V W f) (blocks : PassageBlocks (passageBlock f)) {ψ : Y → ℂ} (hψ0 : ψ ≠ 0)
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) W.word
      emptyPacketChart W.chart) :
    ∃ M : DisplacementWire A, IsDisplacementWire D V M ∧
      ∀ μ, vecMatrices (fun z x => passageBlock f x z) ψ μ ∈ Submodule.span ℂ (Set.range (basis M)) := by
  set P' : ι → ι → Matrix Y Y ℂ := fun z x => passageBlock f x z
  have tb : PassageBlocks P' :=
    ⟨fun z x => blocks.herm x z, fun z x => blocks.idem x z, fun z => blocks.col z, fun x => blocks.row x⟩
  have hG := isChannel_vecChannel entryPeriod positive periodic V W hf blocks hψ0 hψ
  set c : ℂ := (((Real.sqrt (nsqR ψ))⁻¹ : ℝ) : ℂ) with hc
  have cc : conj c = c := Complex.conj_ofReal _
  have c2 : c * c = (nsq ψ)⁻¹ := by
    rw [hc, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (nsqR_nonneg ψ), nsq_eq, Complex.ofReal_inv]
  have c0 : c ≠ 0 := by
    rw [hc, Complex.ofReal_ne_zero]
    exact inv_ne_zero (Real.sqrt_pos.mpr (nsqR_pos hψ0)).ne'
  set v : Y → ℂ := fun μ => c * ψ μ
  have hv' : ∀ μ, (vecChannel P' ψ μ)ᴴ *ᵥ (fun _ => (1 : ℂ)) = conj (v μ) • fun _ => (1 : ℂ) := fun μ => by
    rw [vecChannel, conjTranspose_smul, smul_mulVec, vecMatrices_adj_mulVec_one tb]
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, v, map_mul, mul_one]
    rw [show star c = conj c from rfl, cc]; rfl
  have hcrit : critMat (vecChannel P' ψ) v = criterionMatrix P' ψ := by
    simp only [critMat, vecChannel, criterionMatrix, v, map_mul, cc, smul_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← c2]; congr 1; rw [show star (ψ μ) = conj (ψ μ) from rfl]; ring
  obtain ⟨M, hM, -, hmem⟩ := displacementWire_of_channel entryPeriod positive periodic hA hE finite hG v hv'
    (fun x z => by rw [hcrit]; exact criterionMatrix_nonneg tb ψ x z)
    (fun x z h μ => by
      rw [hcrit] at h
      have := vecMatrices_eq_zero_of_criterion tb hψ0 h μ
      simp only [vecChannel, Matrix.smul_apply, smul_eq_mul]
      rw [this, mul_zero])
  refine ⟨M, hM, fun μ => ?_⟩
  have e : vecMatrices P' ψ μ = c⁻¹ • vecChannel P' ψ μ := by
    rw [vecChannel, smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [e, ← SymPlGH.Paper.StepsWeight.span_WE_eq M]
  exact Submodule.smul_mem _ _ (hmem μ)

end SymPlGH.Paper.StepsChannelWire
