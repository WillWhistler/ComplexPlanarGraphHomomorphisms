module

public import SymPlGH.Paper.Section14StepsTransportMaps
public import SymPlGH.Paper.Section14StepsTransportRealisable
public import SymPlGH.Paper.Section14StepsDisplacementWireClass
public import SymPlGH.Paper.Section14StepsClassChannelDatum

/-!
# The transport is a unitary map of the system (Section 14.6, "Carrying a base vector past a wire")

At finite type at the four legs of the colour wire `V` of a side, `V` equal to its dual and with a real chart, for a
displacement wire `𝕄` and a realisable passage `f` of the colour through a string `𝕏`: there is a displacement
wire `𝕹` such that `π` maps `𝕏 ⊗ 𝕄` into `𝕹 ⊗ 𝕏`, its restriction is a unitary onto `𝕹 ⊗ 𝕏`, it sends
`ξ ⊗ β_𝕄` to `β_𝕹 ⊗ ξ`, and it is a map of the system: the projections onto `𝕄` and `𝕹` are realisable, and the
restriction is realisable between the framed wires `𝕏 ⊗ 𝕄` and `𝕹 ⊗ 𝕏` (`transport_system`). At the colour wire
of an encoder control the conditions on `V` hold (`transport_system_control`).

* `dispProj_realisable_of_isDisplacementWire` : the projection onto a displacement wire is realisable.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannelWire
  SymPlGH.Paper.StepsDisplacementFrame

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section General

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
variable {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The projection onto a displacement wire is realisable** (Section 14.6, Lemma 14.17): on a colour wire equal
to its dual, with a real chart, for the algebra `𝒜` of the side with `conj 𝒜 = 𝒜`. The channel of the conjugate
wire `conj 𝕄` has the conjugate basis of `𝕄` as its basis, up to a permutation. -/
theorem dispProj_realisable_of_isDisplacementWire [Nonempty ι] {V : FramedWire D ι}
    (selfWord : V.dualWord = V.word) (selfChart : V.dualChart = V.chart) (hV : V.chart.map star = V.chart)
    (hE : IsChannel D V A.E) (hcA : ∀ g, ∃ h, (A.E g).map star = A.E h) {N : DisplacementWire A}
    (hN : IsDisplacementWire D V N) : RealisableOnMatrices V (dispProj N) := by
  have hc := StepsDisplacementWireClass.isDisplacementWire_conj entryPeriod positive periodic hV hE hcA hN
  have hG := (StepsDisplacementWireClass.isDisplacementWire_iff hE _).mp hc
  refine dispProj_realisable entryPeriod positive periodic V selfWord selfChart hG
    (StepsClassChannelAt.conjWire hcA N) N (fun _ => rfl) fun g => ?_
  rw [StepsClassChannelAt.basis_conjWire_map_star hcA]
  exact Submodule.subset_span ⟨_, rfl⟩

include positive periodic in
/-- **The transport of a displacement wire past a string is a unitary map of the system** (Section 14.6, "Carrying
a base vector past a wire"). Let `V` be the colour wire of a side, equal to its dual, with a real chart, `𝒜` the
algebra of the side and `𝕄` a displacement wire; let `f` be a realisable passage of the colour through a string
`𝕏`. There is a displacement wire `𝕹` such that `π` maps `𝕏 ⊗ 𝕄` into `𝕹 ⊗ 𝕏`; its restriction
`π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏` is a unitary (hence onto); it sends `ξ ⊗ β_𝕄` to `β_𝕹 ⊗ ξ` for every `ξ`; and it is a map of
the system: the projections onto `𝕄` and `𝕹` are realisable, and for these the restriction is realisable from
`𝕏 ⊗ 𝕄` to `𝕹 ⊗ 𝕏`. -/
theorem transport_system [Nonempty X] [Nonempty ι] {V : FramedWire D ι} (selfWord : V.dualWord = V.word)
    (selfChart : V.dualChart = V.chart) (hA : IsSideAlgebra D V A) (hE : IsChannel D V A.E)
    (finite : FiniteAt D V.matricesWord) (hV : V.chart.map star = V.chart)
    {M : DisplacementWire A} (hM : IsDisplacementWire D V M) (Vx : FramedWire D X)
    {f : Matrix (X × ι) (ι × X) ℂ} (hf : RealisablePassage V Vx f) (hb : CheckerboardBlockProjections f) :
    ∃ N : DisplacementWire A, IsDisplacementWire D V N ∧ Maps (passageBlock f) M N ∧
      ((transR (passageBlock f) M N)ᴴ * transR (passageBlock f) M N = 1 ∧
        transR (passageBlock f) M N * (transR (passageBlock f) M N)ᴴ = 1) ∧
      (∀ ν μ h, transR (passageBlock f) M N (h, μ) (ν, 0) = if h = 0 ∧ μ = ν then 1 else 0) ∧
      ∃ (projM : RealisableOnMatrices V (dispProj M)) (projN : RealisableOnMatrices V (dispProj N)),
        Realisable (Vx.prodWire (dispFrame V M projM)) ((dispFrame V N projN).prodWire Vx)
          (transR (passageBlock f) M N) := by
  obtain ⟨N₁, hN₁, hmem⟩ := exists_transport_target entryPeriod positive periodic hA hE finite hV hM Vx hf hb
  set N := StepsClassChannelAt.conjWire hA.2 N₁
  have hN : IsDisplacementWire D V N :=
    StepsDisplacementWireClass.isDisplacementWire_conj entryPeriod positive periodic hV hE hA.2 hN₁
  have hmaps : Maps (passageBlock f) M N := fun g ν μ => by
    have h := StepsClassChannelAt.map_star_mem_conjWire hA.2 N₁ (hmem g ν μ)
    rwa [Matrix.map_map, show (star ∘ star : ℂ → ℂ) = id from funext star_star, Matrix.map_id] at h
  have hL := passageBlocks_of_checkerboard hb
  have projM := dispProj_realisable_of_isDisplacementWire entryPeriod positive periodic selfWord selfChart hV hE
    hA.2 hM
  have projN := dispProj_realisable_of_isDisplacementWire entryPeriod positive periodic selfWord selfChart hV hE
    hA.2 hN
  exact ⟨N, hN, hmaps, transR_unitary hL hmaps, fun ν μ h => transR_base hL hmaps ν μ h, projM, projN,
    transR_realisable entryPeriod positive periodic selfWord selfChart Vx hf hb M N projM projN⟩

end General

section Control

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
variable {X : Type} [Fintype X] [DecidableEq X] {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The transport at the colour wire of an encoder control** (Section 14.6, "Carrying a base vector past a
wire"): the colour wire of the control is equal to its dual and has a real chart, so `transport_system` applies. -/
theorem transport_system_control [Nonempty X] [Nonempty (Fin q)] {side : Bool} {colour : Fin q ↪ Fin q ⊕ Fin q}
    (c : CheckerboardEncoderControl D.residuePalette side colour D.presentation.field.complexEmbedding)
    (hA : IsSideAlgebra D (controlWire D c) A) (hE : IsChannel D (controlWire D c) A.E)
    (finite : FiniteAt D (controlWire D c).matricesWord)
    {M : DisplacementWire A} (hM : IsDisplacementWire D (controlWire D c) M) (Vx : FramedWire D X)
    {f : Matrix (X × Fin q) (Fin q × X) ℂ} (hf : RealisablePassage (controlWire D c) Vx f)
    (hb : CheckerboardBlockProjections f) :
    ∃ N : DisplacementWire A, IsDisplacementWire D (controlWire D c) N ∧ Maps (passageBlock f) M N ∧
      ((transR (passageBlock f) M N)ᴴ * transR (passageBlock f) M N = 1 ∧
        transR (passageBlock f) M N * (transR (passageBlock f) M N)ᴴ = 1) ∧
      (∀ ν μ h, transR (passageBlock f) M N (h, μ) (ν, 0) = if h = 0 ∧ μ = ν then 1 else 0) ∧
      ∃ (projM : RealisableOnMatrices (controlWire D c) (dispProj M))
        (projN : RealisableOnMatrices (controlWire D c) (dispProj N)),
        Realisable (Vx.prodWire (dispFrame (controlWire D c) M projM))
          ((dispFrame (controlWire D c) N projN).prodWire Vx) (transR (passageBlock f) M N) :=
  transport_system entryPeriod positive periodic (controlWire_dualWord D c) (controlWire_dualChart D c) hA hE finite
    (StepsClassChannelDatum.controlWire_chart_mapStar D c) hM Vx hf hb

end Control

end SymPlGH.Paper.StepsTransport
