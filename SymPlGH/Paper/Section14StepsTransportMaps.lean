module

public import SymPlGH.Paper.Section14StepsTransportTarget
public import SymPlGH.Paper.Section14StepsClassChannelAt

/-!
# The transport of a displacement wire past a string (Section 14.6, "Carrying a base vector past a wire")

At finite type at the four legs of the colour wire of a side, for a displacement wire `𝕄` read off a channel and a
realisable passage `f` of the colour through a string `𝕏`, with `L_{xz} = P_{xz}[f]`: there is a displacement wire
`𝕹` (the conjugate of the wire `𝕹₁` of the channel of `𝕏` carried round `conj Γ`) such that `π` maps `𝕏 ⊗ 𝕄` into
`𝕹 ⊗ 𝕏`, its restriction is a unitary onto `𝕹 ⊗ 𝕏`, and it sends `ξ ⊗ β_𝕄` to `β_𝕹 ⊗ ξ` (`exists_transport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsTransport

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsChannel SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsChannelWire
  SymPlGH.Paper.StepsChannelBridge
open scoped ComplexConjugate

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [Fintype X] [DecidableEq X]
variable {f : Matrix (X × ι) (ι × X) ℂ} {r d : ℕ} [NeZero r] {A : SideAlgebra ι r d}

theorem passageBlocks_of_checkerboard (hb : CheckerboardBlockProjections f) : PassageBlocks (passageBlock f) :=
  ⟨fun a x => (hb.hermitian a x).eq, fun a x => by rw [hb.rowProduct, if_pos rfl], hb.rowSum, hb.columnSum⟩

variable {l r₀ : ℕ} {P : Presentation l r₀} {R : ResiduePalette P} {D : FramedProductData P R}
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **The transport** (Section 14.6, "Carrying a base vector past a wire"): there is a displacement wire `𝕹` such
that `π` maps `𝕏 ⊗ 𝕄` into `𝕹 ⊗ 𝕏`; its restriction `π : 𝕏 ⊗ 𝕄 → 𝕹 ⊗ 𝕏` is a unitary; and
`π(ξ ⊗ β_𝕄) = β_𝕹 ⊗ ξ` for every `ξ`. -/
theorem exists_transport [Nonempty X] [Nonempty ι] {V : FramedWire D ι} (hA : IsSideAlgebra D V A)
    (hE : IsChannel D V A.E) (finite : FiniteAt D V.matricesWord) (hV : V.chart.map star = V.chart)
    {M : DisplacementWire A} (hM : IsDisplacementWire D V M) (Vx : FramedWire D X)
    (hf : RealisablePassage V Vx f) (hb : CheckerboardBlockProjections f) :
    ∃ N : DisplacementWire A, Maps (passageBlock f) M N ∧
      ((transR (passageBlock f) M N)ᴴ * transR (passageBlock f) M N = 1 ∧
        transR (passageBlock f) M N * (transR (passageBlock f) M N)ᴴ = 1) ∧
      ∀ ν μ h, transR (passageBlock f) M N (h, μ) (ν, 0) = if h = 0 ∧ μ = ν then 1 else 0 := by
  obtain ⟨N₁, -, hmem⟩ := exists_transport_target entryPeriod positive periodic hA hE finite hV hM Vx hf hb
  set N := StepsClassChannelAt.conjWire hA.2 N₁
  have hmaps : Maps (passageBlock f) M N := fun g ν μ => by
    have h := StepsClassChannelAt.map_star_mem_conjWire hA.2 N₁ (hmem g ν μ)
    rwa [Matrix.map_map, show (star ∘ star : ℂ → ℂ) = id from funext star_star, Matrix.map_id] at h
  have hL := passageBlocks_of_checkerboard hb
  exact ⟨N, hmaps, transR_unitary hL hmaps, fun ν μ h => transR_base hL hmaps ν μ h⟩

end SymPlGH.Paper.StepsTransport
