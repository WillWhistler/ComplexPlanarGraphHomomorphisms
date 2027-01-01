module

public import SymPlGH.Paper.Section14StepsSideAlgebraStatement
public import SymPlGH.Paper.Section14StepsBaseVectorMapWire

/-!
# Lemma 14.20 (c) at a side with the laws of Lemma 14.17

`baseVectorForm_map` and `baseVectorForm_map_right` take the realisable projection onto `𝕹 = 𝕄^*` and the
invariance of `𝕹` under the arrays `κ` as premises. At a side with the laws (a) to (g) of Lemma 14.17
(`Step4Side`) and a displacement wire `𝕄` of the side these hold: `𝕹` is a displacement wire (14.17(c)), so its
projection is realisable (14.17(c)), and `κ^{(u,u')}` carries it into itself for all odd `u, u'` (14.17(f)).

* `baseVectorForm_map_full`: Lemma 14.20 (c) for the left colour, with the passages of the right colour formed with
  the exponents `1, 1`.
* `baseVectorForm_map_right_full`: the same with the sides exchanged, the exponents `-1, -1` of `Cᵀ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsBaseVectorMap

open Matrix SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Paper.StepsFiveWire
  SymPlGH.Paper.StepsDisplacement SymPlGH.Paper.StepsDisplacementFrame SymPlGH.Paper.StepsChannelWire
  SymPlGH.Paper.StepsSideAlgebraStatement

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
variable {Y : Type} [Fintype Y] [DecidableEq Y]
variable (entryPeriod : ℕ) (positive : 0 < entryPeriod)
  (periodic : ∀ x y, D.presentation.block x y ^ entryPeriod = 1)

include positive periodic in
/-- **Lemma 14.20 (c)**, at a side with the laws of Lemma 14.17. Let the colour wire `V` of a side with the laws
(a) to (g) of Lemma 14.17, for the other colour wire `Vo` and the passage of the other colour formed with `Cs`,
pass a wire `𝕐` by a realisable passage `f` with the blocks `P_{zx}`, let `ψ` be a realisable vector on `𝕐` whose
matrices lie in the displacement wire `𝕄` of the side, and let `𝕹 = 𝕄^*`. Then the projection onto `𝕹` is
realisable, `j_ψ(Z) = d^{-1/2} ∑_{x,z} Z(x, z) P_{zx} ψ` is a realisable map from `𝕹` to `𝕐`, it sends the base
vector of `𝕹` to `ψ` and it commutes with the passages of the colour; and if `ψ` is transparent to the other colour,
for a passage `R` of that colour with which `𝕐` runs from `1` to `1`, it commutes with the passages of the other
colour, `𝕹` carrying the passage formed with the exponents `1, 1`. -/
theorem baseVectorForm_map_full [Nonempty (Fin q)] {V Vo : FramedWire D (Fin q)} {Cs : Matrix (Fin q) (Fin q) ℂ}
    {e : ℤ} {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d} (S4 : Step4Side D V Vo Cs e A)
    (Wy : FramedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) (M : DisplacementWire A) (hM : IsDisplacementWire D V M)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) :
    ∃ proj : RealisableOnMatrices V (dispProj (dualWire M)),
      Realisable (dispFrame V (dualWire M) proj) Wy (jmap (passageBlock f) ψ (dualWire M)) ∧
      jmap (passageBlock f) ψ (dualWire M) *ᵥ StepsBaseVector.e₀ = ψ ∧
      (∀ z x, passageBlock f z x * jmap (passageBlock f) ψ (dualWire M) =
        jmap (passageBlock f) ψ (dualWire M) * StepsDisplacement.pass (dualWire M) z x) ∧
      ∀ Rr : Fin q → Fin q → Matrix Y Y ℂ, Cs.IsHadamard → StepsRuns.RunsFrom Cs (passageBlock f) Rr 1 1 →
        (∀ yh y, Rr yh y *ᵥ ψ = if yh = y then ψ else 0) →
        ∀ yh y, Rr yh y * jmap (passageBlock f) ψ (dualWire M) =
          jmap (passageBlock f) ψ (dualWire M) * StepsOtherPassage.compression (dualWire M) Cs 1 1 yh y := by
  have hN : IsDisplacementWire D V (dualWire M) := (S4.conjDual M hM).2
  obtain ⟨proj, -⟩ := S4.projBase (dualWire M) hN
  obtain ⟨h₁, h₂, h₃, h₄⟩ := baseVectorForm_map entryPeriod positive periodic V Wy hf blocks hψ M hmem proj
  exact ⟨proj, h₁, h₂, h₃, fun Rr hC runs transp =>
    h₄ Cs Rr hC runs transp (S4.otherCarries (dualWire M) hN 1 1 odd_one odd_one)⟩

include positive periodic in
/-- **Lemma 14.20 (c), the sides exchanged**, at a side with the laws of Lemma 14.17 for the passage of the other
colour formed with `Cs = Cᵀ`. For the colour wire `V` of the right side passing `𝕐` by `f` with the blocks
`R_{ŷy}`, a realisable vector `ψ` on `𝕐` whose matrices lie in the displacement wire `𝕄` of the side and
`𝕹 = 𝕄^*`, the projection onto `𝕹` is realisable, `j_ψ(Z) = d^{-1/2} ∑_{y,ŷ} Z(y, ŷ) R_{ŷy} ψ` from `𝕹` is
realisable, sends the base vector to `ψ` and commutes with the passages of the right colour; and if `ψ` is
transparent to the left colour, with a passage `L` with which `𝕐` runs from `1` to `1`, it commutes with the
passages of the left colour, `𝕹` carrying the array formed with the exponents `-1, -1` of `Cᵀ`. -/
theorem baseVectorForm_map_right_full [Nonempty (Fin q)] {V Vo : FramedWire D (Fin q)}
    {Cs : Matrix (Fin q) (Fin q) ℂ} {e : ℤ} {r d : ℕ} [NeZero r] {A : SideAlgebra (Fin q) r d}
    (S4 : Step4Side D V Vo Cs e A)
    (Wy : FramedWire D Y) {f : Matrix (Y × Fin q) (Fin q × Y) ℂ} (hf : RealisablePassage V Wy f)
    (blocks : StepsChannelBridge.PassageBlocks (passageBlock f)) {ψ : Y → ℂ}
    (hψ : (Matrix.of fun μ (_ : Unit) => ψ μ) ∈ D.neutralCodeMapBank (Fin.elim0 : Fin 0 → Bool) Wy.word
      emptyPacketChart Wy.chart) (M : DisplacementWire A) (hM : IsDisplacementWire D V M)
    (hmem : ∀ μ, StepsChannelBridge.vecMatrices (passageBlock f) ψ μ ∈ Submodule.span ℂ (Set.range (basis M))) :
    ∃ proj : RealisableOnMatrices V (dispProj (dualWire M)),
      Realisable (dispFrame V (dualWire M) proj) Wy (jmap (passageBlock f) ψ (dualWire M)) ∧
      jmap (passageBlock f) ψ (dualWire M) *ᵥ StepsBaseVector.e₀ = ψ ∧
      (∀ yh y, passageBlock f yh y * jmap (passageBlock f) ψ (dualWire M) =
        jmap (passageBlock f) ψ (dualWire M) * StepsDisplacement.pass (dualWire M) yh y) ∧
      ∀ (C : Matrix (Fin q) (Fin q) ℂ) (n₀ : ℕ), Cᵀ = Cs → C.IsHadamard → 0 < n₀ → (∀ x y, C x y ^ n₀ = 1) →
        ∀ Ll : Fin q → Fin q → Matrix Y Y ℂ, StepsRuns.RunsFrom C Ll (passageBlock f) 1 1 →
        (∀ z x, Ll z x *ᵥ ψ = if z = x then ψ else 0) →
        ∀ z x, Ll z x * jmap (passageBlock f) ψ (dualWire M) =
          jmap (passageBlock f) ψ (dualWire M) * StepsOtherPassage.compression (dualWire M) Cs (-1) (-1) z x := by
  have hN : IsDisplacementWire D V (dualWire M) := (S4.conjDual M hM).2
  obtain ⟨proj, -⟩ := S4.projBase (dualWire M) hN
  obtain ⟨h₁, h₂, h₃, h₄⟩ := baseVectorForm_map_right entryPeriod positive periodic V Wy hf blocks hψ M hmem proj
  refine ⟨proj, h₁, h₂, h₃, fun C n₀ hCs hC hn₀ roots Ll runs transp => ?_⟩
  subst hCs
  exact h₄ C n₀ hC hn₀ roots Ll runs transp
    (S4.otherCarries (dualWire M) hN (-1) (-1) (by decide) (by decide))

end SymPlGH.Paper.StepsBaseVectorMap
