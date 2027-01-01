module

public import SymPlGH.Evaluation.Odd.Fine.ScaledDensity
public import SymPlGH.Evaluation.Odd.Fine.FineFrameBank
public import SymPlGH.Evaluation.Odd.Record.Bent.BentMembers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent densities pass the vacuum range of a fine strand at larger carriers (Lemma 15.16, Steps 1–2)

Lemma 15.16 of (o), Steps 1–2, at the bent carriers `Z̄ᵢ ⊗ Zⱼ` of the padded passage inside larger
carriers `Kᵢ`, `Kⱼ`.

`FineCodeData.bentCable_reads_of_scaled`: for two passages `Aᵢ`, `Aⱼ` of a fine strand through `Kᵢ`, `Kⱼ` with
checkerboard block projections whose matrices are scaled members of the fine palette at isometric charts with member
identities, and a scaled member `G : Kᵢ → Kⱼ`, the bent passage of `Aᵢ`, `Aⱼ` passes the density `t tᴴ` of the bent
state `t` of `G` literally on the vacuum range `P_0 D` of the strand: the cable is the bent passage, the state is the
right multiplication by `t tᴴ / |t|²`, both scaled members on `C = (Z̄ᵢ ⊗ Zⱼ) ⊗ (Z̄ⱼ ⊗ Zᵢ)`, and the initial reader
(1) gives `R(x ⊗ p_t) = p_t ⊗ x` on the vacuum range.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted MarkedRectangularOperator SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' idVec vecOf UnitFlip rightMul)
open scoped Kronecker ComplexOrder

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)}
  {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCodeData

variable (d : FineCodeData X CR CL) (i : Bool)

/-- **The bent densities pass the vacuum range literally at larger carriers** (Lemma 15.16, Steps 1–2): for passages
`Aᵢ`, `Aⱼ` of the strand `i` through `Kᵢ`, `Kⱼ` with checkerboard block projections, whose matrices are scaled members
from the strand followed by the words of `Kᵢ`, `Kⱼ` (isometric charts with member identities) to the words followed by
the strand, and a scaled member `G : Kᵢ → Kⱼ`, the bent passage of `Aᵢ`, `Aⱼ` passes the density of the bent state of
`G` literally on every vector of the vacuum range `P_0 D`. -/
theorem bentCable_reads_of_scaled {Ki Kj : Coord}
    (Ai : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) Ki)
    (Aj : Passage Coord.dagger (⟨FineProbeLabel S T i⟩ : Coord) Kj)
    (hi : CheckerboardBlockProjections (Coord.mat Ai.map)) (hj : CheckerboardBlockProjections (Coord.mat Aj.map))
    {ni nj : ℕ} {xi : Fin ni → Bool} {xj : Fin nj → Bool} {ci : Fin ni → X.palette.PortCurrent}
    {cj : Fin nj → X.palette.PortCurrent} {Hi : Matrix (Fin ni → Fin q ⊕ Fin q) Ki.ι ℂ}
    {Hj : Matrix (Fin nj → Fin q ⊕ Fin q) Kj.ι ℂ} (isoI : Hiᴴ * Hi = 1) (isoJ : Hjᴴ * Hj = 1)
    (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ X.palette.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ X.palette.currentCodeMapBank xj xj cj cj Hj Hj)
    (hMi : Coord.mat Ai.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) xi)
      (Fin.append xi (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 ci) (Fin.append ci 0)
      (orderedProductChart (d.F.chart i) Hi) (orderedProductChart Hi (d.F.chart i)))
    (hMj : Coord.mat Aj.map ∈ X.palette.ScaledMem (Fin.append (fun _ : Fin 1 => d.F.shore i) xj)
      (Fin.append xj (fun _ : Fin 1 => d.F.shore i)) (Fin.append 0 cj) (Fin.append cj 0)
      (orderedProductChart (d.F.chart i) Hj) (orderedProductChart Hj (d.F.chart i)))
    {G : Matrix Kj.ι Ki.ι ℂ} (hG : G ∈ X.palette.ScaledMem xi xj ci cj Hi Hj)
    {x : FineProbeLabel S T i → ℂ} (vacuum : (d.D i).codeAtom (d.root i) *ᵥ x = x) :
    bentCableMat Ai Aj *ᵥ tens x (vecOf (vecMulVec (bentState G) (star (bentState G)))) =
      tens' (vecOf (vecMulVec (bentState G) (star (bentState G)))) x := by
  by_cases ht : bentState G = 0
  · rw [ht]
    funext c
    simp [tens, tens', vecOf, Matrix.mulVec, dotProduct]
  obtain ⟨⟨a, b⟩, -⟩ := Function.ne_iff.mp ht
  have : Nonempty Ki.ι := ⟨a⟩
  have : Nonempty Kj.ι := ⟨b⟩
  have probeReal : (d.F.chart i).map star = d.F.chart i := by
    ext y k
    exact d.real i y k
  have cable := ResiduePalette.scaledMem_bentCable xi xj ci cj (d.F.isometry i) probeReal isoI isoJ wireI wireJ
    hMi hMj
  rw [← mat_bentCableMap Ai Aj hi hj] at cable
  have state0 := ResiduePalette.scaledMem_rightMul_bentDensity xi xj ci cj X.adjoint_closed isoJ wireI wireJ hG
  have hs : star (bentState G) ⬝ᵥ bentState G ≠ 0 := fun h0 => ht (dotProduct_star_self_eq_zero.mp h0)
  have state : rightMul (rankOne (bentState G)) ∈ X.palette.ScaledMem (ResiduePalette.bentWord xi xj)
      (ResiduePalette.bentWord xi xj) (ResiduePalette.bentCurrents ci cj) (ResiduePalette.bentCurrents ci cj)
      (ResiduePalette.bentChart Hi Hj) (ResiduePalette.bentChart Hi Hj) := by
    have e : rightMul (rankOne (bentState G)) =
        (star (bentState G) ⬝ᵥ bentState G)⁻¹ • rightMul (vecMulVec (bentState G) (star (bentState G))) := by
      rw [rankOne, rightMul, rightMul, Matrix.transpose_smul, Matrix.kronecker_smul]
    rw [e]
    exact ResiduePalette.scaledMem_smul state0 (inv_ne_zero hs)
  have pass := d.vacuum_passes_of_scaled i (bentCableMat Ai Aj) (bentCableMat_unitary Ai Aj hi hj).1
    (bentCableMat_unitary Ai Aj hi hj).2 (bentCableMat_cup Ai Aj hi hj) (bentCableMat_flip Ai Aj hi hj)
    (rankOne_isOrthProjection ht) (rankOne_trace ht) (ResiduePalette.bentChart_isometry isoI isoJ)
    (ResiduePalette.currentCodeMapBank_bentWire xi xj ci cj wireI wireJ) cable state vacuum
  rw [vecMulVec_eq_smul_rankOne ht]
  exact mulVec_tens_smul pass _

end FineCodeData

end SymPlGH.Evaluation.Odd.Fine
