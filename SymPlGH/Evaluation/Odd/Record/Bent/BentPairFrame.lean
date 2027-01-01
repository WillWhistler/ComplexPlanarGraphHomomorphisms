module

public import SymPlGH.Evaluation.Odd.Record.Bent.BentVacuumPair
public import SymPlGH.Core.Matrix.MatrixCarrierNaturality

/-!
# Two letters pass the bent densities at a padding read from larger carriers (Lemma 15.16 at two letters)

Lemma 15.16 (cabling letter by letter, a word in `D` and `D^v` of total opened grade zero sends `x (x) p_t` to
`p_t (x) x`), on the padded spaces inside larger carriers.

A reduction `(1 ⊗ J) m' = m (J ⊗ 1)` of passages of the probe through carriers intertwines the blocks of the two
passages with `J` (`CarrierReduces.blocks`), so it intertwines their cables of two letters, and a literal passage of
`w` by the cable of two letters of `m` gives the literal passage of `J w` by that of `m'`
(`CarrierReduces.pair_mulVec`). Along the bent reductions of two ordinary passages this carries the literal passage
of the density of the bent state of `G` by the cable of two letters of the bent passage of `Aᵢ`, `Aⱼ` to that of the
density of the bent state of the compressed state (`pairBentReads_of_reduces`), and with `Jⱼᴴ G Jᵢ = f⁺` to that of
the padded map `f⁺` (`PaddingPresentations.pairReads_of_frame`): the premise of
`PaddingPresentations.vacuumReads_power_two_of_mulVec` at the padding from the same premise at larger carriers. A
unitary `J` is a reduction both ways, so the same lemma moves the premise between paddings whose ordinary passages and
padded maps correspond under unitaries.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' vecOf)
open scoped Kronecker

/-- **The blocks of a reduced passage intertwine the reduction**: `B'_(a,b) J = J B_(a,b)`. -/
theorem CarrierReduces.blocks {Xo Z K : Coord} {m' : Xo ⊗ K ⟶ K ⊗ Xo} {m : Xo ⊗ Z ⟶ Z ⊗ Xo} {J : Z ⟶ K}
    (h : CarrierReduces m' m J) (a b : Xo.ι) :
    passageBlock (Coord.mat m') a b * Coord.mat J = Coord.mat J * passageBlock (Coord.mat m) a b := by
  have e := congrArg Coord.mat h
  rw [Coord.mat_comp, Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight] at e
  exact (matrixCarrierNaturality_iff_block _ _ _).mp e a b

/-- **A literal passage of two letters survives a reduction**: when the cable of two letters of `m` passes `w`
literally on `y`, that of the reduced passage `m'` passes `J w` literally on `y`. -/
theorem CarrierReduces.pair_mulVec {Xo Z K : Coord} {m' : Xo ⊗ K ⟶ K ⊗ Xo} {m : Xo ⊗ Z ⟶ Z ⊗ Xo} {J : Z ⟶ K}
    (h : CarrierReduces m' m J) {y : Xo.ι × Xo.ι → ℂ} {w : Z.ι → ℂ}
    (hw : successiveCablePassage (Coord.mat m) (Coord.mat m) *ᵥ vtens y w = vtens w y) :
    successiveCablePassage (Coord.mat m') (Coord.mat m') *ᵥ vtens y (Coord.mat J *ᵥ w) =
      vtens (Coord.mat J *ᵥ w) y := by
  funext ⟨c, u, s⟩
  rw [successive_mulVec_vtens]
  have e : ∀ u' s', passageBlock (Coord.mat m') u u' *ᵥ (passageBlock (Coord.mat m') s s' *ᵥ
      (Coord.mat J *ᵥ w)) = Coord.mat J *ᵥ (passageBlock (Coord.mat m) u u' *ᵥ
        (passageBlock (Coord.mat m) s s' *ᵥ w)) := by
    intro u' s'
    simp only [Matrix.mulVec_mulVec]
    rw [h.blocks, ← Matrix.mul_assoc, h.blocks, Matrix.mul_assoc]
  simp_rw [e]
  have hslice : ∀ c', ∑ u', ∑ s', y (u', s') * (passageBlock (Coord.mat m) u u' *ᵥ
      (passageBlock (Coord.mat m) s s' *ᵥ w)) c' = w c' * y (u, s) := by
    intro c'
    rw [← successive_mulVec_vtens]
    exact congrFun hw (c', (u, s))
  have lin : ∀ v : Xo.ι → Xo.ι → Z.ι → ℂ, ∑ u', ∑ s', y (u', s') * (Coord.mat J *ᵥ v u' s') c =
      (Coord.mat J *ᵥ fun c' => ∑ u', ∑ s', y (u', s') * v u' s' c') c := by
    intro v
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u' _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun c' _ => ?_
    ring
  rw [lin]
  simp only [hslice]
  simp only [vtens, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c' _ => ?_
  ring

/-- **The literal passage of a bent density by two letters restricts along the reductions** (Lemma 15.16 at
two letters, on the padded spaces inside larger carriers): the form of `bentReads_of_reduces` for the cable of two
letters of the bent passages. -/
theorem pairBentReads_of_reduces {Xo Zi Zj Ki Kj : Coord} {Ai : Passage Coord.dagger Xo Ki}
    {Aj : Passage Coord.dagger Xo Kj} {Oi : Passage Coord.dagger Xo Zi} {Oj : Passage Coord.dagger Xo Zj}
    {Ji : Zi ⟶ Ki} {Jj : Zj ⟶ Kj} (hi : CarrierReduces Oi.map Ai.map (Coord.dagger.adjoint Ji))
    (hj : CarrierReduces Oj.map Aj.map (Coord.dagger.adjoint Jj)) {y : Xo.ι × Xo.ι → ℂ} {t : Ki.ι × Kj.ι → ℂ}
    (h : successiveCablePassage (reindexCarrier (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj)))
        (reindexCarrier (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj))) *ᵥ
        vtens y (vecOf (vecMulVec t (star t))) = vtens (vecOf (vecMulVec t (star t))) y) :
    successiveCablePassage (reindexCarrier (bentCarrierEquiv Zi Zj) (Coord.mat (bentCableMap Oi Oj)))
        (reindexCarrier (bentCarrierEquiv Zi Zj) (Coord.mat (bentCableMap Oi Oj))) *ᵥ
        vtens y (vecOf (vecMulVec (bentCompress Ji Jj t) (star (bentCompress Ji Jj t)))) =
      vtens (vecOf (vecMulVec (bentCompress Ji Jj t) (star (bentCompress Ji Jj t)))) y := by
  have hy : (vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj) ∘ (bentCarrierEquiv Ki Kj).symm =
      vecOf (vecMulVec t (star t)) := by
    funext q
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [← reindexCarrier_successive] at h
  have hraw := (reindexCarrier_reads_iff (bentCarrierEquiv Ki Kj)
    (successiveCablePassage (Coord.mat (bentCableMap Ai Aj)) (Coord.mat (bentCableMap Ai Aj))) y
    (vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj)).mp (by rw [hy]; exact h)
  have hreg := (CarrierReduces.bentCableMap hi hj).pair_mulVec hraw
  have e := (reindexCarrier_reads_iff (bentCarrierEquiv Zi Zj)
    (successiveCablePassage (Coord.mat (bentCableMap Oi Oj)) (Coord.mat (bentCableMap Oi Oj))) y _).mpr hreg
  rw [bentCompress_density, reindexCarrier_successive] at e
  exact e

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The bent densities pass two letters at the padding, read from larger carriers** (Lemma 15.16 at two
letters): if the ordinary passages through `obj i`, `obj j` are the reductions of passages `Aᵢ`, `Aⱼ` along the
adjoints of `Jᵢ`, `Jⱼ`, the matrix `G` reads the padded map `f⁺` through them (`Jⱼᴴ G Jᵢ = f⁺`), and the cable of two
letters of the bent passage of `Aᵢ`, `Aⱼ` passes the density of the bent state of `G` literally on `y`, then the
cable of two letters of the bent passage of the padded passages passes the density of the bent state of `f⁺` literally
on `y`: the premise of `vacuumReads_power_two_of_mulVec` at the pair `i`, `j`. -/
theorem PaddingPresentations.pairReads_of_frame {κ : PadCoordReading d} {M H Yp : C}
    (P' : PaddingPresentations κ M H Yp) {ι : Type} {obj : ι → C} (c : ∀ i, Passage d Yp (obj i)) {i j : ι}
    {Ki Kj : Coord} (Ai : Passage Coord.dagger P'.Xo Ki) (Aj : Passage Coord.dagger P'.Xo Kj)
    (Ji : P'.toPaddingData.padObj (obj i) ⟶ Ki) (Jj : P'.toPaddingData.padObj (obj j) ⟶ Kj)
    (hi : CarrierReduces (P'.toPaddingData.ordinaryPassage (c i)).map Ai.map (Coord.dagger.adjoint Ji))
    (hj : CarrierReduces (P'.toPaddingData.ordinaryPassage (c j)).map Aj.map (Coord.dagger.adjoint Jj))
    {f : obj i ⟶ obj j} {G : Matrix Kj.ι Ki.ι ℂ}
    (hG : (Coord.mat Jj)ᴴ * G * Coord.mat Ji = Coord.mat (P'.toPaddingData.padMap f))
    {y : P'.Xo.ι × P'.Xo.ι → ℂ}
    (h : successiveCablePassage (bentCableMat Ai Aj) (bentCableMat Ai Aj) *ᵥ
        vtens y (vecOf (vecMulVec (bentState G) (star (bentState G)))) =
      vtens (vecOf (vecMulVec (bentState G) (star (bentState G)))) y) :
    successiveCablePassage (PaddingPresentations.bentMat P' c i j) (PaddingPresentations.bentMat P' c i j) *ᵥ
        vtens y (vecOf (vecMulVec (stateCol (paddedBent P'.toPaddingData f))
          (star (stateCol (paddedBent P'.toPaddingData f))))) =
      vtens (vecOf (vecMulVec (stateCol (paddedBent P'.toPaddingData f))
          (star (stateCol (paddedBent P'.toPaddingData f))))) y := by
  have e := pairBentReads_of_reduces (Ai := Ai) (Aj := Aj) (Ji := Coord.dagger.adjoint (Coord.dagger.adjoint Ji))
    (Jj := Coord.dagger.adjoint (Coord.dagger.adjoint Jj))
    (by rw [Coord.dagger.adjoint_adjoint]; exact hi) (by rw [Coord.dagger.adjoint_adjoint]; exact hj) h
  rw [Coord.dagger.adjoint_adjoint, Coord.dagger.adjoint_adjoint, bentCompress_bentState, hG] at e
  rw [stateCol_paddedBent]
  exact e

end SymPlGH.Evaluation.Odd.Detectors
