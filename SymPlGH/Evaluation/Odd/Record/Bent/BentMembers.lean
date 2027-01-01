module

public import SymPlGH.Evaluation.Odd.Detectors.BentCable
public import SymPlGH.Evaluation.Odd.Record.PaletteMates
public import SymPlGH.Core.SuccessivePassageInterchange
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent passage and the right multiplication by a bent density as scaled members (Lemma 15.16, Step 1)

The proof of Lemma 15.16, with C := Y (x) Y^v = End(Y), k := dim Y, R : D (x) C -> C
(x) D the cable of c and of its genuine mate and R_(p_t) the right multiplication by p_t on C, at the bent
carriers `Z̄ᵢ ⊗ Zⱼ`.

* `mat_passCableMap`, `checkerboardMatePassage_eq_oppositeProbePassage`, `mat_bentCableMap`: the cable of two passages
  of coordinate spaces is the successive passage of their matrices; with checkerboard block projections the bent
  passage of `Aᵢ`, `Aⱼ` is the successive passage of the opposite passage of `Aᵢ`, of `Aⱼ`, of the opposite passage of
  `Aⱼ` and of `Aᵢ`;
* `bentWord`, `bentCurrents`, `bentRawChart`, `bentChart`: the word, the port currents and the chart of
  `C = (Z̄ᵢ ⊗ Zⱼ) ⊗ (Z̄ⱼ ⊗ Zᵢ)`, in the order of its words and in the coordinates of `End(Kᵢ ⊗ Kⱼ)`;
* `bentRawChart_isometry`, `bentChart_isometry`, `currentCodeMapBank_bentRawWire`, `currentCodeMapBank_bentWire`: the
  charts of `C` are isometric and its identity is a member;
* `scaledMem_bentCable`: **the bent passage of two scaled members of passages of a one-site real probe is a scaled
  member** from the probe followed by `C` to `C` followed by the probe;
* `conjBentState`, `conjBentState_apply`, `scaledMem_conjBentState`: the conjugate bent state `(b, a) ↦ conj (G b a)`,
  the cup of the reversed dual of the word of `Zⱼ` followed by `1 ⊗ Gᴴ`, a scaled member of `Z̄ⱼ ⊗ Zᵢ`;
* `rightMul_bentDensity`, `scaledMem_rightMul_bentDensity`: **the right multiplication by the density `t tᴴ` of the
  bent state `t` of a scaled member `G` is the identity of `Z̄ᵢ ⊗ Zⱼ` beside the density of the conjugate bent state,
  a scaled member on `C`**.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

/-- **The cable of two passages of coordinate spaces is the successive passage of their matrices.** -/
theorem mat_passCableMap {Xo Z₁ Z₂ : Coord} (m₁ : Xo ⊗ Z₁ ⟶ Z₁ ⊗ Xo) (m₂ : Xo ⊗ Z₂ ⟶ Z₂ ⊗ Xo) :
    Coord.mat (passCableMap m₁ m₂) = successiveCarrierPassage (Coord.mat m₁) (Coord.mat m₂) := by
  ext ⟨⟨z₁', z₂'⟩, b'⟩ ⟨b, ⟨z₁, z₂⟩⟩
  rw [successiveCarrierPassage_apply]
  simp only [passCableMap, Coord.mat_comp, Coord.mat_associator_inv, Coord.mat_associator_hom,
    Coord.mat_whiskerLeft, Coord.mat_whiskerRight, Matrix.mul_assoc, Coord.permMatrix_mul, Coord.mul_permMatrix]
  rw [Matrix.mul_apply]
  simp only [Matrix.submatrix_apply, id, Equiv.symm_symm, Equiv.prodAssoc, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact mul_comm _ _

/-- The transposed-block mate is the opposite passage. -/
theorem checkerboardMatePassage_eq_oppositeProbePassage {Z D : Type} (m : Matrix (Z × D) (D × Z) ℂ) :
    checkerboardMatePassage m = oppositeProbePassage m := by
  ext ⟨i, a⟩ ⟨b, j⟩
  rfl

/-- **The bent passage of two passages with checkerboard block projections in matrices**: the successive passage of
the opposite passage of `Aᵢ`, of `Aⱼ`, of the opposite passage of `Aⱼ` and of `Aᵢ`. -/
theorem mat_bentCableMap {Xo Ki Kj : Coord} (Ai : Passage Coord.dagger Xo Ki) (Aj : Passage Coord.dagger Xo Kj)
    (hi : CheckerboardBlockProjections (Coord.mat Ai.map)) (hj : CheckerboardBlockProjections (Coord.mat Aj.map)) :
    Coord.mat (bentCableMap Ai Aj) = successiveCarrierPassage
      (successiveCarrierPassage (oppositeProbePassage (Coord.mat Ai.map)) (Coord.mat Aj.map))
      (successiveCarrierPassage (oppositeProbePassage (Coord.mat Aj.map)) (Coord.mat Ai.map)) := by
  rw [bentCableMap, mat_passCableMap, mat_passCableMap, mat_passCableMap, mat_mateMap, mat_mateMap,
    coordMate_eq_checkerboardMatePassage hi.hermitian, coordMate_eq_checkerboardMatePassage hj.hermitian,
    checkerboardMatePassage_eq_oppositeProbePassage, checkerboardMatePassage_eq_oppositeProbePassage]

end SymPlGH.Evaluation.Odd.Detectors

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Detectors
open SymPlGH.Evaluation.Odd.Detectors.Density (rightMul)
open scoped Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

section Bent

variable {Ki Kj : Coord} {ni nj : ℕ} (xi : Fin ni → Bool) (xj : Fin nj → Bool) (ci : Fin ni → R.PortCurrent)
  (cj : Fin nj → R.PortCurrent) (Hi : Matrix (Fin ni → Fin l ⊕ Fin r) Ki.ι ℂ)
  (Hj : Matrix (Fin nj → Fin l ⊕ Fin r) Kj.ι ℂ)

/-- **The word of `C = (Z̄ᵢ ⊗ Zⱼ) ⊗ (Z̄ⱼ ⊗ Zᵢ)`**: the reversed dual of the word of `Zᵢ`, the word of `Zⱼ`, the reversed
dual of the word of `Zⱼ` and the word of `Zᵢ`. -/
abbrev bentWord : Fin ((ni + nj) + (nj + ni)) → Bool :=
  Fin.append (Fin.append (xi ∘ Fin.rev) xj) (Fin.append (xj ∘ Fin.rev) xi)

/-- The port currents of `C`: the negated reversed currents on the reversed duals. -/
abbrev bentCurrents : Fin ((ni + nj) + (nj + ni)) → R.PortCurrent :=
  Fin.append (Fin.append (fun k => -ci k.rev) cj) (Fin.append (fun k => -cj k.rev) ci)

/-- The chart of `C` in the order of its words. -/
abbrev bentRawChart :
    Matrix (Fin ((ni + nj) + (nj + ni)) → Fin l ⊕ Fin r) ((Ki.ι × Kj.ι) × (Kj.ι × Ki.ι)) ℂ :=
  orderedProductChart (orderedProductChart (reverseDualProbeChart Hi) Hj)
    (orderedProductChart (reverseDualProbeChart Hj) Hi)

/-- **The chart of `C` in the coordinates of `End(Kᵢ ⊗ Kⱼ)`.** -/
def bentChart : Matrix (Fin ((ni + nj) + (nj + ni)) → Fin l ⊕ Fin r) ((Ki.ι × Kj.ι) × (Ki.ι × Kj.ι)) ℂ :=
  (bentRawChart Hi Hj).submatrix id (bentCarrierEquiv Ki Kj).symm

variable {Hi Hj}

private theorem opc_rd_iso {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ} (isoA : Aᴴ * A = 1)
    (isoB : Bᴴ * B = 1) :
    (orderedProductChart (reverseDualProbeChart A) B)ᴴ * orderedProductChart (reverseDualProbeChart A) B = 1 :=
  orderedProductChart_isometry _ _ (reverseDualProbeChart_isometry A isoA) isoB

/-- The raw bent chart of two isometries is an isometry. -/
theorem bentRawChart_isometry (isoI : Hiᴴ * Hi = 1) (isoJ : Hjᴴ * Hj = 1) :
    (bentRawChart Hi Hj)ᴴ * bentRawChart Hi Hj = 1 :=
  orderedProductChart_isometry _ _ (opc_rd_iso isoI isoJ) (opc_rd_iso isoJ isoI)

/-- **The chart of `C` is isometric.** -/
theorem bentChart_isometry (isoI : Hiᴴ * Hi = 1) (isoJ : Hjᴴ * Hj = 1) :
    (bentChart Hi Hj)ᴴ * bentChart Hi Hj = 1 := by
  have e : (bentChart Hi Hj)ᴴ * bentChart Hi Hj =
      ((bentRawChart Hi Hj)ᴴ * bentRawChart Hi Hj).submatrix (bentCarrierEquiv Ki Kj).symm
        (bentCarrierEquiv Ki Kj).symm := by
    rw [bentChart, Matrix.conjTranspose_submatrix]
    exact Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _
  rw [e, bentRawChart_isometry isoI isoJ, Matrix.submatrix_one_equiv]

private theorem wire_rd {n m : ℕ} {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {x : Fin n → Bool} {y : Fin m → Bool} {cx : Fin n → R.PortCurrent} {cy : Fin m → R.PortCurrent}
    {A : Matrix (Fin n → Fin l ⊕ Fin r) X ℂ} {B : Matrix (Fin m → Fin l ⊕ Fin r) Y ℂ}
    (wireA : (1 : Matrix X X ℂ) ∈ R.currentCodeMapBank x x cx cx A A)
    (wireB : (1 : Matrix Y Y ℂ) ∈ R.currentCodeMapBank y y cy cy B B) :
    (1 : Matrix (X × Y) (X × Y) ℂ) ∈ R.currentCodeMapBank (Fin.append (x ∘ Fin.rev) y)
      (Fin.append (x ∘ Fin.rev) y) (Fin.append (fun k => -cx k.rev) cy) (Fin.append (fun k => -cx k.rev) cy)
      (orderedProductChart (reverseDualProbeChart A) B) (orderedProductChart (reverseDualProbeChart A) B) := by
  have h := R.currentCodeMapBank_parallel (currentCodeMapBank_dualWire wireA) wireB
  rwa [Matrix.one_kronecker_one] at h

/-- The identity of `C` in the order of its words is a member. -/
theorem currentCodeMapBank_bentRawWire
    (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ R.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ R.currentCodeMapBank xj xj cj cj Hj Hj) :
    (1 : Matrix ((Ki.ι × Kj.ι) × (Kj.ι × Ki.ι)) ((Ki.ι × Kj.ι) × (Kj.ι × Ki.ι)) ℂ) ∈
      R.currentCodeMapBank (bentWord xi xj) (bentWord xi xj) (bentCurrents ci cj) (bentCurrents ci cj)
        (bentRawChart Hi Hj) (bentRawChart Hi Hj) := by
  have h := R.currentCodeMapBank_parallel (wire_rd wireI wireJ) (wire_rd wireJ wireI)
  rwa [Matrix.one_kronecker_one] at h

/-- **The identity of `C` is a member.** -/
theorem currentCodeMapBank_bentWire
    (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ R.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ R.currentCodeMapBank xj xj cj cj Hj Hj) :
    (1 : Matrix ((Ki.ι × Kj.ι) × (Ki.ι × Kj.ι)) ((Ki.ι × Kj.ι) × (Ki.ι × Kj.ι)) ℂ) ∈
      R.currentCodeMapBank (bentWord xi xj) (bentWord xi xj) (bentCurrents ci cj) (bentCurrents ci cj)
        (bentChart Hi Hj) (bentChart Hi Hj) := by
  have h := R.currentCodeMapBank_recastCuts (currentCodeMapBank_bentRawWire xi xj ci cj wireI wireJ) rfl rfl rfl
    rfl rfl rfl (bentCarrierEquiv Ki Kj).symm (bentCarrierEquiv Ki Kj).symm rfl rfl
  rwa [Matrix.submatrix_one_equiv] at h

/-- **The bent passage of two scaled members of passages of a one-site real probe is a scaled member** from the probe
followed by `C` to `C` followed by the probe, in the coordinates of `End(Kᵢ ⊗ Kⱼ)`: the successive passage of the
genuine mate of `Mᵢ`, of `Mⱼ`, of the genuine mate of `Mⱼ` and of `Mᵢ`. -/
theorem scaledMem_bentCable {D : Type} [Fintype D] [DecidableEq D] {pr : Fin 1 → Bool}
    {Jp : Matrix (Fin 1 → Fin l ⊕ Fin r) D ℂ} (probeIso : Jpᴴ * Jp = 1) (probeReal : Jp.map star = Jp)
    (isoI : Hiᴴ * Hi = 1) (isoJ : Hjᴴ * Hj = 1)
    (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ R.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ R.currentCodeMapBank xj xj cj cj Hj Hj)
    {Mi : Matrix (Ki.ι × D) (D × Ki.ι) ℂ} {Mj : Matrix (Kj.ι × D) (D × Kj.ι) ℂ}
    (hMi : Mi ∈ R.ScaledMem (Fin.append pr xi) (Fin.append xi pr) (Fin.append 0 ci) (Fin.append ci 0)
      (orderedProductChart Jp Hi) (orderedProductChart Hi Jp))
    (hMj : Mj ∈ R.ScaledMem (Fin.append pr xj) (Fin.append xj pr) (Fin.append 0 cj) (Fin.append cj 0)
      (orderedProductChart Jp Hj) (orderedProductChart Hj Jp)) :
    reindexCarrier (bentCarrierEquiv Ki Kj) (successiveCarrierPassage
        (successiveCarrierPassage (oppositeProbePassage Mi) Mj)
        (successiveCarrierPassage (oppositeProbePassage Mj) Mi)) ∈
      R.ScaledMem (Fin.append pr (bentWord xi xj)) (Fin.append (bentWord xi xj) pr)
        (Fin.append 0 (bentCurrents ci cj)) (Fin.append (bentCurrents ci cj) 0)
        (orderedProductChart Jp (bentChart Hi Hj)) (orderedProductChart (bentChart Hi Hj) Jp) := by
  have oi := scaledMem_oppositeProbe probeReal hMi
  have oj := scaledMem_oppositeProbe probeReal hMj
  have s1 := scaledMem_successiveCarrierPassage probeIso (reverseDualProbeChart_isometry Hi isoI) isoJ oi hMj
    (currentCodeMapBank_dualWire wireI) wireJ
  have s2 := scaledMem_successiveCarrierPassage probeIso (reverseDualProbeChart_isometry Hj isoJ) isoI oj hMi
    (currentCodeMapBank_dualWire wireJ) wireI
  have s3 := scaledMem_successiveCarrierPassage probeIso (opc_rd_iso isoI isoJ) (opc_rd_iso isoJ isoI) s1 s2
    (wire_rd wireI wireJ) (wire_rd wireJ wireI)
  exact scaledMem_recastCuts s3 rfl rfl rfl rfl rfl rfl
    (Equiv.prodCongr (Equiv.refl D) (bentCarrierEquiv Ki Kj)).symm
    (Equiv.prodCongr (bentCarrierEquiv Ki Kj) (Equiv.refl D)).symm rfl rfl

/-- The unnormalized empty chart is isometric. -/
private theorem emptyPacketChart_iso :
    (emptyPacketChart (l := l) (r := r))ᴴ * emptyPacketChart (l := l) (r := r) = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [emptyPacketChart, Matrix.mul_apply]

/-- **The conjugate bent state** `(b, a) ↦ conj (G b a)` of `G : Kᵢ → Kⱼ`, on `K̄ⱼ ⊗ Kᵢ`: the cup of `K̄ⱼ ⊗ Kⱼ`
followed by `1 ⊗ Gᴴ`. -/
def conjBentState {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (G : Matrix B A ℂ) :
    Matrix (B × A) Unit ℂ :=
  ((1 : Matrix B B ℂ) ⊗ₖ Gᴴ) * (coordinateCupColumn : Matrix (B × B) Unit ℂ)

/-- The entries of the conjugate bent state. -/
theorem conjBentState_apply {A B : Type} [Fintype A] [Fintype B] [DecidableEq B] (G : Matrix B A ℂ) (b : B)
    (a : A) : conjBentState G (b, a) () = star (G b a) := by
  simp only [conjBentState, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, coordinateCupColumn, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_one, mul_zero]
  simp

/-- **The conjugate bent state of a scaled member is a scaled member** of `Z̄ⱼ ⊗ Zᵢ`: the cup of the reversed dual of
the word of `Zⱼ` followed by `1 ⊗ Gᴴ`. -/
theorem scaledMem_conjBentState [Nonempty Kj.ι] (adj : R.AdjointClosed) (isoJ : Hjᴴ * Hj = 1)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ R.currentCodeMapBank xj xj cj cj Hj Hj)
    {G : Matrix Kj.ι Ki.ι ℂ} (hG : G ∈ R.ScaledMem xi xj ci cj Hi Hj) :
    conjBentState G ∈ R.ScaledMem Fin.elim0 (Fin.append (xj ∘ Fin.rev) xi)
      Fin.elim0 (Fin.append (fun k => -cj k.rev) ci) emptyPacketChart
      (orderedProductChart (reverseDualProbeChart Hj) Hi) := by
  have cup := currentCodeMapBank_dualCup wireJ
  have mid := scaledMem_parallel (scaledMem_of_mem (currentCodeMapBank_dualWire wireJ)) (scaledMem_adjoint' adj hG)
  exact scaledMem_series (opc_rd_iso isoJ isoJ) (scaledMem_of_mem cup) mid

/-- **The right multiplication by the density of the bent state is the identity of `Z̄ᵢ ⊗ Zⱼ` beside the density of
the conjugate bent state**, in the coordinates of `End(Kᵢ ⊗ Kⱼ)`. -/
theorem rightMul_bentDensity (G : Matrix Kj.ι Ki.ι ℂ) :
    rightMul (Matrix.vecMulVec (bentState G) (star (bentState G))) =
      ((1 : Matrix (Ki.ι × Kj.ι) (Ki.ι × Kj.ι) ℂ) ⊗ₖ (conjBentState G * (conjBentState G)ᴴ)).submatrix
        (bentCarrierEquiv Ki Kj).symm (bentCarrierEquiv Ki Kj).symm := by
  ext ⟨⟨a, b⟩, ⟨a', b'⟩⟩ ⟨⟨a₂, b₂⟩, ⟨a₂', b₂'⟩⟩
  simp only [rightMul, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, bentState]
  change _ = (1 : Matrix (Ki.ι × Kj.ι) (Ki.ι × Kj.ι) ℂ) (a, b) (a₂, b₂) *
    (conjBentState G * (conjBentState G)ᴴ) (b', a') (b₂', a₂')
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply, conjBentState_apply, conjBentState_apply,
    star_star]
  ring

/-- **The right multiplication by the density `t tᴴ` of the bent state `t` of a scaled member `G` is a scaled member on
`C`** (Lemma 15.16: `R_(p_t)`). -/
theorem scaledMem_rightMul_bentDensity [Nonempty Kj.ι] (adj : R.AdjointClosed)
    (isoJ : Hjᴴ * Hj = 1) (wireI : (1 : Matrix Ki.ι Ki.ι ℂ) ∈ R.currentCodeMapBank xi xi ci ci Hi Hi)
    (wireJ : (1 : Matrix Kj.ι Kj.ι ℂ) ∈ R.currentCodeMapBank xj xj cj cj Hj Hj)
    {G : Matrix Kj.ι Ki.ι ℂ} (hG : G ∈ R.ScaledMem xi xj ci cj Hi Hj) :
    rightMul (Matrix.vecMulVec (bentState G) (star (bentState G))) ∈ R.ScaledMem (bentWord xi xj) (bentWord xi xj)
      (bentCurrents ci cj) (bentCurrents ci cj) (bentChart Hi Hj) (bentChart Hi Hj) := by
  have s := scaledMem_conjBentState xi xj ci cj adj isoJ wireJ hG
  have ss := scaledMem_series emptyPacketChart_iso (scaledMem_adjoint' adj s) s
  have raw := scaledMem_parallel (scaledMem_of_mem (wire_rd wireI wireJ)) ss
  rw [rightMul_bentDensity]
  exact scaledMem_recastCuts raw rfl rfl rfl rfl rfl rfl (bentCarrierEquiv Ki Kj).symm (bentCarrierEquiv Ki Kj).symm
    rfl rfl

end Bent

end SymPlGH.TwoSorted.ResiduePalette
