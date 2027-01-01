module

public import SymPlGH.Evaluation.Odd.Detectors.BentReduction
public import SymPlGH.Core.Checkerboard.CheckerboardSourceMateCube
public import SymPlGH.Core.Checkerboard.CheckerboardCurrentPassageIsometry

@[expose] public section

attribute [local simp] Function.swap

/-!
# The bent passage of passages with checkerboard block projections (Lemmas 13.4 and 15.16)

The proof of Lemma 15.16: the cable `R : D ⊗ C → C ⊗ D` of `c` and of its genuine
mate, and both partial transposes of `c` (its genuine mates) are unitary.

For passages `Aᵢ`, `Aⱼ` of a coordinate space `Xo` through coordinate spaces whose blocks are orthogonal projections
resolving the identity in rows and in columns (`CheckerboardBlockProjections`, the conclusion of Section 15):

* `mat_mateMap`, `passageBlock_coordMate`: the genuine mate for the standard duality is `coordMate`, its block at
  `(x', x)` the conjugate of the block of the passage at `(x, x')`; `coordMate_eq_checkerboardMatePassage`: with
  Hermitian blocks it is the transposed-block mate `checkerboardMatePassage`, so (`blockMate`) **the genuine mate is a
  unitary passage with checkerboard block projections** (Lemma 13.4);
* `matPassage`: a unitary matrix as a passage of coordinate spaces;
* `ProbeFlip`, `probeFlip_iff_mulVec`, `ProbeFlip.passCableMap`, `probeFlip_of_rowSum`: a passage passing a state of
  the passing space literally, closed under cables, from the row sums of the blocks;
* `bentCableMat`: the bent passage `bentCableMap Aᵢ Aⱼ` read in the coordinates of `End(Kᵢ ⊗ Kⱼ)`;
  `bentCableMat_unitary`, `bentCableMat_cup`, `bentCableMat_flip`: it is unitary, passes the identity vector `I_Y` of
  `End(Y)`, `R(d ⊗ I_Y) = I_Y ⊗ d`, and passes the vector of ones of `Xo`, `R(η ⊗ z) = z ⊗ η` (the cup naturality and
  the unit flip of Step 1);
* `PaddingPresentations.bentMat_reads_of_frame`: **the bent padded ordinary passage passes the
  density of the bent state of a
  padded map `f⁺` literally on `x` when the ordinary passages are reductions of passages `Aᵢ`, `Aⱼ` along the adjoints
  of `Jᵢ`, `Jⱼ`, `Jⱼᴴ G Jᵢ = f⁺`, and the bent passage of `Aᵢ`, `Aⱼ` passes the density of the bent state of `G`
  literally on `x`** (the mulVec premise of `PaddingPresentations.vacuumReads_of_mulVec`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Detectors

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.CopyPartition
  SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Evaluation.Odd.Detectors.Density (tens tens' idVec vecOf UnitFlip)
open scoped Kronecker

/-! ### The genuine mate in coordinates -/

/-- **The genuine mate of a passage in coordinates**: `m^∨((a, x'), (x, b)) = conj m((a, x), (x', b))`. -/
def coordMate {Z D : Type} (m : Matrix (Z × D) (D × Z) ℂ) : Matrix (Z × D) (D × Z) ℂ :=
  Matrix.of fun p q => star (m (p.1, q.1) (p.2, q.2))

/-- **The genuine mate for the standard duality is `coordMate`.** -/
theorem mat_mateMap {Xo Z : Coord} (r : Passage Coord.dagger Xo Z) :
    Coord.mat (mateMap (coordCup Z) (coordCap Z) r) = coordMate (Coord.mat r.map) := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  simp only [mateMap, Coord.mat_comp, ← Matrix.mulVec_mulVec, mulVec_mat_whiskerLeft, mulVec_mat_whiskerRight,
    Coord.mat_associator_hom, Coord.mat_associator_inv, Coord.mat_leftUnitor_inv, Coord.mat_rightUnitor_hom,
    permMatrix_mulVec]
  funext ⟨a, x'⟩
  simp [Function.comp, Equiv.prodAssoc, Equiv.punitProd, Equiv.prodPUnit, Matrix.mulVec, dotProduct,
    coord_sum_tensor, coord_sum_unit, coordCup, coordCap, coordMate, mat_dagger_adjoint, Finset.sum_ite_eq,
    ite_mul, mul_ite]
  rw [Finset.sum_comm]
  rfl

/-- **With Hermitian blocks the genuine mate is the transposed-block mate.** -/
theorem coordMate_eq_checkerboardMatePassage {Z D : Type} {m : Matrix (Z × D) (D × Z) ℂ}
    (h : ∀ a x, (passageBlock m a x).IsHermitian) : coordMate m = checkerboardMatePassage m := by
  ext ⟨i, a⟩ ⟨b, j⟩
  have e := congrFun (congrFun (h b a) j) i
  simp only [conjTranspose_apply] at e
  simp only [coordMate, checkerboardMatePassage, Matrix.of_apply]
  rw [← e]
  rfl

/-- **The genuine mate of a passage with checkerboard block projections has checkerboard block projections.** -/
theorem blockProjections_mateMap {Xo Z : Coord} {r : Passage Coord.dagger Xo Z}
    (h : CheckerboardBlockProjections (Coord.mat r.map)) :
    CheckerboardBlockProjections (Coord.mat (mateMap (coordCup Z) (coordCap Z) r)) := by
  rw [mat_mateMap, coordMate_eq_checkerboardMatePassage h.hermitian]
  exact h.mate

/-- **The genuine mate of a passage with checkerboard block projections, as a passage** (Section 15). -/
def blockMate {Xo Z : Coord} (r : Passage Coord.dagger Xo Z) (h : CheckerboardBlockProjections (Coord.mat r.map)) :
    Passage Coord.dagger Xo Z where
  map := mateMap (coordCup Z) (coordCap Z) r
  unitary_left := by
    apply Coord.hom_ext
    rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id]
    exact (blockProjections_mateMap h).unitary.1
  unitary_right := by
    apply Coord.hom_ext
    rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id]
    exact (blockProjections_mateMap h).unitary.2

/-- **A unitary matrix of a passage as a passage of coordinate spaces.** -/
def matPassage {D K : Type} [Fintype D] [DecidableEq D] [Fintype K] [DecidableEq K]
    (m : Matrix (K × D) (D × K) ℂ) (h : mᴴ * m = 1 ∧ m * mᴴ = 1) : Passage Coord.dagger (⟨D⟩ : Coord) ⟨K⟩ where
  map := Coord.ofMat m
  unitary_left := Coord.hom_ext h.1
  unitary_right := Coord.hom_ext h.2

/-! ### The probe state passing a passage -/

/-- **A passage passes a state `e` of the passing space literally**: `m (e ⊗ z) = z ⊗ e` for every `z`. -/
def ProbeFlip {Xo Z : Coord} (m : Xo ⊗ Z ⟶ Z ⊗ Xo) (e : 𝟙_ Coord ⟶ Xo) : Prop :=
  (λ_ Z).inv ≫ (e ▷ Z) ≫ m = (ρ_ Z).inv ≫ (Z ◁ e)

/-- The probe flip condition, in coordinates. -/
theorem probeFlip_iff_mulVec {Xo Z : Coord} (m : Xo ⊗ Z ⟶ Z ⊗ Xo) (e : 𝟙_ Coord ⟶ Xo) :
    ProbeFlip m e ↔ ∀ y : Z.ι → ℂ, Coord.mat m *ᵥ vtens (stateCol e) y = vtens y (stateCol e) := by
  have hL : ∀ y, Coord.mat ((λ_ Z).inv ≫ (e ▷ Z) ≫ m) *ᵥ y = Coord.mat m *ᵥ vtens (stateCol e) y := by
    intro y
    simp only [Coord.mat_comp, ← Matrix.mulVec_mulVec]
    rw [mulVec_whiskerRight_state]
  have hR : ∀ y, Coord.mat ((ρ_ Z).inv ≫ (Z ◁ e)) *ᵥ y = vtens y (stateCol e) := by
    intro y
    simp only [Coord.mat_comp, ← Matrix.mulVec_mulVec]
    rw [mulVec_whiskerLeft_state]
  unfold ProbeFlip
  constructor
  · intro h y
    rw [← hL, ← hR, h]
  · intro h
    apply Coord.hom_ext
    rw [Matrix.ext_iff_mulVec]
    intro y
    rw [hL, hR, h]

/-- **The cable of two passages passing a state passes it.** -/
theorem ProbeFlip.passCableMap {Xo Z₁ Z₂ : Coord} {m₁ : Xo ⊗ Z₁ ⟶ Z₁ ⊗ Xo} {m₂ : Xo ⊗ Z₂ ⟶ Z₂ ⊗ Xo}
    {e : 𝟙_ Coord ⟶ Xo} (h₁ : ProbeFlip m₁ e) (h₂ : ProbeFlip m₂ e) :
    ProbeFlip (Detectors.passCableMap m₁ m₂) e := by
  unfold ProbeFlip at h₁ h₂ ⊢
  unfold Detectors.passCableMap
  calc (λ_ (Z₁ ⊗ Z₂)).inv ≫ e ▷ (Z₁ ⊗ Z₂) ≫ (α_ Xo Z₁ Z₂).inv ≫ m₁ ▷ Z₂ ≫ (α_ Z₁ Xo Z₂).hom ≫ Z₁ ◁ m₂ ≫
        (α_ Z₁ Z₂ Xo).inv
      = 𝟙 _ ⊗≫ ((λ_ Z₁).inv ≫ e ▷ Z₁ ≫ m₁) ▷ Z₂ ⊗≫ Z₁ ◁ m₂ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ Z₁ ◁ ((λ_ Z₂).inv ≫ e ▷ Z₂ ≫ m₂) ⊗≫ 𝟙 _ := by rw [h₁]; monoidal
    _ = _ := by rw [h₂]; monoidal

/-- The state of ones. -/
def onesState (Xo : Coord) : 𝟙_ Coord ⟶ Xo := Coord.ofMat (Matrix.of fun _ _ => 1)

/-- **A passage whose blocks sum to the identity at each output label passes the state of ones.** -/
theorem probeFlip_of_rowSum {Xo Z : Coord} (m : Xo ⊗ Z ⟶ Z ⊗ Xo)
    (h : ∀ a, ∑ x, passageBlock (Coord.mat m) a x = 1) : ProbeFlip m (onesState Xo) := by
  rw [probeFlip_iff_mulVec]
  intro y
  funext ⟨k, a⟩
  have e := congrArg (fun M => (M *ᵥ y) k) (h a)
  simp only [Matrix.sum_mulVec, Finset.sum_apply, Matrix.one_mulVec] at e
  simp only [Matrix.mulVec, dotProduct, coord_sum_tensor, vtens, stateCol, onesState, Coord.mat_ofMat,
    Matrix.of_apply, one_mul, mul_one, passageBlock] at e ⊢
  rw [← e, Finset.sum_comm]

/-! ### The bent passage -/

section Bent

variable {Xo Ki Kj : Coord} (Ai : Passage Coord.dagger Xo Ki) (Aj : Passage Coord.dagger Xo Kj)
  (hi : CheckerboardBlockProjections (Coord.mat Ai.map)) (hj : CheckerboardBlockProjections (Coord.mat Aj.map))

/-- **The bent passage of two passages with checkerboard block projections**: the cable of the genuine mate of `Aᵢ`
and of `Aⱼ`, then of the genuine mate of `Aⱼ` and of `Aᵢ`. -/
def bentPassageOf : Passage Coord.dagger Xo ((Ki ⊗ Kj) ⊗ (Kj ⊗ Ki)) :=
  ((blockMate Ai hi).cable Aj).cable ((blockMate Aj hj).cable Ai)

/-- **The bent passage as a matrix** in the coordinates of `End(Kᵢ ⊗ Kⱼ)`. -/
abbrev bentCableMat : Matrix (((Ki.ι × Kj.ι) × (Ki.ι × Kj.ι)) × Xo.ι) (Xo.ι × ((Ki.ι × Kj.ι) × (Ki.ι × Kj.ι))) ℂ :=
  reindexCarrier (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj))

include hi hj in
/-- **The bent passage is unitary.** -/
theorem bentCableMat_unitary :
    (bentCableMat Ai Aj)ᴴ * bentCableMat Ai Aj = 1 ∧ bentCableMat Ai Aj * (bentCableMat Ai Aj)ᴴ = 1 := by
  constructor
  · apply reindexCarrier_unitary
    have h := congrArg Coord.mat (bentPassageOf Ai Aj hi hj).unitary_left
    rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id] at h
    exact h
  · apply reindexCarrier_counitary
    have h := congrArg Coord.mat (bentPassageOf Ai Aj hi hj).unitary_right
    rw [Coord.mat_comp, mat_dagger_adjoint, Coord.mat_id] at h
    exact h

/-- **The identity vector of `End(Kᵢ ⊗ Kⱼ)` passes the bent passage literally** (the genuine mates). -/
theorem bentPassageOf_transparent :
    (bentPassageOf Ai Aj hi hj).Transparent (nestCup (coordCup Ki) (coordCup Kj)) := by
  rw [transparent_iff_passNatural]
  have h₁ := mate_cup_natural (coordCup _) (coordCap _) (coord_zig _) Ai (blockMate Ai hi) rfl
  have h₀ := mate_cup_natural (coordCup _) (coordCap _) (coord_zig _) Aj (blockMate Aj hj) rfl
  have h₂ := (cap_natural_of_cup (coordCup _) (coordCap _) (coord_zig _) (coord_zag _) Aj (blockMate Aj hj)
    h₀).adjoint
  rw [coordCap_adjoint] at h₂
  exact nestCup_natural (coordCup _) (coordCup _) h₁ h₂

include hi hj in
/-- **The cup naturality of the bent passage**: `R(d ⊗ I_Y) = I_Y ⊗ d`. -/
theorem bentCableMat_cup (v : Xo.ι → ℂ) : bentCableMat Ai Aj *ᵥ tens v idVec = tens' idVec v := by
  have hT := bentPassageOf_transparent Ai Aj hi hj
  have hR : ReadsOn (bentCableMap Ai Aj) (𝟙 _) (nestCup (coordCup Ki) (coordCup Kj))
      (nestCup (coordCup Ki) (coordCup Kj)) := by
    unfold ReadsOn
    rw [Category.id_comp, Category.id_comp]
    exact hT
  have h := (readsOn_iff_mulVec _ _ _ _).mp hR v
  rw [Coord.mat_id, Matrix.one_mulVec] at h
  have h' := (reindexCarrier_reads_iff (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj)) v
    (stateCol (nestCup (coordCup Ki) (coordCup Kj)))).mpr h
  rw [stateCol_nestCup] at h'
  exact h'

include hi hj in
/-- **The unit flip of the bent passage**: the vector of ones of `Xo` passes it literally. -/
theorem bentCableMat_flip : UnitFlip (bentCableMat Ai Aj) (fun _ => 1) := by
  have fA : ∀ {K : Coord} (A : Passage Coord.dagger Xo K), CheckerboardBlockProjections (Coord.mat A.map) →
      ProbeFlip A.map (onesState Xo) ∧ ProbeFlip (mateMap (coordCup K) (coordCap K) A) (onesState Xo) :=
    fun A hA => ⟨probeFlip_of_rowSum _ hA.rowSum, probeFlip_of_rowSum _ (blockProjections_mateMap hA).rowSum⟩
  have hf : ProbeFlip (bentCableMap Ai Aj) (onesState Xo) :=
    ((fA Ai hi).2.passCableMap (fA Aj hj).1).passCableMap ((fA Aj hj).2.passCableMap (fA Ai hi).1)
  intro z
  have h := (probeFlip_iff_mulVec _ _).mp hf (z ∘ bentCarrierEquiv Ki Kj)
  have h' := (reindexCarrier_reads_iff (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj))
    (stateCol (onesState Xo)) (z ∘ bentCarrierEquiv Ki Kj)).mpr h
  have hz : (z ∘ bentCarrierEquiv Ki Kj) ∘ (bentCarrierEquiv Ki Kj).symm = z := by
    funext q
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [hz] at h'
  exact h'

end Bent

/-! ### The bent padded ordinary passages from larger carriers -/

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

/-- **The vacuum read of a bent density at the padded ordinary passage from a larger carrier** (Lemma 15.16, on the
padded spaces inside larger carriers): if the ordinary passages through `obj i`, `obj j` are the reductions of
passages `Aᵢ`, `Aⱼ` along the adjoints of `Jᵢ`, `Jⱼ`, the matrix `G` reads the padded map `f⁺` through them
(`Jⱼᴴ G Jᵢ = f⁺`), and the bent passage of `Aᵢ`, `Aⱼ` passes the density of the bent state of `G` literally on `x`,
then the bent padded ordinary passage passes the density of the bent state of `f⁺` literally on `x`. -/
theorem PaddingPresentations.bentMat_reads_of_frame {κ : PadCoordReading d} {M H Yp : C}
    (P' : PaddingPresentations κ M H Yp) {ι : Type} {obj : ι → C} (c : ∀ i, Passage d Yp (obj i)) {i j : ι}
    {Ki Kj : Coord} (Ai : Passage Coord.dagger P'.Xo Ki) (Aj : Passage Coord.dagger P'.Xo Kj)
    (Ji : P'.toPaddingData.padObj (obj i) ⟶ Ki) (Jj : P'.toPaddingData.padObj (obj j) ⟶ Kj)
    (hi : CarrierReduces (P'.toPaddingData.ordinaryPassage (c i)).map Ai.map (Coord.dagger.adjoint Ji))
    (hj : CarrierReduces (P'.toPaddingData.ordinaryPassage (c j)).map Aj.map (Coord.dagger.adjoint Jj))
    {f : obj i ⟶ obj j} {G : Matrix Kj.ι Ki.ι ℂ}
    (hG : (Coord.mat Jj)ᴴ * G * Coord.mat Ji = Coord.mat (P'.toPaddingData.padMap f)) {x : P'.Xo.ι → ℂ}
    (h : bentCableMat Ai Aj *ᵥ tens x (vecOf (vecMulVec (bentState G) (star (bentState G)))) =
      tens' (vecOf (vecMulVec (bentState G) (star (bentState G)))) x) :
    PaddingPresentations.bentMat P' c i j *ᵥ
        tens x (vecOf (vecMulVec (stateCol (paddedBent P'.toPaddingData f))
          (star (stateCol (paddedBent P'.toPaddingData f))))) =
      tens' (vecOf (vecMulVec (stateCol (paddedBent P'.toPaddingData f))
        (star (stateCol (paddedBent P'.toPaddingData f))))) x := by
  have e := bentReads_of_reduces (Ai := Ai) (Aj := Aj) (Ji := Coord.dagger.adjoint (Coord.dagger.adjoint Ji))
    (Jj := Coord.dagger.adjoint (Coord.dagger.adjoint Jj))
    (by rw [Coord.dagger.adjoint_adjoint]; exact hi) (by rw [Coord.dagger.adjoint_adjoint]; exact hj) h
  rw [Coord.dagger.adjoint_adjoint, Coord.dagger.adjoint_adjoint, bentCompress_bentState, hG] at e
  rw [stateCol_paddedBent]
  exact e

end SymPlGH.Evaluation.Odd.Detectors
