module

public import SymPlGH.Evaluation.Odd.Detectors.BentMatrices
public import SymPlGH.Evaluation.Odd.Detectors.DensityChannel

/-!
# The bent padded ordinary passages as restrictions of bent passages on larger carriers (Lemma 15.16, Steps 2–3)

The proof of Lemma 15.16: with `R : D ⊗ C → C ⊗ D` the cable of `c` and of its genuine
mate, for `d` in the vacuum range `P_0 D` one has `R(d ⊗ p_t) = p_t ⊗ d`; for the padding, the cable
is formed on carriers that contain the padded spaces `Z_T` isometrically, and the literal passage of a density
proved there restricts to the padded spaces.

A passage `m'` of `Xo` through `K` **reduces** to a passage `m` through `Z` along `J : Z → K` when
`(1 ⊗ J) m' = m (J ⊗ 1)` (`CarrierReduces`). For coordinate spaces with their standard dualities:

* `coordConj`, `coordCup_conj`, `coordCap_conj`: the entrywise conjugate `J̄` of `J` moves along the cup and the cap as
  the adjoint of `J`;
* `CarrierReduces.mateMap`, `CarrierReduces.passCableMap`, `CarrierReduces.bentCableMap`: the genuine mates reduce
  along `J̄`, the cables along the tensor products, so the bent passage `bentCableMap Oᵢ Oⱼ` of two passages (the cable
  of the genuine mate of `Oᵢ`, `Oⱼ`, the genuine mate of `Oⱼ` and `Oᵢ`, the passage of `PaddingPresentations.bentMap`)
  reduces along `(J̄ᵢ ⊗ Jⱼ) ⊗ (J̄ⱼ ⊗ Jᵢ)`;
* `CarrierReduces.mulVec`: a literal passage of a vector `w` survives the reduction as the literal passage of `J w`;
* `bentState`, `bentCompress`, `bentCompress_bentState`, `bentCompress_density`: the bent state `t(a, b) = G(b, a)` of
  a matrix `G`, compressed by `Lᴴ`, `L = J̄ᵢ ⊗ Jⱼ`, is the bent state of `Jⱼᴴ G Jᵢ`, and the reduction map of the bent
  passages carries the vector of `t tᴴ` to the vector of the compressed density (`kronecker_mulVec_vtens`);
* `bentReads_of_reduces`: **if the bent passage of two passages `Aᵢ`, `Aⱼ` passes the density `vec(t tᴴ)` of a vector
  `t` literally on a vector `x`, and the passages `Oᵢ`, `Oⱼ` are their reductions along the adjoints of `Jᵢ`, `Jⱼ`,
  then the bent passage of `Oᵢ`, `Oⱼ` passes the density of the compressed vector `Lᴴ t` literally on `x`**.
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

/-! ### The conjugate of a map along the standard dualities -/

/-- The entrywise conjugate of a map of coordinate spaces. -/
def coordConj {Z K : Coord} (J : Z ⟶ K) : Z ⟶ K := Coord.ofMat ((Coord.mat J).map star)

/-- **The cup of `Z` carries the conjugate of `J` to the adjoint of `J` on the cup of `K`.** -/
theorem coordCup_conj {Z K : Coord} (J : Z ⟶ K) :
    coordCup Z ≫ (coordConj J ▷ Z) = coordCup K ≫ (K ◁ Coord.dagger.adjoint J) := by
  ext ⟨k, z⟩ u
  cases u
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, coordCup, coordConj, Coord.mat_ofMat,
    mat_dagger_adjoint, Matrix.mul_apply, kroneckerMap_apply, Matrix.of_apply, Matrix.map_apply, conjTranspose_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq, ite_mul, mul_ite]

/-- **The cap of `K` carries the conjugate of `J` to the adjoint of `J` on the cap of `Z`.** -/
theorem coordCap_conj {Z K : Coord} (J : Z ⟶ K) :
    (K ◁ coordConj J) ≫ coordCap K = (Coord.dagger.adjoint J ▷ Z) ≫ coordCap Z := by
  ext u ⟨k, z⟩
  cases u
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, coordCap, coordConj, Coord.mat_ofMat,
    mat_dagger_adjoint, Matrix.mul_apply, kroneckerMap_apply, Matrix.of_apply, Matrix.map_apply, conjTranspose_apply,
    Matrix.one_apply, coord_sum_tensor]
  simp [Finset.sum_ite_eq, ite_mul, mul_ite, eq_comm]

/-! ### Reductions of passages along maps of the carriers -/

/-- **A passage `m'` of `Xo` through `K` reduces to a passage `m` through `Z` along `J : Z → K`**:
`(1 ⊗ J) m' = m (J ⊗ 1)`. -/
def CarrierReduces {Xo Z K : Coord} (m' : Xo ⊗ K ⟶ K ⊗ Xo) (m : Xo ⊗ Z ⟶ Z ⊗ Xo) (J : Z ⟶ K) : Prop :=
  (Xo ◁ J) ≫ m' = m ≫ (J ▷ Xo)

/-- **The cables of reduced passages reduce along the tensor product.** -/
theorem CarrierReduces.passCableMap {Xo Z₁ Z₂ K₁ K₂ : Coord} {m₁' : Xo ⊗ K₁ ⟶ K₁ ⊗ Xo}
    {m₁ : Xo ⊗ Z₁ ⟶ Z₁ ⊗ Xo} {J₁ : Z₁ ⟶ K₁} {m₂' : Xo ⊗ K₂ ⟶ K₂ ⊗ Xo} {m₂ : Xo ⊗ Z₂ ⟶ Z₂ ⊗ Xo}
    {J₂ : Z₂ ⟶ K₂} (h₁ : CarrierReduces m₁' m₁ J₁) (h₂ : CarrierReduces m₂' m₂ J₂) :
    CarrierReduces (Detectors.passCableMap m₁' m₂') (Detectors.passCableMap m₁ m₂) (J₁ ⊗ₘ J₂) := by
  unfold CarrierReduces at h₁ h₂ ⊢
  unfold Detectors.passCableMap
  calc Xo ◁ (J₁ ⊗ₘ J₂) ≫ (α_ Xo K₁ K₂).inv ≫ m₁' ▷ K₂ ≫ (α_ K₁ Xo K₂).hom ≫ K₁ ◁ m₂' ≫ (α_ K₁ K₂ Xo).inv
      = 𝟙 _ ⊗≫ (Xo ◁ J₁) ▷ Z₂ ⊗≫ ((Xo ⊗ K₁) ◁ J₂ ≫ m₁' ▷ K₂) ⊗≫ K₁ ◁ m₂' ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ (Xo ◁ J₁) ▷ Z₂ ⊗≫ (m₁' ▷ Z₂ ≫ (K₁ ⊗ Xo) ◁ J₂) ⊗≫ K₁ ◁ m₂' ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ ((Xo ◁ J₁) ≫ m₁') ▷ Z₂ ⊗≫ K₁ ◁ ((Xo ◁ J₂) ≫ m₂') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (m₁ ≫ J₁ ▷ Xo) ▷ Z₂ ⊗≫ K₁ ◁ (m₂ ≫ J₂ ▷ Xo) ⊗≫ 𝟙 _ := by rw [h₁, h₂]
    _ = 𝟙 _ ⊗≫ m₁ ▷ Z₂ ⊗≫ (J₁ ▷ (Xo ⊗ Z₂) ≫ K₁ ◁ m₂) ⊗≫ K₁ ◁ J₂ ▷ Xo ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ m₁ ▷ Z₂ ⊗≫ (Z₁ ◁ m₂ ≫ J₁ ▷ (Z₂ ⊗ Xo)) ⊗≫ K₁ ◁ J₂ ▷ Xo ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = _ := by rw [MonoidalCategory.tensorHom_def]; monoidal

/-- **The genuine mates of reduced passages reduce along the conjugate map.** -/
theorem CarrierReduces.mateMap {Xo Z K : Coord} {rA : Passage Coord.dagger Xo K} {r : Passage Coord.dagger Xo Z}
    {J : Z ⟶ K} (h : CarrierReduces rA.map r.map J) :
    CarrierReduces (Detectors.mateMap (coordCup K) (coordCap K) rA) (Detectors.mateMap (coordCup Z) (coordCap Z) r)
      (coordConj J) := by
  have ha : Coord.dagger.adjoint rA.map ≫ (Xo ◁ Coord.dagger.adjoint J) =
      (Coord.dagger.adjoint J ▷ Xo) ≫ Coord.dagger.adjoint r.map := by
    have e := congrArg Coord.dagger.adjoint h
    rw [Coord.dagger.adjoint_comp, Coord.dagger.adjoint_comp, Coord.dagger.adjoint_whiskerLeft,
      Coord.dagger.adjoint_whiskerRight] at e
    exact e
  unfold CarrierReduces
  symm
  calc Detectors.mateMap (coordCup Z) (coordCap Z) r ≫ coordConj J ▷ Xo
      = 𝟙 _ ⊗≫ coordCup Z ▷ (Xo ⊗ Z) ⊗≫ Z ◁ (Coord.dagger.adjoint r.map ▷ Z) ⊗≫
          (Z ◁ (Xo ◁ coordCap Z) ≫ coordConj J ▷ (Xo ⊗ 𝟙_ _)) ⊗≫ 𝟙 _ := by
        unfold Detectors.mateMap; monoidal
    _ = 𝟙 _ ⊗≫ coordCup Z ▷ (Xo ⊗ Z) ⊗≫ Z ◁ (Coord.dagger.adjoint r.map ▷ Z) ⊗≫
          (coordConj J ▷ (Xo ⊗ (Z ⊗ Z)) ≫ K ◁ (Xo ◁ coordCap Z)) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ coordCup Z ▷ (Xo ⊗ Z) ⊗≫
          (Z ◁ (Coord.dagger.adjoint r.map ▷ Z) ≫ coordConj J ▷ ((Xo ⊗ Z) ⊗ Z)) ⊗≫
          K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ coordCup Z ▷ (Xo ⊗ Z) ⊗≫
          (coordConj J ▷ ((Z ⊗ Xo) ⊗ Z) ≫ K ◁ (Coord.dagger.adjoint r.map ▷ Z)) ⊗≫
          K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by
        rw [MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (coordCup Z ≫ coordConj J ▷ Z) ▷ (Xo ⊗ Z) ⊗≫ K ◁ (Coord.dagger.adjoint r.map ▷ Z) ⊗≫
          K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (coordCup K ≫ K ◁ Coord.dagger.adjoint J) ▷ (Xo ⊗ Z) ⊗≫
          K ◁ (Coord.dagger.adjoint r.map ▷ Z) ⊗≫ K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by
        rw [coordCup_conj]
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫
          K ◁ ((Coord.dagger.adjoint J ▷ Xo ≫ Coord.dagger.adjoint r.map) ▷ Z) ⊗≫
          K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫
          K ◁ ((Coord.dagger.adjoint rA.map ≫ Xo ◁ Coord.dagger.adjoint J) ▷ Z) ⊗≫
          K ◁ (Xo ◁ coordCap Z) ⊗≫ 𝟙 _ := by rw [← ha]
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫ K ◁ (Coord.dagger.adjoint rA.map ▷ Z) ⊗≫
          K ◁ (Xo ◁ (Coord.dagger.adjoint J ▷ Z ≫ coordCap Z)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫ K ◁ (Coord.dagger.adjoint rA.map ▷ Z) ⊗≫
          K ◁ (Xo ◁ (K ◁ coordConj J ≫ coordCap K)) ⊗≫ 𝟙 _ := by rw [← coordCap_conj]
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫
          K ◁ (Coord.dagger.adjoint rA.map ▷ Z ≫ (Xo ⊗ K) ◁ coordConj J) ⊗≫
          K ◁ (Xo ◁ coordCap K) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ coordCup K ▷ (Xo ⊗ Z) ⊗≫
          K ◁ ((K ⊗ Xo) ◁ coordConj J ≫ Coord.dagger.adjoint rA.map ▷ K) ⊗≫
          K ◁ (Xo ◁ coordCap K) ⊗≫ 𝟙 _ := by rw [← MonoidalCategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ (coordCup K ▷ (Xo ⊗ Z) ≫ (K ⊗ K) ◁ (Xo ◁ coordConj J)) ⊗≫
          K ◁ (Coord.dagger.adjoint rA.map ▷ K) ⊗≫ K ◁ (Xo ◁ coordCap K) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ _ ◁ (Xo ◁ coordConj J) ≫ coordCup K ▷ (Xo ⊗ K)) ⊗≫
          K ◁ (Coord.dagger.adjoint rA.map ▷ K) ⊗≫ K ◁ (Xo ◁ coordCap K) ⊗≫ 𝟙 _ := by
        rw [← MonoidalCategory.whisker_exchange]
    _ = Xo ◁ coordConj J ≫ Detectors.mateMap (coordCup K) (coordCap K) rA := by
        unfold Detectors.mateMap; monoidal

/-- **The bent passage of two passages**: the cable of the genuine mate of `Oᵢ` and of `Oⱼ`, then of the genuine
mate of `Oⱼ` and of `Oᵢ`, on the carrier `(Zᵢ ⊗ Zⱼ) ⊗ (Zⱼ ⊗ Zᵢ)` (`PaddingPresentations.bentMap` at the ordinary
passages). -/
abbrev bentCableMap {Xo Zi Zj : Coord} (Oi : Passage Coord.dagger Xo Zi) (Oj : Passage Coord.dagger Xo Zj) :
    Xo ⊗ ((Zi ⊗ Zj) ⊗ (Zj ⊗ Zi)) ⟶ ((Zi ⊗ Zj) ⊗ (Zj ⊗ Zi)) ⊗ Xo :=
  passCableMap (passCableMap (mateMap (coordCup Zi) (coordCap Zi) Oi) Oj.map)
    (passCableMap (mateMap (coordCup Zj) (coordCap Zj) Oj) Oi.map)

/-- **The bent passages of reduced passages reduce** along `(J̄ᵢ ⊗ Jⱼ) ⊗ (J̄ⱼ ⊗ Jᵢ)`. -/
theorem CarrierReduces.bentCableMap {Xo Zi Zj Ki Kj : Coord} {Ai : Passage Coord.dagger Xo Ki}
    {Aj : Passage Coord.dagger Xo Kj} {Oi : Passage Coord.dagger Xo Zi} {Oj : Passage Coord.dagger Xo Zj}
    {Ji : Zi ⟶ Ki} {Jj : Zj ⟶ Kj} (hi : CarrierReduces Ai.map Oi.map Ji) (hj : CarrierReduces Aj.map Oj.map Jj) :
    CarrierReduces (Detectors.bentCableMap Ai Aj) (Detectors.bentCableMap Oi Oj)
      ((coordConj Ji ⊗ₘ Jj) ⊗ₘ (coordConj Jj ⊗ₘ Ji)) :=
  (hi.mateMap.passCableMap hj).passCableMap (hj.mateMap.passCableMap hi)

/-- **A literal passage of a vector survives a reduction**: when `m` passes `w` literally on `x`, the reduced
passage `m'` passes `J w` literally on `x`. -/
theorem CarrierReduces.mulVec {Xo Z K : Coord} {m' : Xo ⊗ K ⟶ K ⊗ Xo} {m : Xo ⊗ Z ⟶ Z ⊗ Xo} {J : Z ⟶ K}
    (h : CarrierReduces m' m J) {x : Xo.ι → ℂ} {w : Z.ι → ℂ}
    (hw : Coord.mat m *ᵥ vtens x w = vtens w x) :
    Coord.mat m' *ᵥ vtens x (Coord.mat J *ᵥ w) = vtens (Coord.mat J *ᵥ w) x := by
  have e := congrArg (fun f => Coord.mat f *ᵥ vtens x w) h
  simp only [Coord.mat_comp, ← Matrix.mulVec_mulVec, hw] at e
  rw [mulVec_mat_whiskerLeft, mulVec_mat_whiskerRight] at e
  have h1 : (fun q : (Xo ⊗ K).ι => (Coord.mat J *ᵥ fun w' => vtens x w (q.1, w')) q.2) =
      vtens x (Coord.mat J *ᵥ w) := by
    funext ⟨a, k⟩
    have s : (fun w' => vtens x w (a, w')) = x a • w := by
      funext w'
      rfl
    rw [s, Matrix.mulVec_smul]
    rfl
  have h2 : (fun q : (K ⊗ Xo).ι => (Coord.mat J *ᵥ fun w' => vtens w x (w', q.2)) q.1) =
      vtens (Coord.mat J *ᵥ w) x := by
    funext ⟨k, a⟩
    have s : (fun w' => vtens w x (w', a)) = x a • w := by
      funext w'
      simp only [vtens, Pi.smul_apply, smul_eq_mul]
      ring
    rw [s, Matrix.mulVec_smul]
    simp only [vtens, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h1, h2] at e
  exact e

/-! ### The bent state and its compression -/

/-- **The compression `Lᴴ t` of a vector of `Kᵢ ⊗ Kⱼ`** by `L = J̄ᵢ ⊗ Jⱼ`. -/
def bentCompress {Zi Zj Ki Kj : Coord} (Ji : Zi ⟶ Ki) (Jj : Zj ⟶ Kj) (t : Ki.ι × Kj.ι → ℂ) : Zi.ι × Zj.ι → ℂ :=
  fun q => ∑ a, ∑ b, Coord.mat Ji a q.1 * star (Coord.mat Jj b q.2) * t (a, b)

/-- **The bent state of a matrix**, `t(a, b) = G(b, a)`, the column of `η (1 ⊗ G)` for the standard cup. -/
def bentState {Ki Kj : Type} (G : Matrix Kj Ki ℂ) : Ki × Kj → ℂ := fun q => G q.2 q.1

/-- **The compressed bent state is the bent state of the compression** `Jⱼᴴ G Jᵢ`. -/
theorem bentCompress_bentState {Zi Zj Ki Kj : Coord} (Ji : Zi ⟶ Ki) (Jj : Zj ⟶ Kj)
    (G : Matrix Kj.ι Ki.ι ℂ) :
    bentCompress Ji Jj (bentState G) = bentState ((Coord.mat Jj)ᴴ * G * Coord.mat Ji) := by
  funext ⟨u, v⟩
  simp only [bentCompress, bentState, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- A Kronecker product applied to a tensor of two vectors. -/
theorem kronecker_mulVec_vtens {α β γ δ : Type} [Fintype β] [Fintype δ] (A : Matrix α β ℂ) (B : Matrix γ δ ℂ)
    (x : β → ℂ) (y : δ → ℂ) : (A ⊗ₖ B) *ᵥ vtens x y = vtens (A *ᵥ x) (B *ᵥ y) := by
  funext ⟨a, c⟩
  simp only [Matrix.mulVec, dotProduct, vtens, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **The density of a bent state is compressed with it**: the reduction map of the bent passages carries the vector
of `t tᴴ` (in the coordinates of `End(Kᵢ ⊗ Kⱼ)`) to the vector of the compressed density. -/
theorem bentCompress_density {Zi Zj Ki Kj : Coord} (Ji : Zi ⟶ Ki) (Jj : Zj ⟶ Kj) (t : Ki.ι × Kj.ι → ℂ) :
    (Coord.mat ((coordConj (Coord.dagger.adjoint Ji) ⊗ₘ Coord.dagger.adjoint Jj) ⊗ₘ
        (coordConj (Coord.dagger.adjoint Jj) ⊗ₘ Coord.dagger.adjoint Ji)) *ᵥ
        (vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj)) ∘ (bentCarrierEquiv Zi Zj).symm =
      vecOf (vecMulVec (bentCompress Ji Jj t) (star (bentCompress Ji Jj t))) := by
  have e1 : vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj =
      vtens t (fun q : Kj.ι × Ki.ι => star (t (q.2, q.1))) := by
    funext ⟨⟨a, b⟩, ⟨b', a'⟩⟩
    rfl
  have e2 : (Coord.mat (coordConj (Coord.dagger.adjoint Ji)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Jj)) *ᵥ t =
      bentCompress Ji Jj t := by
    funext ⟨u, v⟩
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, coordConj, Coord.mat_ofMat, mat_dagger_adjoint,
      Matrix.map_apply, conjTranspose_apply, star_star, bentCompress, Fintype.sum_prod_type]
  have e3 : (Coord.mat (coordConj (Coord.dagger.adjoint Jj)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Ji)) *ᵥ
      (fun q : Kj.ι × Ki.ι => star (t (q.2, q.1))) =
      fun q : Zj.ι × Zi.ι => star (bentCompress Ji Jj t (q.2, q.1)) := by
    funext ⟨v, u⟩
    simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, coordConj, Coord.mat_ofMat, mat_dagger_adjoint,
      Matrix.map_apply, conjTranspose_apply, star_star, bentCompress, Fintype.sum_prod_type, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [e1, Coord.mat_tensorHom, Coord.mat_tensorHom, Coord.mat_tensorHom]
  rw [show ((Coord.mat (coordConj (Coord.dagger.adjoint Ji)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Jj)) ⊗ₖ
      (Coord.mat (coordConj (Coord.dagger.adjoint Jj)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Ji))) *ᵥ
      vtens t (fun q : Kj.ι × Ki.ι => star (t (q.2, q.1))) =
      vtens ((Coord.mat (coordConj (Coord.dagger.adjoint Ji)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Jj)) *ᵥ t)
        ((Coord.mat (coordConj (Coord.dagger.adjoint Jj)) ⊗ₖ Coord.mat (Coord.dagger.adjoint Ji)) *ᵥ
          (fun q : Kj.ι × Ki.ι => star (t (q.2, q.1)))) from kronecker_mulVec_vtens _ _ _ _, e2, e3]
  funext ⟨⟨u, v⟩, ⟨u', v'⟩⟩
  rfl

/-- **The literal passage of a bent density restricts along the reductions** (Lemma 15.16, on the padded
spaces inside larger carriers): if the bent passage of `Aᵢ`, `Aⱼ` passes the density `vec(t tᴴ)` literally on `x`,
and `Oᵢ`, `Oⱼ` are the reductions of `Aᵢ`, `Aⱼ` along the adjoints of `Jᵢ`, `Jⱼ`, then the bent passage of `Oᵢ`,
`Oⱼ` passes the density of the compressed state `Lᴴ t`, `L = J̄ᵢ ⊗ Jⱼ`, literally on `x`. -/
theorem bentReads_of_reduces {Xo Zi Zj Ki Kj : Coord} {Ai : Passage Coord.dagger Xo Ki}
    {Aj : Passage Coord.dagger Xo Kj} {Oi : Passage Coord.dagger Xo Zi} {Oj : Passage Coord.dagger Xo Zj}
    {Ji : Zi ⟶ Ki} {Jj : Zj ⟶ Kj} (hi : CarrierReduces Oi.map Ai.map (Coord.dagger.adjoint Ji))
    (hj : CarrierReduces Oj.map Aj.map (Coord.dagger.adjoint Jj)) {x : Xo.ι → ℂ} {t : Ki.ι × Kj.ι → ℂ}
    (h : reindexCarrier (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj)) *ᵥ
        tens x (vecOf (vecMulVec t (star t))) = tens' (vecOf (vecMulVec t (star t))) x) :
    reindexCarrier (bentCarrierEquiv Zi Zj) (Coord.mat (bentCableMap Oi Oj)) *ᵥ
        tens x (vecOf (vecMulVec (bentCompress Ji Jj t) (star (bentCompress Ji Jj t)))) =
      tens' (vecOf (vecMulVec (bentCompress Ji Jj t) (star (bentCompress Ji Jj t)))) x := by
  have hy : (vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj) ∘ (bentCarrierEquiv Ki Kj).symm =
      vecOf (vecMulVec t (star t)) := by
    funext q
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have hraw := (reindexCarrier_reads_iff (bentCarrierEquiv Ki Kj) (Coord.mat (bentCableMap Ai Aj)) x
    (vecOf (vecMulVec t (star t)) ∘ bentCarrierEquiv Ki Kj)).mp (by rw [hy]; exact h)
  have hreg := (CarrierReduces.bentCableMap hi hj).mulVec hraw
  have e := (reindexCarrier_reads_iff (bentCarrierEquiv Zi Zj) (Coord.mat (bentCableMap Oi Oj)) x _).mpr hreg
  rw [bentCompress_density] at e
  exact e

end SymPlGH.Evaluation.Odd.Detectors
