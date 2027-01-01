module

public import SymPlGH.Evaluation.Odd.Fine.RefineCornerHom
public import SymPlGH.Evaluation.Odd.Fine.RefineTensor
public import SymPlGH.Evaluation.Odd.Fine.HostOpened
public import SymPlGH.Evaluation.Odd.Fine.ChainReference
public import SymPlGH.Evaluation.Odd.Record.RecordChainTensor
public import SymPlGH.Evaluation.Odd.Record.RecordChainWhisker
public import SymPlGH.Evaluation.Odd.Fine.RefChainTrace
public import SymPlGH.Evaluation.Frames.CodeFamilySum

@[expose] public section

attribute [local simp] Function.swap

/-!
# Maps of openings at a corner carried to a corner of a refined reference (Lemma 15.17(b))

Let `R` be a slot resolution of a family of codes `F`, `R'` a slot resolution of the family `F.sum G C` of the old
and the new codes, and `Cn` a column chain from the reference of `R` into the reference of `R'`. Open carriers of `F`
at a corner `V` of the old reference and carriers of `F.sum G C` at a corner `V'` of the refined reference. A map of
openings at `V` is extended to the whole old reference, realized along the chain and cut by `V'` (`refineMat`).

* `Under`: `V'` lies under the image of the corner `V`, `ρ(V Vᴴ) (V' V'ᴴ) = V' V'ᴴ` with `ρ` the star homomorphism of
  the chain (`under_iff_colStarAlgHom`); then the refined identity is the identity (`refineMat_one_of_under`).
* `CutNatural`: the realization, cut by the corner `V'`, commutes with the opened right actions of the refined
  reference through the refined passages. Only the cut matters: the realization of `V Vᴴ ⊗ 1` is the right
  multiplication by the image of `V Vᴴ`, which is not central in the refined reference in general.
* `cornerLeftComm_of_bimHom`: a map of openings commutes with the compressed left actions.
* `refineBim`: the refined map of openings, with matrix `refineMat` (`mat_refineBim`); it is functorial, linear and
  compatible with adjoints (`refineBim_comp`, `refineBim_id`, `refineBim_adjoint`, `refineBim_add`,
  `refineBim_smul`, `refineBim_zero`), and the cut naturality is kept by composites, identities and adjoints.
* `refineBim_carrierHom`: the openings of natural maps of carriers refine to themselves.
* `refineBim_tensor`: the refined map of a tensor product of maps of openings, read through the tensor comparisons
  `carrierTensorIso`, is the tensor product of the refined maps.
* `trace_refineBim`: a closed scalar arrow keeps its normalised trace.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Under

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  (laws : SpecialDaggerFrobeniusMatrix m η 1) {r : ℕ} {V : Matrix X (Fin r) ℂ}
  (hV : CornerData (regularAlg m laws) V) (hp : V * Vᴴ ∈ regularAlg m laws)

include laws hV hp in
/-- **A left multiplication fixing a central projection fixes it on both sides as a right multiplication.** -/
theorem frobRight_mul_proj_of_left {a : Matrix X Unit ℂ} (ha : frobeniusLeftAction m a * (V * Vᴴ) = V * Vᴴ) :
    frobRight m a * (V * Vᴴ) = V * Vᴴ ∧ V * Vᴴ * frobRight m a = V * Vᴴ := by
  have hcomm : ∀ b, V * Vᴴ * frobeniusLeftAction m b = frobeniusLeftAction m b * (V * Vᴴ) := fun b =>
    hV.central _ (frobeniusLeftAction_intertwines _ _ laws.assoc)
  have hR : V * Vᴴ = frobRight m (V * Vᴴ * η) := eq_frobRight_of_comm laws _ hcomm
  have hL : V * Vᴴ = frobeniusLeftAction m (V * Vᴴ * η) :=
    IntertwinesRightProduct.eq_leftAction laws.leftUnit (Matrix.mul_one _) hp
  have hLa : frobeniusLeftAction m a ∈ regularAlg m laws := frobeniusLeftAction_intertwines _ _ laws.assoc
  have e1 : frobeniusLeftAction m (V * Vᴴ * η) * a = V * Vᴴ * η := by
    rw [← hL]
    calc V * Vᴴ * a = V * Vᴴ * (frobeniusLeftAction m a * η) := by rw [leftAction_unit laws]
      _ = frobeniusLeftAction m a * (V * Vᴴ) * η := by
          rw [← Matrix.mul_assoc, hV.central _ hLa]
      _ = V * Vᴴ * η := by rw [ha]
  have e2 : frobeniusLeftAction m a * (V * Vᴴ * η) = V * Vᴴ * η := by
    rw [← Matrix.mul_assoc, ha]
  constructor
  · calc frobRight m a * (V * Vᴴ) = frobRight m a * frobRight m (V * Vᴴ * η) := by rw [← hR]
      _ = frobRight m (frobeniusLeftAction m (V * Vᴴ * η) * a) := (frobRight_mul laws _ _).symm
      _ = V * Vᴴ := by rw [e1, ← hR]
  · calc V * Vᴴ * frobRight m a = frobRight m (V * Vᴴ * η) * frobRight m a := by rw [← hR]
      _ = frobRight m (frobeniusLeftAction m a * (V * Vᴴ * η)) := (frobRight_mul laws _ _).symm
      _ = V * Vᴴ := by rw [e2, ← hR]

end Under

section Refine

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} {R' : (F.sum G C).SlotResolution sort' k'}
  (Cn : RefChain R ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]

variable (V V') in
/-- **The corner `V'` lies under the image of the corner `V`**: the image `ρ(V Vᴴ)` of the projection of `V` under
the star homomorphism of the chain fixes the projection of `V'`. -/
def Under : Prop :=
  frobeniusLeftAction ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) * (V' * V'ᴴ) = V' * V'ᴴ

/-- The image of `V Vᴴ` under the star homomorphism of the chain is the left multiplication in `Under`. -/
theorem under_iff_colStarAlgHom (hp : V * Vᴴ ∈ R.refAlg) :
    Under Cn V V' ↔
      ((colStarAlgHom R.specialDaggerFrobenius Cn.laws Cn.K Cn.mul Cn.unit Cn.star ⟨V * Vᴴ, hp⟩ :
          regularAlg ((F.sum G C).compMulOf sort' R'.ι) Cn.laws) : Matrix (Fin k') (Fin k') ℂ) * (V' * V'ᴴ) =
        V' * V'ᴴ :=
  Iff.rfl

variable (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData R'.refAlg V')
  (hp' : V' * V'ᴴ ∈ R'.refAlg)

include hV' hp' in
/-- **Under the image of the corner, the refined identity is the identity.** -/
theorem refineMat_one_of_under (hU : Under Cn V V') :
    refineMat Cn V V' (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ) = 1 := by
  refine refineMat_one Cn hV' ?_
  have h := (frobRight_mul_proj_of_left Cn.laws hV' hp' hU).1
  calc frobRight _ (Cn.K * (V * Vᴴ * R.unitCol)) * V'
      = frobRight _ (Cn.K * (V * Vᴴ * R.unitCol)) * (V' * V'ᴴ) * V' := by
        rw [Matrix.mul_assoc _ (V' * V'ᴴ), Matrix.mul_assoc V', hV'.iso, Matrix.mul_one]
    _ = V' := by rw [h, Matrix.mul_assoc, hV'.iso, Matrix.mul_one]

variable (R') in
/-- The refined passage of a carrier of the family of both codes. -/
abbrev rPass (P' : (F.sum G C).Carrier Y) : Matrix (Y × Fin k') (Fin k' × Y) ℂ :=
  (F.sum G C).compPass P' sort' R'.ι

variable (V') in
/-- **The cut naturality of a realized map**: the realization of `f`, cut by the corner `V'`, commutes with the opened
right actions of the refined reference through the refined passages of the two carriers. -/
def CutNatural (P' : (F.sum G C).Carrier Y) (Q' : (F.sum G C).Carrier Z) (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    Prop :=
  ∀ t : R'.refAlg, Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) *
      openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ) =
    openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ) *
      (Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)))

include hp' in
/-- The opened right action through a refined passage commutes with the corner projection. -/
theorem proj_comm_openedRight (P' : (F.sum G C).Carrier Y) (T : Matrix (Fin k') (Fin k') ℂ) :
    ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') T =
      openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') T * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) :=
  openedRight_comm_corner R'.specialDaggerFrobenius (R'.compPass_unitary' P').1 (R'.compPass_unitary' P').2
    (R'.compPass_mul' P') hp' T

include hp' in
/-- The realization of a map commutes with the corner projection. -/
theorem realize_comm_proj (f : Matrix (Fin k × Z) (Fin k × Y) ℂ) :
    Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Cn.realizeMat f :=
  leftLin_comm_regular Cn.laws (Cn.leftLin_realizeMat f) hp'

include hp' in
/-- **The naturality implies the cut naturality.** -/
theorem cutNatural_of_natural {P' : (F.sum G C).Carrier Y} {Q' : (F.sum G C).Carrier Z}
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hn : Cn.Natural (rPass R' P') (rPass R' Q') f) : CutNatural Cn V' P' Q' f := by
  intro t
  rw [Matrix.mul_assoc, proj_comm_openedRight hp' P', ← Matrix.mul_assoc, hn t, Matrix.mul_assoc]

include hV' hp' in
/-- **The refined map commutes with the compressed right actions of the refined reference** under the cut
naturality. -/
theorem refineMat_right_cut {P' : (F.sum G C).Carrier Y} {Q' : (F.sum G C).Carrier Z}
    (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) (hn : CutNatural Cn V' P' Q' (cornerExtend V g)) (t : R'.refAlg) :
    refineMat Cn V V' g * ((V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) *
        openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) *
        openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ) *
        (V' ⊗ₖ (1 : Matrix Z Z ℂ))) * refineMat Cn V V' g := by
  have iso : V'ᴴ * (V' * V'ᴴ) = V'ᴴ := by rw [← Matrix.mul_assoc, hV'.iso, Matrix.one_mul]
  have iso' : V' * V'ᴴ * V' = V' := by rw [Matrix.mul_assoc, hV'.iso, Matrix.mul_one]
  have hc := realize_comm_proj Cn hp' (cornerExtend V g)
  have hnt := hn t
  unfold refineMat
  set Gm := Cn.realizeMat (cornerExtend V g)
  set oY := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ)
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)
  set A := V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)
  set AY := V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)
  set B := V' ⊗ₖ (1 : Matrix Y Y ℂ)
  set BZ := V' ⊗ₖ (1 : Matrix Z Z ℂ)
  have g1 : B * AY = PY := cornerKron_mul _ _
  have g4 : BZ * A = PZ := cornerKron_mul _ _
  have hB : PY * B = B := by rw [cornerKron_mul, iso']
  calc A * Gm * B * (AY * oY * B) = A * (Gm * PY * oY) * B := by
        rw [← g1]; simp only [Matrix.mul_assoc]
    _ = A * (oZ * (Gm * PY)) * B := by rw [hnt]
    _ = A * oZ * (Gm * (PY * B)) := by simp only [Matrix.mul_assoc]
    _ = A * oZ * (PZ * Gm * B) := by rw [← hc, Matrix.mul_assoc Gm PY B]
    _ = A * oZ * BZ * (A * Gm * B) := by rw [← g4]; simp only [Matrix.mul_assoc]

include hV' in
theorem proj_idem :
    ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul]
  congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc V'ᴴ, hV'.iso, Matrix.one_mul]

omit [Fintype Y] in
theorem proj_adj : ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))ᴴ = (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]

include hV' hp' in
/-- **The cut naturality is kept by composites.** -/
theorem cutNatural_mul {P' : (F.sum G C).Carrier Y} {Q' : (F.sum G C).Carrier Z} {S' : (F.sum G C).Carrier W}
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} {g : Matrix (Fin k × W) (Fin k × Z) ℂ}
    (hf : LeftLin (F.compMulOf sort R.ι) f) (hg : LeftLin (F.compMulOf sort R.ι) g)
    (hnf : CutNatural Cn V' P' Q' f) (hng : CutNatural Cn V' Q' S' g) : CutNatural Cn V' P' S' (g * f) := by
  intro t
  rw [Cn.realizeMat_mul hf hg]
  have cZ := proj_comm_openedRight hp' Q' (t : Matrix (Fin k') (Fin k') ℂ)
  have e : Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * (Cn.realizeMat f * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) := by
    rw [← Matrix.mul_assoc, ← realize_comm_proj Cn hp' f, Matrix.mul_assoc, proj_idem hV']
  have hnft := hnf t
  have hngt := hng t
  set Gf := Cn.realizeMat f
  set Gg := Cn.realizeMat g
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)
  set oY := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ)
  set oW := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' S') (t : Matrix (Fin k') (Fin k') ℂ)
  calc Gg * Gf * PY * oY = Gg * (Gf * PY * oY) := by simp only [Matrix.mul_assoc]
    _ = Gg * (oZ * (Gf * PY)) := by rw [hnft]
    _ = Gg * (oZ * PZ * (Gf * PY)) := by rw [Matrix.mul_assoc oZ PZ, ← e]
    _ = Gg * PZ * oZ * (Gf * PY) := by rw [← cZ]; simp only [Matrix.mul_assoc]
    _ = oW * (Gg * PZ) * (Gf * PY) := by rw [hngt]
    _ = oW * (Gg * Gf * PY) := by rw [Matrix.mul_assoc, Matrix.mul_assoc Gg PZ, ← e]; simp only [Matrix.mul_assoc]

include hV' hp' in
/-- **Under the image of the corner, the identity is cut natural.** -/
theorem cutNatural_one (hU : Under Cn V V') (P' : (F.sum G C).Carrier Y) :
    CutNatural Cn V' P' P' (cornerExtend V (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ)) := by
  intro t
  have h := (frobRight_mul_proj_of_left Cn.laws hV' hp' hU).1
  have e : Cn.realizeMat (cornerExtend V (1 : Matrix (Fin r × Y) (Fin r × Y) ℂ)) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) =
      (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ) := by
    rw [cornerExtend_one, realizeMat_kron_one, cornerKron_mul, h]
  rw [e, proj_comm_openedRight hp' P']

include hV' hp' in
/-- **The cut naturality is kept by adjoints.** -/
theorem cutNatural_conjTranspose {P' : (F.sum G C).Carrier Y} {Q' : (F.sum G C).Carrier Z}
    {f : Matrix (Fin k × Z) (Fin k × Y) ℂ} (hf : LeftLin (F.compMulOf sort R.ι) f)
    (hnf : CutNatural Cn V' P' Q' f) : CutNatural Cn V' Q' P' fᴴ := by
  intro t
  have hst : ((Star.star t : R'.refAlg) : Matrix (Fin k') (Fin k') ℂ) = (t : Matrix (Fin k') (Fin k') ℂ)ᴴ := rfl
  have h := congrArg conjTranspose (hnf (Star.star t))
  have hc := congrArg conjTranspose (realize_comm_proj Cn hp' f)
  simp only [conjTranspose_mul, hst, openedRight_conjTranspose R'.specialDaggerFrobenius R'.unitValue_eq_leftTrace t.2,
    conjTranspose_conjTranspose, proj_adj] at h hc
  rw [Cn.realizeMat_conjTranspose hf]
  rw [hc] at h
  exact h.symm

theorem conjTranspose_passFirstC_mul {T : Type} [Fintype T] [DecidableEq T] {c : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (hc : cᴴ * c = 1) : (passFirstC c Y)ᴴ * passFirstC c Y = 1 := by
  rw [passFirstC_eq_kronecker, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hc, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- **Tensoring on the left, through a unitary passage carrying a matrix, keeps that matrix beside the identity.** -/
theorem openWhiskerLeft_kron_one {T : Type} [Fintype T] [DecidableEq T] {c : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (hc : cᴴ * c = 1) {S : Matrix (Fin k') (Fin k') ℂ}
    (hS : c * (S ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ S) * c) :
    openWhiskerLeft c (S ⊗ₖ (1 : Matrix Y Y ℂ)) = S ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ) := by
  unfold openWhiskerLeft
  rw [Matrix.mul_assoc, ← passFirstC_wire S hS, ← Matrix.mul_assoc, conjTranspose_passFirstC_mul hc, Matrix.one_mul]

include hV' in
/-- The cut of a corner map by its corner. -/
theorem conj_cornerExtend (M : Matrix (Fin r' × Z) (Fin r' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * cornerExtend V' M * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) = M := by
  unfold cornerExtend
  simp only [← Matrix.mul_assoc]
  rw [cornerKron_mul, hV'.iso, one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, cornerKron_mul, hV'.iso,
    one_kronecker_one, Matrix.mul_one]

/-- The extension of a refined map is the realization cut by the corner projections. -/
theorem cornerExtend_refineMat (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    cornerExtend V' (refineMat Cn V V' g) =
      ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Cn.realizeMat (cornerExtend V g) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  rw [cornerExtend, refineMat, ← cornerKron_mul V' V'ᴴ, ← cornerKron_mul V' V'ᴴ]
  simp only [Matrix.mul_assoc]

include hV' in
theorem corner_proj_left : (V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) = V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul, ← Matrix.mul_assoc, hV'.iso, Matrix.one_mul]

include hV' in
theorem corner_proj_right : ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) * (V' ⊗ₖ (1 : Matrix Y Y ℂ)) = V' ⊗ₖ (1 : Matrix Y Y ℂ) := by
  rw [cornerKron_mul, Matrix.mul_assoc, hV'.iso, Matrix.mul_one]

include hV' in
/-- **The corner cut of a map tensored on the right with an identity ignores the corner projections.** -/
theorem sandwich_openWhiskerRight {T : Type} [Fintype T] [DecidableEq T] (Gm : Matrix (Fin k' × Z) (Fin k' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) *
        openWhiskerRight T (((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Gm * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (V' ⊗ₖ (1 : Matrix (Y × T) (Y × T) ℂ)) =
      (V'ᴴ ⊗ₖ (1 : Matrix (Z × T) (Z × T) ℂ)) * openWhiskerRight T Gm * (V' ⊗ₖ (1 : Matrix (Y × T) (Y × T) ℂ)) := by
  rw [← openWhiskerRight_mul_openWhiskerRight, ← openWhiskerRight_mul_openWhiskerRight, openWhiskerRight_kron_one,
    openWhiskerRight_kron_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, corner_proj_left hV', Matrix.mul_assoc,
    corner_proj_right hV']

include hV' in
/-- **The corner cut of a map tensored on the left with an identity ignores the corner projections**, through a
unitary passage carrying the corner projection. -/
theorem sandwich_openWhiskerLeft {T : Type} [Fintype T] [DecidableEq T] {c : Matrix (T × Fin k') (Fin k' × T) ℂ}
    (hc : cᴴ * c = 1) (hc' : c * cᴴ = 1)
    (hS : c * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix T T ℂ)) = ((1 : Matrix T T ℂ) ⊗ₖ (V' * V'ᴴ)) * c)
    (Gm : Matrix (Fin k' × Z) (Fin k' × Y) ℂ) :
    (V'ᴴ ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) *
        openWhiskerLeft c (((V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)) * Gm * ((V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ))) *
        (V' ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) =
      (V'ᴴ ⊗ₖ (1 : Matrix (T × Z) (T × Z) ℂ)) * openWhiskerLeft c Gm * (V' ⊗ₖ (1 : Matrix (T × Y) (T × Y) ℂ)) := by
  rw [openWhiskerLeft_mul hc', openWhiskerLeft_mul hc', openWhiskerLeft_kron_one hc hS,
    openWhiskerLeft_kron_one hc hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, corner_proj_left hV', Matrix.mul_assoc,
    corner_proj_right hV']

end Refine

section Letter

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}

/-- **The compressed right action of any element of the reference is a right action of the corner** on the opened
carrier. -/
theorem OpenedCarrierData.rightW_eq_right (D : OpenedCarrierData laws std hV hp) {T : Matrix X X ℂ}
    (hT : T ∈ regularAlg m laws) :
    (Vᴴ ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * openedRight m η D.c T * (V ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
      D.letter.bim.right (op ⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩) := by
  rw [OpenedCarrierData.letter_right, OpenedCarrierData.rightW, OpenedCarrierData.W_adj]
  have e := Supported.right_eq D.supported ⟨T, hT⟩ (Supported.pre (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ :
    cornerAlg hV)) (Supported.pre_spec (hV := hV) (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV)).symm
  exact e

/-- The matrix of a map of opened carriers, in the coordinates `Fin r × Y`. -/
def dmat {D₁ D₂ : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₂.letter) : Matrix (Fin r × D₂.Y) (Fin r × D₁.Y) ℂ :=
  BimCat.mat φ

/-- **A map of opened carriers commutes with the compressed right actions of every element of the reference.** -/
theorem dmat_rightW {D₁ D₁' : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₁'.letter) :
    ∀ T ∈ regularAlg m laws, dmat φ * D₁.rightW T = D₁'.rightW T * dmat φ := by
  intro T hT
  have e := φ.right_comm (op ⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩)
  rw [← OpenedCarrierData.rightW_eq_right D₁ hT, ← OpenedCarrierData.rightW_eq_right D₁' hT] at e
  rw [OpenedCarrierData.rightW, OpenedCarrierData.rightW, OpenedCarrierData.W_adj, OpenedCarrierData.W_adj]
  exact e

/-- **A map of opened carriers commutes with the compressed left actions.** -/
theorem dmat_cornerLeftComm {D₁ D₁' : OpenedCarrierData laws std hV hp} (φ : D₁.letter ⟶ D₁'.letter) :
    CornerLeftComm m laws V (dmat φ) := by
  intro T hT
  have h := φ.left_comm ⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩
  rw [OpenedCarrierData.letter_left, OpenedCarrierData.letter_left] at h
  have e : Vᴴ * ((Supported.pre (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV) : regularAlg m laws) :
      Matrix X X ℂ) * V = Vᴴ * T * V := Supported.pre_spec (hV := hV) _
  rw [e] at h
  exact h

/-- Cancelling the balancing projections around a matrix conjugated by two tensor comparisons. -/
theorem conj_tensorIso_mat (D₁ D₂ D₁' D₂' : OpenedCarrierData laws std hV hp) (c₃ hc passMul pass c₃' hc' passMul' pass')
    (M : Matrix (D₁'.letter.bim.ι × D₂'.letter.bim.ι) (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ) :
    OpenedCarrierData.tensorMapB D₁' D₂' c₃' hc' passMul' pass' * (BimCat.bc D₁'.letter D₂'.letter).E *
        ((BimCat.bc D₁'.letter D₂'.letter).Eᴴ * M * (BimCat.bc D₁.letter D₂.letter).E) *
        (OpenedCarrierData.tensorMapB D₁ D₂ c₃ hc passMul pass * (BimCat.bc D₁.letter D₂.letter).E)ᴴ =
      OpenedCarrierData.tensorMapB D₁' D₂' c₃' hc' passMul' pass' * M *
        (OpenedCarrierData.tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ := by
  have hb := (D₁.letter.bim).mul_balancing_of_balanced D₂.letter.bim (cornerRefFrobenius hV).toSeparability
    (OpenedCarrierData.tensorMapB D₁ D₂ c₃ hc passMul pass) (OpenedCarrierData.tensorMap_hbal D₁ D₂ c₃ hc passMul pass)
  have hb' := (D₁'.letter.bim).mul_balancing_of_balanced D₂'.letter.bim (cornerRefFrobenius hV).toSeparability
    (OpenedCarrierData.tensorMapB D₁' D₂' c₃' hc' passMul' pass')
    (OpenedCarrierData.tensorMap_hbal D₁' D₂' c₃' hc' passMul' pass')
  rw [← (BimCat.bc D₁.letter D₂.letter).range] at hb
  rw [← (BimCat.bc D₁'.letter D₂'.letter).range] at hb'
  set T := OpenedCarrierData.tensorMapB D₁ D₂ c₃ hc passMul pass
  set T' := OpenedCarrierData.tensorMapB D₁' D₂' c₃' hc' passMul' pass'
  set E := (BimCat.bc D₁.letter D₂.letter).E
  set E' := (BimCat.bc D₁'.letter D₂'.letter).E
  have h2 : E * Eᴴ * Tᴴ = Tᴴ := by
    have := congrArg conjTranspose hb
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    exact this
  calc T' * E' * (E'ᴴ * M * E) * (T * E)ᴴ = T' * (E' * E'ᴴ) * M * (E * Eᴴ * Tᴴ) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = T' * M * Tᴴ := by rw [hb', h2]

/-- **The comparison of the openings carries a map tensored on the right with an identity to the comparison
conjugate `g (φ ⊗ 1) gᴴ`.** -/
theorem dmat_conj_whiskerRight (D₁ D₁' D₂ : OpenedCarrierData laws std hV hp) (c₃ hc passMul pass c₃' hc' passMul' pass')
    (φ : D₁.letter ⟶ D₁'.letter) :
    dmat ((OpenedCarrierData.tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫ (φ ▷ D₂.letter) ≫
        (OpenedCarrierData.tensorIso D₁' D₂ c₃' hc' passMul' pass').hom) =
      OpenedCarrierData.tensorMap D₁' D₂ * (dmat φ ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) *
        (OpenedCarrierData.tensorMap D₁ D₂)ᴴ := by
  unfold dmat
  rw [BimCat.mat_comp, BimCat.mat_comp, OpenedCarrierData.mat_tensorIso_hom, BimCat.mat_whiskerRight']
  unfold BimCat.tmat
  exact conj_tensorIso_mat D₁ D₂ D₁' D₂ c₃ hc passMul pass c₃' hc' passMul' pass' _

/-- **The comparison of the openings carries a map tensored on the left with an identity to the comparison
conjugate `g (1 ⊗ φ) gᴴ`.** -/
theorem dmat_conj_whiskerLeft (D₁ D₂ D₂' : OpenedCarrierData laws std hV hp) (c₃ hc passMul pass c₃' hc' passMul' pass')
    (φ : D₂.letter ⟶ D₂'.letter) :
    dmat ((OpenedCarrierData.tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫ (D₁.letter ◁ φ) ≫
        (OpenedCarrierData.tensorIso D₁ D₂' c₃' hc' passMul' pass').hom) =
      OpenedCarrierData.tensorMap D₁ D₂' * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ dmat φ) *
        (OpenedCarrierData.tensorMap D₁ D₂)ᴴ := by
  unfold dmat
  rw [BimCat.mat_comp, BimCat.mat_comp, OpenedCarrierData.mat_tensorIso_hom, BimCat.mat_whiskerLeft']
  unfold BimCat.tmat
  exact conj_tensorIso_mat D₁ D₂ D₁ D₂' c₃ hc passMul pass c₃' hc' passMul' pass' _

/-- **A map tensored on the right with an identity, through the comparisons, extended to the whole reference**, is
the extended map tensored on the right with the identity of the carrier. -/
theorem cornerExtend_conj_whiskerRight (D₁ D₁' D₂ : OpenedCarrierData laws std hV hp)
    (c₃ hc passMul pass c₃' hc' passMul' pass') (φ : D₁.letter ⟶ D₁'.letter) :
    cornerExtend V (dmat ((OpenedCarrierData.tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫ (φ ▷ D₂.letter) ≫
        (OpenedCarrierData.tensorIso D₁' D₂ c₃' hc' passMul' pass').hom)) =
      openWhiskerRight D₂.Y (cornerExtend V (dmat φ)) := by
  rw [dmat_conj_whiskerRight]
  exact OpenedCarrierData.cornerExtend_tensorMap_right D₁ D₁' D₂ (dmat_rightW φ)

/-- **A map tensored on the left with an identity, through the comparisons, extended to the whole reference**, is the
extended map tensored on the left through the passage of the reference. -/
theorem cornerExtend_conj_whiskerLeft (D₁ D₂ D₂' : OpenedCarrierData laws std hV hp)
    (c₃ hc passMul pass c₃' hc' passMul' pass') (φ : D₂.letter ⟶ D₂'.letter) :
    cornerExtend V (dmat ((OpenedCarrierData.tensorIso D₁ D₂ c₃ hc passMul pass).inv ≫ (D₁.letter ◁ φ) ≫
        (OpenedCarrierData.tensorIso D₁ D₂' c₃' hc' passMul' pass').hom)) =
      openWhiskerLeft D₁.c (cornerExtend V (dmat φ)) := by
  rw [dmat_conj_whiskerLeft]
  exact OpenedCarrierData.cornerExtend_tensorMap_left D₁ D₂ D₂' (dmat_cornerLeftComm φ)

end Letter

section Openings

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} {R' : (F.sum G C).SlotResolution sort' k'}
  (Cn : RefChain R ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData R'.refAlg V')
  (hp' : V' * V'ᴴ ∈ R'.refAlg)
  {Y Z W : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
  {P : F.Carrier Y} {Q : F.Carrier Z} {S : F.Carrier W}
  {P' : (F.sum G C).Carrier Y} {Q' : (F.sum G C).Carrier Z} {S' : (F.sum G C).Carrier W}
  {passP : CPass R V P} {passQ : CPass R V Q} {passS : CPass R V S}
  {passP' : CPass R' V' P'} {passQ' : CPass R' V' Q'} {passS' : CPass R' V' S'}

/-- The matrix of a map of openings, in the coordinates `Fin r × Y` of the openings. -/
def fmat {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {F₀ : CodeFamily σ₀} {n₀ : ℕ} {sort₀ : Fin (n₀ + 2) → σ₀} {k₀ : ℕ}
    {R₀ : F₀.SlotResolution sort₀ k₀} {r₀ : ℕ} {V₀ : Matrix (Fin k₀) (Fin r₀) ℂ} {hV₀ : CornerData R₀.refAlg V₀}
    {hp₀ : V₀ * V₀ᴴ ∈ R₀.refAlg} {P₀ : F₀.Carrier Y} {Q₀ : F₀.Carrier Z} {pP : CPass R₀ V₀ P₀} {pQ : CPass R₀ V₀ Q₀}
    (φ : FO R₀ hV₀ hp₀ P₀ pP ⟶ FO R₀ hV₀ hp₀ Q₀ pQ) : Matrix (Fin r₀ × Z) (Fin r₀ × Y) ℂ :=
  BimCat.mat φ

theorem fmat_comp (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (ψ : FO R hV hp Q passQ ⟶ FO R hV hp S passS) :
    fmat (φ ≫ ψ) = fmat ψ * fmat φ := rfl

theorem fmat_id : fmat (𝟙 (FO R hV hp P passP)) = 1 := rfl

theorem fmat_adj (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) : fmat (BimCat.adj φ) = (fmat φ)ᴴ := rfl

theorem fmat_add (φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) : fmat (φ + ψ) = fmat φ + fmat ψ := rfl

theorem fmat_smul (c : ℂ) (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) : fmat (c • φ) = c • fmat φ := rfl

theorem fmat_injective {φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ} (h : fmat φ = fmat ψ) : φ = ψ :=
  BimCat.mat_injective h

/-- **A map of openings at the corner `V` commutes with the compressed left actions.** -/
theorem cornerLeftComm_of_bimHom (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) :
    CornerLeftComm (F.compMulOf sort R.ι) R.specialDaggerFrobenius V
      (fmat φ) := by
  intro T hT
  have h := φ.left_comm ⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩
  rw [OpenedCarrierData.letter_left, OpenedCarrierData.letter_left] at h
  have e : Vᴴ * ((Supported.pre (⟨cornerHom hV ⟨T, hT⟩, ⟨T, hT⟩, rfl⟩ : cornerAlg hV) : R.refAlg) :
      Matrix (Fin k) (Fin k) ℂ) * V = Vᴴ * T * V := Supported.pre_spec (hV := hV) _
  rw [e] at h
  exact h

theorem leftLin_cornerExtend_bimHom (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) :
    LeftLin (F.compMulOf sort R.ι) (cornerExtend V (fmat φ)) :=
  leftLin_cornerExtend R.specialDaggerFrobenius hV (cornerLeftComm_of_bimHom hV hp φ)

/-- **A map of openings at the corner `V` carried to the corner `V'` of the refined reference** (Lemma 15.17(b)):
when the realization of its extension is cut natural, the refined matrix is a map of the openings of the refined
carriers at `V'`. -/
def refineBim (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hn : CutNatural Cn V' P' Q' (cornerExtend V (fmat φ))) :
    FO R' hV' hp' P' passP' ⟶ FO R' hV' hp' Q' passQ' :=
  BimCat.ofMat (refineMat Cn V V' (fmat φ))
    (fun x => by
      rw [OpenedCarrierData.letter_left, OpenedCarrierData.letter_left]
      exact refineMat_left Cn hV' _ (Supported.pre x).2)
    (fun y => by
      rw [OpenedCarrierData.letter_right, OpenedCarrierData.letter_right]
      simp only [OpenedCarrierData.rightW, OpenedCarrierData.W_adj]
      exact refineMat_right_cut Cn hV' hp' _ hn (Supported.pre (unop y)))

theorem mat_refineBim (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hn) :
    fmat (refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passQ') φ hn) =
      refineMat Cn V V' (fmat φ) :=
  rfl

include hV' hp' in
/-- **The cut naturality of composites.** -/
theorem cutNatural_comp (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (ψ : FO R hV hp Q passQ ⟶ FO R hV hp S passS)
    (hφ : CutNatural Cn V' P' Q' (cornerExtend V (fmat φ)))
    (hψ : CutNatural Cn V' Q' S' (cornerExtend V (fmat ψ))) :
    CutNatural Cn V' P' S' (cornerExtend V (fmat (φ ≫ ψ))) := by
  rw [fmat_comp, cornerExtend_mul R.specialDaggerFrobenius hV]
  exact cutNatural_mul Cn hV' hp' (leftLin_cornerExtend_bimHom hV hp φ) (leftLin_cornerExtend_bimHom hV hp ψ) hφ hψ

/-- **The refined map of a composite is the composite of the refined maps.** -/
theorem refineBim_comp (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (ψ : FO R hV hp Q passQ ⟶ FO R hV hp S passS)
    (hφ hψ hφψ) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passS') (φ ≫ ψ) hφψ =
      refineBim Cn hV hp hV' hp' (passQ' := passQ') φ hφ ≫ refineBim Cn hV hp hV' hp' ψ hψ := by
  apply fmat_injective
  rw [fmat_comp, mat_refineBim, mat_refineBim, mat_refineBim, fmat_comp]
  exact refineMat_mul Cn hV hV' hp' (cornerLeftComm_of_bimHom hV hp ψ) (cornerLeftComm_of_bimHom hV hp φ)

include hV' hp' in
/-- **Under the image of the corner, the identity is cut natural.** -/
theorem cutNatural_id (hU : Under Cn V V') :
    CutNatural Cn V' P' P' (cornerExtend V (fmat (𝟙 (FO R hV hp P passP)))) :=
  cutNatural_one Cn hV' hp' hU P'

/-- **Under the image of the corner, the refined identity is the identity.** -/
theorem refineBim_id (hU : Under Cn V V') (hn) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passP') (𝟙 (FO R hV hp P passP)) hn = 𝟙 _ := by
  apply fmat_injective
  rw [mat_refineBim, fmat_id, fmat_id]
  exact refineMat_one_of_under Cn hV' hp' hU

include hV' hp' in
/-- **The cut naturality of adjoints.** -/
theorem cutNatural_adj (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : CutNatural Cn V' P' Q' (cornerExtend V (fmat φ))) :
    CutNatural Cn V' Q' P' (cornerExtend V (fmat (BimCat.adj φ))) := by
  rw [fmat_adj, cornerExtend_conjTranspose]
  exact cutNatural_conjTranspose Cn hV' hp' (leftLin_cornerExtend_bimHom hV hp φ) hφ

/-- **The refined map of an adjoint is the adjoint of the refined map.** -/
theorem refineBim_adj (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hφ') :
    refineBim Cn hV hp hV' hp' (passP' := passQ') (passQ' := passP') (BimCat.adj φ) hφ' =
      BimCat.adj (refineBim Cn hV hp hV' hp' φ hφ) := by
  apply fmat_injective
  rw [mat_refineBim, fmat_adj, fmat_adj, mat_refineBim]
  exact refineMat_conjTranspose Cn hV (cornerLeftComm_of_bimHom hV hp φ)

theorem refineMat_add (g h : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    refineMat Cn V V' (g + h) = refineMat Cn V V' g + refineMat Cn V V' h := by
  unfold refineMat cornerExtend
  rw [Matrix.mul_add, Matrix.add_mul, Cn.realizeMat_add, Matrix.mul_add, Matrix.add_mul]

theorem refineMat_smul (c : ℂ) (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) :
    refineMat Cn V V' (c • g) = c • refineMat Cn V V' g := by
  unfold refineMat cornerExtend
  rw [Matrix.mul_smul, Matrix.smul_mul, Cn.realizeMat_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The refined map is additive.** -/
theorem refineBim_add (φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hψ hφψ) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passQ') (φ + ψ) hφψ =
      refineBim Cn hV hp hV' hp' φ hφ + refineBim Cn hV hp hV' hp' ψ hψ := by
  apply fmat_injective
  rw [mat_refineBim, fmat_add, fmat_add, mat_refineBim, mat_refineBim]
  exact refineMat_add Cn _ _

/-- **The refined map is linear in scalars.** -/
theorem refineBim_smul (c : ℂ) (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ) (hφ hcφ) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passQ') (c • φ) hcφ =
      c • refineBim Cn hV hp hV' hp' φ hφ := by
  apply fmat_injective
  rw [mat_refineBim, fmat_smul, fmat_smul, mat_refineBim]
  exact refineMat_smul Cn c _

/-- **The refined zero map is zero.** -/
theorem refineBim_zero (h0) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passQ')
      (0 : FO R hV hp P passP ⟶ FO R hV hp Q passQ) h0 = 0 := by
  apply fmat_injective
  have h := refineMat_smul Cn (V := V) (V' := V') 0 (0 : Matrix (Fin r × Z) (Fin r × Y) ℂ)
  rw [zero_smul, zero_smul] at h
  exact h

/-- **The cut naturality of sums.** -/
theorem cutNatural_add (φ ψ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : CutNatural Cn V' P' Q' (cornerExtend V (fmat φ)))
    (hψ : CutNatural Cn V' P' Q' (cornerExtend V (fmat ψ))) :
    CutNatural Cn V' P' Q' (cornerExtend V (fmat (φ + ψ))) := by
  intro t
  rw [fmat_add]
  have e : cornerExtend V (fmat φ + fmat ψ) = cornerExtend V (fmat φ) + cornerExtend V (fmat ψ) := by
    unfold cornerExtend; rw [Matrix.mul_add, Matrix.add_mul]
  rw [e, Cn.realizeMat_add, Matrix.add_mul, Matrix.add_mul, hφ t, hψ t, ← Matrix.mul_add, ← Matrix.add_mul]

/-- **The cut naturality of scalar multiples.** -/
theorem cutNatural_smul (c : ℂ) (φ : FO R hV hp P passP ⟶ FO R hV hp Q passQ)
    (hφ : CutNatural Cn V' P' Q' (cornerExtend V (fmat φ))) :
    CutNatural Cn V' P' Q' (cornerExtend V (fmat (c • φ))) := by
  intro t
  rw [fmat_smul]
  have e : cornerExtend V (c • fmat φ) =
      c • cornerExtend V (fmat φ) := by
    unfold cornerExtend; rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Cn.realizeMat_smul, Matrix.smul_mul, Matrix.smul_mul, hφ t, Matrix.mul_smul]

include hV' hp' in
/-- **A refined matrix equal to the matrix of a map of the refined openings is cut natural.** -/
theorem cutNatural_of_refineMat_eq (g : Matrix (Fin r × Z) (Fin r × Y) ℂ) (ψ' : FO R' hV' hp' P' passP' ⟶ FO R' hV' hp' Q' passQ')
    (h : refineMat Cn V V' g = fmat ψ') : CutNatural Cn V' P' Q' (cornerExtend V g) := by
  intro t
  have key : fmat ψ' * ((V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol
      (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ) * (V' ⊗ₖ (1 : Matrix Y Y ℂ))) =
      ((V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol
      (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ) * (V' ⊗ₖ (1 : Matrix Z Z ℂ))) * fmat ψ' := by
    have e := ψ'.right_comm (op ⟨cornerHom hV' t, t, rfl⟩)
    rw [← OpenedCarrierData.rightW_eq_right (carrierData R' P' hV' hp' passP') t.2,
      ← OpenedCarrierData.rightW_eq_right (carrierData R' Q' hV' hp' passQ') t.2] at e
    exact e
  rw [← h] at key
  unfold refineMat at key
  have hc := realize_comm_proj Cn hp' (cornerExtend V g)
  have cY := proj_comm_openedRight hp' P' (t : Matrix (Fin k') (Fin k') ℂ)
  have cZ := proj_comm_openedRight hp' Q' (t : Matrix (Fin k') (Fin k') ℂ)
  have iY := proj_idem hV' (Y := Y)
  have iZ := proj_idem hV' (Y := Z)
  have hkey := congrArg (fun M => (V' ⊗ₖ (1 : Matrix Z Z ℂ)) * M * (V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ))) key
  simp only at hkey
  set Gm := Cn.realizeMat (cornerExtend V g)
  set oY := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' P') (t : Matrix (Fin k') (Fin k') ℂ)
  set oZ := openedRight ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol (rPass R' Q') (t : Matrix (Fin k') (Fin k') ℂ)
  set PY := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)
  set PZ := (V' * V'ᴴ) ⊗ₖ (1 : Matrix Z Z ℂ)
  have bY : ∀ M : Matrix (Fin k' × Y) (Fin k' × Y) ℂ, (V' ⊗ₖ (1 : Matrix Y Y ℂ)) * ((V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) * M) =
      PY * M := fun M => by rw [← Matrix.mul_assoc, cornerKron_mul]
  have bZ : ∀ M : Matrix (Fin k' × Z) (Fin k' × Y) ℂ,
      (V' ⊗ₖ (1 : Matrix Z Z ℂ)) * ((V'ᴴ ⊗ₖ (1 : Matrix Z Z ℂ)) * M) = PZ * M := fun M => by
    rw [← Matrix.mul_assoc, cornerKron_mul]
  have bY' : (V' ⊗ₖ (1 : Matrix Y Y ℂ)) * (V'ᴴ ⊗ₖ (1 : Matrix Y Y ℂ)) = PY := cornerKron_mul _ _
  simp only [Matrix.mul_assoc, bY, bZ, bY'] at hkey
  -- hkey : PZ * (Gm * (PY * (oY * PY))) = PZ * (oZ * (PZ * (Gm * PY)))
  have hG : PZ * (Gm * PY) = Gm * PY := by rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, iY]
  have l : PZ * (Gm * (PY * (oY * PY))) = Gm * PY * oY := by
    have e1 : PY * (oY * PY) = PY * oY := by rw [← cY, ← Matrix.mul_assoc, iY]
    rw [e1, ← Matrix.mul_assoc Gm, ← Matrix.mul_assoc PZ, hG]
  have rr : PZ * (oZ * (PZ * (Gm * PY))) = oZ * (Gm * PY) := by
    rw [hG, ← Matrix.mul_assoc, cZ, Matrix.mul_assoc, hG]
  rw [l, rr] at hkey
  exact hkey

/-- The opening of a natural map of carriers extended to the whole reference. -/
theorem cornerExtend_one_kron (f : Matrix Z Y ℂ) :
    cornerExtend V ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ f) * ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
  unfold cornerExtend
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

include hV hV' hp' in
/-- **Under the image of the corner, the opening of a natural map of carriers refines to the opening of the same
matrix.** -/
theorem refineMat_one_kron (hU : Under Cn V V') (f : Matrix Z Y ℂ) :
    refineMat Cn V V' ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ f) = (1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ f := by
  have hR : frobRight ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) * V' = V' := by
    have h := (frobRight_mul_proj_of_left Cn.laws hV' hp' hU).1
    calc frobRight ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) * V'
        = frobRight ((F.sum G C).compMulOf sort' R'.ι) (Cn.K * (V * Vᴴ * R.unitCol)) * (V' * V'ᴴ) * V' := by
          rw [Matrix.mul_assoc _ (V' * V'ᴴ), Matrix.mul_assoc V', hV'.iso, Matrix.mul_one]
      _ = V' := by rw [h, Matrix.mul_assoc, hV'.iso, Matrix.mul_one]
  have hl1 : LeftLin (F.compMulOf sort R.ι) ((V * Vᴴ) ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← cornerExtend_one]
    exact leftLin_cornerExtend R.specialDaggerFrobenius hV (cornerLeftComm_one (m := F.compMulOf sort R.ι) R.specialDaggerFrobenius)
  unfold refineMat
  rw [cornerExtend_one_kron, Cn.realizeMat_mul hl1 (leftLin_one_kronecker _ f), Cn.realizeMat_one_kronecker,
    realizeMat_kron_one, Matrix.mul_assoc, Matrix.mul_assoc, cornerKron_mul, hR, ← mul_kronecker_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hV'.iso, Matrix.one_mul]

include hV' hp' passP' passQ' in
/-- **The opening of a natural map of carriers is cut natural** under the image of the corner. -/
theorem cutNatural_carrierHom (hU : Under Cn V V') {f : Matrix Z Y ℂ} (hf : Carrier.Hom P Q f)
    (hf' : Carrier.Hom P' Q' f) :
    CutNatural Cn V' P' Q' (cornerExtend V (fmat (carrierHom R hV hp hf passP passQ))) :=
  cutNatural_of_refineMat_eq Cn hV' hp' _ (carrierHom R' hV' hp' hf' passP' passQ')
    (refineMat_one_kron Cn hV hV' hp' hU f)

/-- **The openings of natural maps of carriers refine to themselves** (under the image of the corner). -/
theorem refineBim_carrierHom (hU : Under Cn V V') {f : Matrix Z Y ℂ} (hf : Carrier.Hom P Q f)
    (hf' : Carrier.Hom P' Q' f) (hn) :
    refineBim Cn hV hp hV' hp' (carrierHom R hV hp hf passP passQ) hn = carrierHom R' hV' hp' hf' passP' passQ' := by
  apply fmat_injective
  rw [mat_refineBim]
  exact refineMat_one_kron Cn hV hV' hp' hU f

/-- **Under the image of the corner, a scalar multiple of the identity refines to the same scalar multiple.** -/
theorem refineBim_smul_id (hU : Under Cn V V') (a : ℂ) (hn) :
    refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passP') (a • 𝟙 (FO R hV hp P passP)) hn = a • 𝟙 _ := by
  apply fmat_injective
  rw [mat_refineBim, fmat_smul, fmat_smul, fmat_id, fmat_id, refineMat_smul, refineMat_one_of_under Cn hV' hp' hU]

/-- A scalar endomorphism of an object read through an isomorphism is the same scalar. -/
theorem iso_conj_smul_id {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞] {A B : 𝒞} (u : A ≅ B) (a : ℂ) :
    u.inv ≫ (a • 𝟙 A) ≫ u.hom = a • 𝟙 B := by
  simp

/-- **Under the image of the corner, a scalar endomorphism of the unit, read on the opening of the unit carrier,
refines to the same scalar endomorphism of the unit read on the refined opening.** -/
theorem refineBim_unit (hU : Under Cn V V') (a : ℂ)
    (pass : CPass R V (Carrier.unitC F)) (pass' : CPass R' V' (Carrier.unitC (F.sum G C))) (hn) :
    refineBim Cn hV hp hV' hp' (passP' := pass') (passQ' := pass')
        ((unitCarrierIso R hV hp pass).inv ≫ (a • 𝟙 _) ≫ (unitCarrierIso R hV hp pass).hom) hn =
      (unitCarrierIso R' hV' hp' pass').inv ≫ (a • 𝟙 _) ≫ (unitCarrierIso R' hV' hp' pass').hom := by
  have h1 : (unitCarrierIso R hV hp pass).inv ≫ (a • 𝟙 _) ≫ (unitCarrierIso R hV hp pass).hom = a • 𝟙 _ :=
    iso_conj_smul_id _ a
  apply fmat_injective
  rw [mat_refineBim, h1, iso_conj_smul_id, fmat_smul, fmat_smul, fmat_id, fmat_id, refineMat_smul,
    refineMat_one_of_under Cn hV' hp' hU]

/-- **A closed scalar arrow keeps its normalised trace** (the read with scale `1`): under the image of the corner,
when the map of openings is a scalar `a`, the traces of the map and of its refinement, divided by the ranks of the two
corners, agree. -/
theorem trace_refineBim (hU : Under Cn V V') (hr : 0 < r) (hr' : 0 < r')
    (φ : FO R hV hp P passP ⟶ FO R hV hp P passP) (hn) (hscal : ∃ a : ℂ, fmat φ = a • 1) :
    (fmat (refineBim Cn hV hp hV' hp' (passP' := passP') (passQ' := passP') φ hn)).trace / r' =
      (fmat φ).trace / r := by
  obtain ⟨a, ha⟩ := hscal
  rw [mat_refineBim, ha, refineMat_smul, refineMat_one_of_under Cn hV' hp' hU, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have h1 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h2 : (r' : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr'.ne'
  simp only [smul_eq_mul]
  field_simp
  push_cast
  ring

end Openings

/-- **A tensor product of maps through comparisons is the composite of the two whiskered maps through
comparisons.** -/
theorem conj_tensorHom {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] {A A' B B' X₁ X₂ X₃ : 𝒞}
    (i : A ⊗ B ≅ X₁) (j : A' ⊗ B ≅ X₂) (l : A' ⊗ B' ≅ X₃) (f : A ⟶ A') (g : B ⟶ B') :
    i.inv ≫ (f ⊗ₘ g) ≫ l.hom = (i.inv ≫ (f ▷ B) ≫ j.hom) ≫ (j.inv ≫ (A' ◁ g) ≫ l.hom) := by
  simp [MonoidalCategory.tensorHom_def]

section Tensor

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  {F : CodeFamily σ} {G : CodeFamily τ} {C : MixedCrossing F G}
  {n : ℕ} {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k}
  {n' : ℕ} {sort' : Fin (n' + 2) → σ ⊕ τ} {k' : ℕ} {R' : (F.sum G C).SlotResolution sort' k'}
  (Cn : RefChain R ((F.sum G C).compMulOf sort' R'.ι) R'.unitCol)
  {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ} {r' : ℕ} {V' : Matrix (Fin k') (Fin r') ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg) (hV' : CornerData R'.refAlg V')
  (hp' : V' * V'ᴴ ∈ R'.refAlg)
  {Y Y₂ Z Z₂ : Type} [Fintype Y] [DecidableEq Y] [Fintype Y₂] [DecidableEq Y₂] [Fintype Z] [DecidableEq Z]
  [Fintype Z₂] [DecidableEq Z₂]
  {P : F.Carrier Y} {P₂ : F.Carrier Y₂} {Q : F.Carrier Z} {Q₂ : F.Carrier Z₂}
  {P' : (F.sum G C).Carrier Y} {P₂' : (F.sum G C).Carrier Y₂} {Q' : (F.sum G C).Carrier Z}
  {Q₂' : (F.sum G C).Carrier Z₂}
  {passP : CPass R V P} {passP₂ : CPass R V P₂} {passQ : CPass R V Q} {passQ₂ : CPass R V Q₂}
  {passP' : CPass R' V' P'} {passP₂' : CPass R' V' P₂'} {passQ' : CPass R' V' Q'} {passQ₂' : CPass R' V' Q₂'}

/-- **A map of openings tensored on the right with an identity, through the comparisons, refines to the refined map
tensored on the right with the identity.** -/
theorem refineMat_conj_whiskerRight (passPQ : CPass R V (P.tensor Q)) (passP₂Q : CPass R V (P₂.tensor Q))
    (passPQ' : CPass R' V' (P'.tensor Q')) (passP₂Q' : CPass R' V' (P₂'.tensor Q'))
    (φ : FO R hV hp P passP ⟶ FO R hV hp P₂ passP₂) (hφ : CutNatural Cn V' P' P₂' (cornerExtend V (fmat φ))) :
    refineMat Cn V V' (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ▷ FO R hV hp Q passQ) ≫
        (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).hom)) =
      fmat ((carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
        (refineBim Cn hV hp hV' hp' φ hφ ▷ FO R' hV' hp' Q' passQ') ≫
        (carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').hom) := by
  have e1 : cornerExtend V (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫
      (φ ▷ FO R hV hp Q passQ) ≫ (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).hom)) =
      openWhiskerRight Z (cornerExtend V (fmat φ)) :=
    cornerExtend_conj_whiskerRight (carrierData R P hV hp passP) (carrierData R P₂ hV hp passP₂)
      (carrierData R Q hV hp passQ) (F.compPass (P.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P Q)
      (R.compPass_mul' _) passPQ (F.compPass (P₂.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q)
      (R.compPass_mul' _) passP₂Q φ
  have e2 : cornerExtend V' (fmat ((carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
        (refineBim Cn hV hp hV' hp' φ hφ ▷ FO R' hV' hp' Q' passQ') ≫
        (carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').hom)) =
      openWhiskerRight Z (cornerExtend V' (fmat (refineBim Cn hV hp hV' hp' φ hφ))) :=
    cornerExtend_conj_whiskerRight (carrierData R' P' hV' hp' passP') (carrierData R' P₂' hV' hp' passP₂')
      (carrierData R' Q' hV' hp' passQ') ((F.sum G C).compPass (P'.tensor Q') sort' R'.ι)
      (CodeFamily.compPass_tensor R' P' Q') (R'.compPass_mul' _) passPQ'
      ((F.sum G C).compPass (P₂'.tensor Q') sort' R'.ι) (CodeFamily.compPass_tensor R' P₂' Q') (R'.compPass_mul' _)
      passP₂Q' (refineBim Cn hV hp hV' hp' φ hφ)
  rw [← conj_cornerExtend hV' (fmat ((carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
        (refineBim Cn hV hp hV' hp' φ hφ ▷ FO R' hV' hp' Q' passQ') ≫
        (carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').hom)), e2, mat_refineBim,
    cornerExtend_refineMat, sandwich_openWhiskerRight hV']
  unfold refineMat
  rw [e1, Cn.realizeMat_whiskerRight]

/-- **A map of openings tensored on the left with an identity, through the comparisons, refines to the identity
tensored on the left with the refined map**, when the refined passage of the left carrier is tied to the old one by
the column map. -/
theorem refineMat_conj_whiskerLeft (passP₂Q : CPass R V (P₂.tensor Q)) (passP₂Q₂ : CPass R V (P₂.tensor Q₂))
    (passP₂Q' : CPass R' V' (P₂'.tensor Q')) (passP₂Q₂' : CPass R' V' (P₂'.tensor Q₂'))
    (htie : rPass R' P₂' * (Cn.K ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = ((1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ Cn.K) * F.compPass P₂ sort R.ι)
    (ψ : FO R hV hp Q passQ ⟶ FO R hV hp Q₂ passQ₂) (hψ : CutNatural Cn V' Q' Q₂' (cornerExtend V (fmat ψ))) :
    refineMat Cn V V' (fmat ((carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).inv ≫
        (FO R hV hp P₂ passP₂ ◁ ψ) ≫ (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      fmat ((carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').inv ≫
        (FO R' hV' hp' P₂' passP₂' ◁ refineBim Cn hV hp hV' hp' ψ hψ) ≫
        (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom) := by
  have e1 : cornerExtend V (fmat ((carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q).inv ≫
      (FO R hV hp P₂ passP₂ ◁ ψ) ≫ (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      openWhiskerLeft (F.compPass P₂ sort R.ι) (cornerExtend V (fmat ψ)) :=
    cornerExtend_conj_whiskerLeft (carrierData R P₂ hV hp passP₂) (carrierData R Q hV hp passQ)
      (carrierData R Q₂ hV hp passQ₂) (F.compPass (P₂.tensor Q) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q)
      (R.compPass_mul' _) passP₂Q (F.compPass (P₂.tensor Q₂) sort R.ι) (CodeFamily.compPass_tensor R P₂ Q₂)
      (R.compPass_mul' _) passP₂Q₂ ψ
  have e2 : cornerExtend V' (fmat ((carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').inv ≫
        (FO R' hV' hp' P₂' passP₂' ◁ refineBim Cn hV hp hV' hp' ψ hψ) ≫
        (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom)) =
      openWhiskerLeft (rPass R' P₂') (cornerExtend V' (fmat (refineBim Cn hV hp hV' hp' ψ hψ))) :=
    cornerExtend_conj_whiskerLeft (carrierData R' P₂' hV' hp' passP₂') (carrierData R' Q' hV' hp' passQ')
      (carrierData R' Q₂' hV' hp' passQ₂') ((F.sum G C).compPass (P₂'.tensor Q') sort' R'.ι)
      (CodeFamily.compPass_tensor R' P₂' Q') (R'.compPass_mul' _) passP₂Q'
      ((F.sum G C).compPass (P₂'.tensor Q₂') sort' R'.ι) (CodeFamily.compPass_tensor R' P₂' Q₂') (R'.compPass_mul' _)
      passP₂Q₂' (refineBim Cn hV hp hV' hp' ψ hψ)
  have hg := leftLin_cornerExtend_bimHom hV hp ψ
  have hG := leftLin_openWhiskerLeft R.specialDaggerFrobenius (R.compPass_unitary' P₂).1 (R.compPass_unitary' P₂).2
    (R.compPass_mul' P₂) hg
  have hN := leftLin_openWhiskerLeft R'.specialDaggerFrobenius (R'.compPass_unitary' P₂').1
    (R'.compPass_unitary' P₂').2 (R'.compPass_mul' P₂') (Cn.leftLin_realizeMat (cornerExtend V (fmat ψ)))
  have hreal := Cn.realizeMat_whiskerLeft htie (R.compPass_unitary' P₂).2 (R'.compPass_unitary' P₂').1 hg hG hN
  have hcorner := OpenedCarrierData.c_corner (carrierData R' P₂' hV' hp' passP₂')
  rw [← conj_cornerExtend hV' (fmat ((carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q').inv ≫
        (FO R' hV' hp' P₂' passP₂' ◁ refineBim Cn hV hp hV' hp' ψ hψ) ≫
        (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom)), e2, mat_refineBim,
    cornerExtend_refineMat, sandwich_openWhiskerLeft hV' (R'.compPass_unitary' P₂').1 (R'.compPass_unitary' P₂').2
    hcorner]
  unfold refineMat
  rw [e1, hreal]

variable (passPQ : CPass R V (P.tensor Q)) (passP₂Q : CPass R V (P₂.tensor Q))
  (passP₂Q₂ : CPass R V (P₂.tensor Q₂)) (passPQ' : CPass R' V' (P'.tensor Q'))
  (passP₂Q' : CPass R' V' (P₂'.tensor Q')) (passP₂Q₂' : CPass R' V' (P₂'.tensor Q₂'))
  (htie : rPass R' P₂' * (Cn.K ⊗ₖ (1 : Matrix Y₂ Y₂ ℂ)) = ((1 : Matrix Y₂ Y₂ ℂ) ⊗ₖ Cn.K) * F.compPass P₂ sort R.ι)
  (φ : FO R hV hp P passP ⟶ FO R hV hp P₂ passP₂) (ψ : FO R hV hp Q passQ ⟶ FO R hV hp Q₂ passQ₂)
  (hφ : CutNatural Cn V' P' P₂' (cornerExtend V (fmat φ))) (hψ : CutNatural Cn V' Q' Q₂' (cornerExtend V (fmat ψ)))

include passP₂Q passP₂Q' htie in
/-- **The tensor product of maps of openings, through the comparisons, refines to the tensor product of the refined
maps**. -/
theorem refineMat_tensor :
    refineMat Cn V V' (fmat ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ⊗ₘ ψ) ≫
        (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom)) =
      fmat ((carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
        (refineBim Cn hV hp hV' hp' φ hφ ⊗ₘ refineBim Cn hV hp hV' hp' ψ hψ) ≫
        (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom) := by
  rw [conj_tensorHom _ (carrierTensorIso R P₂ Q hV hp passP₂ passQ passP₂Q), fmat_comp,
    conj_tensorHom _ (carrierTensorIso R' P₂' Q' hV' hp' passP₂' passQ' passP₂Q'), fmat_comp,
    refineMat_mul Cn hV hV' hp' (cornerLeftComm_of_bimHom hV hp _) (cornerLeftComm_of_bimHom hV hp _),
    refineMat_conj_whiskerRight Cn hV hp hV' hp' passPQ passP₂Q passPQ' passP₂Q' φ hφ,
    refineMat_conj_whiskerLeft Cn hV hp hV' hp' passP₂Q passP₂Q₂ passP₂Q' passP₂Q₂' htie ψ hψ]

include hV' hp' passP' passP₂' passQ' passQ₂' passPQ' passP₂Q₂' passP₂Q passP₂Q' htie hφ hψ in
/-- **The tensor product of maps of openings through the comparisons is cut natural.** -/
theorem cutNatural_tensor :
    CutNatural Cn V' (P'.tensor Q') (P₂'.tensor Q₂') (cornerExtend V (fmat ((carrierTensorIso R P Q hV hp passP passQ
      passPQ).inv ≫ (φ ⊗ₘ ψ) ≫ (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom))) :=
  cutNatural_of_refineMat_eq Cn hV' hp' _ ((carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
      (refineBim Cn hV hp hV' hp' φ hφ ⊗ₘ refineBim Cn hV hp hV' hp' ψ hψ) ≫
      (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom)
    (refineMat_tensor Cn hV hp hV' hp' passPQ passP₂Q passP₂Q₂ passPQ' passP₂Q' passP₂Q₂' htie φ ψ hφ hψ)

include passP₂Q passP₂Q' htie in
/-- **The refined map of a tensor product of maps of openings, through the comparisons, is the tensor product of the
refined maps through the refined comparisons.** -/
theorem refineBim_tensor (hn) :
    refineBim Cn hV hp hV' hp' (passP' := passPQ') (passQ' := passP₂Q₂')
        ((carrierTensorIso R P Q hV hp passP passQ passPQ).inv ≫ (φ ⊗ₘ ψ) ≫
          (carrierTensorIso R P₂ Q₂ hV hp passP₂ passQ₂ passP₂Q₂).hom) hn =
      (carrierTensorIso R' P' Q' hV' hp' passP' passQ' passPQ').inv ≫
        (refineBim Cn hV hp hV' hp' φ hφ ⊗ₘ refineBim Cn hV hp hV' hp' ψ hψ) ≫
        (carrierTensorIso R' P₂' Q₂' hV' hp' passP₂' passQ₂' passP₂Q₂').hom := by
  apply fmat_injective
  rw [mat_refineBim]
  exact refineMat_tensor Cn hV hp hV' hp' passPQ passP₂Q passP₂Q₂ passPQ' passP₂Q' passP₂Q₂' htie φ ψ hφ hψ

end Tensor

end SymPlGH.Paper.Section15
