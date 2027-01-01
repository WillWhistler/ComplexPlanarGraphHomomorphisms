module

public import SymPlGH.Paper.Section15StateWhiskers
public import SymPlGH.Evaluation.Odd.Fine.OpenedUnitCoherence
public import SymPlGH.Evaluation.Odd.Fine.LetterSeedSpan
public import SymPlGH.Paper.Section15ExtensionBridgeTensor

/-!
# A state of an opened carrier passed by another opened carrier

At a component `p = V Vᴴ` of a reference, let `D_T`, `D_H` be opened carriers, `D_T` passing the unit of the
reference literally, and `u` a state of `F(H)` whose value is the compression `Vᴴ σ` of a column `σ` of the
reference opened by `H`, under `p`. If `T` passes `σ` through the reference by its passage and then through `H` by a
matrix `G` (`MatrixPassNatural unitCarrierPassage (successiveCablePassage c_T G) σ`), then the state is carried by
the opening of `G` from the left of `F(T)` to its right (`state_carried`):
`λ⁻¹ ≫ (u ▷ F(T)) ≫ Φ ≫ F(G) = ρ⁻¹ ≫ (F(T) ◁ u) ≫ Φ`.

* `OpenedCarrierData.hom_ext_seed`: maps out of an opened letter agreeing on the seeds of the coordinate vectors
  agree;
* `OpenedCarrierData.tensorMap_seed_left`: the comparison on a seed on the left and any vector on the right.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open scoped Kronecker

section Native

variable {X H T : Type} [Fintype X] [DecidableEq X] [Fintype H] [DecidableEq H] [Fintype T] [DecidableEq T]

/-- **A column carried by a successive passage, read backwards**: if `T` passes `σ` through `X` by `c` and then
through `H` by `G`, then `G` on `σ ⊗ e_t` is `cᴴ` on `e_t ⊗ σ`. -/
theorem successive_pass_flip (c : Matrix (T × X) (X × T) ℂ) (cu : cᴴ * c = 1) (G : Matrix (T × H) (H × T) ℂ)
    (σ : Matrix (X × H) Unit ℂ)
    (hN : MatrixPassNatural unitCarrierPassage (successiveCablePassage c G) σ) (x₀ : X) (t₀ t' : T) (h : H) :
    ∑ h', G (t₀, h) (h', t') * σ (x₀, h') () = ∑ x, star (c (t', x) (x₀, t₀)) * σ (x, h) () := by
  have key : ∀ t x, ∑ x', ∑ h', (∑ t'', c (t, x) (x', t'') * G (t'', h) (h', t')) * σ (x', h') () =
      if t = t' then σ (x, h) () else 0 := by
    intro t x
    have e := congrFun (congrFun hN (t, (x, h))) ((), t')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      unitCarrierPassage, Matrix.submatrix_apply, successiveCablePassage, passageBlock,
      Fintype.univ_punit, Finset.sum_singleton] at e
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at e
    exact e
  have hc : ∀ x' t'', ∑ t, ∑ x, star (c (t, x) (x₀, t₀)) * c (t, x) (x', t'') =
      if (x₀, t₀) = (x', t'') then 1 else 0 := by
    intro x' t''
    have e := congrFun (congrFun cu (x₀, t₀)) (x', t'')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
    rw [← e]
    simp only [conjTranspose_apply]
  calc ∑ h', G (t₀, h) (h', t') * σ (x₀, h') ()
      = ∑ x', ∑ h', ∑ t'', (if (x₀, t₀) = (x', t'') then 1 else 0) * (G (t'', h) (h', t') * σ (x', h') ()) := by
        rw [Finset.sum_eq_single x₀]
        · refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.sum_eq_single t₀]
          · simp
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · intro b _ hb
          refine Finset.sum_eq_zero fun h' _ => Finset.sum_eq_zero fun t'' _ => ?_
          simp [Ne.symm hb]
        · simp
    _ = ∑ x', ∑ h', ∑ t'', ∑ t, ∑ x,
          star (c (t, x) (x₀, t₀)) * (c (t, x) (x', t'') * G (t'', h) (h', t') * σ (x', h') ()) := by
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun h' _ =>
          Finset.sum_congr rfl fun t'' _ => ?_
        rw [← hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = ∑ t, ∑ x, ∑ x', ∑ h', ∑ t'',
          star (c (t, x) (x₀, t₀)) * (c (t, x) (x', t'') * G (t'', h) (h', t') * σ (x', h') ()) :=
        (sum_rotate_five _).symm
    _ = ∑ t, ∑ x, star (c (t, x) (x₀, t₀)) * (if t = t' then σ (x, h) () else 0) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
        rw [← key, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
    _ = ∑ x, star (c (t', x) (x₀, t₀)) * σ (x, h) () := by
        rw [Finset.sum_eq_single t']
        · simp
        · intro b _ hb
          simp [hb]
        · simp

end Native

section Sums

theorem sum_rotate_four {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (F : α → β → γ → δ → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h := Fintype.sum_equiv (Equiv.prodComm (α × β) (γ × δ))
    (fun p => F p.1.1 p.1.2 p.2.1 p.2.2) (fun q => F q.2.1 q.2.2 q.1.1 q.1.2) (fun _ => rfl)
  simpa only [Fintype.sum_prod_type] using h

end Sums

section Opened

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

namespace OpenedCarrierData

open SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

/-- **Maps out of an opened letter are determined by their values on the seeds of the coordinate vectors.** -/
theorem hom_ext_seed (D : OpenedCarrierData laws std hV hp) {Z : BimCat (cornerRefFrobenius hV)}
    {f g : D.letter ⟶ Z} (h : ∀ y, mat f * D.seedVec (D.coordCol y) = mat g * D.seedVec (D.coordCol y)) :
    f = g := by
  apply BimCat.mat_injective
  have hall : ∀ u : Matrix D.letter.bim.ι Unit ℂ, mat f * u = mat g * u := by
    intro u
    have hu := D.mem_span_left_seed u
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨a, y⟩, rfl⟩ := hx
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, f.left_comm, g.left_comm, Matrix.mul_assoc, Matrix.mul_assoc,
        h y]
    | zero => rw [Matrix.mul_zero, Matrix.mul_zero]
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.mul_smul, Matrix.mul_smul, hx]
  ext i j
  have e := congrFun (congrFun (hall (Matrix.of fun j' (_ : Unit) => if j' = j then 1 else 0)) i) ()
  simpa [Matrix.mul_apply] using e

/-- **A passage passing the unit literally passes the point of the component literally.** -/
theorem c_point (D : OpenedCarrierData laws std hV hp) (hU : MatrixPassNatural unitCarrierPassage D.c η)
    (w : Matrix D.Y Unit ℂ) :
    D.c * ((V * Vᴴ * η) ⊗ₖ w) = w ⊗ₖ (V * Vᴴ * η) := by
  have hP : D.c * ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) =
      ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ frobRight m (V * Vᴴ * η)) * D.c := by
    have e := D.pass
    unfold PassesCarrier openedRight at e
    rw [← e, ← Matrix.mul_assoc, ← Matrix.mul_assoc, D.cu', Matrix.one_mul]
  have hη : D.c * (η ⊗ₖ w) = w ⊗ₖ η := by
    have e : η ⊗ₖ w = (η ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * ((1 : Matrix Unit Unit ℂ) ⊗ₖ w) := by
      rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [e, ← Matrix.mul_assoc, hU]
    ext ⟨y, x⟩ ⟨u, u'⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, unitCarrierPassage, Matrix.one_apply, mul_comm]
  have hR : frobRight m (V * Vᴴ * η) * η = V * Vᴴ * η := by
    rw [← leftAction_mul_eq_frobRight_mul, show frobeniusLeftAction m η = 1 from laws.leftUnit, Matrix.one_mul]
  have e1 : (V * Vᴴ * η) ⊗ₖ w = ((V * Vᴴ) ⊗ₖ (1 : Matrix D.Y D.Y ℂ)) * (η ⊗ₖ w) := by
    rw [← mul_kronecker_mul, Matrix.one_mul]
  rw [e1, ← Matrix.mul_assoc, hP, Matrix.mul_assoc, hη, ← mul_kronecker_mul, Matrix.one_mul, hR]

/-- The transported right multiplication by a coordinate vector on the point of the component. -/
theorem passRight_point (D : OpenedCarrierData laws std hV hp) (hU : MatrixPassNatural unitCarrierPassage D.c η)
    (w : Matrix D.Y Unit ℂ) (t : X) :
    Record.passRightAct (refRegAlgebra laws) D.recPass (Pi.single t 1) * ((V * Vᴴ * η) ⊗ₖ w) =
      D.cᴴ * (w ⊗ₖ Matrix.of fun x (_ : Unit) => (V * Vᴴ) x t) := by
  unfold Record.passRightAct
  change D.cᴴ * ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) (Pi.single t 1)) * D.c *
    ((V * Vᴴ * η) ⊗ₖ w) = _
  rw [Matrix.mul_assoc, c_point D hU w, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul]
  congr 2
  ext x u
  exact rightMulR_single_point hp x t

variable (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The multiplication map with the point of the component on the left**, for a carrier passing the unit
literally: on `(p η ⊗ w) ⊗ M` it is `cᴴ (w ⊗ M)`, for `M` under `p`. -/
theorem jMat_point_left (hU : MatrixPassNatural unitCarrierPassage D₁.c η) (w : Matrix D₁.Y Unit ℂ)
    (M : Matrix (X × D₂.Y) Unit ℂ) (hM : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * M = M) :
    jMat D₁ D₂ * ((((V * Vᴴ * η) ⊗ₖ w).submatrix id (fun _ : Unit => ((), ()))) ⊗ₖ M) =
      Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (_ : Unit × Unit) =>
        ∑ y, ∑ x, star (D₁.c (y, x) (q.1, q.2.1)) * w y () * M (x, q.2.2) () := by
  ext ⟨i, u, y₂⟩ ⟨⟨⟩, ⟨⟩⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have inner : ∀ pb : X × D₂.Y, ∑ pa : X × D₁.Y, jMat D₁ D₂ (i, (u, y₂)) (pa, pb) *
      ((((V * Vᴴ * η) ⊗ₖ w).submatrix id (fun _ : Unit => ((), ()))) ⊗ₖ M) (pa, pb) ((), ()) =
      (if y₂ = pb.2 then 1 else 0) * M pb () *
        (D₁.cᴴ * (w ⊗ₖ Matrix.of fun x (_ : Unit) => (V * Vᴴ) x pb.1)) (i, u) ((), ()) := by
    intro pb
    rw [← passRight_point D₁ hU w pb.1, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pa _ => ?_
    simp only [jMat, Record.jt, of_apply, kroneckerMap_apply, submatrix_apply, id]
    ring
  simp only [inner]
  have hMx : ∀ x, M (x, y₂) () = ∑ t, (V * Vᴴ) x t * M (t, y₂) () := by
    intro x
    have e := congrFun (congrFun hM (x, y₂)) ()
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at e
    exact e.symm
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, of_apply]
  have hL : ∀ t : X, (D₁.cᴴ * (w ⊗ₖ Matrix.of fun x (_ : Unit) => (V * Vᴴ) x t)) (i, u) ((), ()) =
      ∑ y, ∑ x, star (D₁.c (y, x) (i, u)) * (w y () * (V * Vᴴ) x t) := by
    intro t
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, kroneckerMap_apply, of_apply]
  simp only [hL]
  have hR : ∑ y, ∑ x, star (D₁.c (y, x) (i, u)) * w y () * M (x, y₂) () =
      ∑ y, ∑ x, ∑ t, star (D₁.c (y, x) (i, u)) * w y () * ((V * Vᴴ) x t * M (t, y₂) ()) := by
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [hMx x, Finset.mul_sum]
  rw [hR]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **The comparison on a seed on the left**, for a carrier passing the unit literally:
`Φ ((Vᴴ η ⊗ w) ⊗ v) = Vᴴ cᴴ (w ⊗ W v)`. -/
theorem tensorMap_seed_left (hU : MatrixPassNatural unitCarrierPassage D₁.c η) (w : Matrix D₁.Y Unit ℂ)
    (v : Matrix (Fin r × D₂.Y) Unit ℂ) :
    tensorMap D₁ D₂ * (D₁.seedCol w ⊗ₖ v) =
      (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
        Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (_ : Unit × Unit) =>
          ∑ y, ∑ x, star (D₁.c (y, x) (q.1, q.2.1)) * w y () * (D₂.W * v) (x, q.2.2) () := by
  unfold tensorMap
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, W_seedCol, Matrix.mul_assoc (Vᴴ ⊗ₖ _)]
  rw [jMat_point_left D₁ D₂ hU w (D₂.W * v) (by rw [← Matrix.mul_assoc, D₂.proj_W])]

/-- The value at the unit of a state of an opened letter, on the coordinates of the letter. -/
def openedCol (D : OpenedCarrierData laws std hV hp) (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D.letter) :
    Matrix (Fin r × D.Y) Unit ℂ :=
  Matrix.of fun i _ => (mat u *ᵥ unitVec (cornerRefFrobenius hV)) i

theorem mat_leftUnitor_opened (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) :
    mat ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom) =
      (show Matrix (succTensor D₂ D₁).letter.bim.ι (D₂.letter.bim.ι × D₁.letter.bim.ι) ℂ from tensorMap D₂ D₁) *
        (stateCol u ⊗ₖ (1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ)) * unitLeftCol D₁.letter.bim.ι := by
  have h := mat_leftUnitor_whisker u (tensorMap D₂ D₁)
    (fun a => by
      rw [letter_right, letter_left, unop_op]
      exact tensorMap_balanced D₂ D₁ (Supported.pre a).2) (succTensorIso D₂ D₁).hom rfl
  exact h

theorem mat_rightUnitor_opened (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) :
    mat ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom) =
      (show Matrix (succTensor D₁ D₂).letter.bim.ι (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ from tensorMap D₁ D₂) *
        ((1 : Matrix D₁.letter.bim.ι D₁.letter.bim.ι ℂ) ⊗ₖ stateCol u) * unitRightCol D₁.letter.bim.ι := by
  have h := mat_rightUnitor_whisker u (tensorMap D₁ D₂)
    (fun a => by
      rw [letter_right, letter_left, unop_op]
      exact tensorMap_balanced D₁ D₂ (Supported.pre a).2) (succTensorIso D₁ D₂).hom rfl
  exact h

/-- The comparison on a vector on the left and a seed on the right. -/
theorem tensorMap_vec_seed (v : Matrix (Fin r × D₂.Y) Unit ℂ) (w : Matrix D₁.Y Unit ℂ) :
    tensorMap D₂ D₁ * (v ⊗ₖ D₁.seedCol w) =
      Matrix.of fun (q : Fin r × (D₂.Y × D₁.Y)) (_ : Unit × Unit) => w q.2.2 () * v (q.1, q.2.1) () := by
  have h := tensorMap_seedCol_right D₂ D₁ w
  have e : v ⊗ₖ D₁.seedCol w = ((1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ) ⊗ₖ D₁.seedCol w) *
      (v ⊗ₖ (1 : Matrix Unit Unit ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [e, ← Matrix.mul_assoc, h]
  ext ⟨j, h₂, t⟩ ⟨⟨⟩, ⟨⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]

/-- **The state tensored on the left of a seed**, in the coordinates of the openings. -/
theorem leftUnitor_whisker_seed (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) (w : Matrix D₁.Y Unit ℂ) :
    (show Matrix (Fin r × (D₂.Y × D₁.Y)) (Fin r × D₁.Y) ℂ from
        mat ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom)) * D₁.seedCol w =
      Matrix.of fun (q : Fin r × (D₂.Y × D₁.Y)) (_ : Unit) => w q.2.2 () * openedCol D₂ u (q.1, q.2.1) () := by
  have h1 : mat ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom) * D₁.seedVec w =
      ((show Matrix (succTensor D₂ D₁).letter.bim.ι (D₂.letter.bim.ι × D₁.letter.bim.ι) ℂ from tensorMap D₂ D₁) *
        (stateCol u ⊗ₖ D₁.seedVec w)).submatrix id (fun _ : Unit => ((), ())) := by
    rw [mat_leftUnitor_opened, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_submatrix_col]
    congr 1
    ext ⟨a, b⟩ ⟨⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitLeftCol, Matrix.one_apply]
  have h2 : (show Matrix (succTensor D₂ D₁).letter.bim.ι (D₂.letter.bim.ι × D₁.letter.bim.ι) ℂ from tensorMap D₂ D₁) *
        (stateCol u ⊗ₖ D₁.seedVec w) =
      (show Matrix (succTensor D₂ D₁).letter.bim.ι (Unit × Unit) ℂ from
        Matrix.of fun (q : Fin r × (D₂.Y × D₁.Y)) (_ : Unit × Unit) => w q.2.2 () * openedCol D₂ u (q.1, q.2.1) ()) :=
    tensorMap_vec_seed D₁ D₂ (openedCol D₂ u) w
  have h3 := h1.trans (congrArg (fun M => M.submatrix id (fun _ : Unit => ((), ()))) h2)
  exact h3

/-- **The state tensored on the right of a seed**, in the coordinates of the openings. -/
theorem rightUnitor_whisker_seed (hU : MatrixPassNatural unitCarrierPassage D₁.c η)
    (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) (w : Matrix D₁.Y Unit ℂ) :
    (show Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × D₁.Y) ℂ from
        mat ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom)) * D₁.seedCol w =
      ((Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
        Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (_ : Unit × Unit) =>
          ∑ y, ∑ x, star (D₁.c (y, x) (q.1, q.2.1)) * w y () * (D₂.W * openedCol D₂ u) (x, q.2.2) ()).submatrix
        id (fun _ : Unit => ((), ())) := by
  have h1 : mat ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom) * D₁.seedVec w =
      ((show Matrix (succTensor D₁ D₂).letter.bim.ι (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ from tensorMap D₁ D₂) *
        (D₁.seedVec w ⊗ₖ stateCol u)).submatrix id (fun _ : Unit => ((), ())) := by
    rw [mat_rightUnitor_opened, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_submatrix_col]
    congr 1
    ext ⟨a, b⟩ ⟨⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitRightCol, Matrix.one_apply, mul_comm]
  have h2 : (show Matrix (succTensor D₁ D₂).letter.bim.ι (D₁.letter.bim.ι × D₂.letter.bim.ι) ℂ from tensorMap D₁ D₂) *
        (D₁.seedVec w ⊗ₖ stateCol u) =
      (show Matrix (succTensor D₁ D₂).letter.bim.ι (Unit × Unit) ℂ from
        (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) *
          Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (_ : Unit × Unit) =>
            ∑ y, ∑ x, star (D₁.c (y, x) (q.1, q.2.1)) * w y () * (D₂.W * openedCol D₂ u) (x, q.2.2) ()) :=
    tensorMap_seed_left D₁ D₂ hU w (openedCol D₂ u)
  exact h1.trans (congrArg (fun M => M.submatrix id (fun _ : Unit => ((), ()))) h2)

/-- **A state carried by a passage from the left of an opened carrier to its right.** -/
theorem state_carried (hU : MatrixPassNatural unitCarrierPassage D₁.c η)
    (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) (σ : Matrix (X × D₂.Y) Unit ℂ)
    (hσ : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * σ = σ) (hu : openedCol D₂ u = D₂.Wᴴ * σ)
    (G : Matrix (D₁.Y × D₂.Y) (D₂.Y × D₁.Y) ℂ)
    (hN : MatrixPassNatural unitCarrierPassage (successiveCablePassage D₁.c G) σ)
    (Rg : (succTensor D₂ D₁).letter ⟶ (succTensor D₁ D₂).letter)
    (hRg : mat Rg = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ G) :
    (λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom ≫ Rg =
      (ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom := by
  have hWu : D₂.W * openedCol D₂ u = σ := by
    rw [hu, ← Matrix.mul_assoc, W_proj, hσ]
  have hassoc : (λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom ≫ Rg =
      ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom) ≫ Rg := by
    simp only [Category.assoc]
  rw [hassoc]
  apply hom_ext_seed D₁
  intro y
  change (show Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × D₁.Y) ℂ from
      mat (((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom) ≫ Rg)) * D₁.seedCol (D₁.coordCol y) =
    (show Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × D₁.Y) ℂ from
      mat ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom)) * D₁.seedCol (D₁.coordCol y)
  have hc : (show Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × D₁.Y) ℂ from
      mat (((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom) ≫ Rg)) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ G) * (show Matrix (Fin r × (D₂.Y × D₁.Y)) (Fin r × D₁.Y) ℂ from
        mat ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom)) := by
    rw [← hRg]
    rfl
  rw [hc, Matrix.mul_assoc, leftUnitor_whisker_seed, rightUnitor_whisker_seed D₁ D₂ hU, hWu]
  ext ⟨j, t, h⟩ ⟨⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.submatrix_apply, id, coordCol, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right (Ne.symm hb))
    (by simp)]
  simp only [ite_true]
  have hcol : ∀ h', openedCol D₂ u (j, h') () = ∑ x, Vᴴ j x * σ (x, h') () := by
    intro h'
    rw [hu, W_adj, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hin : ∀ x, ∑ x₁, ∑ x₂, (if x₁ = y then star (D₁.c (x₁, x₂) (x, t)) * σ (x₂, h) () else 0) =
      ∑ h', G (t, h) (h', y) * σ (x, h') () := by
    intro x
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb) (by simp)]
    simp only [ite_true]
    exact (successive_pass_flip D₁.c D₁.cu G σ hN x t y h).symm
  simp only [hin, hcol, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- **A state carried by a unitary passage from the right of an opened carrier to its left.** -/
theorem state_carried_right (hU : MatrixPassNatural unitCarrierPassage D₁.c η)
    (u : 𝟙_ (BimCat (cornerRefFrobenius hV)) ⟶ D₂.letter) (σ : Matrix (X × D₂.Y) Unit ℂ)
    (hσ : ((V * Vᴴ) ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * σ = σ) (hu : openedCol D₂ u = D₂.Wᴴ * σ)
    (G : Matrix (D₁.Y × D₂.Y) (D₂.Y × D₁.Y) ℂ) (hG : Gᴴ * G = 1)
    (hN : MatrixPassNatural unitCarrierPassage (successiveCablePassage D₁.c G) σ)
    (Rg : (succTensor D₁ D₂).letter ⟶ (succTensor D₂ D₁).letter)
    (hRg : mat Rg = (1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Gᴴ) :
    (ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom ≫ Rg =
      (λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom := by
  have hWu : D₂.W * openedCol D₂ u = σ := by
    rw [hu, ← Matrix.mul_assoc, W_proj, hσ]
  have hassoc : (ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom ≫ Rg =
      ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom) ≫ Rg := by
    simp only [Category.assoc]
  rw [hassoc]
  apply hom_ext_seed D₁
  intro y
  change (show Matrix (Fin r × (D₂.Y × D₁.Y)) (Fin r × D₁.Y) ℂ from
      mat (((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom) ≫ Rg)) * D₁.seedCol (D₁.coordCol y) =
    (show Matrix (Fin r × (D₂.Y × D₁.Y)) (Fin r × D₁.Y) ℂ from
      mat ((λ_ D₁.letter).inv ≫ (u ▷ D₁.letter) ≫ (succTensorIso D₂ D₁).hom)) * D₁.seedCol (D₁.coordCol y)
  have hc : (show Matrix (Fin r × (D₂.Y × D₁.Y)) (Fin r × D₁.Y) ℂ from
      mat (((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom) ≫ Rg)) =
      ((1 : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ Gᴴ) * (show Matrix (Fin r × (D₁.Y × D₂.Y)) (Fin r × D₁.Y) ℂ from
        mat ((ρ_ D₁.letter).inv ≫ (D₁.letter ◁ u) ≫ (succTensorIso D₁ D₂).hom)) := by
    rw [← hRg]
    rfl
  rw [hc, Matrix.mul_assoc, rightUnitor_whisker_seed D₁ D₂ hU, leftUnitor_whisker_seed, hWu]
  have hcol : ∀ j h', openedCol D₂ u (j, h') () = ∑ x, Vᴴ j x * σ (x, h') () := by
    intro j h'
    rw [hu, W_adj, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hGG : ∀ h t h'' y', ∑ t', ∑ h', star (G (t', h') (h, t)) * G (t', h') (h'', y') =
      if (h, t) = (h'', y') then 1 else 0 := by
    intro h t h'' y'
    have e := congrFun (congrFun hG (h, t)) (h'', y')
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at e
    simpa only [conjTranspose_apply] using e
  ext ⟨j, h, t⟩ ⟨⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.submatrix_apply, id, coordCol, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, conjTranspose_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
    ite_eq_right (Ne.symm hb)) (by simp)]
  simp only [ite_true]
  have hin : ∀ x t' h', ∑ x₁, ∑ x₂, (if x₁ = y then star (D₁.c (x₁, x₂) (x, t')) * σ (x₂, h') () else 0) =
      ∑ h'', G (t', h') (h'', y) * σ (x, h'') () := by
    intro x t' h'
    rw [Finset.sum_eq_single y (fun b _ hb => Finset.sum_eq_zero fun _ _ => ite_eq_right hb) (by simp)]
    simp only [ite_true]
    exact (successive_pass_flip D₁.c D₁.cu G σ hN x t' y h').symm
  simp only [hin]
  rw [hcol]
  calc ∑ t', ∑ h', star (G (t', h') (h, t)) * ∑ x, star (V x j) * ∑ h'', G (t', h') (h'', y) * σ (x, h'') ()
      = ∑ t', ∑ h', ∑ x, ∑ h'', star (V x j) * (star (G (t', h') (h, t)) * G (t', h') (h'', y)) * σ (x, h'') () := by
        refine Finset.sum_congr rfl fun t' _ => Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun h'' _ => ?_
        ring
    _ = ∑ x, ∑ h'', ∑ t', ∑ h', star (V x j) * (star (G (t', h') (h, t)) * G (t', h') (h'', y)) * σ (x, h'') () :=
        sum_rotate_four _
    _ = ∑ x, ∑ h'', star (V x j) * (if (h, t) = (h'', y) then 1 else 0) * σ (x, h'') () := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h'' _ => ?_
        rw [← hGG h t h'' y, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = if t = y then ∑ x, Vᴴ j x * σ (x, h) () else 0 := by
        by_cases hty : t = y
        · subst hty
          simp only [ite_true]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single h]
          · simp [conjTranspose_apply]
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · simp [hty]

end OpenedCarrierData

end Opened

end SymPlGH.Paper.Section15
