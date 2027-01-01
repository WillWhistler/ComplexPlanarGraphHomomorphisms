module

public import SymPlGH.Evaluation.Odd.Fine.OpenedCoherence
public import SymPlGH.Evaluation.Frames.CarrierRightUnit

/-!
# The opened tensor comparison is unital Lemma 13.19, Lemmas 13.19 and 13.25

Lemma 13.19 (the bimodule opening; `F` is a strong monoidal dagger functor that keeps the separability
idempotent of `A_L`; the unit object passes every code by the literal exchange),
Section 44 (the regular bimodule is the unit of the balanced product).

At a passing component, with `U : 𝟙 ≅ F(ℂ)` the opened seed of the unit carrier
(`unitCarrierIso`) and `Φ` the opened tensor comparison:

* `leftUnitor_of_columns`, `rightUnitor_of_columns`: a map out of a balanced product with a unit
  object on one side is the unitor as soon as it sends `ε ⊗ n` (resp. `n ⊗ ε`) to `n`, for the
  vector `ε` of the seed;
* `jMat_mul_lit`, `jMat_mul_unitRight`: the record's multiplication map with a literal unit
  vector on the left, resp. the point `p η` of the component on the right;
* `carrierTensorIso_leftUnit`, `carrierTensorIso_rightUnit`:
  `(U ▷ F(Q)) ≫ Φ_(ℂ,Q) ≫ F(l) = λ` and `(F(Q) ◁ U) ≫ Φ_(Q,ℂ) ≫ F(r) = ρ` for the unitors `l`, `r`
  of the carriers; `carrierTensorIso_leftUnit'`, `carrierTensorIso_rightUnit'` are the same with
  the inverse unitors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains OrderedCoordinateMatrix
open scoped Kronecker

section Bim

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

open BimCat

/-- **Coherence with the left unitor**, with a map after the balanced product. -/
theorem leftUnitor_homOfBalanced' {X N Z : BimCat F} (φ : unitObj F ⟶ X)
    (T : Matrix Z.bim.ι (X.bim.ι × N.bim.ι) ℂ) (hb hl hr) (c : Z ⟶ N)
    (H : mat c * T * (mat φ ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = actL N) :
    (φ ▷ N) ≫ homOfBalanced X N Z T hb hl hr ≫ c = (λ_ N).hom := by
  apply BimHom.ext
  rw [show BimHom.mat ((φ ▷ N) ≫ homOfBalanced X N Z T hb hl hr ≫ c) =
      mat c * mat (homOfBalanced X N Z T hb hl hr) * mat (φ ▷ N) from rfl, mat_whiskerRight',
    mat_homOfBalanced]
  change _ = actL N * (bc (unitObj F) N).E
  unfold tmat
  have hT : T * X.bim.balancing N.bim F.toSeparability = T :=
    X.bim.mul_balancing_of_balanced N.bim _ T hb
  rw [← H]
  exact absorb_balancing (mat c) T (bc X N).E (mat φ ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))
    (bc (unitObj F) N).E _ hT (bc X N).range

/-- Composing a left-linear matrix with a bimodule map keeps it left-linear. -/
theorem comp_left_linear {X N Z : BimCat F} (T : Matrix Z.bim.ι (X.bim.ι × N.bim.ι) ℂ)
    (hl : ∀ a, T * (X.bim.left a ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = Z.bim.left a * T)
    (c : Z ⟶ N) (a : K) :
    mat c * T * (X.bim.left a ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = N.bim.left a * (mat c * T) := by
  rw [Matrix.mul_assoc, hl, ← Matrix.mul_assoc, c.left_comm, Matrix.mul_assoc]

/-- Composing a balanced matrix with a bimodule map keeps it balanced. -/
theorem comp_balanced {N X Z : BimCat F} (T : Matrix Z.bim.ι (N.bim.ι × X.bim.ι) ℂ)
    (hb : ∀ a, T * (N.bim.right (op a) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) =
      T * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ X.bim.left a))
    (c : Z ⟶ N) (a : K) :
    mat c * T * (N.bim.right (op a) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) =
      mat c * T * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ X.bim.left a) := by
  rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc]

/-- **The unit columns of a left-linear map**: if `G` commutes with the left actions and sends
`ε ⊗ n` to `n`, it sends the unit columns `b_l ε ⊗ n` to `b_l n`. -/
theorem mul_unitColumns_left {X N : BimCat F} (G : Matrix N.bim.ι (X.bim.ι × N.bim.ι) ℂ)
    (hlin : ∀ a, G * (X.bim.left a ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = N.bim.left a * G)
    (ε : Matrix X.bim.ι Unit ℂ)
    (hε : G * (ε ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) =
      Matrix.of fun n (p : Unit × N.bim.ι) => if p.2 = n then 1 else 0) :
    G * (unitColumns F X.bim ε ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) = actL N := by
  ext n ⟨l, n'⟩
  have e := congrArg (fun M => M n ((), n'))
    (show G * (X.bim.left (F.b l) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) *
        (ε ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ)) =
      N.bim.left (F.b l) * (G * (ε ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))) by
      rw [hlin, Matrix.mul_assoc])
  simp only [hε] at e
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul] at e
  have lhs : (G * (unitColumns F X.bim ε ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))) n (l, n') =
      (G * ((X.bim.left (F.b l) * ε) ⊗ₖ (1 : Matrix N.bim.ι N.bim.ι ℂ))) n ((), n') := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitColumns, of_apply]
  rw [lhs, e]
  simp [Matrix.mul_apply, actL]

/-- **The unit columns of a balanced map**: if `G` is balanced and sends `n ⊗ ε` to `n`, it sends
`n ⊗ b_l ε` to `n b_l`. -/
theorem mul_unitColumns_right {N X : BimCat F} (G : Matrix N.bim.ι (N.bim.ι × X.bim.ι) ℂ)
    (hbal : ∀ a, G * (N.bim.right (op a) ⊗ₖ (1 : Matrix X.bim.ι X.bim.ι ℂ)) =
      G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ X.bim.left a))
    (ε : Matrix X.bim.ι Unit ℂ)
    (hε : G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ ε) =
      Matrix.of fun n (p : N.bim.ι × Unit) => if p.1 = n then 1 else 0) :
    G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ unitColumns F X.bim ε) = actR N := by
  ext n ⟨n', l⟩
  have e := congrArg (fun M => M n (n', ()))
    (show G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ X.bim.left (F.b l)) *
        ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ ε) =
      G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ ε) *
        (N.bim.right (op (F.b l)) ⊗ₖ (1 : Matrix Unit Unit ℂ)) by
      rw [← hbal, Matrix.mul_assoc, Matrix.mul_assoc, ← mul_kronecker_mul, ← mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul])
  simp only [hε] at e
  rw [Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul] at e
  have lhs : (G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ unitColumns F X.bim ε)) n (n', l) =
      (G * ((1 : Matrix N.bim.ι N.bim.ι ℂ) ⊗ₖ (X.bim.left (F.b l) * ε))) n (n', ()) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, unitColumns, of_apply]
  rw [lhs, e]
  simp [Matrix.mul_apply, actR, Fintype.sum_prod_type, kroneckerMap_apply]

end Bim

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1}
  {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V}
  {hp : V * Vᴴ ∈ regularAlg m laws}

section Linear

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The transported right multiplication is linear in the multiplier. -/
theorem passRightAct_eq_sum_single (A : Record.RegAlgebra Λ ℂ) (P : Record.RefPassage Λ Y ℂ)
    (z : Λ → ℂ) :
    Record.passRightAct A P z = ∑ t, z t • Record.passRightAct A P (Pi.single t 1) := by
  have hR : Record.rightMulR A z = ∑ t, z t • Record.rightMulR A (Pi.single t 1) := by
    ext i a
    simp only [Record.rightMulR, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  unfold Record.passRightAct
  rw [hR, bim_kron_sum, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [kronecker_smul, Matrix.mul_smul, Matrix.smul_mul]

end Linear

namespace OpenedCarrierData

/-- The right multiplication by a coordinate vector, read on the point of an element `T`. -/
theorem rightMulR_single_point {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) (i t : X) :
    (Record.rightMulR (refRegAlgebra laws) (Pi.single t 1) * (T * η)) i () = T i t := by
  have h := congrFun (congrFun (leftMulR_eq_of_mem (laws := laws) hT) i) t
  rw [← h, Matrix.mul_apply]
  simp only [Record.rightMulR, Record.leftMulR, of_apply, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The transported right multiplication on a vector passed literally**:
`c⁻¹ (1 ⊗ R_z) c (k ⊗ w) = (R_z k) ⊗ w`. -/
theorem passRightAct_lit (D : OpenedCarrierData laws std hV hp) {w : Matrix D.Y Unit ℂ}
    (hw : D.PassesLiterally w) (z : X → ℂ) (k : Matrix X Unit ℂ) :
    Record.passRightAct (refRegAlgebra laws) D.recPass z * (k ⊗ₖ w) =
      (Record.rightMulR (refRegAlgebra laws) z * k) ⊗ₖ w := by
  unfold Record.passRightAct
  change D.cᴴ * ((1 : Matrix D.Y D.Y ℂ) ⊗ₖ Record.rightMulR (refRegAlgebra laws) z) * D.c *
    (k ⊗ₖ w) = _
  rw [Matrix.mul_assoc, hw, Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    ← hw (Record.rightMulR (refRegAlgebra laws) z * k), ← Matrix.mul_assoc, D.cu, Matrix.one_mul]

/-- **The multiplication map with a literal unit vector on the left**: on `(T η ⊗ w) ⊗ M` it is
`w ⊗ (T ⊗ 1) M`. -/
theorem jMat_mul_lit (D₁ D₂ : OpenedCarrierData laws std hV hp) {w : Matrix D₁.Y Unit ℂ}
    (hw : D₁.PassesLiterally w) {T : Matrix X X ℂ} (hT : T ∈ regularAlg m laws) {n : Type}
    [Fintype n] (M : Matrix (X × D₂.Y) n ℂ) :
    jMat D₁ D₂ * (((T * η) ⊗ₖ w) ⊗ₖ M) =
      Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (c : (Unit × Unit) × n) =>
        w q.2.1 () * ((T ⊗ₖ (1 : Matrix D₂.Y D₂.Y ℂ)) * M) (q.1, q.2.2) c.2 := by
  ext ⟨i, u, y⟩ ⟨⟨⟨⟩, ⟨⟩⟩, c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  have inner : ∀ pb : X × D₂.Y, ∑ pa : X × D₁.Y, jMat D₁ D₂ (i, (u, y)) (pa, pb) *
      (((T * η) ⊗ₖ w) ⊗ₖ M) (pa, pb) (((), ()), c) =
      (if y = pb.2 then 1 else 0) * M pb c * (T i pb.1 * w u ()) := by
    intro pb
    have h1 := congrFun (congrFun (passRightAct_lit D₁ hw (Pi.single pb.1 1) (T * η)) (i, u)) ((), ())
    rw [Matrix.mul_apply, kroneckerMap_apply, rightMulR_single_point hT] at h1
    rw [← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun pa _ => ?_
    simp only [jMat, Record.jt, of_apply, kroneckerMap_apply]
    ring
  simp only [inner]
  rw [of_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pb _ => ?_
  simp only [kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> ring

/-- **The multiplication map with the point of the component on the right**: on `M ⊗ (p η ⊗ w)`
it is `(p ⊗ 1) M ⊗ w`, by the passing of the component. -/
theorem jMat_mul_unitRight (D₁ D₂ : OpenedCarrierData laws std hV hp) (w : Matrix D₂.Y Unit ℂ)
    {n : Type} [Fintype n] (M : Matrix (X × D₁.Y) n ℂ) :
    jMat D₁ D₂ * (M ⊗ₖ ((V * Vᴴ * η) ⊗ₖ w)) =
      Matrix.of fun (q : X × (D₁.Y × D₂.Y)) (c : n × (Unit × Unit)) =>
        w q.2.2 () * (((V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ)) * M) (q.1, q.2.1) c.1 := by
  have hpass : Record.passRightAct (refRegAlgebra laws) D₁.recPass (fun g => (V * Vᴴ * η) g ()) =
      (V * Vᴴ) ⊗ₖ (1 : Matrix D₁.Y D₁.Y ℂ) := by
    rw [← openedRight_eq_passRight D₁.c D₁.cu D₁.cu']
    exact D₁.pass
  ext ⟨i, y, u⟩ ⟨c, ⟨⟨⟩, ⟨⟩⟩⟩
  rw [of_apply, ← hpass, passRightAct_eq_sum_single, Matrix.sum_mul, Matrix.sum_apply,
    Finset.mul_sum, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single u]
  · set s := (V * Vᴴ * η) t ()
    rw [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun pa _ => ?_
    simp only [jMat, Record.jt, of_apply, kroneckerMap_apply, ite_true]
    ring
  · intro u' _ hu
    refine Finset.sum_eq_zero fun pa _ => ?_
    simp [jMat, Record.jt, kroneckerMap_apply, Ne.symm hu]
  · simp

/-- Column reindexing commutes with left multiplication. -/
theorem mul_submatrix_col {a b c d : Type} [Fintype b] (A : Matrix a b ℂ) (B : Matrix b c ℂ)
    (e : d → c) : A * B.submatrix id e = (A * B).submatrix id e := by
  ext i j
  simp [Matrix.mul_apply]

/-- The opening isometry applied to the seed column is the seed of `V Vᴴ η`. -/
theorem W_seedCol (D : OpenedCarrierData laws std hV hp) (w : Matrix D.Y Unit ℂ) :
    D.W * D.seedCol w = ((V * Vᴴ * η) ⊗ₖ w).submatrix id (fun _ : Unit => ((), ())) := by
  rw [mul_seedCol, W, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc]

/-- **The comparison on the opened seed of a literal unit vector on the left** inserts the vector:
`Φ ((Vᴴ η ⊗ w) ⊗ n) = w ⊗ n`. -/
theorem tensorMap_seedCol_left (D₁ D₂ : OpenedCarrierData laws std hV hp)
    {w : Matrix D₁.Y Unit ℂ} (hw : D₁.PassesLiterally w) :
    tensorMap D₁ D₂ * (D₁.seedCol w ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      Matrix.of fun (q : Fin r × (D₁.Y × D₂.Y)) (c : Unit × (Fin r × D₂.Y)) =>
        w q.2.1 () * (if (q.1, q.2.2) = c.2 then 1 else 0) := by
  have e1 : (D₁.W ⊗ₖ D₂.W) * (D₁.seedCol w ⊗ₖ (1 : Matrix (Fin r × D₂.Y) (Fin r × D₂.Y) ℂ)) =
      ((((V * Vᴴ * η) ⊗ₖ w) ⊗ₖ D₂.W).submatrix id (fun c : Unit × (Fin r × D₂.Y) => (((), ()), c.2))) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, W_seedCol]
    ext p ⟨⟨⟩, c⟩
    rfl
  have e2 := jMat_mul_lit D₁ D₂ hw hp D₂.W
  rw [proj_W] at e2
  unfold tensorMap
  rw [Matrix.mul_assoc, e1, mul_submatrix_col, Matrix.mul_assoc, e2]
  ext ⟨j, u, y⟩ ⟨⟨⟩, ⟨j', y'⟩⟩
  have hiso := congrFun (congrFun hV.iso j) j'
  rw [Matrix.mul_apply] at hiso
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, of_apply, id, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, W, Prod.mk.injEq] at hiso ⊢
  have inner : ∀ x, ∑ x₁, ∑ x₂, (Vᴴ j x * if u = x₁ ∧ y = x₂ then 1 else 0) *
      (w x₁ () * (V x j' * if x₂ = y' then 1 else 0)) =
      w u () * (if y = y' then 1 else 0) * (Vᴴ j x * V x j') := by
    intro x
    rw [Finset.sum_eq_single u, Finset.sum_eq_single y]
    · simp only [and_self, ite_true, mul_one]
      split_ifs <;> ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Ne.symm hb]
    · simp
  simp only [inner]
  rw [← Finset.mul_sum, hiso]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2]

/-- **The comparison on the opened seed of a vector on the right** inserts the vector:
`Φ (n ⊗ (Vᴴ η ⊗ w)) = n ⊗ w`. -/
theorem tensorMap_seedCol_right (D₁ D₂ : OpenedCarrierData laws std hV hp)
    (w : Matrix D₂.Y Unit ℂ) :
    tensorMap D₁ D₂ * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.seedCol w) =
      Matrix.of fun (q : Fin r × (D₁.Y × D₂.Y)) (c : (Fin r × D₁.Y) × Unit) =>
        w q.2.2 () * (if (q.1, q.2.1) = c.1 then 1 else 0) := by
  have e1 : (D₁.W ⊗ₖ D₂.W) * ((1 : Matrix (Fin r × D₁.Y) (Fin r × D₁.Y) ℂ) ⊗ₖ D₂.seedCol w) =
      ((D₁.W ⊗ₖ ((V * Vᴴ * η) ⊗ₖ w)).submatrix id
        (fun c : (Fin r × D₁.Y) × Unit => (c.1, ((), ())))) := by
    rw [← mul_kronecker_mul, Matrix.mul_one, W_seedCol]
    ext p ⟨c, ⟨⟩⟩
    rfl
  have e2 := jMat_mul_unitRight D₁ D₂ w D₁.W
  rw [proj_W] at e2
  unfold tensorMap
  rw [Matrix.mul_assoc, e1, mul_submatrix_col, Matrix.mul_assoc, e2]
  ext ⟨j, y, u⟩ ⟨⟨j', y'⟩, ⟨⟩⟩
  have hiso := congrFun (congrFun hV.iso j) j'
  rw [Matrix.mul_apply] at hiso
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, of_apply, id, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, W, Prod.mk.injEq] at hiso ⊢
  have inner : ∀ x, ∑ x₁, ∑ x₂, (Vᴴ j x * if y = x₁ ∧ u = x₂ then 1 else 0) *
      (w x₂ () * (V x j' * if x₁ = y' then 1 else 0)) =
      w u () * (if y = y' then 1 else 0) * (Vᴴ j x * V x j') := by
    intro x
    rw [Finset.sum_eq_single y, Finset.sum_eq_single u]
    · simp only [and_self, ite_true, mul_one]
      split_ifs <;> ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
    · intro b _ hb
      refine Finset.sum_eq_zero fun c _ => ?_
      simp [Ne.symm hb]
    · simp
  simp only [inner]
  rw [← Finset.mul_sum, hiso]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2]

end OpenedCarrierData

section Unitors

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The left unitor matrix is an isometry. -/
theorem leftUnitorMat_conjTranspose_mul :
    (CodeFamily.Carrier.leftUnitorMat Y)ᴴ * CodeFamily.Carrier.leftUnitorMat Y = 1 := by
  ext ⟨⟨⟩, y⟩ ⟨⟨⟩, y'⟩
  simp [Matrix.mul_apply, CodeFamily.Carrier.leftUnitorMat, Matrix.one_apply, eq_comm]

/-- The right unitor matrix is an isometry. -/
theorem rightUnitorMat_conjTranspose_mul :
    (CodeFamily.Carrier.rightUnitorMat Y)ᴴ * CodeFamily.Carrier.rightUnitorMat Y = 1 := by
  ext ⟨y, ⟨⟩⟩ ⟨y', ⟨⟩⟩
  simp [Matrix.mul_apply, CodeFamily.Carrier.rightUnitorMat, Matrix.one_apply, eq_comm]

end Unitors

section Resolution

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r' : ℕ} {V' : Matrix (Fin k) (Fin r') ℂ}
  (hV' : CornerData R.refAlg V') (hp' : V' * V'ᴴ ∈ R.refAlg)
  {Y : Type} [Fintype Y] [DecidableEq Y] (Q : F.Carrier Y)
  (pU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (CodeFamily.Carrier.unitC F) sort R.ι) (V' * V'ᴴ))
  (pQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol (F.compPass Q sort R.ι) (V' * V'ᴴ))

/-- The opened seed vector `Vᴴ η ⊗ 1` of the unit carrier. -/
def unitSeedCol : Matrix (Fin r' × Unit) Unit ℂ :=
  ((V'ᴴ * R.unitCol) ⊗ₖ (1 : Matrix Unit Unit ℂ)).submatrix id (fun _ : Unit => ((), ()))

/-- The comparison into the opening of `ℂ ⊗ Q`, on product coordinates. -/
def tensorMapUL : Matrix (Fin r' × (Unit × Y)) ((Fin r' × Unit) × (Fin r' × Y)) ℂ :=
  OpenedCarrierData.tensorMap (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU)
    (carrierData R Q hV' hp' pQ)

/-- The comparison into the opening of `Q ⊗ ℂ`, on product coordinates. -/
def tensorMapUR : Matrix (Fin r' × (Y × Unit)) ((Fin r' × Y) × (Fin r' × Unit)) ℂ :=
  OpenedCarrierData.tensorMap (carrierData R Q hV' hp' pQ)
    (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU)

/-- The left unit tensor map, followed by the left unitor and applied to the unit seed column
    tensored with the identity, is the left unitor matrix of `Fin r' × Y`. -/
theorem tensorMapUL_seed :
    ((1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ CodeFamily.Carrier.leftUnitorMat Y) *
        tensorMapUL R hV' hp' Q pU pQ *
        (unitSeedCol R (V' := V') ⊗ₖ (1 : Matrix (Fin r' × Y) (Fin r' × Y) ℂ)) =
      CodeFamily.Carrier.leftUnitorMat (Fin r' × Y) := by
  have h : tensorMapUL R hV' hp' Q pU pQ *
      (unitSeedCol R (V' := V') ⊗ₖ (1 : Matrix (Fin r' × Y) (Fin r' × Y) ℂ)) =
      Matrix.of fun (q : Fin r' × (Unit × Y)) (c : Unit × (Fin r' × Y)) =>
        (1 : Matrix Unit Unit ℂ) q.2.1 () * (if (q.1, q.2.2) = c.2 then 1 else 0) :=
    OpenedCarrierData.tensorMap_seedCol_left _ _ (compPass_unitC_passesLiterally R hV' hp' pU)
  rw [Matrix.mul_assoc, h]
  ext ⟨j, y⟩ ⟨⟨⟩, ⟨j', y'⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.leftUnitorMat, eq_comm]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

/-- The right unit tensor map, followed by the right unitor and applied to the identity tensored
    with the unit seed column, is the right unitor matrix of `Fin r' × Y`. -/
theorem tensorMapUR_seed :
    ((1 : Matrix (Fin r') (Fin r') ℂ) ⊗ₖ CodeFamily.Carrier.rightUnitorMat Y) *
        tensorMapUR R hV' hp' Q pU pQ *
        ((1 : Matrix (Fin r' × Y) (Fin r' × Y) ℂ) ⊗ₖ unitSeedCol R (V' := V')) =
      CodeFamily.Carrier.rightUnitorMat (Fin r' × Y) := by
  have h : tensorMapUR R hV' hp' Q pU pQ *
      ((1 : Matrix (Fin r' × Y) (Fin r' × Y) ℂ) ⊗ₖ unitSeedCol R (V' := V')) =
      Matrix.of fun (q : Fin r' × (Y × Unit)) (c : (Fin r' × Y) × Unit) =>
        (1 : Matrix Unit Unit ℂ) q.2.2 () * (if (q.1, q.2.1) = c.1 then 1 else 0) :=
    OpenedCarrierData.tensorMap_seedCol_right (carrierData R Q hV' hp' pQ)
      (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU) (1 : Matrix Unit Unit ℂ)
  rw [Matrix.mul_assoc, h]
  ext ⟨j, y⟩ ⟨⟨j', y'⟩, ⟨⟩⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    CodeFamily.Carrier.rightUnitorMat, eq_comm]
  by_cases h1 : j = j' <;> by_cases h2 : y = y' <;> simp [h1, h2, ite_and]

/-- **(for Lemma 21.5) on a slot resolution: the tensor comparison is left unital**,
`(U ▷ F(Q)) ≫ Φ_(ℂ,Q) ≫ F(l) = λ` for the opened seed `U : 𝟙 ≅ F(ℂ)` and the left unitor `l` of
the carriers. -/
theorem carrierTensorIso_leftUnit
    (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V' * V'ᴴ)) :
    ((unitCarrierIso R hV' hp' pU).hom ▷ (carrierData R Q hV' hp' pQ).letter) ≫
        (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV' hp' pU pQ pUQ).hom ≫
        carrierHom R hV' hp' (CodeFamily.Carrier.hom_unitor Q) pUQ pQ =
      (λ_ (carrierData R Q hV' hp' pQ).letter).hom := by
  refine leftUnitor_homOfBalanced' _
    (OpenedCarrierData.tensorMapB (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU)
      (carrierData R Q hV' hp' pQ) _ (CodeFamily.compPass_tensor R _ Q) (R.compPass_mul' _) pUQ)
    (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hr _ _ _ _ _ _) _ ?_
  refine mul_unitColumns_left _
    (comp_left_linear _ (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _) _)
    ((carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU).seedVec (1 : Matrix Unit Unit ℂ)) ?_
  exact tensorMapUL_seed R hV' hp' Q pU pQ

/-- **(for Lemma 21.5) on a slot resolution: the tensor comparison is right unital**,
`(F(Q) ◁ U) ≫ Φ_(Q,ℂ) ≫ F(r) = ρ`. -/
theorem carrierTensorIso_rightUnit
    (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V' * V'ᴴ)) :
    ((carrierData R Q hV' hp' pQ).letter ◁ (unitCarrierIso R hV' hp' pU).hom) ≫
        (carrierTensorIso R Q (CodeFamily.Carrier.unitC F) hV' hp' pQ pU pQU).hom ≫
        carrierHom R hV' hp' (CodeFamily.Carrier.hom_rightUnitor Q) pQU pQ =
      (ρ_ (carrierData R Q hV' hp' pQ).letter).hom := by
  refine BimCat.rightUnitor_homOfBalanced _
    (OpenedCarrierData.tensorMapB (carrierData R Q hV' hp' pQ)
      (carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU) _ (CodeFamily.compPass_tensor R Q _)
      (R.compPass_mul' _) pQU)
    (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hl _ _ _ _ _ _)
    (OpenedCarrierData.tensorMap_hr _ _ _ _ _ _) _ ?_
  exact mul_unitColumns_right _
    (comp_balanced _ (OpenedCarrierData.tensorMap_hbal _ _ _ _ _ _) _)
    ((carrierData R (CodeFamily.Carrier.unitC F) hV' hp' pU).seedVec (1 : Matrix Unit Unit ℂ))
    (tensorMapUR_seed R hV' hp' Q pU pQ)

/-- The left unit square in the form `λ⁻¹ ≫ (U ▷ F(Q)) ≫ Φ_(ℂ,Q) = F(l⁻¹)`. -/
theorem carrierTensorIso_leftUnit'
    (pUQ : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass ((CodeFamily.Carrier.unitC F).tensor Q) sort R.ι) (V' * V'ᴴ)) :
    (λ_ (carrierData R Q hV' hp' pQ).letter).inv ≫
        ((unitCarrierIso R hV' hp' pU).hom ▷ (carrierData R Q hV' hp' pQ).letter) ≫
        (carrierTensorIso R (CodeFamily.Carrier.unitC F) Q hV' hp' pU pQ pUQ).hom =
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_unitor Q).adjoint pQ pUQ := by
  have e : carrierHom R hV' hp' (CodeFamily.Carrier.hom_unitor Q) pUQ pQ ≫
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_unitor Q).adjoint pQ pUQ = 𝟙 _ :=
    (OpenedCarrierData.openedHom_comp _ _).trans
      ((OpenedCarrierData.openedHom_eq_of_eq _ _ leftUnitorMat_conjTranspose_mul).trans
        (OpenedCarrierData.openedHom_id _))
  have h' := congrArg
    (fun t => (λ_ (carrierData R Q hV' hp' pQ).letter).inv ≫ t ≫
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_unitor Q).adjoint pQ pUQ)
    (carrierTensorIso_leftUnit R hV' hp' Q pU pQ pUQ)
  simp only [Category.assoc, e, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  exact h'

/-- The right unit square in the form `ρ⁻¹ ≫ (F(Q) ◁ U) ≫ Φ_(Q,ℂ) = F(r⁻¹)`. -/
theorem carrierTensorIso_rightUnit'
    (pQU : PassesCarrier (F.compMulOf sort R.ι) R.unitCol
      (F.compPass (Q.tensor (CodeFamily.Carrier.unitC F)) sort R.ι) (V' * V'ᴴ)) :
    (ρ_ (carrierData R Q hV' hp' pQ).letter).inv ≫
        ((carrierData R Q hV' hp' pQ).letter ◁ (unitCarrierIso R hV' hp' pU).hom) ≫
        (carrierTensorIso R Q (CodeFamily.Carrier.unitC F) hV' hp' pQ pU pQU).hom =
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_rightUnitor Q).adjoint pQ pQU := by
  have e : carrierHom R hV' hp' (CodeFamily.Carrier.hom_rightUnitor Q) pQU pQ ≫
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_rightUnitor Q).adjoint pQ pQU = 𝟙 _ :=
    (OpenedCarrierData.openedHom_comp _ _).trans
      ((OpenedCarrierData.openedHom_eq_of_eq _ _ rightUnitorMat_conjTranspose_mul).trans
        (OpenedCarrierData.openedHom_id _))
  have h' := congrArg
    (fun t => (ρ_ (carrierData R Q hV' hp' pQ).letter).inv ≫ t ≫
      carrierHom R hV' hp' (CodeFamily.Carrier.hom_rightUnitor Q).adjoint pQ pQU)
    (carrierTensorIso_rightUnit R hV' hp' Q pU pQ pQU)
  simp only [Category.assoc, e, Category.comp_id, Iso.inv_hom_id_assoc] at h'
  exact h'

end Resolution

end SymPlGH.Evaluation.Odd.Fine
