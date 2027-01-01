module

public import SymPlGH.Evaluation.Odd.Chains.BalancedCoherence
public import SymPlGH.Evaluation.Odd.Chains.BalancedTrace
public import SymPlGH.Evaluation.Odd.Fine.BalFrobenius
public import SymPlGH.Core.FrobeniusRegularLeftAction

/-!
# An action on a bimodule read in flat coordinates Lemma 15.16, Lemma 15.17, Section 44

Lemma 15.16 (`C := S Sᵛ` acting on `S`), Lemma 15.17, Section 44.

For bimodules `A`, `S` over the reference and a map `act : A ⊗ S → S`, the flat action `leftFlatAct act = mat act Eᴴ`
reads `act` on the Kronecker coordinates of `A` and `S` (`E` the isometric coordinates of the balanced product); it
absorbs the balancing projection (`leftFlatAct_balancing`). A vector `x` of `A` acts on `S` by
`actVec act x = leftFlatAct act (x ⊗ 1)`. The computations run in the balanced word category of the two letters `A`,
`S` (`twoLetters`), whose flat reading sends the associator to the permutation of the coordinates and the left unitor
to the left action. Then:

* `leftFlatAct_unit`, `actVec_unit`: when the unit `u` acts as the identity (`(λ_ S).hom = (u ▷ S) ≫ act`), the image
  `u(1)` of the unit of the reference acts as `1`;
* `leftFlatAct_assoc`, `actVec_mul`: when `act` is associative for a product `μ`, the flat action is associative for
  the flat product `mat μ Eᴴ`, so `x ↦ actVec act x` is multiplicative for the flat product;
* `flatMul_chart`: a map `g` carrying a product `μ'` to `μ` carries the flat products,
  `g · flatMul μ' = flatMul μ (g ⊗ g)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix MulOpposite SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Chains
  SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.OrderedCoordinateMatrix SymPlGH.Decision.Spaces.Pair
  SymPlGH.Decision.Spaces.Pair.BalObj SymPlGH.Decision.Spaces
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

section Vec

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **A vector of the first factor placed before the identity of the second**: `(x ⊗ 1)` read as a map
`ℂ^Y → ℂ^(X × Y)`. -/
def vecLeft (x : Matrix X Unit ℂ) : Matrix (X × Y) Y ℂ :=
  Matrix.of fun p s => x p.1 () * if p.2 = s then 1 else 0

/-- The entry of the left placement of `x` at `(p, s)` is `x p.1` when `p.2 = s`, and `0`
    otherwise. -/
theorem vecLeft_apply (x : Matrix X Unit ℂ) (p : X × Y) (s : Y) :
    (vecLeft x : Matrix (X × Y) Y ℂ) p s = x p.1 () * if p.2 = s then 1 else 0 := rfl

/-- `B ⊗ₖ 1` applied to the left placement of `x` is the left placement of `B * x`. -/
theorem kron_one_mul_vecLeft {X' : Type} [Fintype X'] [DecidableEq X'] (B : Matrix X' X ℂ)
    (x : Matrix X Unit ℂ) :
    (B ⊗ₖ (1 : Matrix Y Y ℂ)) * (vecLeft x : Matrix (X × Y) Y ℂ) = (vecLeft (B * x) : Matrix (X' × Y) Y ℂ) := by
  ext ⟨a, s⟩ t
  change ∑ q : X × Y, (B ⊗ₖ (1 : Matrix Y Y ℂ)) (a, s) q * (vecLeft x : Matrix (X × Y) Y ℂ) q t =
    (vecLeft (B * x) : Matrix (X' × Y) Y ℂ) (a, s) t
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, vecLeft_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  split_ifs <;> simp_all [Finset.sum_ite_eq']

/-- The left placement of `x` followed by `B` is `1 ⊗ₖ B` applied to the left placement. -/
theorem vecLeft_mul {Z : Type} [Fintype Z] [DecidableEq Z] (x : Matrix X Unit ℂ) (B : Matrix Y Z ℂ) :
    (vecLeft x : Matrix (X × Y) Y ℂ) * B = ((1 : Matrix X X ℂ) ⊗ₖ B) * vecLeft x := by
  ext ⟨a, s⟩ t
  change ∑ j, (vecLeft x : Matrix (X × Y) Y ℂ) (a, s) j * B j t =
    ∑ q : X × Z, ((1 : Matrix X X ℂ) ⊗ₖ B) (a, s) q * (vecLeft x : Matrix (X × Z) Z ℂ) q t
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, vecLeft_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  ring
/-- `(A ⊗ B) (v ⊗ 1) = (A v ⊗ 1) B`. -/
theorem kron_mul_vecLeft {P P' : Type} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (A : Matrix P' P ℂ) (B : Matrix Y Y ℂ) (v : Matrix P Unit ℂ) :
    (A ⊗ₖ B) * (vecLeft v : Matrix (P × Y) Y ℂ) = vecLeft (A * v) * B := by
  ext ⟨p, s⟩ t
  change ∑ q : P × Y, (A ⊗ₖ B) (p, s) q * (vecLeft v : Matrix (P × Y) Y ℂ) q t =
    ∑ j, (vecLeft (A * v) : Matrix (P' × Y) Y ℂ) (p, s) j * B j t
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, vecLeft_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- `a ⊗ b`, read as `insertLeftUnit a * b`, has entries `a_p b_q`. -/
theorem insertLeftUnit_mul_kron (a b : Matrix X Unit ℂ) :
    insertLeftUnit a * b = Matrix.of fun (p : X × X) (_ : Unit) => a p.1 () * b p.2 () := by
  ext ⟨x, y⟩ u
  simp only [insertLeftUnit, Matrix.mul_apply, submatrix_apply, kroneckerMap_apply, Matrix.one_apply, of_apply, id]
  rw [Finset.sum_eq_single y (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
  simp

/-- `(G ⊗ G)(a ⊗ b) = G a ⊗ G b`, with `a ⊗ b` read as `insertLeftUnit a * b`. -/
theorem kron_mul_insertLeftUnit (G : Matrix Y X ℂ) (a b : Matrix X Unit ℂ) :
    (G ⊗ₖ G) * (insertLeftUnit a * b) = insertLeftUnit (G * a) * (G * b) := by
  rw [insertLeftUnit_mul_kron, insertLeftUnit_mul_kron]
  ext ⟨p, q⟩ u
  simp only [Matrix.mul_apply, kroneckerMap_apply, of_apply, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


end Vec

section Act

variable (F) in
/-- The coordinates `τ(b_i)` of `1 ∈ K` in the regular bimodule. -/
def refCol : Matrix (Fin F.k) Unit ℂ := Matrix.of fun i _ => F.τ (F.b i)

variable {A S : BimCat F}
/-- **The flat action** `mat act Eᴴ` of `act : A ⊗ S → S` on the Kronecker coordinates of `A` and `S`. -/
def leftFlatAct (act : A ⊗ S ⟶ S) : Matrix S.bim.ι (A.bim.ι × S.bim.ι) ℂ :=
  (show Matrix S.bim.ι (Fin (bc A S).d) ℂ from mat act) * (bc A S).Eᴴ

/-- **The action of a vector of `A` on `S`**: `x ↦ leftFlatAct act (x ⊗ 1)`. -/
def actVec (act : A ⊗ S ⟶ S) (x : Matrix A.bim.ι Unit ℂ) : Matrix S.bim.ι S.bim.ι ℂ :=
  leftFlatAct act * (vecLeft x : Matrix (A.bim.ι × S.bim.ι) S.bim.ι ℂ)


/-- **The flat product** `mat μ Eᴴ` of a product on `A`. -/
def flatMul (μ : A ⊗ A ⟶ A) : Matrix A.bim.ι (A.bim.ι × A.bim.ι) ℂ :=
  (show Matrix A.bim.ι (Fin (bc A A).d) ℂ from mat μ) * (bc A A).Eᴴ

/-! ### The two letters `A`, `S` of the balanced word category -/

/-- The letters `A` (`false`) and `S` (`true`). -/
@[reducible] def twoLetters (A S : BimCat F) : Bool → BimCat F
  | false => A
  | true => S

/-- The letter `A`. -/
abbrev wA (A S : BimCat F) : BalObj (twoLetters A S) := ⟨.letter false⟩

/-- The letter `S`. -/
abbrev wS (A S : BimCat F) : BalObj (twoLetters A S) := ⟨.letter true⟩

/-- The flat matrix of an action of `A` on `S` is the flat left action. -/
theorem bflat_wAS (f : wA A S ⊗ wS A S ⟶ wS A S) : bflat f = leftFlatAct (A := A) (S := S) f := by
  change (1 : Matrix S.bim.ι S.bim.ι ℂ) * (show Matrix S.bim.ι (Fin (bc A S).d) ℂ from mat f) *
    (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (1 : Matrix S.bim.ι S.bim.ι ℂ)) * (bc A S).E)ᴴ = _
  rw [one_kronecker_one, Matrix.one_mul, Matrix.one_mul]
  rfl

/-- The flat matrix of a multiplication of `A` is the flat multiplication. -/
theorem bflat_wAA (f : wA A S ⊗ wA A S ⟶ wA A S) : bflat f = flatMul (A := A) f := by
  change (1 : Matrix A.bim.ι A.bim.ι ℂ) * (show Matrix A.bim.ι (Fin (bc A A).d) ℂ from mat f) *
    (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (1 : Matrix A.bim.ι A.bim.ι ℂ)) * (bc A A).E)ᴴ = _
  rw [one_kronecker_one, Matrix.one_mul, Matrix.one_mul]
  rfl

/-- The flat matrix of a state of `A` is its bimodule matrix. -/
theorem bflat_wEA (f : 𝟙_ (BalObj (twoLetters A S)) ⟶ wA A S) :
    bflat f = (show Matrix A.bim.ι (Fin F.k) ℂ from BimHom.mat f) := by
  change (1 : Matrix A.bim.ι A.bim.ι ℂ) * (show Matrix A.bim.ι (Fin F.k) ℂ from BimHom.mat f) *
    (1 : Matrix (Fin F.k) (Fin F.k) ℂ)ᴴ = _
  rw [Matrix.one_mul, conjTranspose_one, Matrix.mul_one]

/-- The balancing projection of the word `A ⊗ S` is the balancing projection of `A` with `S`. -/
theorem bP_wAS : bP (twoLetters A S) ((Word.letter false : Word Bool).tensor (Word.letter true)) =
    A.bim.balancing S.bim F.toSeparability := by
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The balancing projection of the word `1 ⊗ S` is the range projection `(actL S)ᴴ * actL S` of
    the left action map of `S`. -/
theorem bP_wES : bP (twoLetters A S) ((Word.empty : Word Bool).tensor (Word.letter true)) =
    (actL S)ᴴ * actL S := by
  rw [actL_adj_mul]
  simp only [bP, BimTree.P, BimTree.R, BimTree.L, Matrix.mul_one]
  rfl

/-- The left action map of the letter `S` is the left action map of `S`. -/
theorem bActL_wS : bActL (wS A S) = actL S := by
  change (1 : Matrix S.bim.ι S.bim.ι ℂ) * actL S *
    ((1 : Matrix (Fin F.k) (Fin F.k) ℂ) ⊗ₖ (1 : Matrix S.bim.ι S.bim.ι ℂ))ᴴ = _
  rw [one_kronecker_one, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

/-- The adjoint balanced embedding absorbs the balancing projection. -/
theorem adj_E_balancing (M N : BimCat F) :
    (bc M N).Eᴴ * M.bim.balancing N.bim F.toSeparability = (bc M N).Eᴴ := by
  rw [← (bc M N).range, ← Matrix.mul_assoc, (bc M N).iso, Matrix.one_mul]
/-- The flat action absorbs the balancing projection. -/
theorem leftFlatAct_balancing (act : A ⊗ S ⟶ S) :
    leftFlatAct act * A.bim.balancing S.bim F.toSeparability = leftFlatAct act := by
  rw [leftFlatAct, Matrix.mul_assoc, adj_E_balancing]

/-- `actL` applied to the coordinates of `1 ∈ K` is the identity. -/
theorem actL_vecLeft_refCol (M : BimCat F) :
    actL M * (vecLeft (refCol F) : Matrix (Fin F.k × M.bim.ι) M.bim.ι ℂ) = 1 := by
  have h : M.bim.left (∑ i, F.τ (F.b i) • F.b i) = 1 := by rw [sum_tau_smul_b, map_one]
  rw [map_sum] at h
  ext m s
  rw [← h, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single s (fun t _ ht => by simp [vecLeft_apply, ht]) (by simp)]
  simp [actL, vecLeft_apply, refCol, mul_comm]

/-- **The unit acts as the identity in flat coordinates**: if `(λ_ S).hom = (u ▷ S) ≫ act`, then
`leftFlatAct act (mat u ⊗ 1)` is the action map `actL`. -/
theorem leftFlatAct_unit (act : A ⊗ S ⟶ S) (u : 𝟙_ (BimCat F) ⟶ A) (hu : (λ_ S).hom = (u ▷ S) ≫ act) :
    leftFlatAct act * (mat u ⊗ₖ (1 : Matrix S.bim.ι S.bim.ι ℂ)) = actL S := by
  let u' : 𝟙_ (BalObj (twoLetters A S)) ⟶ wA A S := u
  let act' : wA A S ⊗ wS A S ⟶ wS A S := act
  have h := congrArg (bflat (A := twoLetters A S) (X := 𝟙_ (BalObj (twoLetters A S)) ⊗ wS A S) (Y := wS A S))
    (show (λ_ (wS A S)).hom = (u' ▷ wS A S) ≫ act' from hu)
  rw [bflat_comp, bflat_leftUnitor, ← MonoidalCategory.tensorHom_id, bflat_tensor, bflat_wEA, bflat_id,
    bP_letter, bP_wAS, ← Matrix.mul_assoc, bflat_wAS, leftFlatAct_balancing, bActL_wS, bP_wES,
    ← Matrix.mul_assoc, actL_mul_adj, Matrix.one_mul] at h
  exact h.symm

/-- **The image of the unit acts as `1`.** -/
theorem actVec_unit (act : A ⊗ S ⟶ S) (u : 𝟙_ (BimCat F) ⟶ A) (hu : (λ_ S).hom = (u ▷ S) ≫ act) :
    actVec act (mat u * refCol F) = 1 := by
  rw [actVec, ← kron_one_mul_vecLeft, ← Matrix.mul_assoc, leftFlatAct_unit act u hu, actL_vecLeft_refCol]

/-- **The flat action is associative** for the flat product when `act` is associative for `μ`. -/
theorem leftFlatAct_assoc (act : A ⊗ S ⟶ S) (μ : A ⊗ A ⟶ A)
    (hμ : (μ ▷ S) ≫ act = (α_ A A S).hom ≫ (A ◁ act) ≫ act) :
    leftFlatAct act * (flatMul μ ⊗ₖ (1 : Matrix S.bim.ι S.bim.ι ℂ)) =
      leftFlatAct act * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) *
        ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) := by
  let μ' : wA A S ⊗ wA A S ⟶ wA A S := μ
  let act' : wA A S ⊗ wS A S ⟶ wS A S := act
  have h := congrArg (bflat (A := twoLetters A S) (X := (wA A S ⊗ wA A S) ⊗ wS A S) (Y := wS A S))
    (show (μ' ▷ wS A S) ≫ act' = (α_ (wA A S) (wA A S) (wS A S)).hom ≫ (wA A S ◁ act') ≫ act' from hμ)
  have hL : bflat (μ' ▷ wS A S) =
      A.bim.balancing S.bim F.toSeparability * (flatMul μ ⊗ₖ (1 : Matrix S.bim.ι S.bim.ι ℂ)) := by
    rw [← MonoidalCategory.tensorHom_id, bflat_tensor, bflat_wAA, bflat_id, bP_letter, bP_wAS]
  have hR1 : bflat (wA A S ◁ act') =
      A.bim.balancing S.bim F.toSeparability * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) := by
    rw [← MonoidalCategory.id_tensorHom, bflat_tensor, bflat_wAS, bflat_id, bP_letter, bP_wAS]
  have hR2 : bflat (wA A S ◁ act') = ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) *
      bP (twoLetters A S) ((Word.letter false : Word Bool).tensor ((Word.letter false).tensor (Word.letter true))) := by
    rw [← MonoidalCategory.id_tensorHom, bflat_tensor', bflat_wAS, bflat_id, bP_letter]
    rfl
  have hS : ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) *
      BimTree.P (.node (.node (.leaf A) (.leaf A)) (.leaf S)) =
      BimTree.P (.node (.leaf A) (.node (.leaf A) (.leaf S))) * ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) :=
    (BimTree.Shift.assoc (.leaf A) (.leaf A) (.leaf S)).P_comm
  have e1 : leftFlatAct act * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) *
      bP (twoLetters A S) ((Word.letter false : Word Bool).tensor ((Word.letter false).tensor (Word.letter true))) =
      leftFlatAct act * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) := by
    rw [Matrix.mul_assoc, ← hR2, hR1, ← Matrix.mul_assoc, leftFlatAct_balancing]
  rw [bflat_comp, bflat_comp, bflat_comp, bflat_wAS, hL, ← Matrix.mul_assoc, leftFlatAct_balancing,
    bflat_associator, hR1, ← Matrix.mul_assoc (leftFlatAct act), leftFlatAct_balancing] at h
  rw [h]
  change leftFlatAct act * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) *
      (ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) *
        BimTree.P (.node (.node (.leaf A) (.leaf A)) (.leaf S))) = _
  rw [hS, ← Matrix.mul_assoc]
  change leftFlatAct act * ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ leftFlatAct act) *
      bP (twoLetters A S) ((Word.letter false : Word Bool).tensor ((Word.letter false).tensor (Word.letter true))) *
      ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) = _
  rw [e1]

/-- **The action is multiplicative for the flat product**: `actVec (L_x y) = actVec x · actVec y`. -/
theorem actVec_mul (act : A ⊗ S ⟶ S) (μ : A ⊗ A ⟶ A) (hμ : (μ ▷ S) ≫ act = (α_ A A S).hom ≫ (A ◁ act) ≫ act)
    (x y : Matrix A.bim.ι Unit ℂ) :
    actVec act (frobeniusLeftAction (flatMul μ) x * y) = actVec act x * actVec act y := by
  have hv : (vecLeft (insertLeftUnit x * y) : Matrix ((A.bim.ι × A.bim.ι) × S.bim.ι) S.bim.ι ℂ) =
      (ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι))ᴴ *
        (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ (vecLeft y : Matrix (A.bim.ι × S.bim.ι) S.bim.ι ℂ)) *
          (vecLeft x : Matrix (A.bim.ι × S.bim.ι) S.bim.ι ℂ)) := by
    rw [ofEquiv_adj, ofEquiv_mul, insertLeftUnit_mul_kron]
    ext ⟨⟨a, b⟩, s⟩ t
    simp only [submatrix_apply, Matrix.mul_apply, vecLeft_apply, kroneckerMap_apply, Matrix.one_apply, of_apply,
      Fintype.sum_prod_type, Equiv.symm_symm, Equiv.prodAssoc_apply, id]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
    rw [Finset.sum_eq_single t (fun c _ hc => by simp [hc]) (by simp)]
    simp only [ite_true, one_mul, mul_one]
    split_ifs <;> ring
  have hσ : ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι) * (ofEquiv (Equiv.prodAssoc A.bim.ι A.bim.ι S.bim.ι))ᴴ
      = 1 := by
    rw [ofEquiv_adj, ofEquiv_mul]
    ext ⟨a, b, c⟩ ⟨a', b', c'⟩
    simp [Matrix.one_apply, Prod.ext_iff, and_assoc]
  have hR : actVec act x * actVec act y =
      leftFlatAct act * (((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ
        (leftFlatAct act * (vecLeft y : Matrix (A.bim.ι × S.bim.ι) S.bim.ι ℂ))) *
        (vecLeft x : Matrix (A.bim.ι × S.bim.ι) S.bim.ι ℂ)) := by
    rw [actVec, actVec, Matrix.mul_assoc, vecLeft_mul x (leftFlatAct act * vecLeft y)]
    rfl
  rw [hR, actVec, frobeniusLeftAction, Matrix.mul_assoc, ← kron_one_mul_vecLeft, ← Matrix.mul_assoc,
    leftFlatAct_assoc act μ hμ, hv, Matrix.mul_assoc _ (ofEquiv _), ← Matrix.mul_assoc (ofEquiv _), hσ,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : Matrix A.bim.ι A.bim.ι ℂ) ⊗ₖ _),
    ← mul_kronecker_mul, Matrix.one_mul]


/-- **A map of products carries the flat products**: if `(g ⊗ g) ≫ μ = μ' ≫ g`, then
`mat g · flatMul μ' = flatMul μ (mat g ⊗ mat g)`. -/
theorem flatMul_chart {B : BimCat F} (g : B ⟶ A) (μ' : B ⊗ B ⟶ B) (μ : A ⊗ A ⟶ A) (h : (g ⊗ₘ g) ≫ μ = μ' ≫ g) :
    mat g * flatMul μ' = flatMul μ * (mat g ⊗ₖ mat g) := by
  have hc := RefBimodule.balancing_tensor_comm F.toSeparability g g
  set G : Matrix A.bim.ι B.bim.ι ℂ := mat g with hG
  set Mμ : Matrix A.bim.ι (Fin (bc A A).d) ℂ := mat μ with hMμ
  set Mμ' : Matrix B.bim.ι (Fin (bc B B).d) ℂ := mat μ' with hMμ'
  have hm : Mμ * ((bc A A).Eᴴ * (G ⊗ₖ G) * (bc B B).E) = G * Mμ' := congrArg BimHom.mat h
  change A.bim.balancing A.bim F.toSeparability * (G ⊗ₖ G) = (G ⊗ₖ G) * B.bim.balancing B.bim _ at hc
  change G * (Mμ' * (bc B B).Eᴴ) = Mμ * (bc A A).Eᴴ * (G ⊗ₖ G)
  calc G * (Mμ' * (bc B B).Eᴴ) = (Mμ * ((bc A A).Eᴴ * (G ⊗ₖ G) * (bc B B).E)) * (bc B B).Eᴴ := by
        rw [hm, Matrix.mul_assoc]
    _ = Mμ * ((bc A A).Eᴴ * ((G ⊗ₖ G) * B.bim.balancing B.bim F.toSeparability)) := by
        rw [← (bc B B).range]; simp only [Matrix.mul_assoc]
    _ = Mμ * (bc A A).Eᴴ * (G ⊗ₖ G) := by
        rw [← hc, ← Matrix.mul_assoc (bc A A).Eᴴ, adj_E_balancing, Matrix.mul_assoc]

end Act

end SymPlGH.Evaluation.Odd.Fine
