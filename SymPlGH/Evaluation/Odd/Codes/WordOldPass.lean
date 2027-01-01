module

public import SymPlGH.Evaluation.Odd.Codes.WordCentralOld
public import SymPlGH.Evaluation.Odd.Codes.WordCentralSlot

/-!
# A vector natural for the passages of the letters of a word crosses the left multiplications
(Theorem 13.16 and Lemma 13.19)

Theorem 13.16 (the coordinate rule: the products read as COPY and the crossings as literal exchanges),
Lemma 13.19 (the right action through the cable of a carrier; `I ⊗ f` a bimodule map exactly when
`c_V (I ⊗ f) = (f ⊗ I) c_Y`).

For a word `w` of codes on their whole spaces, a carrier `W` and a code `z`:

* `leftAction_point_eq_swap`: the left multiplication by a point crosses the vector by the cable of the word over
  itself before the product (the product is braided commutative, `wordM_mul_codeWordCable`);
* `cableAct_point_mulVec`: the right action of a point through the cable of `W` in terms of the product and the
  inverse cable;
* `oldPass_of_hom`: a family of vectors `Φ_h` beside `W`, indexed by the points of `z`, natural for the passages of
  the letters of `w` through the word beside `W` and through `z`, satisfies
  `(L_{e_q} ⊗ 1) Φ_{h'} = Σ C((h₂,q₂),(q,h')) cableAct(e_{q₂}) Φ_{h₂}` for the cable `C` of `z` over `w`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open SymPlGH.OrderedCoordinateMatrix (ofEquiv ofEquiv_apply)
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The left multiplication by a point crosses the vector by the cable of the word over itself before the
product**, for codes on their whole spaces. -/
theorem leftAction_point_eq_swap (hc : ∀ s, (F.code s).P = 1) (w : List σ) (q : F.word w) (v : F.word w → ℂ)
    (t : F.word w) :
    (frobeniusLeftAction (F.wordM w) (wordVecCol (wordPoint q)) *ᵥ v) t =
      ∑ pv, ∑ pw, mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) *
        ∑ r, (F.codeWordCarrier w).cable w (pv, pw) (q, r) * v r := by
  have hm : ∀ r : F.word w, mat (F.wordMul w) t ((wordAppend _ w w).symm (q, r)) =
      ∑ pv, ∑ pw, mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) *
        (F.codeWordCarrier w).cable w (pv, pw) (q, r) := by
    intro r
    have e1 := congrFun (congrFun (F.wordM_mul_codeWordCable hc w) t) (q, r)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e1
    exact e1.symm
  rw [leftAction_col_mulVec]
  have hl : (rightMulM (F.wordM w) v *ᵥ fun r => wordVecCol (wordPoint q) r ()) t =
      ∑ r, mat (F.wordMul w) t ((wordAppend _ w w).symm (q, r)) * v r := by
    simp only [Matrix.mulVec, dotProduct, rightMulM, Matrix.of_apply, wordPairMul, Matrix.submatrix_apply, id,
      wordVecCol, wordPoint, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_mul]
    simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rw [hl]
  simp only [hm, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pv _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun pw _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Moving one sum inside three. -/
theorem sum_comm_in_three {M : Type} [AddCommMonoid M] {B C D E : Type} [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] (f : B → C → D → E → M) :
    ∑ b, ∑ c, ∑ d, ∑ e, f b c d e = ∑ c, ∑ d, ∑ e, ∑ b, f b c d e := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_comm

variable {F} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- The right action of a point through a cable, as the product after the inverse cable of the point. -/
def cablePointAct (W : F.Carrier Y) (w : List σ) (x : F.word w) : Matrix (F.word w × Y) (F.word w × Y) ℂ :=
  Matrix.of fun ty py => ∑ pw, mat (F.wordMul w) ty.1 ((wordAppend _ w w).symm (py.1, pw)) *
    star (W.cable w (py.2, x) (pw, ty.2))

/-- **The right action of a point through the cable of a carrier** is the product after the inverse cable of the
point (the cable passes the product, `cable_passMul`). -/
theorem cableAct_point (W : F.Carrier Y) (w : List σ) (x : F.word w) :
    cableAct W w (wordPoint x) = cablePointAct W w x := by
  have hU1 := (W.cable_unitary w).1
  have hU2 := (W.cable_unitary w).2
  have hδ : ∀ (y₂ : Y) (s : F.word w) (y' : Y), ∑ pw, ∑ y₁, W.cable w (y₂, s) (pw, y₁) *
      star (W.cable w (y', x) (pw, y₁)) = if y₂ = y' ∧ s = x then 1 else 0 := by
    intro y₂ s y'
    have e := congrFun (congrFun hU2 (y₂, s)) (y', x)
    rw [Matrix.mul_apply, Fintype.sum_prod_type] at e
    simp only [Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq] at e
    exact e
  have key : W.cable w * cablePointAct W w x =
      ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM w) (wordPoint x)) * W.cable w := by
    ext ⟨y₀, t₀⟩ ⟨pv, y'⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [cablePointAct, Matrix.of_apply, Finset.mul_sum]
    have hp : ∀ (pw : F.word w) (y₁ : Y), ∑ t, W.cable w (y₀, t₀) (t, y₁) *
        mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) = ∑ y₂, ∑ s, ∑ t', W.cable w (y₂, s) (pw, y₁) *
          W.cable w (y₀, t') (pv, y₂) * mat (F.wordMul w) t₀ ((wordAppend _ w w).symm (t', s)) :=
      fun pw y₁ => F.cable_passMul W w y₀ t₀ pv y₁ pw
    calc ∑ t, ∑ y₁, ∑ pw, W.cable w (y₀, t₀) (t, y₁) *
          (mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) * star (W.cable w (y', x) (pw, y₁)))
        = ∑ pw, ∑ y₁, (∑ t, W.cable w (y₀, t₀) (t, y₁) * mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw))) *
            star (W.cable w (y', x) (pw, y₁)) := by
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun y₁ _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun pw _ => Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => ?_
          ring
      _ = ∑ pw, ∑ y₁, ∑ y₂, ∑ s, ∑ t', W.cable w (y₀, t') (pv, y₂) *
            mat (F.wordMul w) t₀ ((wordAppend _ w w).symm (t', s)) *
              (W.cable w (y₂, s) (pw, y₁) * star (W.cable w (y', x) (pw, y₁))) := by
          refine Finset.sum_congr rfl fun pw _ => Finset.sum_congr rfl fun y₁ _ => ?_
          rw [hp pw y₁]
          simp only [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => ?_
          ring
      _ = ∑ y₂, ∑ s, ∑ t', W.cable w (y₀, t') (pv, y₂) * mat (F.wordMul w) t₀ ((wordAppend _ w w).symm (t', s)) *
            ∑ pw, ∑ y₁, W.cable w (y₂, s) (pw, y₁) * star (W.cable w (y', x) (pw, y₁)) := by
          refine (Finset.sum_congr rfl fun pw _ => sum_comm_in_three _).trans ?_
          refine (sum_comm_in_three _).trans ?_
          refine Finset.sum_congr rfl fun y₂ _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun pw _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ t', W.cable w (y₀, t') (pv, y') * mat (F.wordMul w) t₀ ((wordAppend _ w w).symm (t', x)) := by
          simp only [hδ]
          rw [Finset.sum_eq_single y' (fun y₂ _ hy => by simp [hy]) (by simp)]
          rw [Finset.sum_eq_single x (fun s _ hs => by simp [hs]) (by simp)]
          simp
      _ = _ := by
          rw [Finset.sum_eq_single y₀ (fun y _ hy => by simp [Matrix.one_apply, Ne.symm hy]) (by simp)]
          refine Finset.sum_congr rfl fun t' _ => ?_
          simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_true, one_mul, rightMulM, Matrix.of_apply,
            wordPairMul, Matrix.submatrix_apply, id, wordPoint, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ]
          ring
  unfold cableAct
  rw [Matrix.mul_assoc, ← key, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

omit [Fintype Y] [DecidableEq Y] in
/-- Moving one sum outside two. -/
theorem sum_pull_out_two {M : Type} [AddCommMonoid M] {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    (f : A → B → C → M) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c :=
  (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

variable (F) in
/-- **A family of vectors natural for the passages of the letters of a word crosses the left multiplications**
(Theorem 13.16 and Lemma 13.19): if `Φ` (on the points of a code `z`, beside a carrier `W`) carries the passage of
every letter `s` of
`w` through `z` to its passage through the word beside `W`, then the left multiplication by a point `e_q` on `Φ_{h'}`
is `Σ C((h₂,q₂),(q,h')) cableAct(e_{q₂}) Φ_{h₂}`, for the cable `C` of `z` over `w`, for codes on their whole spaces:
the product is braided commutative, so `e_q` crosses `Φ_{h'}` by the cable of the word over itself, which is that
through `z` after the inverse cable of `W`. -/
theorem oldPass_of_hom (hc : ∀ s, (F.code s).P = 1) {Q : Type} (W : F.Carrier Y) (w : List σ) (z : σ)
    (Φ : (F.code z).H → Matrix (F.word w × Y) Q ℂ)
    (hΦ : ∀ c : Q, ∀ s ∈ w, ∀ p₁ p, passageBlock (((F.codeWordCarrier w).tensor W).pass s) p₁ p *
        Matrix.of (fun r h => Φ h r c) =
          Matrix.of (fun r h => Φ h r c) * passageBlock ((F.codeLetterCarrier z).pass s) p₁ p)
    (q₁ : F.word w) (h' : (F.code z).H) :
    (frobeniusLeftAction (F.wordM w) (wordVecCol (wordPoint q₁)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Φ h' =
      ∑ h₂, ∑ q₂, F.letterCodeCable z w (h₂, q₂) (q₁, h') • (cableAct W w (wordPoint q₂) * Φ h₂) := by
  ext ⟨t, y₁⟩ c
  set Mc : Matrix (F.word w × Y) (F.code z).H ℂ := Matrix.of (fun r h => Φ h r c) with hMc
  have h1 := Carrier.cable_comm_of_mem (V := F.codeLetterCarrier z) (V' := (F.codeWordCarrier w).tensor W)
    (M := Mc) w (hΦ c)
  rw [cable_tensor_placements] at h1
  set Wp := ((1 : Matrix (F.word w) (F.word w) ℂ) ⊗ₖ W.cable w).submatrix
    (Equiv.prodAssoc (F.word w) Y (F.word w)) id with hWp
  have hWu : Wpᴴ * Wp = 1 := by
    rw [hWp, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul, (W.cable_unitary w).1,
      Matrix.one_kronecker_one, Matrix.submatrix_id_id]
  have h2 := congrArg (fun M => Wpᴴ * M) h1
  simp only [← Matrix.mul_assoc, hWu, Matrix.one_mul] at h2
  have e2 : ∀ pv pw : F.word w, ∑ r, (F.codeWordCarrier w).cable w (pv, pw) (q₁, r) * Φ h' (r, y₁) c =
      ∑ h₂, ∑ q'', ∑ y', star (W.cable w (y', q'') (pw, y₁)) * Φ h₂ (pv, y') c *
        F.letterCodeCable z w (h₂, q'') (q₁, h') := by
    intro pv pw
    have e := congrFun (congrFun h2 (pv, (pw, y₁))) (q₁, h')
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply, id, Matrix.conjTranspose_apply, hMc,
      hWp, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero] at e
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero] at e
    rw [e]
    refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun q'' _ => ?_
    simp [Finset.sum_mul, apply_ite star]
  set Zc := F.letterCodeCable z w
  have hL : ((frobeniusLeftAction (F.wordM w) (wordVecCol (wordPoint q₁)) ⊗ₖ (1 : Matrix Y Y ℂ)) * Φ h') (t, y₁) c =
      ∑ pv, ∑ pw, ∑ h₂, ∑ q₂, ∑ y', mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) *
        (star (W.cable w (y', q₂) (pw, y₁)) * Φ h₂ (pv, y') c * Zc (h₂, q₂) (q₁, h')) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [show (∑ r, frobeniusLeftAction (F.wordM w) (wordVecCol (wordPoint q₁)) t r * Φ h' (r, y₁) c) =
      (frobeniusLeftAction (F.wordM w) (wordVecCol (wordPoint q₁)) *ᵥ fun r => Φ h' (r, y₁) c) t from rfl,
      F.leftAction_point_eq_swap hc]
    simp only [e2, Finset.mul_sum]
  have hR : (∑ h₂, ∑ q₂, Zc (h₂, q₂) (q₁, h') • (cableAct W w (wordPoint q₂) * Φ h₂)) (t, y₁) c =
      ∑ h₂, ∑ q₂, ∑ pv, ∑ y', ∑ pw, mat (F.wordMul w) t ((wordAppend _ w w).symm (pv, pw)) *
        (star (W.cable w (y', q₂) (pw, y₁)) * Φ h₂ (pv, y') c * Zc (h₂, q₂) (q₁, h')) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, cableAct_point, Matrix.mul_apply, Fintype.sum_prod_type,
      cablePointAct, Matrix.of_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun pv _ =>
      Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun pw _ => ?_
    ring
  rw [hL, hR]
  symm
  refine (Finset.sum_congr rfl fun h₂ _ => Finset.sum_congr rfl fun q₂ _ => Finset.sum_congr rfl fun pv _ =>
    Finset.sum_comm).trans ?_
  refine (sum_pull_out_two _).trans ?_
  exact Finset.sum_congr rfl fun pv _ => sum_pull_out_two _

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
