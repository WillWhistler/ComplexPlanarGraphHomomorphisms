module

public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreSupp
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellCentre.Notation

/-!
# The copy of the centre of the cell is idempotent (Lemmas 15.17 and 13.19)

Lemma 15.17 (the lifted block unit `p̂_i = (γ_i ⊗ 1)(m^* η)`), Lemma 15.17
(the bundle of the centre is a special Frobenius algebra; in a product the coefficient of the second factor passes the
letters of the first by the passage), Lemma 13.19 (the coordinate COPY, the slot embeddings are multiplicative).

* `Fine.coproductUnit_sq`: for a special dagger Frobenius algebra the coproduct of the unit `v = m^* η` is idempotent in
  the product of the algebra with its opposite, `Σ v(h,h') v(h₂,h₂') m(k; h h₂) m(c; h₂' h') = v(k,c)` (the coordinate
  COPY `(Δ η)² = Δ η`), from the Casimir property `(L_x ⊗ 1) v = (1 ⊗ R_x) v` (`Fine.sdf_casimir_apply`);
* `RecordDatum.otensor_state_ocomp`: for a bimodule state `c` of a word `w`, `c ⊗ (g f) = (1_w ⊗ g) ((c ⊗ 1) f)` for a
  state `g` commuting with the left multiplications and a left-linear map `f` of the empty word (the second factor
  passes the word of the first, which is the bimodule property of `c`);
* `RecordDatum.copySum`, `RecordDatum.otensor_copySum`, `RecordDatum.copySum_idem`: a bimodule sum
  `root Σ v(h,h') F(h') R_{γ(h)}` of states after right multiplications is idempotent for a product carrying
  `(1 ⊗ F(x)) F(y)` to a combination of the states, when the elements multiply by a combination and the coefficients
  satisfy the corresponding identity;
* `vecProd_copyImage_mul`: the images of two points of a code at one slot multiply as the points;
* `centreImage_prod`, `centreCopy_idem`: **the copy of the centre is idempotent** (`CopyCutData.c_idem`) as soon as it
  is a bimodule map and the product of the host carries `(1 ⊗ F(col x)) F(col y)` to the realized bundle columns with
  the coefficients of the product of the centre divided by `root` (`hbundle`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open Matrix SymPlGH.CopyPartition

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}

/-- Moving the innermost of three sums outside. -/
theorem sum3_comm {ι κ M : Type} [Fintype ι] [Fintype κ] [AddCommMonoid M] (f : ι → ι → κ → M) :
    ∑ a, ∑ b, ∑ q, f a b q = ∑ q, ∑ a, ∑ b, f a b q := by
  have h1 : ∀ a, ∑ b, ∑ q, f a b q = ∑ q, ∑ b, f a b q := fun _ => Finset.sum_comm
  simp only [h1]
  exact Finset.sum_comm

section SepIdem

variable (laws : SpecialDaggerFrobeniusMatrix m η 1)
include laws

/-- The Frobenius law of a special dagger Frobenius algebra, entrywise. -/
theorem sdf_frob_apply (a b h q : X) :
    ∑ r, star (m r (a, b)) * m r (h, q) = ∑ y, m a (h, y) * star (m q (y, b)) := by
  have e := congrFun (congrFun laws.frobenius (a, b)) (h, q)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, multiplyFirstPair, Matrix.submatrix_apply, id,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply] at e
  simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', star_mul', apply_ite (star : ℂ → ℂ)] using e

/-- The Frobenius law, entrywise, in the other order. -/
theorem sdf_frob_apply' (a b h q : X) :
    ∑ y, star (m a (h, y)) * m q (y, b) = ∑ r, star (m r (h, q)) * m r (a, b) := by
  have e := congrArg star (sdf_frob_apply laws a b h q)
  simp only [star_sum, star_mul', star_star] at e
  rw [← e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The left unit law, entrywise. -/
theorem sdf_leftUnit_apply (a i : X) : ∑ x, m a (x, i) * η x () = if a = i then 1 else 0 := by
  have e := congrFun (congrFun laws.leftUnit a) i
  simp only [Matrix.mul_apply, insertLeftUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type] at e
  simpa [mul_ite, Finset.sum_ite_eq'] using e

/-- The right unit law, entrywise. -/
theorem sdf_rightUnit_apply (a i : X) : ∑ y, m a (i, y) * η y () = if a = i then 1 else 0 := by
  have e := congrFun (congrFun laws.rightUnit a) i
  simp only [Matrix.mul_apply, insertRightUnit, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type] at e
  simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e

/-- Associativity, entrywise. -/
theorem sdf_assoc_apply (a x y z : X) : ∑ p, m a (p, z) * m p (x, y) = ∑ q, m a (x, q) * m q (y, z) := by
  have e := congrFun (congrFun laws.assoc a) (x, (y, z))
  simp only [Matrix.mul_apply, multiplyFirstPair, Matrix.submatrix_apply, id, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Equiv.prodAssoc_symm_apply] at e
  simpa [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq'] using e

/-- The special law, entrywise. -/
theorem sdf_special_apply (p q : X) : ∑ x, ∑ y, m p (x, y) * star (m q (x, y)) = if p = q then 1 else 0 := by
  have e := congrFun (congrFun laws.special p) q
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply] using e

/-- **The Casimir property of the coproduct of the unit**: `(L_x ⊗ 1)(m^* η) = (1 ⊗ R_x)(m^* η)` at a point. -/
theorem sdf_casimir_apply (k h b : X) :
    ∑ h₂, m k (h, h₂) * (mᴴ * η) (h₂, b) () = ∑ j, (mᴴ * η) (k, j) () * m b (j, h) := by
  have hL : ∑ h₂, m k (h, h₂) * (mᴴ * η) (h₂, b) () = star (m h (k, b)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e : ∀ q, ∑ h₂, m k (h, h₂) * (star (m q (h₂, b)) * η q ()) =
        (∑ r, star (m r (k, b)) * m r (h, q)) * η q () := by
      intro q
      rw [sdf_frob_apply laws, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e2 : ∀ r, ∑ q, star (m r (k, b)) * m r (h, q) * η q () = star (m r (k, b)) * if r = h then 1 else 0 := by
      intro r
      rw [← sdf_rightUnit_apply laws, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (Finset.sum_congr rfl fun r _ => e2 r).trans (by simp)
  have hR : ∑ j, (mᴴ * η) (k, j) () * m b (j, h) = star (m h (k, b)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e : ∀ q, ∑ j, star (m q (k, j)) * η q () * m b (j, h) =
        (∑ r, star (m r (k, b)) * m r (q, h)) * η q () := by
      intro q
      rw [← sdf_frob_apply' laws, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    have e2 : ∀ r, ∑ q, star (m r (k, b)) * m r (q, h) * η q () = star (m r (k, b)) * if r = h then 1 else 0 := by
      intro r
      rw [← sdf_leftUnit_apply laws, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    exact (Finset.sum_congr rfl fun r _ => e2 r).trans (by simp)
  rw [hL, hR]

/-- **The coproduct of the unit is idempotent in the product of the algebra with its opposite** (the coordinate COPY,
`(Δ η)² = Δ η`): `Σ v(h,h') v(h₂,h₂') m(k; h h₂) m(c; h₂' h') = v(k,c)` for `v = m^* η`. -/
theorem coproductUnit_sq (k c : X) :
    ∑ h, ∑ h', ∑ h₂, ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
      (mᴴ * η) (k, c) () := by
  have hin : ∀ h h', ∑ h₂, ∑ h₂', (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
      ∑ j, (mᴴ * η) (k, j) () * ∑ q, m c (j, q) * m q (h, h') := by
    intro h h'
    rw [Finset.sum_comm]
    have e : ∀ h₂', ∑ h₂, (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
        (∑ j, (mᴴ * η) (k, j) () * m h₂' (j, h)) * m c (h₂', h') := by
      intro h₂'
      rw [← sdf_casimir_apply laws, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sdf_assoc_apply laws, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hV : ∀ q, ∑ h, ∑ h', (mᴴ * η) (h, h') () * m q (h, h') = η q () := by
    intro q
    have e : ∀ h h', (mᴴ * η) (h, h') () * m q (h, h') = ∑ r, η r () * (m q (h, h') * star (m r (h, h'))) := by
      intro h h'
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [sum3_comm]
    simp only [← Finset.mul_sum, sdf_special_apply laws]
    simp [Finset.sum_ite_eq]
  have hB : ∀ h h', ∑ j, (mᴴ * η) (k, j) () * ∑ q, m c (j, q) * m q (h, h') =
      ∑ q, (∑ j, (mᴴ * η) (k, j) () * m c (j, q)) * m q (h, h') := by
    intro h h'
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∑ h, ∑ h', ∑ h₂, ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
      ∑ q, (∑ j, (mᴴ * η) (k, j) () * m c (j, q)) * ∑ h, ∑ h', (mᴴ * η) (h, h') () * m q (h, h') := by
    have e : ∀ h h', ∑ h₂, ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
        ∑ q, (∑ j, (mᴴ * η) (k, j) () * m c (j, q)) * ((mᴴ * η) (h, h') () * m q (h, h')) := by
      intro h h'
      have e' : ∑ h₂, ∑ h₂', (mᴴ * η) (h, h') () * (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) =
          (mᴴ * η) (h, h') () * ∑ h₂, ∑ h₂', (mᴴ * η) (h₂, h₂') () * (m k (h, h₂) * m c (h₂', h')) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [e', hin, hB, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [sum3_comm]
    simp only [← Finset.mul_sum]
  rw [e1]
  simp only [hV]
  have e2 : ∀ q, (∑ j, (mᴴ * η) (k, j) () * m c (j, q)) * η q () = ∑ j, (mᴴ * η) (k, j) () * (m c (j, q) * η q ()) :=
    fun q => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e2]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sdf_rightUnit_apply laws]
  simp

end SepIdem

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- Casting commutes with scalar multiplication. -/
theorem ocast_smul' {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (k : L.K) (f : R.OMap u v) :
    ocast R hu hv (k • f) = k • ocast R hu hv f := by
  subst hu hv
  rfl

/-- Casting commutes with finite sums. -/
alias ocast_sum' := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocast_sum

/-- Casting the target of a composite casts the left factor. -/
theorem ocast_ocomp_left {u v w w' : List (Fin R.letters)} (hu : u = u) (hw : w = w') (g : R.OMap v w)
    (f : R.OMap u v) : ocast R hu hw (ocomp laws g f) = ocomp laws (ocast R rfl hw g) f := by
  subst hw
  rfl

/-- **The tensor product of a bimodule state with a composite**: `c ⊗ (g f) = (1_w ⊗ g) ((c ⊗ 1) f)`. -/
theorem otensor_state_ocomp {w w' : List (Fin R.letters)} {c : R.OMap [] w} (hc : R.OBimod laws c)
    (g : R.OMap [] w') (hg : R.LeftComm laws g) (f : R.OMap [] []) (hf : R.LeftLinear f) :
    otensor laws c (ocomp laws g f) =
      ocomp laws (otensor laws (oid laws w) g)
        (ocomp laws (ocast R (List.append_nil []).symm (List.append_nil w).symm c) f) := by
  have h1 : otensor laws c (ocomp laws g f) = ocomp laws (otensor laws (oid laws w) g) (otensor laws c f) := by
    rw [otensor_ocomp laws (oid laws w) g c f hc.2.2 hg, ocomp_oid_left laws c hc.1]
  have h2 : otensor laws c f = ocomp laws (otensor laws c (oid laws [])) (otensor laws (oid laws []) f) := by
    rw [otensor_ocomp laws c (oid laws []) (oid laws []) f (obimod_oid laws []).2.2 (obimod_oid laws []).2.1,
      ocomp_oid_right, ocomp_oid_left laws f hf]
  rw [h1, h2, otensor_oid_nil laws c hc.1, oid_nil_otensor laws f hf]

/-- Moving the innermost of five sums outside. -/
theorem sum_comm_inner4 {ι M : Type} [Fintype ι] [AddCommMonoid M] (f : ι → ι → ι → ι → ι → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, f a b c d k = ∑ k, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d k := by
  have h1 : ∀ a b c, ∑ d, ∑ k, f a b c d k = ∑ k, ∑ d, f a b c d k := fun _ _ _ => Finset.sum_comm
  have h2 : ∀ a b, ∑ c, ∑ k, ∑ d, f a b c d k = ∑ k, ∑ c, ∑ d, f a b c d k := fun _ _ => Finset.sum_comm
  have h3 : ∀ a, ∑ b, ∑ k, ∑ c, ∑ d, f a b c d k = ∑ k, ∑ b, ∑ c, ∑ d, f a b c d k := fun _ => Finset.sum_comm
  simp only [h1, h2, h3]
  exact Finset.sum_comm

/-! ### Sums of right multiplications after states -/

section CopySum

variable {w : List (Fin R.letters)} {ι : Type} [Fintype ι] (F : ι → R.OMap [] w) (γ : ι → R.Reg → L.K)
  (v : ι → ι → L.K) (root : L.K)

variable (laws) in
/-- A sum `root Σ_{h,h'} v(h,h') F(h') R_{γ(h)}` of states after right multiplications. -/
def copySum : R.OMap [] w := root • ∑ h, ∑ h', v h h' • ocomp laws (F h') (rmulO laws (γ h))

/-- **The tensor square of a bimodule sum of states after right multiplications**: the sum over two pairs of indices
of `(1 ⊗ F(h')) F(h₂')` after the right multiplication by `γ(h) γ(h₂)`. -/
theorem otensor_copySum (hc : R.OBimod laws (copySum laws F γ v root)) (hF : ∀ x, R.LeftComm laws (F x)) :
    otensor laws (copySum laws F γ v root) (copySum laws F γ v root) =
      (root * root) • ∑ h, ∑ h', ∑ h₂, ∑ h₂', (v h h' * v h₂ h₂') •
        ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
            (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂')))
          (rmulO laws (R.prod (γ h) (γ h₂))) := by
  set c := copySum laws F γ v root with hcdef
  have e1 : otensor laws c c = root • ∑ h, ∑ h', v h h' •
      ocomp laws (otensor laws (oid laws w) (F h')) (ocomp laws (ocast R (List.append_nil []).symm
        (List.append_nil w).symm c) (rmulO laws (γ h))) := by
    conv_lhs => arg 3; rw [hcdef, copySum]
    rw [otensor_smul_right, otensor_sum_right]
    refine congrArg _ (Finset.sum_congr rfl fun h _ => ?_)
    rw [otensor_sum_right]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [otensor_smul_right, otensor_state_ocomp hc _ (hF h') _ (leftLinear_rmulO _)]
  have e2 : ∀ h h', ocomp laws (otensor laws (oid laws w) (F h')) (ocomp laws (ocast R (List.append_nil []).symm
      (List.append_nil w).symm c) (rmulO laws (γ h))) = root • ∑ h₂, ∑ h₂', v h₂ h₂' •
        ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
            (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂')))
          (rmulO laws (R.prod (γ h) (γ h₂))) := by
    intro h h'
    rw [hcdef, copySum, ocast_smul', ocast_sum', ocomp_smul_left, ocomp_sum_left, ocomp_smul_right, ocomp_sum_right]
    refine congrArg _ (Finset.sum_congr rfl fun h₂ _ => ?_)
    rw [ocast_sum', ocomp_sum_left, ocomp_sum_right]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [ocast_smul', ocomp_smul_left, ocomp_smul_right, ocast_ocomp_left, ← ocomp_assoc, ocomp_rmulO, ocomp_assoc]
  rw [e1]
  simp only [e2, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by congr 1; ring

/-- **A bimodule sum of states after right multiplications is idempotent** when the products of the states through a
product are combinations of the states (`hbundle`), the products of the elements combinations of the elements
(`hγ`), and the coefficients satisfy the identity `hcopy`. -/
theorem copySum_idem (hc : R.OBimod laws (copySum laws F γ v root)) (hF : ∀ x, R.LeftComm laws (F x))
    (mul : R.OMap (w ++ w) w) (κ : ι → ι → ι → L.K)
    (hbundle : ∀ x y, ocomp laws mul (ocomp laws (otensor laws (oid laws w) (F x))
      (ocast R (List.append_nil []).symm (List.append_nil w).symm (F y))) = ∑ c, κ x y c • F c)
    (mL : ι → ι → ι → L.K) (hγ : ∀ h h₂, R.prod (γ h) (γ h₂) = ∑ k, mL k h h₂ • γ k)
    (hcopy : ∀ k c, ∑ h, ∑ h', ∑ h₂, ∑ h₂', root * root * ((v h h' * v h₂ h₂') * (κ h' h₂' c * mL k h h₂)) =
      root * v k c) :
    ocomp laws mul (otensor laws (copySum laws F γ v root) (copySum laws F γ v root)) = copySum laws F γ v root := by
  have hterm : ∀ h h' h₂ h₂', ocomp laws mul (ocomp laws (ocomp laws (otensor laws (oid laws w) (F h'))
      (ocast R (List.append_nil []).symm (List.append_nil w).symm (F h₂'))) (rmulO laws (R.prod (γ h) (γ h₂)))) =
      ∑ c, ∑ k, (κ h' h₂' c * mL k h h₂) • ocomp laws (F c) (rmulO laws (γ k)) := by
    intro h h' h₂ h₂'
    rw [ocomp_assoc, hbundle, hγ, rmulO_sum, ocomp_sum_left]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ocomp_smul_left, ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rmulO_smul, ocomp_smul_right, smul_smul]
  have hL : ocomp laws mul (otensor laws (copySum laws F γ v root) (copySum laws F γ v root)) =
      ∑ h, ∑ h', ∑ h₂, ∑ h₂', ∑ c, ∑ k, (root * root * ((v h h' * v h₂ h₂') * (κ h' h₂' c * mL k h h₂))) •
        ocomp laws (F c) (rmulO laws (γ k)) := by
    rw [otensor_copySum F γ v root hc hF, ocomp_smul_right, ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [ocomp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h₂' _ => ?_
    rw [ocomp_smul_right, hterm, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, smul_smul, mul_assoc]
  have hR : ∀ k, root • ∑ c, v k c • ocomp laws (F c) (rmulO laws (γ k)) =
      ∑ c, ∑ h, ∑ h', ∑ h₂, ∑ h₂', (root * root * ((v h h' * v h₂ h₂') * (κ h' h₂' c * mL k h h₂))) •
        ocomp laws (F c) (rmulO laws (γ k)) := by
    intro k
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, ← hcopy k c]
    simp only [Finset.sum_smul]
  rw [hL, copySum, Finset.smul_sum]
  simp only [hR]
  exact (sum_comm_inner4 _).trans ((Finset.sum_congr rfl fun c _ => sum_comm_inner4 _).trans Finset.sum_comm)

end CopySum

end RecordDatum

/-! ### Products of the images of points at one slot -/

section CopyImageMul

open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {C : F.Coords} {k : ℕ}
  (R : C.FrameResolution k)

/-- **The slot states of the points of a code at one place multiply as the points** (Lemma 13.19, the slot embedding is
multiplicative). -/
theorem frameMul_frameSlotState_mul (s : σ) (x : C.X s) (h h₂ : (F.code s).H) :
    C.frameCode.m *ᵥ (fun tt => frameSlotState C s x h tt.1 * frameSlotState C s x h₂ tt.2) =
      ∑ j, (F.code s).m j (h, h₂) • frameSlotState C s x j := by
  have key := congrArg (· * (pointCol (F.code s) h ⊗ₖ pointCol (F.code s) h₂)) (C.gmat_mul_mul s x)
  simp only [Matrix.mul_assoc] at key
  rw [← Matrix.mul_kronecker_mul] at key
  funext r
  have e := congrFun (congrFun key r) ((), ())
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, pointCol, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  simp only [Matrix.mulVec, dotProduct, frameSlotState, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, pointCol, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [← e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The images of two points of a code at one slot multiply as the points** (Lemma 13.19). -/
theorem vecProd_copyImage_mul (s : σ) (i : Fin (Fintype.card (C.X s))) (h h₂ : (F.code s).H) :
    vecProd R.toSlotFrame.mul (R.copyImage s i h) (R.copyImage s i h₂) =
      ∑ j, (F.code s).m j (h, h₂) • R.copyImage s i j := by
  rw [copyImage_eq, copyImage_eq, vecProd_compress_frame, frameMul_frameSlotState_mul, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, copyImage_eq]

end CopyImageMul

/-- The multiplication of a Frobenius code is invariant under transport along an equality of codes. -/
theorem frobCode_m_cast {A B : SymPlGH.Evaluation.Odd.Codes.FrobCode} (e : A = B) (j h h₂ : B.H) :
    A.m (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm j)
        (cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm h,
          cast (congrArg (fun K' : SymPlGH.Evaluation.Odd.Codes.FrobCode => K'.H) e).symm h₂) = B.m j (h, h₂) := by
  subst e
  rfl

namespace RNatCell

open CategoryTheory MonoidalCategory SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
open scoped Notation.LObjY

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  (zs : N.τ) (hZ : N.G.code zs = K.codeR)
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)

open scoped Notation.Rn Notation.RLaws Notation.AlphY

variable {Y N R' K zs hZ X E hK hO}

variable (hF : CentreCopyField Y N R' K zs hZ X) (i : Fin (Fintype.card (Cd.X (Sum.inr zs))))

set_option hygiene false in
/-- The realized bundle column of a coordinate of the range. -/
local notation "Fc " a:max =>
  realMat Y N R' X E hK hO (l := []) (l' := (AlphY).rword U) (centreCol Y K a) (hF.col a)

/-- **The lifted image of a coordinate of the centre at a slot**, an element of the regular frame over the field. -/
def centreImageL (h : K.codeR.H) : (Rn).Reg → X.L.K := fun t => (hF.image i h t).choose

/-- The complex embedding of the field image of the centre is the image of the centre. -/
theorem centreImageL_spec (h : K.codeR.H) (t : (Rn).Reg) :
    X.L.complexEmbedding (centreImageL hF i h t) = centreImage Y N R' K zs hZ i h t :=
  (hF.image i h t).choose_spec

set_option hygiene false in
local notation "γL " h:max => centreImageL hF i h

open scoped Notation.vL Notation.wU

omit hF in
/-- The images of the coordinates of the centre at a slot multiply as the coordinates, entrywise. -/
theorem centreImage_mul_apply (h h₂ : K.codeR.H) (t : Fin k') :
    ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) * centreImage Y N R' K zs hZ i h a * centreImage Y N R' K zs hZ i h₂ b =
      ∑ j, K.codeR.m j (h, h₂) * centreImage Y N R' K zs hZ i j t := by
  have hv := congrFun (vecProd_copyImage_mul R' (Sum.inr zs) i (cast (centreH_eq Y N K zs hZ).symm h)
    (cast (centreH_eq Y N K zs hZ).symm h₂)) t
  rw [Finset.sum_apply] at hv
  simp only [vecProd, Pi.smul_apply, smul_eq_mul] at hv
  refine hv.trans (Fintype.sum_equiv (Equiv.cast (centreH_eq Y N K zs hZ)) _ _ fun j => ?_)
  have e := frobCode_m_cast (hZ : N.family.code (Sum.inr zs) = K.codeR) (cast (centreH_eq Y N K zs hZ) j) h h₂
  simp only [cast_cast] at e
  rw [Equiv.cast_apply, ← e]
  simp only [centreImage, cast_cast]
  rfl

/-- **The images of the coordinates of the centre at the slot multiply as the coordinates** (`hγ` of
`copySum_idem`), with the product of the code of the centre lifted to the field. -/
theorem centreImage_prod (mL : K.codeR.H → K.codeR.H → K.codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = K.codeR.m j (h, h₂)) (h h₂ : K.codeR.H) :
    (Rn).prod (γL h) (γL h₂) = ∑ j, mL j h h₂ • (γL j) := by
  funext t
  apply X.L.complexEmbedding.injective
  have hL : X.L.complexEmbedding ((Rn).prod (γL h) (γL h₂) t) = ∑ a, ∑ b, Cd.compMul R'.ι t (a, b) *
      centreImage Y N R' K zs hZ i h a * centreImage Y N R' K zs hZ i h₂ b := by
    simp only [RecordDatum.prod, map_sum, map_mul, realize_hm N R' X E, centreImageL_spec]
    rfl
  have hR : X.L.complexEmbedding ((∑ j, mL j h h₂ • (γL j)) t) =
      ∑ j, K.codeR.m j (h, h₂) * centreImage Y N R' K zs hZ i j t := by
    simp only [Finset.sum_apply, map_sum, Pi.smul_apply, smul_eq_mul, map_mul, hmL, centreImageL_spec]
  refine hL.trans (Eq.trans ?_ hR.symm)
  exact centreImage_mul_apply i h h₂ t

/-- **The copy of the centre is idempotent** (`CopyCutData.c_idem`, Lemma 15.17): for a bimodule copy, given that the
product of the host carries the product `(1 ⊗ F(col x)) F(col y)` of two realized bundle columns to the realized
bundle columns with the coefficients of the product of the centre divided by `root` (`hbundle`). The coefficients
then satisfy the coordinate COPY `(Δ η)² = Δ η` (`Fine.coproductUnit_sq`). -/
theorem centreCopy_idem (root : X.L.K) (hroot : root ≠ 0) (hc : (Rn).OBimod (RLaws) (centreCopy E hK hO hF root i))
    (mul : (Rn).OMap ((wU) ++ (wU)) (wU)) (mL : K.codeR.H → K.codeR.H → K.codeR.H → X.L.K)
    (hmL : ∀ j h h₂, X.L.complexEmbedding (mL j h h₂) = K.codeR.m j (h, h₂))
    (hbundle : ∀ x y, RecordDatum.ocomp (RLaws) mul
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws) (RecordDatum.oid (RLaws) (wU)) (Fc x))
        (RecordDatum.ocast (Rn) (List.append_nil []).symm (List.append_nil (wU)).symm (Fc y))) =
      ∑ c, (root⁻¹ * mL c y x) • (Fc c)) :
    RecordDatum.ocomp (RLaws) mul (RecordDatum.otensor (RLaws) (centreCopy E hK hO hF root i)
      (centreCopy E hK hO hF root i)) = centreCopy E hK hO hF root i := by
  have hP : K.codeR.P = 1 := FrobCode.compress_P K.code K.rangeIso K.rangeIso_iso K.rangeIso_range
  have hlaws : SymPlGH.CopyPartition.SpecialDaggerFrobeniusMatrix K.codeR.m K.codeR.η 1 := hP ▸ K.codeR.frob
  refine RecordDatum.copySum_idem (fun a => Fc a) (fun h => γL h) (fun h h' => vL h h') root hc
    (fun a => leftComm_realMat Y N R' X E hK hO (hF.col a)) mul (fun x y c => root⁻¹ * mL c y x) hbundle mL
    (centreImage_prod hF i mL hmL) fun j c => ?_
  apply X.L.complexEmbedding.injective
  have hsq := Fine.coproductUnit_sq hlaws j c
  have hvc : ∀ a b, X.L.complexEmbedding (vL a b) = (K.codeR.mᴴ * K.codeR.η) (a, b) () :=
    fun a b => (hF.vec a b).choose_spec
  simp only [map_sum, map_mul, map_inv₀, hmL, hvc]
  rw [← hsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun h₂' _ => ?_
  have hr : X.L.complexEmbedding root ≠ 0 := (map_ne_zero _).mpr hroot
  field_simp

end RNatCell

end SymPlGH.Evaluation.Odd.Record
