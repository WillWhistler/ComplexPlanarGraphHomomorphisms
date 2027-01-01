module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCuts
public import SymPlGH.Evaluation.Odd.Record.RightLinClosure
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedBimodule
public import SymPlGH.Evaluation.Odd.Record.VerificationComponent

/-!
# Opened bimodule maps

Lemma 13.19 (actual maps are bimodule maps `F(u) → F(v)`, left-linear on the outer
factor), Lemma 15.17 (the verification category is closed under composites, tensor
products, adjoints and the cut by available projections).

An opened map is a bimodule map (`OBimod`) when it is left-linear on the outer factor, its value at
the unit commutes with left multiplication on the `R` line (`LeftComm`), and that value is
right-linear for the word passages (`OLin`). These maps are closed under composition
(`obimod_ocomp`), the tensor rule (`obimod_otensor`), transport along equal words
(`obimod_ocast`), the cut by a central element (`obimod_ocut`) and the adjoint (`obimod_oadj`).
The adjoint step uses that the word passages are unitary (`wordPassage_cinv_eq_adj`) and that
adjoints of right multiplications are right multiplications.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The value at the unit of an opened map commutes with left multiplication on its `R` line. -/
def LeftComm {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      atUnit (R.regAlgebra laws) f =
    atUnit (R.regAlgebra laws) f *
      (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))

/-- **An opened bimodule map** (Lemma 13.19). -/
def OBimod {u v : List (Fin R.letters)} (f : R.OMap u v) : Prop :=
  R.LeftLinear f ∧ R.LeftComm laws f ∧ R.OLin laws f

variable {laws}

omit laws in
/-- Left multiplication tensored with the identity commutes with reindexing the second factor of the
columns. -/
theorem kron_mul_submatrix {A B C C' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix R.Reg R.Reg L.K) (M : Matrix (R.Reg × A) C L.K) (e : B ≃ A) (c : C' → C) :
    ((N ⊗ₖ (1 : Matrix A A L.K)) * M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) c =
      (N ⊗ₖ (1 : Matrix B B L.K)) * M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) c := by
  have hk : (N ⊗ₖ (1 : Matrix B B L.K)) = (N ⊗ₖ (1 : Matrix A A L.K)).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [hk, Matrix.submatrix_mul_equiv]

omit laws in
/-- Reindexing the second factor of the columns commutes with right multiplication by a Kronecker
product with the identity. -/
theorem submatrix_mul_kron {A B C C' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix R.Reg R.Reg L.K) (M : Matrix C (R.Reg × A) L.K) (r : C' → C) (e : B ≃ A) :
    (M * (N ⊗ₖ (1 : Matrix A A L.K))).submatrix r (Equiv.prodCongr (Equiv.refl R.Reg) e) =
      M.submatrix r (Equiv.prodCongr (Equiv.refl R.Reg) e) * (N ⊗ₖ (1 : Matrix B B L.K)) := by
  have hk : (N ⊗ₖ (1 : Matrix B B L.K)) = (N ⊗ₖ (1 : Matrix A A L.K)).submatrix
      (Equiv.prodCongr (Equiv.refl R.Reg) e) (Equiv.prodCongr (Equiv.refl R.Reg) e) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [kroneckerMap_apply, Matrix.one_apply, e.injective.eq_iff]
  rw [hk, Matrix.submatrix_mul_equiv]

/-- Bimodule maps are closed under composition. -/
theorem obimod_ocomp {u v w : List (Fin R.letters)} {g : R.OMap v w} {f : R.OMap u v}
    (hg : R.OBimod laws g) (hf : R.OBimod laws f) : R.OBimod laws (ocomp laws g f) := by
  refine ⟨R.leftLinear_compNode laws hg.1 f, fun x => ?_, olin_ocomp hg.2.2 hf.2.2⟩
  rw [ocomp, atUnit_compNode, ← Matrix.mul_assoc, hg.2.1 x, Matrix.mul_assoc, hf.2.1 x,
    Matrix.mul_assoc]

/-- Bimodule maps are closed under tensor products. -/
theorem obimod_otensor {u v u' v' : List (Fin R.letters)} {f : R.OMap u v} {f' : R.OMap u' v'}
    (hf : R.OBimod laws f) (hf' : R.OBimod laws f') : R.OBimod laws (otensor laws f f') := by
  refine ⟨?_, fun x => ?_, olin_otensor hf.2.2 hf'.2.2⟩
  · unfold otensor tensorNode
    exact R.leftLinear_submatrix laws (R.leftLinear_leftExtend laws _) _ _
  · rw [atUnit_otensor]
    have h := tensorConj_leftMul_comm (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (R.passLeft_wordPassage laws u) f f' hf.2.1 hf'.2.1 x
    rw [← kron_mul_submatrix, h, submatrix_mul_kron]

/-- Bimodule maps are preserved by transport along equalities of words. -/
theorem obimod_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {f : R.OMap u v}
    (hf : R.OBimod laws f) : R.OBimod laws (ocast R hu hv f) := by
  subst hu hv; exact hf

/-- The cut of a bimodule map by a central element is a bimodule map. -/
theorem obimod_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    {f : R.OMap u v} (hf : R.OBimod laws f) : R.OBimod laws (ocut R z f) := by
  refine ⟨?_, fun x => ?_, fun w => ?_⟩
  · rw [R.eq_leftExtend_atUnit laws hf.1, ocut_leftExtend laws hz]
    exact R.leftLinear_leftExtend laws _
  · rw [atUnit_ocut, ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc, ← hf.2.1 x,
      ← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    congr 2
    change R.leftMul x * R.leftMul z = R.leftMul z * R.leftMul x
    rw [leftMul_mul_leftMul laws, leftMul_mul_leftMul laws, prod_comm_of_central hz]
  · rw [atUnit_ocut, Matrix.mul_assoc, hf.2.2 w, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    exact leftMul_comm_rightAct (R.regAlgebra laws) (R.regAlgebra_assoc laws) _
      (R.passLeft_wordPassage laws v) z w

/-! ## Adjoints -/

variable (laws)

/-- **The word passages are unitary**: the inverse passage is the adjoint. -/
theorem wordPassage_cinv_eq_adj : ∀ w : List (Fin R.letters),
    (wordPassage (R.refPassage laws) w).cinv = R.adj (wordPassage (R.refPassage laws) w).c
  | [] => by
    ext ⟨u, _⟩ ⟨_, v⟩
    simp only [wordPassage, RefPassage.trivial, Matrix.of_apply, RecordDatum.adj, Matrix.map_apply,
      Matrix.transpose_apply]
    split_ifs with h1 h2 h2 <;> simp_all
  | a :: w => by
    ext ⟨u, z, z'⟩ ⟨⟨y, y'⟩, v⟩
    change ((R.refPassage laws a).cable (wordPassage (R.refPassage laws) w)).cinv (u, (z, z')) ((y, y'), v) =
      R.conj (((R.refPassage laws a).cable (wordPassage (R.refPassage laws) w)).c ((y, y'), v) (u, (z, z')))
    rw [RefPassage.cable_cinv_apply, RefPassage.cable_c_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, wordPassage_cinv_eq_adj w]
    rfl

omit laws in
/-- Right multiplication in the regular algebra is the record's right multiplication. -/
theorem rightMul_eq_rightMulR (z : R.Reg → L.K) (laws : R.Laws) :
    rightMulR (R.regAlgebra laws) z = R.rightMul z := rfl

include laws in
/-- A matrix commuting with every left multiplication is a right multiplication. -/
theorem eq_rightMul_of_comm_leftMul {T : Matrix R.Reg R.Reg L.K}
    (hT : ∀ x, T * R.leftMul x = R.leftMul x * T) : T = R.rightMul (T *ᵥ R.unit) := by
  ext i y
  have h := congrFun (congrFun (hT (Pi.single y 1)) i) y
  have hL : ∀ p q, R.leftMul (Pi.single y 1) p q = R.mul p (y, q) := by
    intro p q; simp [leftMul_apply, Pi.single_apply]
  simp only [Matrix.mul_apply, hL] at h
  -- left side: `∑_q T(i, q) m_q(y, ·)` at the unit column is `T(i, y)`
  have hu : ∑ c, (∑ q, T i q * R.mul q (y, c)) * R.unit c = T i y := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ q, ∑ c, T i q * R.mul q (y, c) * R.unit c = T i q * (if q = y then 1 else 0) := by
      intro q
      rw [← laws.mul_unit q y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcol : ∀ c, ∑ q, T i q * R.mul q (y, c) = ∑ q, R.mul i (y, q) * T q c := fun c => by
    have := congrFun (congrFun (hT (Pi.single y 1)) i) c
    simpa only [Matrix.mul_apply, hL] using this
  rw [← hu]
  simp only [hcol, rightMul, Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

include laws in
/-- Right multiplications commute with left multiplications (associativity). -/
theorem rightMul_comm_leftMul (z y : R.Reg → L.K) :
    R.rightMul z * R.leftMul y = R.leftMul y * R.rightMul z := by
  ext i c
  simp only [Matrix.mul_apply, rightMul, leftMul_apply, Matrix.of_apply]
  calc ∑ t, (∑ b, R.mul i (t, b) * z b) * (∑ a, R.mul t (a, c) * y a)
        = ∑ a, ∑ b, (∑ t, R.mul i (t, b) * R.mul t (a, c)) * (y a * z b) := by
          simp only [Finset.sum_mul_sum]
          conv_lhs => enter [2, t]; rw [Finset.sum_comm]
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_lhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by ring
    _ = ∑ a, ∑ b, (∑ t, R.mul i (a, t) * R.mul t (c, b)) * (y a * z b) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [laws.mul_assoc i a c b]
    _ = ∑ t, (∑ a, R.mul i (a, t) * y a) * (∑ b, R.mul t (c, b) * z b) := by
          simp only [Finset.sum_mul_sum]
          simp only [Finset.sum_mul]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => by ring

include laws in
/-- The star of the record is an involution. -/
theorem star_star (x : R.Reg → L.K) : R.star (R.star x) = x := by
  apply leftMul_injective laws
  rw [← adj_leftMul' laws, ← adj_leftMul' laws, R.adj_adj laws]

include laws in
/-- **Adjoints of right multiplications are right multiplications.** -/
theorem exists_adj_rightMul (z : R.Reg → L.K) : ∃ z', R.adj (R.rightMul z) = R.rightMul z' := by
  refine ⟨_, eq_rightMul_of_comm_leftMul laws fun x => ?_⟩
  have hx : R.leftMul x = R.adj (R.leftMul (R.star x)) := by rw [adj_leftMul' laws, star_star laws]
  rw [hx, ← adj_mul, ← adj_mul, rightMul_comm_leftMul laws]

/-- **Right-linearity passes to the adjoint.** -/
theorem rightLin_adj {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (hX : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u)
      (wordPassage (R.refPassage laws) v) X) :
    RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) v)
      (wordPassage (R.refPassage laws) u) (R.adj X) := by
  intro w
  -- `R_w = (R_z)^*` for `R_z = (R_w)^*`
  obtain ⟨z, hz⟩ := exists_adj_rightMul laws w
  have hzw : R.adj (R.rightMul z) = R.rightMul w := by rw [← hz, R.adj_adj laws]
  have key : ∀ y, R.adj (passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) y) z) =
      passRightAct (R.regAlgebra laws) (wordPassage (R.refPassage laws) y) w := by
    intro y
    unfold passRightAct
    rw [adj_mul, adj_mul, wordPassage_cinv_eq_adj laws, R.adj_adj laws, adj_kronecker, adj_one,
      ← wordPassage_cinv_eq_adj laws, Matrix.mul_assoc]
    congr 2
    rw [rightMul_eq_rightMulR, hzw]
    rfl
  rw [← key u, ← key v, ← adj_mul, ← adj_mul, hX z]

/-- Bimodule maps are closed under adjoints. -/
theorem obimod_oadj {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.OBimod laws f) :
    R.OBimod laws (oadj laws f) := by
  refine ⟨R.leftLinear_leftExtend laws _, fun x => ?_, ?_⟩
  · unfold oadj
    rw [atUnit_leftExtend]
    have h := hf.2.1 (R.star x)
    have hL : ∀ (W : List (Fin R.letters)), R.adj (leftMulR (R.regAlgebra laws) (R.star x) ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim W) (WordIdx R.letterDim W) L.K)) =
        leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim W) (WordIdx R.letterDim W) L.K) := by
      intro W
      rw [adj_kronecker, adj_one]
      change R.adj (R.leftMul (R.star x)) ⊗ₖ _ = R.leftMul x ⊗ₖ _
      rw [adj_leftMul' laws, star_star laws]
    rw [← hL u, ← hL v, ← adj_mul, ← adj_mul, h]
  · unfold OLin oadj
    rw [atUnit_leftExtend]
    exact rightLin_adj laws hf.2.2

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
