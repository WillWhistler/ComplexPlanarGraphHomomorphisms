module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCalculus
public import SymPlGH.Evaluation.Odd.Record.PhaseSetup

/-!
# Cuts by central elements in the calculus of opened maps

Lemmas 13.25 and 15.24; the cut by the selected component `e` of
the unit (Section 15).

* `central_mul_comm`: a central element passes the product of `R`.
* `atUnit_ocut`, `ocut_leftExtend`: the cut on the output read at the unit, and on extensions.
* `ocomp_ocut_right`: `g ∘ (z f) = z (g ∘ f)` for central `z` and a bimodule map `g`.
* `otensor_ocut_left`: `(z f) ⊗ f' = z (f ⊗ f')` for central `z`.
* `oadj_ocut`: `(z f)^* = z^* f^*` for central `z` and a left `R`-linear value of `f` at the unit.
* `Passes`, `passes_cable`, `passes_trivial`, `passes_word`, `passes_iff`, `passes_cinv`: an element passing a
  passage (`c (L ⊗ I) = (I ⊗ L) c`), from letters to words; `otensor_ocut_right`: the cut passes the second
  factor of a tensor product when the central element passes the first source.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A central element passes the product**: `z (q r) = q (z r)` in coordinates. -/
theorem central_mul_comm (laws : R.Laws) {z : R.Reg → L.K} (hz : R.IsCentral z) (i q r : R.Reg) :
    ∑ t, R.leftMul z i t * R.mul t (q, r) = ∑ s, R.mul i (q, s) * R.leftMul z s r := by
  have hzc : ∀ t q', R.leftMul z t q' = R.rightMul z t q' := fun t q' => by rw [hz]
  calc ∑ t, R.leftMul z i t * R.mul t (q, r)
        = ∑ a, z a * ∑ t, R.mul i (a, t) * R.mul t (q, r) := by
          simp only [leftMul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, z a * ∑ t, R.mul i (t, r) * R.mul t (a, q) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← laws.mul_assoc i a q r]
    _ = ∑ t, R.mul i (t, r) * R.leftMul z t q := by
          simp only [leftMul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, R.mul i (t, r) * R.rightMul z t q := by simp only [hzc]
    _ = ∑ b, z b * ∑ t, R.mul i (t, r) * R.mul t (q, b) := by
          simp only [rightMul, Matrix.of_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ b, z b * ∑ t, R.mul i (q, t) * R.mul t (b, r) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [laws.mul_assoc i q b r]
    _ = ∑ s, R.mul i (q, s) * R.leftMul z s r := by
          simp only [leftMul_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable {laws}

/-- The cut read at the unit is left multiplication on the output. -/
theorem atUnit_ocut {u v : List (Fin R.letters)} (z : R.Reg → L.K) (f : R.OMap u v) :
    atUnit (R.regAlgebra laws) (ocut R z f) =
      (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
        atUnit (R.regAlgebra laws) f := by
  ext p q
  simp only [atUnit, ocut, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.mul_sum]
  conv_rhs => enter [2, x]; rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (laws) in
/-- **The cut of an extension by a central element.** -/
theorem ocut_leftExtend {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    ocut R z (leftExtend (R.regAlgebra laws) X) =
      leftExtend (R.regAlgebra laws)
        ((R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) * X) := by
  ext p q
  simp only [ocut, leftExtend, regAlgebra, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  have K := central_mul_comm laws hz
  calc ∑ t, ∑ s, R.leftMul z p.1 t * (R.mul t (q.1.1, s) * X (s, p.2) (q.1.2, q.2))
        = ∑ s, (∑ t, R.leftMul z p.1 t * R.mul t (q.1.1, s)) * X (s, p.2) (q.1.2, q.2) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ s, (∑ r, R.mul p.1 (q.1.1, r) * R.leftMul z r s) * X (s, p.2) (q.1.2, q.2) := by
          simp only [K]
    _ = _ := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable (laws) in
/-- **The cut passes a bimodule map on the left**: `g ∘ (z f) = z (g ∘ f)` for central `z`. -/
theorem ocomp_ocut_right {u v w : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (g : R.OMap v w) (f : R.OMap u v) (hg : R.LeftLinear g)
    (hg' : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim w)
        (WordIdx R.letterDim w) L.K)) * atUnit (R.regAlgebra laws) g =
      atUnit (R.regAlgebra laws) g * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K))) :
    ocomp laws g (ocut R z f) = ocut R z (ocomp laws g f) := by
  have hge := R.eq_leftExtend_atUnit laws hg
  rw [hge]
  simp only [ocomp, compNode_leftExtend, atUnit_ocut]
  rw [ocut_leftExtend laws hz, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 2
  exact (hg' z).symm

/-- The first-factor action of `(L_z ⊗ 1) T` is the first-factor action of `T` followed by left
    multiplication by `z`. -/
theorem onFirst_leftMul {V V' Y : Type} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']
    [Fintype Y] [DecidableEq Y] (z : R.Reg → L.K) (T : Matrix (R.Reg × V) (Y × R.Reg) L.K) :
    onFirst ((R.leftMul z ⊗ₖ (1 : Matrix V V L.K)) * T) V' =
      (R.leftMul z ⊗ₖ (1 : Matrix (V × V') (V × V') L.K)) * onFirst T V' := by
  ext ⟨i, v, v'⟩ ⟨y, b, y'⟩
  simp only [onFirst, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  split_ifs <;> simp_all [Finset.sum_ite_eq']

/-- Left multiplication tensored with the identity commutes with reindexing the second factor. -/
theorem kron_one_mul_submatrix {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (z : R.Reg → L.K) (M : Matrix (R.Reg × A) C L.K) (e : B ≃ A) {C' : Type} (c : C' → C) :
    ((R.leftMul z ⊗ₖ (1 : Matrix A A L.K)) * M).submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) c =
      (R.leftMul z ⊗ₖ (1 : Matrix B B L.K)) * M.submatrix (Equiv.prodCongr (Equiv.refl R.Reg) e) c := by
  ext ⟨i, b⟩ y
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

variable (laws) in
/-- **The cut passes the first factor of a tensor product**: `(z f) ⊗ f' = z (f ⊗ f')` for central
`z`. -/
theorem otensor_ocut_left {u v u' v' : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z)
    (f : R.OMap u v) (f' : R.OMap u' v') :
    otensor laws (ocut R z f) f' = ocut R z (otensor laws f f') := by
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hz]
  congr 1
  rw [tensorConj_eq, tensorConj_eq, atUnit_ocut,
    Matrix.mul_assoc (R.leftMul z ⊗ₖ _) (atUnit (R.regAlgebra laws) f), onFirst_leftMul,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  exact kron_one_mul_submatrix z _ _ _

variable (laws) in
/-- **The adjoint of a cut** by a central element: `(z f)^* = z^* f^*`, for a left `R`-linear value of
`f` at the unit. -/
theorem oadj_ocut {u v : List (Fin R.letters)} {z : R.Reg → L.K} (hz : R.IsCentral z) (f : R.OMap u v)
    (hf : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v)
        (WordIdx R.letterDim v) L.K)) * atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    oadj laws (ocut R z f) = ocut R (R.star z) (oadj laws f) := by
  simp only [oadj]
  rw [atUnit_ocut, ocut_leftExtend laws (R.star_central laws hz)]
  congr 1
  have h := congrArg R.adj (hf z)
  rw [R.adj_mul, R.adj_mul, R.adj_kronecker, R.adj_kronecker, R.adj_one, R.adj_leftMul laws] at h
  rw [R.adj_mul, R.adj_kronecker, R.adj_one]
  have e : R.adj (R.leftMul z) = R.leftMul (R.star z) := R.adj_leftMul laws z
  rw [e]
  rw [R.adj_one] at h
  exact h

/-- **An element passes a passage**: `c (L ⊗ I) = (I ⊗ L) c`, in coordinates. -/
def Passes {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (Lz : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) : Prop :=
  ∀ y v u' z, ∑ u, P.c (y, v) (u, z) * Lz u u' = ∑ v', Lz v v' * P.c (y, v') (u', z)

/-- Commuting with `Lz` is preserved by cabling passages. -/
theorem passes_cable {Λ Y Y' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    [Fintype Y'] [DecidableEq Y'] {Lz : Matrix Λ Λ L.K} {P : RefPassage Λ Y L.K} {P' : RefPassage Λ Y' L.K}
    (h : Passes Lz P) (h' : Passes Lz P') : Passes Lz (P.cable P') := by
  intro ⟨y, y'⟩ v u' ⟨z, z'⟩
  simp only [RefPassage.cable_c_apply]
  calc ∑ u, (∑ t, P.c (y, t) (u, z) * P'.c (y', v) (t, z')) * Lz u u'
        = ∑ t, P'.c (y', v) (t, z') * ∑ u, P.c (y, t) (u, z) * Lz u u' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, P'.c (y', v) (t, z') * ∑ t', Lz t t' * P.c (y, t') (u', z) :=
          Finset.sum_congr rfl fun t _ => congrArg _ (h y t u' z)
    _ = ∑ t', P.c (y, t') (u', z) * ∑ t, P'.c (y', v) (t, z') * Lz t t' := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t', P.c (y, t') (u', z) * ∑ v', Lz v v' * P'.c (y', v') (t', z') :=
          Finset.sum_congr rfl fun t' _ => congrArg _ (h' y' v t' z')
    _ = ∑ v', Lz v v' * ∑ t', P.c (y, t') (u', z) * P'.c (y', v') (t', z') := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The trivial passage commutes with every `Lz`. -/
theorem passes_trivial {Λ : Type} [Fintype Λ] [DecidableEq Λ] (Lz : Matrix Λ Λ L.K) :
    Passes Lz (RefPassage.trivial Λ L.K) := by
  intro y v u' z
  simp only [RefPassage.trivial, Matrix.of_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

variable (laws) in
/-- **Passing a word follows from passing its letters** (the word passage is the cable). -/
theorem passes_word (Lz : Matrix R.Reg R.Reg L.K) (hl : ∀ a, Passes Lz (R.refPassage laws a)) :
    ∀ w : List (Fin R.letters), Passes Lz (wordPassage (R.refPassage laws) w)
  | [] => passes_trivial Lz
  | a :: w => passes_cable (hl a) (passes_word Lz hl w)

/-- A passage passes `Lz` exactly when its matrix intertwines `Lz ⊗ 1` and `1 ⊗ Lz`. -/
theorem passes_iff {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (Lz : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) :
    Passes Lz P ↔ P.c * (Lz ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ Lz) * P.c := by
  constructor
  · intro h
    ext ⟨y, v⟩ ⟨u', z⟩
    rw [mul_kron_one_apply', one_kron_mul_apply]
    exact h y v u' z
  · intro h y v u' z
    have := congrFun (congrFun h (y, v)) (u', z)
    rw [mul_kron_one_apply', one_kron_mul_apply] at this
    exact this

/-- The inverse of a passage passing `Lz` intertwines `1 ⊗ Lz` and `Lz ⊗ 1`. -/
theorem passes_cinv {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    {Lz : Matrix Λ Λ L.K} {P : RefPassage Λ Y L.K} (h : Passes Lz P) :
    (Lz ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz) := by
  have hc := (passes_iff Lz P).1 h
  calc (Lz ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv = P.cinv * (P.c * (Lz ⊗ₖ (1 : Matrix Y Y L.K))) * P.cinv := by
        rw [← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]
    _ = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz) := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]

/-- The second-factor action of `Lz ⊗ 1` is the first-factor extension of `1 ⊗ Lz`. -/
theorem onSecond_kron_eq_kronFirst {Y V' : Type} [Fintype Y] [DecidableEq Y] [Fintype V'] [DecidableEq V']
    (Lz : Matrix R.Reg R.Reg L.K) :
    onSecond Y (Lz ⊗ₖ (1 : Matrix V' V' L.K)) = kronFirst ((1 : Matrix Y Y L.K) ⊗ₖ Lz) V' := by
  ext ⟨y, a, v⟩ ⟨y', b, v'⟩
  simp only [onSecond, kronFirst, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp_all

variable (laws) in
/-- **The cut passes the second factor of a tensor product**, when the central element passes the
word passage of the first source and the value of the first factor commutes with left multiplication. -/
theorem otensor_ocut_right {u v u' v' : List (Fin R.letters)} {z : R.Reg → L.K} (hzc : R.IsCentral z)
    (hz : Passes (R.leftMul z) (wordPassage (R.refPassage laws) u)) (f : R.OMap u v) (f' : R.OMap u' v')
    (hf : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v)
        (WordIdx R.letterDim v) L.K)) * atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    otensor laws f (ocut R z f') = ocut R z (otensor laws f f') := by
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hzc]
  congr 1
  have hcinv := passes_cinv hz
  have hfz : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := hf z
  rw [tensorConj_eq, tensorConj_eq, atUnit_ocut, ← onSecond_mul, onSecond_kron_eq_kronFirst,
    ← Matrix.mul_assoc (onFirst _ _) (kronFirst _ _), onFirst_mul_kronFirst,
    Matrix.mul_assoc (atUnit _ f), ← hcinv, ← Matrix.mul_assoc (atUnit _ f), ← hfz,
    Matrix.mul_assoc (R.leftMul z ⊗ₖ _), onFirst_leftMul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]
  exact kron_one_mul_submatrix z _ _ _

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
