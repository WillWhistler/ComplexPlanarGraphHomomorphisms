module

public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCutsOn
public import SymPlGH.Evaluation.Odd.Record.ProjWord

/-!
# A central cut carried through a word to another central cut

Lemma 15.17 (transport through a piece: `h Y = Y k`), Lemma 13.19.

An element `L` of the reference is carried through a passage `c` to an element `L'` when `c (L ⊗ 1) = (1 ⊗ L') c`
(`PassesAs`); passing (`Passes`) is the case `L' = L`. Carrying composes along cables (`passesAs_cable`), so a
family of elements moved letter by letter by maps `τ_a` is carried through a word by the composite of the moves
(`passesAs_word`). When a central `z` is carried through the source word of a bimodule map `f` to `z'`, the cut of
`f` by `z` on the left is its cut by `z'` on the right, `z f = f z'` (`ocut_eq_rcut_of_passesAs`), from the same
identity for the second factor of a tensor product (`otensor_ocut_right_as`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **An element is carried through a passage to another**: `c (L ⊗ I) = (I ⊗ L') c`, in coordinates. -/
def PassesAs {Λ Y : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y]
    (Lz Lz' : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) : Prop :=
  ∀ y v u' w, ∑ u, P.c (y, v) (u, w) * Lz u u' = ∑ v', Lz' v v' * P.c (y, v') (u', w)

section Generic

variable {Λ Y Y' : Type} [Fintype Λ] [DecidableEq Λ] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y']

/-- Passing is being carried to oneself. -/
theorem passesAs_self_iff (Lz : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) : PassesAs Lz Lz P ↔ Passes Lz P :=
  Iff.rfl

/-- A passage carries `Lz` to `Lz'` iff it intertwines `Lz ⊗ 1` and `1 ⊗ Lz'`. -/
theorem passesAs_iff (Lz Lz' : Matrix Λ Λ L.K) (P : RefPassage Λ Y L.K) :
    PassesAs Lz Lz' P ↔ P.c * (Lz ⊗ₖ (1 : Matrix Y Y L.K)) = ((1 : Matrix Y Y L.K) ⊗ₖ Lz') * P.c := by
  constructor
  · intro h
    ext ⟨y, v⟩ ⟨u', w⟩
    rw [mul_kron_one_apply', one_kron_mul_apply]
    exact h y v u' w
  · intro h y v u' w
    have e := congrFun (congrFun h (y, v)) (u', w)
    rw [mul_kron_one_apply', one_kron_mul_apply] at e
    exact e

/-- **The inverse passage carries back**: `(L ⊗ I) c⁻¹ = c⁻¹ (I ⊗ L')`. -/
theorem passesAs_cinv {Lz Lz' : Matrix Λ Λ L.K} {P : RefPassage Λ Y L.K} (h : PassesAs Lz Lz' P) :
    (Lz ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz') := by
  have hc := (passesAs_iff Lz Lz' P).1 h
  calc (Lz ⊗ₖ (1 : Matrix Y Y L.K)) * P.cinv = P.cinv * (P.c * (Lz ⊗ₖ (1 : Matrix Y Y L.K))) * P.cinv := by
        rw [← Matrix.mul_assoc, P.cinv_c, Matrix.one_mul]
    _ = P.cinv * ((1 : Matrix Y Y L.K) ⊗ₖ Lz') := by
        rw [hc, Matrix.mul_assoc, Matrix.mul_assoc, P.c_cinv, Matrix.mul_one]

/-- **Carrying composes along a cable**: carried to `L''` through `P` and then to `L'` through `P'`. -/
theorem passesAs_cable {Lz Lz'' Lz' : Matrix Λ Λ L.K} {P : RefPassage Λ Y L.K} {P' : RefPassage Λ Y' L.K}
    (h : PassesAs Lz Lz'' P) (h' : PassesAs Lz'' Lz' P') : PassesAs Lz Lz' (P.cable P') := by
  intro ⟨y, y'⟩ v u' ⟨w, w'⟩
  simp only [RefPassage.cable_c_apply]
  calc ∑ u, (∑ t, P.c (y, t) (u, w) * P'.c (y', v) (t, w')) * Lz u u'
        = ∑ t, P'.c (y', v) (t, w') * ∑ u, P.c (y, t) (u, w) * Lz u u' := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t, P'.c (y', v) (t, w') * ∑ t', Lz'' t t' * P.c (y, t') (u', w) :=
          Finset.sum_congr rfl fun t _ => congrArg _ (h y t u' w)
    _ = ∑ t', P.c (y, t') (u', w) * ∑ t, P'.c (y', v) (t, w') * Lz'' t t' := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ t', P.c (y, t') (u', w) * ∑ v', Lz' v v' * P'.c (y', v') (t', w') :=
          Finset.sum_congr rfl fun t' _ => congrArg _ (h' y' v t' w')
    _ = ∑ v', Lz' v v' * ∑ t', P.c (y, t') (u', w) * P'.c (y', v') (t', w') := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Generic

/-- The composite of the moves along a word, letter by letter from the left. -/
def wordMove {G : Type} {n : ℕ} (τ : Fin n → G → G) (w : List (Fin n)) (g : G) : G :=
  w.foldl (fun g a => τ a g) g

/-- **Carrying through a one-letter word** is carrying through its letter. -/
theorem passesAs_letter {Λ : Type} [Fintype Λ] [DecidableEq Λ] {n : ℕ} {dim : Fin n → ℕ}
    (P : ∀ a, RefPassage Λ (Fin (dim a)) L.K) {Lz Lz' : Matrix Λ Λ L.K} {a : Fin n} (h : PassesAs Lz Lz' (P a)) :
    PassesAs Lz Lz' (wordPassage P [a]) :=
  passesAs_cable h (passes_trivial Lz')

variable (laws : R.Laws)

/-- **A carried cut passes the second factor of a tensor product**: `f ⊗ (z' f') = z (f ⊗ f')` when the central
`z` is carried to `z'` through the source word of `f` and the value of `f` commutes with left multiplication. -/
theorem otensor_ocut_right_as {u v u' v' : List (Fin R.letters)} {z z' : R.Reg → L.K} (hzc : R.IsCentral z)
    (hz : PassesAs (R.leftMul z) (R.leftMul z') (wordPassage (R.refPassage laws) u)) (f : R.OMap u v)
    (f' : R.OMap u' v')
    (hf : ∀ x, (leftMulR (R.regAlgebra laws) x ⊗ₖ (1 : Matrix (WordIdx R.letterDim v)
        (WordIdx R.letterDim v) L.K)) * atUnit (R.regAlgebra laws) f =
      atUnit (R.regAlgebra laws) f * (leftMulR (R.regAlgebra laws) x ⊗ₖ
        (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K))) :
    otensor laws f (ocut R z' f') = ocut R z (otensor laws f f') := by
  rw [otensor, otensor, tensorNode, tensorNode, R.leftExtend_submatrix laws, R.leftExtend_submatrix laws,
    ocut_leftExtend laws hzc]
  congr 1
  have hcinv := passesAs_cinv hz
  have hfz : (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim v) (WordIdx R.letterDim v) L.K)) *
      atUnit (R.regAlgebra laws) f = atUnit (R.regAlgebra laws) f *
        (R.leftMul z ⊗ₖ (1 : Matrix (WordIdx R.letterDim u) (WordIdx R.letterDim u) L.K)) := hf z
  rw [tensorConj_eq, tensorConj_eq, atUnit_ocut, ← onSecond_mul, onSecond_kron_eq_kronFirst,
    ← Matrix.mul_assoc (onFirst _ _) (kronFirst _ _), onFirst_mul_kronFirst,
    Matrix.mul_assoc (atUnit _ f), ← hcinv, ← Matrix.mul_assoc (atUnit _ f), ← hfz,
    Matrix.mul_assoc (R.leftMul z ⊗ₖ _), onFirst_leftMul, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc]
  exact kron_one_mul_submatrix z _ _ _

variable {laws}

/-- **A cut carried through the source of a bimodule map is its right cut** (Lemma 15.17, `h Y = Y k`): if the central
`z` is carried to `z'` through the source word of `f`, then `z f = f z'`. -/
theorem ocut_eq_rcut_of_passesAs {u v : List (Fin R.letters)} {z z' : R.Reg → L.K} (hz : R.IsCentral z)
    (hpass : PassesAs (R.leftMul z) (R.leftMul z') (wordPassage (R.refPassage laws) u)) (f : R.OMap u v)
    (hf : R.OBimod laws f) : ocut R z f = rcut laws z' f := by
  apply eq_of_heq
  unfold rcut
  rw [otensor_ocut_right_as laws hz hpass f (oid laws []) hf.2.1, otensor_oid_nil laws f hf.1, ocut_ocast]
  exact ((heq_ocast _ _ _).trans (heq_ocast _ _ _)).symm

/-- **The same through one letter**: if the central `z` is carried to `z'` through the passage of the letter `a`, then
`z f = f z'` for every bimodule map `f` out of `a`. -/
theorem ocut_eq_rcut_of_passesAs_letter {a : Fin R.letters} {v : List (Fin R.letters)} {z z' : R.Reg → L.K}
    (hz : R.IsCentral z) (hpass : PassesAs (R.leftMul z) (R.leftMul z') (R.refPassage laws a)) (f : R.OMap [a] v)
    (hf : R.OBimod laws f) : ocut R z f = rcut laws z' f :=
  ocut_eq_rcut_of_passesAs hz (passesAs_letter (R.refPassage laws) hpass) f hf

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
