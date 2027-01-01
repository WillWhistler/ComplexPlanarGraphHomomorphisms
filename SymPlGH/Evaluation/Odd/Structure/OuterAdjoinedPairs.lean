module

public import SymPlGH.Evaluation.Odd.Structure.OuterOpening

/-!
# The frame of an outer opening with adjoined independent pairs (Section 15)

Lemma 15.16 (the full power `K⁺`, whose factors are independent coordinate slots of the old codes, repetitions
allowed), Lemma 15.17 (independent products and identified slots), and the change of reference of Lemma 15.17 (one
independent old pair is added for each bundle factor to the original old slots, giving the full old power).

For a code family `F` on two sorts and an outer opening `O` of `F`:

* `tupAppendEquiv`: the tuples on appended sorts are the pairs of tuples;
* `pairTupEquiv'`: the tuples of one slot of each sort, `![false, true]`, are the pairs of points;
* `adjoinedSort O p`: the old slots of `O` followed by `p` independent pairs, a slot of sort `false` then a slot of sort
  `true` for each pair, on `O.n + 2 * p + 2` slots (`adjoinedSort_zero`, `adjoinedSort_succ`; one pair is
  `Fin.append O.sort ![false, true]`, `adjoinedSort_one`);
* `adjoinedTupEquiv O p`: `F.Tup (adjoinedSort O p) ≃ F.Tup O.sort × (Fin p → F.X false × F.X true)`, the old tuple
  and the points of the pairs;
* for a finite type `J` of new pairs, `adjoinedTupEquivOf O J e` with `J → F.X false × F.X true`, and
  `adjoinedIota O J e`: the coordinates `ι′ = O.res.ι ⊗ 1` of the frame with the pairs adjoined, the regular
  coordinates of the old slots and all the points of the pairs, an isometry (`adjoinedIota_iso`) with range the old
  regular projection beside the identity on the pairs (`adjoinedIota_range`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Matrix SymPlGH.Evaluation.Frames
open scoped Kronecker

namespace CodeFamilyTuples

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ)

/-- **The tuples on appended sorts are the pairs of tuples.** -/
def tupAppendEquiv {m p : ℕ} (s : Fin m → σ) (t : Fin p → σ) : F.Tup (Fin.append s t) ≃ F.Tup s × F.Tup t where
  toFun τ := (fun i => cast (congrArg F.X (Fin.append_left s t i)) (τ (Fin.castAdd p i)),
    fun j => cast (congrArg F.X (Fin.append_right s t j)) (τ (Fin.natAdd m j)))
  invFun xy := fun k => Fin.addCases (motive := fun k => F.X (Fin.append s t k))
    (fun i => cast (congrArg F.X (Fin.append_left s t i)).symm (xy.1 i))
    (fun j => cast (congrArg F.X (Fin.append_right s t j)).symm (xy.2 j)) k
  left_inv τ := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.addCases_left, cast_cast, cast_eq]
    · simp only [Fin.addCases_right, cast_cast, cast_eq]
  right_inv xy := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [Fin.addCases_left, cast_cast, cast_eq]
    · simp only [Fin.addCases_right, cast_cast, cast_eq]

end CodeFamilyTuples

open CodeFamilyTuples

variable (F : CodeFamily Bool)

/-- **The tuples of one slot of each sort are the pairs of points.** -/
def pairTupEquiv' : F.Tup ![false, true] ≃ F.X false × F.X true :=
  (Fin.consEquiv fun i => F.X (![false, true] i)).symm.trans
    ((Equiv.refl _).prodCongr (Equiv.piUnique fun i : Fin 1 => F.X (![false, true] i.succ)))

/-- **The sorts of an outer opening with `p` independent pairs adjoined**: the old slots, then for each pair a slot of
sort `false` and a slot of sort `true`. -/
def adjoinedSort (O : OuterOpening F) : (p : ℕ) → Fin (O.n + 2 * p + 2) → Bool
  | 0 => O.sort
  | p + 1 => Fin.append (adjoinedSort O p) ![false, true]

/-- Adjoining one more pair appends the sorts `false, true`. -/
theorem adjoinedSort_succ (O : OuterOpening F) (p : ℕ) :
    adjoinedSort F O (p + 1) = Fin.append (adjoinedSort F O p) ![false, true] := rfl

/-- **The tuples of the frame with `p` adjoined pairs**: the old tuple and the points of the pairs. -/
def adjoinedTupEquiv (O : OuterOpening F) :
    (p : ℕ) → F.Tup (adjoinedSort F O p) ≃ F.Tup O.sort × (Fin p → F.X false × F.X true)
  | 0 => (Equiv.prodUnique (F.Tup O.sort) (Fin 0 → F.X false × F.X true)).symm
  | p + 1 => (tupAppendEquiv F (adjoinedSort F O p) ![false, true]).trans
      (((adjoinedTupEquiv O p).prodCongr (pairTupEquiv' F)).trans
        ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr
          ((Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => F.X false × F.X true)))))

/-- **The tuples of the frame with the pairs `J` adjoined**: the old tuple and the points of the pairs. -/
def adjoinedTupEquivOf (O : OuterOpening F) (J : Type) [Fintype J] (e : J ≃ Fin (Fintype.card J)) :
    F.Tup (adjoinedSort F O (Fintype.card J)) ≃ F.Tup O.sort × (J → F.X false × F.X true) :=
  (adjoinedTupEquiv F O (Fintype.card J)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr e.symm (Equiv.refl _)))

variable [∀ b, DecidableEq (F.X b)]

/-- **The coordinates `ι′ = ι ⊗ 1` of the frame with the pairs `J` adjoined**: the regular coordinates `O.res.ι` of the
old slots beside all the points of the pairs. -/
def adjoinedIota (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) :
    Matrix (F.Tup (adjoinedSort F O (Fintype.card J))) (Fin O.k × (J → F.X false × F.X true)) ℂ :=
  (O.res.ι ⊗ₖ (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)).submatrix
    (adjoinedTupEquivOf F O J e) id

/-- The inclusion of the frame with adjoined pairs is an isometry. -/
theorem adjoinedIota_iso (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) :
    (adjoinedIota F O J e)ᴴ * adjoinedIota F O J e = 1 := by
  unfold adjoinedIota
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (adjoinedTupEquivOf F O J e),
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, O.res.iso, Matrix.one_mul,
    Matrix.one_kronecker_one, Matrix.submatrix_id_id]

/-- The range projection of the inclusion with adjoined pairs is the regular projection on the old
    sorts tensored with the identity on the adjoined pairs. -/
theorem adjoinedIota_range (O : OuterOpening F) (J : Type) [Fintype J] [DecidableEq J] (e : J ≃ Fin (Fintype.card J)) :
    adjoinedIota F O J e * (adjoinedIota F O J e)ᴴ =
      ((F.regularProjectionOn O.sort) ⊗ₖ
        (1 : Matrix (J → F.X false × F.X true) (J → F.X false × F.X true) ℂ)).submatrix
        (adjoinedTupEquivOf F O J e) (adjoinedTupEquivOf F O J e) := by
  unfold adjoinedIota
  rw [Matrix.conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, O.res.range,
    Matrix.one_mul]

/-- The adjoined frame with the one-point type of pairs `Unit` is the old frame with one slot of each sort appended:
the instance of `adjoinedIota` at one pair. -/
example (O : OuterOpening F) : adjoinedSort F O (Fintype.card Unit) = Fin.append O.sort ![false, true] := rfl

end SymPlGH.Evaluation.Odd
