module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalBank

/-!
# The identity of a long word, letter by letter

Lemma 14.37 and Evaluation (Lemma 14.37)Lemma
At the identity labels the identity of a concatenation has the value at the unit of the tensor product
of the identities of the parts (`unitOf_id_append`). Rows depend on the value at the unit only
(`fullRowOf_congr`). So the full row of the identity of `u ++ u'` is the tensor step applied to the full
rows of the identities of `u` and `u'` (`fullRowOf_id_append`). The rows of the identity of a word of the
program are computed by this step along its nodes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {couponOut : Fin R.signature.coupons → R.Perms → SelWord R → SelWord R}

/-- The labels of the identity at `1`. -/
def idLabels (w : List (Fin R.letters)) : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) w) := 1

/-- The labels of a tensor product of identities at `1`. -/
def idTensorLabels (u u' : List (Fin R.letters)) :
    Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) u) (Expr.id u')) := (1,1,1)

/-- The tensor product of two identities is consistent. -/
theorem consistent_idTensor (u u' : List (Fin R.letters)) :
    R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) u) (Expr.id u')) (idTensorLabels u u') := by
  refine ⟨rfl, rfl, ?_⟩
  simp [idTensorLabels, RecordDatum.topLabel]

/-- Acting by the identity on the second factor is the identity. -/
theorem onSecond_one {Λ' Y B : Type} [Fintype Λ'] [DecidableEq Λ'] [DecidableEq Y] [Fintype B] [DecidableEq B] :
    onSecond Y (1 : Matrix (Λ' × B) (Λ' × B) L.K) = 1 := by
  ext ⟨y,p⟩ ⟨y',p'⟩
  simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hy : y = y' <;> by_cases hp : p = p' <;> simp [hy, hp]

/-- **The identity of a concatenation is the tensor product of the identities** at the unit. -/
theorem unitOf_id_append (u u' : List (Fin R.letters)) :
    R.unitOf laws (Expr.id (u ++ u')) (idLabels (u ++ u')) =
      R.unitOf laws (Expr.tensor (Expr.id u) (Expr.id u')) (idTensorLabels u u') := by
  rw [R.unitOf_id laws (u ++ u') (idLabels (u ++ u')) (rfl : idLabels (R := R) (u ++ u') = 1),
    R.unitOf_tensor laws _ _ _ (consistent_idTensor u u')]
  have h1 : atUnit (R.regAlgebra laws) (R.termOf laws (Expr.id (S := R.signature) u) 1) = 1 :=
    R.unitOf_id laws u 1 rfl
  have h2 : atUnit (R.regAlgebra laws) (R.termOf laws (Expr.id (S := R.signature) u') 1) = 1 :=
    R.unitOf_id laws u' 1 rfl
  change 1 = (tensorConj (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (R.termOf laws (Expr.id u) 1)
    (R.termOf laws (Expr.id u') 1)).submatrix _ _
  rw [tensorConj_eq, h1, h2, Matrix.one_mul, onSecond_one, Matrix.mul_one]
  change 1 = (passFirstInv (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u') *
    passFirst (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')).submatrix _ _
  rw [passFirstInv_mul, Matrix.submatrix_one_equiv]

namespace WordLines

variable (W : WordLines M)

/-- Rows depend on the value at the unit only. -/
theorem fullRowOf_congr (hsize : ∀ b, 0 < M.size b) {u v : List (Fin R.letters)} {e e' : Expr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e} {ℓ' : Expr.Labels R.Perms R.readerCount e'}
    (he : R.unitOf laws e ℓ = R.unitOf laws e' ℓ') (h : R.Perms) (su sv : SelWord R) (eu : su.letters = u)
    (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize e ℓ h su sv eu ev c = W.fullRowOf hsize e' ℓ' h su sv eu ev c := by
  unfold fullRowOf trueRow
  rw [he]

/-- **The full row of the identity of a concatenation** (Lemma 14.37, along a reused word): the tensor step
of the full rows of the identities of the parts. -/
theorem fullRowOf_id_append (hsize : ∀ b, 0 < M.size b)
    (u u' : List (Fin R.letters)) (hl : ∀ a ∈ u ++ u', M.isLine a) (h : R.Perms) (su : SelWord R)
    (eu : su.letters = u ++ u')
    (e₁ : SelWord.letters (su.take u.length) = u) (e₂ : SelWord.letters (su.drop u.length) = u')
    (f₁ : (outSel couponOut (Expr.id (S := R.signature) u) 1
      (SelWord.move (R.topLabel (Expr.id (S := R.signature) u') 1 * h) (su.take u.length))).letters = u)
    (f₂ : (outSel couponOut (Expr.id (S := R.signature) u') 1 (SelWord.move h (su.drop u.length))).letters = u')
    (ev : (outSel couponOut (Expr.tensor (Expr.id u) (Expr.id u')) (idTensorLabels u u')
      (SelWord.move h su)).letters = u ++ u') (c : Fin M.blocks) :
    W.fullRowOf hsize (Expr.id (u ++ u')) (idLabels (u ++ u')) h su _ eu ev c =
      ∑ c₁, M.tensMap hsize c₁
        (W.fullRowOf hsize (Expr.id u) 1 (R.topLabel (Expr.id (S := R.signature) u') 1 * h) (su.take u.length) _ e₁ f₁ c₁)
        (W.fullRowOf hsize (Expr.id u') 1 h (su.drop u.length) _ e₂ f₂ c) := by
  rw [W.fullRowOf_congr hsize (unitOf_id_append u u')]
  have lu : ∀ a ∈ u, M.isLine a := fun a ha => hl a (List.mem_append_left _ ha)
  have lu' : ∀ a ∈ u', M.isLine a := fun a ha => hl a (List.mem_append_right _ ha)
  exact W.fullRowOf_tensor hsize (Expr.id u) (Expr.id u') (idTensorLabels u u')
    (consistent_idTensor u u') (keepsSel_id u) (keepsSel_id u') h su eu e₁ e₂ f₁ f₂ ev (lines_of_letters e₁ lu) (lines_of_letters f₁ lu)
    (lines_of_letters f₂ lu') c

/-- Full rows are invariant under retyping the source word of an expression along an equality. -/
theorem fullRowOf_cast_source (hsize : ∀ b, 0 < M.size b) {u u' v : List (Fin R.letters)} (hu : u = u')
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (ℓ' : Expr.Labels R.Perms R.readerCount (hu ▸ e : Expr R.signature u' v)) (hℓ : HEq ℓ' ℓ) (h : R.Perms)
    (su sv : SelWord R) (eu : su.letters = u') (ev : sv.letters = v) (c : Fin M.blocks) :
    W.fullRowOf hsize (hu ▸ e : Expr R.signature u' v) ℓ' h su sv eu ev c =
      W.fullRowOf hsize e ℓ h su sv (eu.trans hu.symm) ev c := by
  subst hu
  cases hℓ
  rfl

/-- Full rows are invariant under retyping the target word of an expression along an equality. -/
theorem fullRowOf_cast_target (hsize : ∀ b, 0 < M.size b) {u v v' : List (Fin R.letters)} (hv : v = v')
    (e : Expr R.signature u v) (ℓ : Expr.Labels R.Perms R.readerCount e)
    (ℓ' : Expr.Labels R.Perms R.readerCount (hv ▸ e : Expr R.signature u v')) (hℓ : HEq ℓ' ℓ) (h : R.Perms)
    (su sv : SelWord R) (eu : su.letters = u) (ev : sv.letters = v') (c : Fin M.blocks) :
    W.fullRowOf hsize (hv ▸ e : Expr R.signature u v') ℓ' h su sv eu ev c =
      W.fullRowOf hsize e ℓ h su sv eu (ev.trans hv.symm) c := by
  subst hv
  cases hℓ
  rfl

end WordLines

end SymPlGH.Evaluation.Odd.Record
