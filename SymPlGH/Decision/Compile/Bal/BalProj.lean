module

public import SymPlGH.Decision.Compile.Bal.BalData

/-!
# The flat balancing projections depend only on the letter list

Section 43 (adjacent projections commute by the commuting actions, so the products are associative on
simultaneous ranges). The flat projection of a product of two words
is the sum over the basis of the reference of the Kronecker products of the actions at the join
with the projections of the factors (`flatP_tensor`); it depends only on the letter lists and the
flat projections of the factors. The associator of the balanced products permutes the coordinates
keeping their row-major numbers, so the flat projections of `X (Y Z)` and `(X Y) Z` agree
(`flatP_assoc`). Hence the flat projection of every word is that of the right-nested word on its
letter list (`flatP_eq`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory Matrix MulOpposite
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Compile
open scoped Kronecker

namespace BalData

variable (D : BalData)

/-- The flat projection of a product from the flat projections `PU`, `PV` of the factors with
letter lists `lU`, `lV`. -/
def ptens (lU lV : List ℕ) (PU PV : FM) : FM :=
  ∑ i : Fin D.F.k, fkron (szL D.dimU lU) (szL D.dimU lU) (szL D.dimU lV) (szL D.dimU lV)
    (fmul (szL D.dimU lU) (szL D.dimU lU) (szL D.dimU lU) (D.fR lU i) PU)
    (fmul (szL D.dimU lV) (szL D.dimU lV) (szL D.dimU lV) (D.fL lV i) PV)

/-- The flat balancing projection of a tensor of words is the projection `ptens` built from the
    letter lists and projections of the two words. -/
theorem flatP_tensor (U V : Word ℕ) :
    D.flatP (.tensor U V) = D.ptens (wflatU U) (wflatU V) (D.flatP U) (D.flatP V) := by
  unfold flatP ptens
  rw [show BalObj.bP D.A (.tensor U V) = ∑ i : Fin D.F.k,
      (BalObj.bR D.A U (op (D.F.b i)) * BalObj.bP D.A U) ⊗ₖ
        (BalObj.bL D.A V (D.F.b i) * BalObj.bP D.A V) from rfl, matE_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [D.matE_bnum_kron, matE_mul _ (D.bnum U), matE_mul _ (D.bnum V), ← flatR_eq, ← flatL_eq]
  simp only [flatR, flatL, i.isLt, dite_true, Fin.eta]

/-- The flat projection of `U ⊗ V` depends on `V` only through its letter list and flat projection. -/
theorem flatP_congr_right (U : Word ℕ) {V V' : Word ℕ} (hl : wflatU V = wflatU V')
    (hP : D.flatP V = D.flatP V') : D.flatP (.tensor U V) = D.flatP (.tensor U V') := by
  rw [flatP_tensor, flatP_tensor, hl, hP]

/-- **The associator keeps the flat projection.** -/
theorem flatP_assoc (X Y Z : Word ℕ) :
    D.flatP (.tensor X (.tensor Y Z)) = D.flatP (.tensor (.tensor X Y) Z) := by
  let x : BalObj D.A := ⟨X⟩
  let y : BalObj D.A := ⟨Y⟩
  let z : BalObj D.A := ⟨Z⟩
  have hid : ∀ W : Word ℕ, BalObj.bP D.A W * BalObj.bP D.A W = BalObj.bP D.A W ∧
      (BalObj.bP D.A W)ᴴ = BalObj.bP D.A W := by
    intro W
    let w : BalObj D.A := ⟨W⟩
    refine ⟨?_, ?_⟩
    · rw [← BalObj.bflat_id w, ← BalObj.bflat_comp, Category.comp_id]
    · rw [← BalObj.bflat_id w, ← BalObj.bflat_adjoint, (BalObj.monoidalDagger D.A).adjoint_id]
  have h1 := BalObj.bflat_associator x y z
  have h2 : BalObj.bP D.A (.tensor X (.tensor Y Z)) =
      BalObj.bflat (α_ x y z).hom * (BalObj.bflat (α_ x y z).hom)ᴴ := by
    rw [← BalObj.bflat_adjoint, (BalObj.monoidalDagger D.A).adjoint_associator, ← BalObj.bflat_comp,
      Iso.inv_hom_id, BalObj.bflat_id]
    rfl
  obtain ⟨hidem, hherm⟩ := hid (.tensor (.tensor X Y) Z)
  unfold flatP
  rw [h2, h1]
  change matE _ _ (OrderedCoordinateMatrix.ofEquiv (Equiv.prodAssoc (D.ix X) (D.ix Y) (D.ix Z)) *
      BalObj.bP D.A (.tensor (.tensor X Y) Z) * (OrderedCoordinateMatrix.ofEquiv
        (Equiv.prodAssoc (D.ix X) (D.ix Y) (D.ix Z)) * BalObj.bP D.A (.tensor (.tensor X Y) Z))ᴴ) = _
  rw [conjTranspose_mul, OrderedCoordinateMatrix.ofEquiv_adj, ← Matrix.mul_assoc, hherm,
    Matrix.mul_assoc (OrderedCoordinateMatrix.ofEquiv _), hidem]
  refine (matE_mul_ofEquiv (Equiv.prodAssoc (D.ix X) (D.ix Y) (D.ix Z)).symm
    (D.bnum (.tensor X (.tensor Y Z))) (D.bnum (.tensor X (.tensor Y Z)))
    (D.bnum (.tensor (.tensor X Y) Z)) _ ?_).trans
    (matE_ofEquiv_mul (Equiv.prodAssoc (D.ix X) (D.ix Y) (D.ix Z))
      (D.bnum (.tensor (.tensor X Y) Z)) (D.bnum (.tensor X (.tensor Y Z)))
      (D.bnum (.tensor (.tensor X Y) Z)) _ ?_)
  · rintro ⟨a, b, c⟩
    simp only [Equiv.prodAssoc_symm_apply]
    erw [bnum_tensor, bnum_tensor, bnum_tensor, bnum_tensor]
    simp only [wflatU_tensor, szL_append]; ring
  · rintro ⟨⟨a, b⟩, c⟩
    simp only [Equiv.prodAssoc_apply]
    erw [bnum_tensor, bnum_tensor, bnum_tensor, bnum_tensor]
    simp only [wflatU_tensor, szL_append]; ring

/-- The flat projection of the canonical word of an append is that of the tensor of the canonical
    words. -/
theorem flatP_canon_append : ∀ l₁ l₂ : List ℕ, l₁ ≠ [] → l₂ ≠ [] →
    D.flatP (canonW (l₁ ++ l₂)) = D.flatP (.tensor (canonW l₁) (canonW l₂))
  | [], _, h, _ => absurd rfl h
  | [c], l₂, _, h₂ => by rw [List.singleton_append, canonW_cons h₂]; rfl
  | c :: d :: l, l₂, _, h₂ => by
    have ih := flatP_canon_append (d :: l) l₂ (by simp) h₂
    rw [show c :: d :: l ++ l₂ = c :: (d :: l ++ l₂) from rfl, canonW_cons (by simp),
      flatP_congr_right D _ (by rw [wflatU_canonW _ (by simp), wflatU_tensor, wflatU_canonW _ (by simp),
        wflatU_canonW _ h₂]) ih, flatP_assoc, canonW_cons (l := d :: l) (by simp)]

/-- **The flat projection of a word is that of its letter list.** -/
theorem flatP_eq : ∀ W : Word ℕ, D.flatP W = D.fP (wflatU W)
  | .empty => rfl
  | .letter _ => rfl
  | .tensor U V => by
    rw [flatP_tensor, flatP_eq U, flatP_eq V, wflatU_tensor]
    show _ = D.flatP (canonW (wflatU U ++ wflatU V))
    rw [flatP_canon_append D _ _ (wflatU_ne_nil U) (wflatU_ne_nil V), flatP_tensor,
      wflatU_canonW _ (wflatU_ne_nil U), wflatU_canonW _ (wflatU_ne_nil V)]
    rfl

end BalData

end SymPlGH.Decision.Compile.Bal
