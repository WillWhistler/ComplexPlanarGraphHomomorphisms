module

public import SymPlGH.Paper.Section15Lemma1575PrintedT2eDefs
public import SymPlGH.Paper.Section15PiecesT3_1572

/-!
# Lemma 15.75 (T2e): the coordinates of the closure of the last letters from the right

For `T = T₁ T′`, the closure of the letters of `T′` from the right (`closeRightStr`) is the partial trace over the
coordinates of `T′` in the coordinates `numSplit T₁ T′` of the string; so it passes the operators `X ⊗ 1_{T′}` on
either side, and the closure of the letters `y T″` is the closure of `y` after that of `T″`.

* `dwAssoc`, `dwSplit_assoc_symm`: the regrouping of the coordinates of `(T₁ T₂) T₃` as those of `T₁ (T₂ T₃)`;
* `stringSplitRight_eq_numSplit`: the coordinates of `closeRightStr` are those of `numSplit`;
* `closeRightStr_pad_mul`: `X ⊗ 1` on either side passes the closure;
* `closeRightStr_cons`: **the closure of the letters `y T″` from the right is the closure of `y` after that of `T″`**.

Paper: Lemma 15.75 (T2e), *closures in any order*.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open Matrix
open scoped Matrix Kronecker

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid

section Index

variable {q k : ℕ} {ι : Type}

/-- **The regrouping of the coordinates of `(T₁ T₂) T₃` as those of `T₁ (T₂ T₃)`**, letter by letter. -/
def dwAssoc : (A B C : List ι) →
    strType q (doubledWord ((A ++ B) ++ C).length) ≃ strType q (doubledWord (A ++ (B ++ C)).length)
  | [], _, _ => Equiv.refl _
  | _ :: A, B, C => Equiv.prodCongr (Equiv.refl (Fin q)) (Equiv.prodCongr (Equiv.refl (Fin q)) (dwAssoc A B C))

/-- **The regrouping commutes with the splits**: the coordinates `((a, b), c)` of `(T₁ T₂) T₃` are read as
`(a, (b, c))` in `T₁ (T₂ T₃)`. -/
theorem dwSplit_assoc_symm : ∀ (A B C : List ι) (a : strType q (doubledWord A.length))
    (b : strType q (doubledWord B.length)) (c : strType q (doubledWord C.length)),
    dwAssoc A B C ((dwSplit (A ++ B) C).symm ((dwSplit A B).symm (a, b), c)) =
      (dwSplit A (B ++ C)).symm (a, (dwSplit B C).symm (b, c))
  | [], _, _, _, _, _ => rfl
  | x :: A, B, C, ⟨s₁, s₂, a⟩, b, c => by
    have ih := dwSplit_assoc_symm A B C a b c
    exact congrArg (fun t => ((s₁, s₂, t) : strType q (doubledWord (x :: (A ++ (B ++ C))).length))) ih

/-- The coordinates of a string of doubled wires along an equality of lengths, one more doubled wire in front. -/
theorem dwCast_succ {n m : ℕ} (h : n = m)
    (h' : strType q (doubledWord (n + 1)) = strType q (doubledWord (m + 1)))
    (h'' : strType q (doubledWord n) = strType q (doubledWord m)) (s₁ s₂ : Fin q)
    (t : strType q (doubledWord n)) :
    Equiv.cast h' ((s₁, s₂, t) : strType q (doubledWord (n + 1))) =
      ((s₁, s₂, Equiv.cast h'' t) : strType q (doubledWord (m + 1))) := by
  subst h
  rfl

/-- **The split of `closeRightStr` is `dwSplit`**, pointwise. -/
theorem doubledAppend_cast_eq_dwSplit : ∀ (T₁ T' : List ι)
    (h : strType q (doubledWord (T₁ ++ T').length) = strType q (doubledWord (T'.length + T₁.length)))
    (t : strType q (doubledWord (T₁ ++ T').length)),
    doubledAppend T'.length T₁.length (Equiv.cast h t) = dwSplit T₁ T' t
  | [], _, _, _ => rfl
  | x :: T₁, T', h, ⟨s₁, s₂, t⟩ => by
    have hl : (T₁ ++ T').length = T'.length + T₁.length := by rw [List.length_append, Nat.add_comm]
    have h'' : strType q (doubledWord (T₁ ++ T').length) = strType q (doubledWord (T'.length + T₁.length)) := by
      rw [hl]
    have ih := doubledAppend_cast_eq_dwSplit T₁ T' h'' t
    have e := dwCast_succ (q := q) hl h h'' s₁ s₂ t
    rw [e]
    exact congrArg (fun p => (((s₁, s₂, p.1) : strType q (doubledWord (x :: T₁).length)), p.2)) ih

/-- **The coordinates of `closeRightStr` are those of `numSplit`.** -/
theorem stringSplitRight_eq_numSplit (T₁ T' : List ι) :
    stringSplitRight (q := q) (k := k) T₁ T' = numSplit T₁ T' := by
  ext ⟨i, t⟩ <;>
  · simp only [stringSplitRight, numSplit, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply,
      id]
    rw [doubledAppend_cast_eq_dwSplit]

theorem numSplit_symm_apply (A B : List ι) (i : Fin k) (a : strType q (doubledWord A.length))
    (b : strType q (doubledWord B.length)) :
    (numSplit (k := k) A B).symm ((i, a), b) = (i, (dwSplit A B).symm (a, b)) := rfl

/-- **The closure from the right is the partial trace in the coordinates `numSplit`.** -/
theorem closeRightStr_eq_ptrR (T₁ T' : List ι)
    (Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ T').length)) (Fin k × strType q (doubledWord (T₁ ++ T').length)) ℂ) :
    closeRightStr T₁ T' Y =
      SymPlGH.Evaluation.Odd.Codes.ptrR (Y.submatrix (numSplit T₁ T').symm (numSplit T₁ T').symm) := by
  ext a b
  simp only [closeRightStr, SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply,
    stringSplitRight_eq_numSplit]

/-- **An operator `X ⊗ 1` on either side passes the closure of the letters of `T′` from the right.** -/
theorem closeRightStr_pad_mul (T₁ T' : List ι)
    (A B : Matrix (Fin k × strType q (doubledWord T₁.length)) (Fin k × strType q (doubledWord T₁.length)) ℂ)
    (Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ T').length)) (Fin k × strType q (doubledWord (T₁ ++ T').length)) ℂ) :
    closeRightStr T₁ T'
        ((A ⊗ₖ (1 : Matrix (strType q (doubledWord T'.length)) (strType q (doubledWord T'.length)) ℂ)).submatrix
            (numSplit T₁ T') (numSplit T₁ T') * Y *
          (B ⊗ₖ (1 : Matrix (strType q (doubledWord T'.length)) (strType q (doubledWord T'.length)) ℂ)).submatrix
            (numSplit T₁ T') (numSplit T₁ T')) =
      A * closeRightStr T₁ T' Y * B := by
  rw [closeRightStr_eq_ptrR, closeRightStr_eq_ptrR, ← Matrix.submatrix_mul_equiv _ _ _ (numSplit T₁ T').symm _,
    ← Matrix.submatrix_mul_equiv _ _ _ (numSplit T₁ T').symm _]
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [ptrR_mul_kron_one', ptrR_kron_one_mul']

/-- **The closure of the letters `y T″` from the right is the closure of `y` after that of `T″`.** -/
theorem closeRightStr_cons (T₁ : List ι) (y : ι) (ys : List ι)
    (Y : Matrix (Fin k × strType q (doubledWord (T₁ ++ y :: ys).length))
      (Fin k × strType q (doubledWord (T₁ ++ y :: ys).length)) ℂ) :
    closeRightStr T₁ (y :: ys) Y =
      closeRightStr T₁ [y] (closeRightStr (T₁ ++ [y]) ys
        (Y.submatrix (Prod.map id (dwAssoc T₁ [y] ys)) (Prod.map id (dwAssoc T₁ [y] ys)))) := by
  rw [closeRightStr_eq_ptrR, closeRightStr_eq_ptrR, closeRightStr_eq_ptrR]
  ext ⟨i, a⟩ ⟨i', b⟩
  simp only [SymPlGH.Evaluation.Odd.Codes.ptrR, Matrix.of_apply, Matrix.submatrix_apply, numSplit_symm_apply,
    Prod.map_apply, id]
  refine (Fintype.sum_equiv (dwSplit (q := q) [y] ys) _
    (fun p => Y (i, (dwSplit T₁ (y :: ys)).symm (a, (dwSplit [y] ys).symm p))
      (i', (dwSplit T₁ (y :: ys)).symm (b, (dwSplit [y] ys).symm p))) (fun t => by simp)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [dwSplit_assoc_symm, dwSplit_assoc_symm]
  rfl

/-- The split of `T₁` with the empty string, read through the equality of lengths. -/
theorem dwSplit_nil_cast : ∀ (T : List ι)
    (h : strType q (doubledWord T.length) = strType q (doubledWord (T ++ []).length))
    (a : strType q (doubledWord T.length)), dwSplit T [] (Equiv.cast h a) = (a, ())
  | [], _, _ => rfl
  | x :: T, h, ⟨s₁, s₂, a⟩ => by
    have hl : T.length = (T ++ []).length := by rw [List.append_nil]
    have h'' : strType q (doubledWord T.length) = strType q (doubledWord (T ++ []).length) := by rw [← hl]
    have e := dwCast_succ (q := q) hl h h'' s₁ s₂ a
    rw [e]
    have ih := dwSplit_nil_cast T h'' a
    exact congrArg (fun p => (((s₁, s₂, p.1) : strType q (doubledWord (x :: T).length)), p.2)) ih

/-- **The regrouping is the reading along the equality of the lists.** -/
theorem dwAssoc_eq_cast : ∀ (A B C : List ι),
    dwAssoc (q := q) A B C = Equiv.cast (congrArg (fun L : List ι => strType q (doubledWord L.length))
      (List.append_assoc A B C))
  | [], _, _ => by
    ext t
    rfl
  | x :: A, B, C => by
    ext ⟨s₁, s₂, t⟩
    have hl : ((A ++ B) ++ C).length = (A ++ (B ++ C)).length := by rw [List.append_assoc]
    have ih := dwAssoc_eq_cast A B C
    rw [dwCast_succ (q := q) hl _ (congrArg (fun L : List ι => strType q (doubledWord L.length))
      (List.append_assoc A B C)) s₁ s₂ t]
    show ((s₁, s₂, dwAssoc A B C t) : strType q (doubledWord (x :: (A ++ (B ++ C))).length)) = _
    rw [ih]

end Index

end SymPlGH.Paper.Section15Steps
