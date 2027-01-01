module

public import SymPlGH.Even.Direct.WordCupAppend

/-!
# The genuine cap of a concatenation

Section 14 (the genuine cap of a word) and Lemma 14.37. The cap of `x y`, on `yᵛ xᵛ x y`, is the cap of
`x` on the middle `xᵛ x` followed by the cap of `y`: `cap_{x y} = cap_y (I_{yᵛ} ⊗ cap_x ⊗ I_y)`
(`wordCapSplit`). Both sides are the identity pairing of the indices (`mapRep_wordCapSplit`), so they have
the same value (`value_wordCap_append`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCap : ∀ a : Letter, OExpr S [lo (dualLetter a), lo a] [])

/-- Regrouping the source of the split cap word. -/
theorem wordCapSplit_source (x y : Word) :
    ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) ++ y.map lo =
      (WordNode.dualWord (x ++ y) ++ (x ++ y)).map lo := by
  simp [WordNode.dualWord_append, List.append_assoc]

/-- The middle of the split cap word is the letters of the dual of `y` followed by the letters of
    `y`. -/
theorem wordCapSplit_mid (y : Word) :
    ((WordNode.dualWord y).map lo ++ []) ++ y.map lo = (WordNode.dualWord y ++ y).map lo := by simp

/-- **The cap of a concatenation, split at the concatenation**: `cap_y (I_{yᵛ} ⊗ cap_x ⊗ I_y)`. -/
def wordCapSplit (x y : Word) : OExpr S ((WordNode.dualWord (x ++ y) ++ (x ++ y)).map lo) [] :=
  castSource (wordCapSplit_source lo x y)
    (SymPlGH.Evaluation.Odd.Record.Expr.comp
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id ((WordNode.dualWord y).map lo)) (wordCap lo letterCap x))
        (SymPlGH.Evaluation.Odd.Record.Expr.id (y.map lo)))
      (castSource (wordCapSplit_mid lo y).symm (wordCap lo letterCap y)))

section Values

variable (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- The cap condition of a concatenation: on `D Q₁ Q₂ B` with `|D| = |B| = b` and `|Q₁| = |Q₂| = a` it is
the cap condition of `Q₁ Q₂` and of `D B`. -/
theorem capRep_split (D Q₁ Q₂ B : List ℕ) (_hD : D.length = B.length) (hQ : Q₁.length = Q₂.length) :
    (capRep (Q₁.length + D.length) [] (D ++ Q₁ ++ Q₂ ++ B) : K) =
      capRep Q₁.length [] (Q₁ ++ Q₂) * capRep D.length [] (D ++ B) := by
  unfold capRep
  have es : D ++ Q₁ ++ Q₂ ++ B = (D ++ Q₁) ++ (Q₂ ++ B) := by simp
  have e1 : (D ++ Q₁ ++ Q₂ ++ B).drop (Q₁.length + D.length) = Q₂ ++ B := by
    rw [es]; exact List.drop_left' (by simp; omega)
  have e2 : (D ++ Q₁ ++ Q₂ ++ B).take (Q₁.length + D.length) = D ++ Q₁ := by
    rw [es]; exact List.take_left' (by simp; omega)
  have e3 : (Q₁ ++ Q₂).drop Q₁.length = Q₂ := List.drop_left' rfl
  have e4 : (Q₁ ++ Q₂).take Q₁.length = Q₁ := List.take_left' rfl
  have e5 : (D ++ B).drop D.length = B := List.drop_left' rfl
  have e6 : (D ++ B).take D.length = D := List.take_left' rfl
  rw [e1, e2, e3, e4, e5, e6, List.reverse_append]
  have iff : Q₂ ++ B = Q₁.reverse ++ D.reverse ↔ Q₂ = Q₁.reverse ∧ B = D.reverse :=
    ⟨fun h => List.append_inj h (by simp [hQ]), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  by_cases h1 : Q₂ = Q₁.reverse <;> by_cases h2 : B = D.reverse <;> simp [iff, h1, h2]

variable {lo letterCap dim mat}

/-- **The split cap is the identity pairing** of the indices of the concatenation. -/
theorem mapRep_wordCapSplit (caps : ∀ a, MapRep dim mat (letterCap a) (capRep 1)) (x y : Word) :
    MapRep dim mat (wordCapSplit lo letterCap x y) (capRep (x ++ y).length) := by
  rw [wordCapSplit, mapRep_castSource]
  have rep := mapRep_comp (mapRep_tensor (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat)
      ((WordNode.dualWord y).map lo)) (mapRep_wordCap caps x)) (mapRep_id (y.map lo)))
    ((mapRep_castSource (wordCapSplit_mid lo y).symm _ _).mpr (mapRep_wordCap caps y))
  refine rep.congr fun o i => ?_
  have ho : idxList dim ([] : List (Fin n)) o = [] := rfl
  rw [ho]
  -- the input indices `D Q B` on `yᵛ`, on `xᵛ x` and on `y`
  have hi := idxList_append dim ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) (y.map lo) i
  rw [idxList_append dim ((WordNode.dualWord y).map lo) ((WordNode.dualWord x ++ x).map lo)] at hi
  rw [hi]
  generalize hyd : (appendEquiv dim ((WordNode.dualWord y).map lo) ((WordNode.dualWord x ++ x).map lo)
    (appendEquiv dim ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) (y.map lo) i).1).1 = yd
  generalize hyq : (appendEquiv dim ((WordNode.dualWord y).map lo) ((WordNode.dualWord x ++ x).map lo)
    (appendEquiv dim ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo) (y.map lo) i).1).2 = yq
  generalize hyb : (appendEquiv dim ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo)
    (y.map lo) i).2 = yb
  have lD : (idxList dim ((WordNode.dualWord y).map lo) yd).length = y.length := by
    simp [length_idxList, length_dualWord]
  have lQ : (idxList dim ((WordNode.dualWord x ++ x).map lo) yq).length = x.length + x.length := by
    simp [length_idxList, length_dualWord]
  have lB : (idxList dim (y.map lo) yb).length = y.length := by simp [length_idxList]
  generalize hD : idxList dim ((WordNode.dualWord y).map lo) yd = D at lD ⊢
  generalize hB : idxList dim (y.map lo) yb = B at lB ⊢
  generalize hQ : idxList dim ((WordNode.dualWord x ++ x).map lo) yq = Q at lQ ⊢
  have lProgram : ((WordNode.dualWord y).map lo).length = y.length := by simp [length_dualWord]
  have lP0 : ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length = y.length := by
    simp [length_dualWord]
  have lPQ : ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length =
      y.length + (x.length + x.length) := by
    simp [length_dualWord]
  have t1 : (D ++ Q ++ B).take ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length = D ++ Q := by
    rw [lPQ, ← lD, ← lQ, ← List.length_append]; exact List.take_left' rfl
  have t2 : (D ++ Q ++ B).drop ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length = B := by
    rw [lPQ, ← lD, ← lQ, ← List.length_append]; exact List.drop_left' rfl
  have t3 : (D ++ Q).take ((WordNode.dualWord y).map lo).length = D := by rw [lProgram, ← lD]; exact List.take_left' rfl
  have t4 : (D ++ Q).drop ((WordNode.dualWord y).map lo).length = Q := by rw [lProgram, ← lD]; exact List.drop_left' rfl
  -- the summand at an index `a b` of `yᵛ y`
  have summand : ∀ a b : List ℕ, a.length = y.length →
      capRep y.length [] (a ++ b) *
        ((if ((a ++ b).take ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length).take
              ((WordNode.dualWord y).map lo).length =
            ((D ++ Q ++ B).take ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length).take
              ((WordNode.dualWord y).map lo).length then (1 : K) else 0) *
          capRep x.length (((a ++ b).take ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length).drop
            ((WordNode.dualWord y).map lo).length)
            (((D ++ Q ++ B).take ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length).drop
              ((WordNode.dualWord y).map lo).length) *
        if (a ++ b).drop ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length =
            (D ++ Q ++ B).drop ((WordNode.dualWord y).map lo ++ (WordNode.dualWord x ++ x).map lo).length then 1 else 0) =
      (if a = D then 1 else 0) * (if b = B then 1 else 0) * (capRep x.length [] Q * capRep y.length [] (a ++ b)) := by
    intro a b la
    have s1 : (a ++ b).take ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length = a := by
      rw [lP0, ← la]; exact List.take_left' rfl
    have s2 : (a ++ b).drop ((WordNode.dualWord y).map lo ++ ([] : List (Fin n))).length = b := by
      rw [lP0, ← la]; exact List.drop_left' rfl
    have s3 : a.take ((WordNode.dualWord y).map lo).length = a := List.take_of_length_le (by rw [lProgram, la])
    have s4 : a.drop ((WordNode.dualWord y).map lo).length = [] := List.drop_eq_nil_of_le (by rw [lProgram, la])
    rw [t1, t2, t3, t4, s1, s2, s3, s4]
    by_cases h1 : a = D <;> by_cases h2 : b = B <;> simp [h1, h2, mul_comm]
  set y0 : WordIdx dim (((WordNode.dualWord y).map lo ++ []) ++ y.map lo) :=
    DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo ++ []) (y.map lo)).symm
      ((DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo) []).symm (yd, ()) :
        WordIdx dim ((WordNode.dualWord y).map lo ++ [])), yb) with hy0def
  have hy0 : idxList dim (((WordNode.dualWord y).map lo ++ []) ++ y.map lo) y0 = D ++ B := by
    rw [idxList_append, hy0def, Equiv.apply_symm_apply, idxList_append, Equiv.apply_symm_apply, hD, hB]
    simp [idxList]
  rw [lsum_eq_single dim _ y0]
  · rw [hy0, summand D B lD]
    obtain ⟨Q₁, Q₂, rfl, l1, l2⟩ : ∃ Q₁ Q₂ : List ℕ, Q = Q₁ ++ Q₂ ∧ Q₁.length = x.length ∧ Q₂.length = x.length :=
      ⟨Q.take x.length, Q.drop x.length, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
    have hlen : (x ++ y).length = Q₁.length + D.length := by simp [l1, lD]
    simp only [↓reduceIte, one_mul]
    rw [hlen, ← List.append_assoc, capRep_split D Q₁ Q₂ B (by rw [lD, lB]) (by rw [l1, l2]), l1, lD]
  · intro z hz
    rw [idxList_append, idxList_append, summand _ _ (by simp [length_idxList, length_dualWord])]
    have hne : ¬ (idxList dim ((WordNode.dualWord y).map lo)
          (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo) []) (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo ++ [])
            (y.map lo)) z).1).1 = D ∧
        idxList dim (y.map lo) (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo ++ []) (y.map lo)) z).2 = B) := by
      rintro ⟨h1, h2⟩
      apply hz
      rw [← hD] at h1
      rw [← hB] at h2
      have e1 := idxList_injective dim _ h1
      have e2 := idxList_injective dim _ h2
      rw [hy0def, Equiv.eq_symm_apply, Prod.ext_iff]
      refine ⟨?_, e2⟩
      rw [Equiv.eq_symm_apply, Prod.ext_iff]
      exact ⟨e1, rfl⟩
    by_cases h1 : idxList dim ((WordNode.dualWord y).map lo)
        (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo) []) (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo ++ [])
          (y.map lo)) z).1).1 = D
    · have h2 : ¬ idxList dim (y.map lo) (DFunLike.coe (appendEquiv dim ((WordNode.dualWord y).map lo ++ []) (y.map lo)) z).2 = B :=
        fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [idxList, h1]

/-- **The cap of a concatenation has the value of the split cap.** -/
theorem value_wordCap_append (caps : ∀ a, MapRep dim mat (letterCap a) (capRep 1)) (x y : Word) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (wordCap lo letterCap (x ++ y)) =
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (wordCapSplit lo letterCap x y) := by
  ext o i
  rw [mapRep_wordCap caps (x ++ y) o i, mapRep_wordCapSplit caps x y o i]

end Values

end SymPlGH.Record.Direct
