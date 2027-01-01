module

public import SymPlGH.Even.Direct.Compile.CompileWordCaps
public import SymPlGH.Even.Direct.Compile.CompileRecipes

/-!
# The genuine cup of a concatenation

Section 14 (the genuine cup of a word) and Lemma 14.37. The cup of `x y` is the cup of `x` followed by
the cup of `y` inserted between `x` and its dual:
`cup_{x y} = (I_x ⊗ cup_y ⊗ I_{xᵛ}) cup_x` (`wordCupSplit`). Both sides are the identity pairing of the
indices (`mapRep_wordCupSplit`), so they have the same value (`value_wordCup_append`). The cup of a word
of the program is therefore computed from the cups of the parts of its node.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open scoped BigOperators

variable {n : ℕ} {S : CouponSignature n} (lo : Letter → Fin n)
  (letterCup : ∀ a : Letter, OExpr S [] [lo a, lo (dualLetter a)])

/-- The source of the split cup word is the letters of `x` followed by the letters of its dual. -/
theorem wordCupSplit_source (x : Word) :
    (x.map lo ++ []) ++ (WordNode.dualWord x).map lo = (x ++ WordNode.dualWord x).map lo := by simp

/-- Regrouping the target of the split cup word. -/
theorem wordCupSplit_target (x y : Word) :
    (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ++ (WordNode.dualWord x).map lo =
      ((x ++ y) ++ WordNode.dualWord (x ++ y)).map lo := by
  simp [List.append_assoc]

/-- **The cup of a concatenation, split at the concatenation**: `(I_x ⊗ cup_y ⊗ I_{xᵛ}) cup_x`. -/
def wordCupSplit (x y : Word) : OExpr S [] (((x ++ y) ++ WordNode.dualWord (x ++ y)).map lo) :=
  castTarget (wordCupSplit_target lo x y)
    (SymPlGH.Evaluation.Odd.Record.Expr.comp (wordCup lo letterCup x)
      (castSource (wordCupSplit_source lo x)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (x.map lo))
            (wordCup lo letterCup y))
          (SymPlGH.Evaluation.Odd.Record.Expr.id ((WordNode.dualWord x).map lo)))))

section Values

variable (dim : Fin n → ℕ) {K : Type} [CommRing K]
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) K)

/-- The letter sum can be transported along equal words. -/
theorem lsum_congr_word {v v' : List (Fin n)} (h : v = v') (H : List ℕ → K) :
    lsum dim v H = lsum dim v' H := by
  subst h
  rfl

/-- The sum over the indices of a concatenation is the double sum over the indices of the parts. -/
theorem lsum_append (u v : List (Fin n)) (H : List ℕ → K) :
    lsum dim (u ++ v) H = lsum dim u fun a => lsum dim v fun b => H (a ++ b) := by
  unfold lsum
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (appendEquiv dim u v) _ _ fun y => ?_
  rw [idxList_append]

/-- The cup condition of a concatenation of lengths `a + b`: on `A B C D` with `|A| = |D| = a` and
`|B| = |C| = b` it is the cup condition of `B C` and of `A D`. -/
theorem cupRep_split (A B C D : List ℕ) (_hA : A.length = D.length) (hB : B.length = C.length) :
    (cupRep (A.length + B.length) (A ++ B ++ C ++ D) [] : K) =
      cupRep B.length (B ++ C) [] * cupRep A.length (A ++ D) [] := by
  unfold cupRep
  have es : A ++ B ++ C ++ D = (A ++ B) ++ (C ++ D) := by simp
  have e1 : (A ++ B ++ C ++ D).drop (A.length + B.length) = C ++ D := by
    rw [es]; exact List.drop_left' (by simp)
  have e2 : (A ++ B ++ C ++ D).take (A.length + B.length) = A ++ B := by
    rw [es]; exact List.take_left' (by simp)
  have e3 : (B ++ C).drop B.length = C := List.drop_left' rfl
  have e4 : (B ++ C).take B.length = B := List.take_left' rfl
  have e5 : (A ++ D).drop A.length = D := List.drop_left' rfl
  have e6 : (A ++ D).take A.length = A := List.take_left' rfl
  rw [e1, e2, e3, e4, e5, e6, List.reverse_append]
  have iff : C ++ D = B.reverse ++ A.reverse ↔ C = B.reverse ∧ D = A.reverse :=
    ⟨fun h => List.append_inj h (by simp [hB]), fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  by_cases h1 : C = B.reverse <;> by_cases h2 : D = A.reverse <;> simp [iff, h1, h2]

/-- A sum over the indices of a word that vanishes off one index. -/
theorem lsum_eq_single (v : List (Fin n)) (y0 : WordIdx dim v) (f : List ℕ → K)
    (h : ∀ y, y ≠ y0 → f (idxList dim v y) = 0) : lsum dim v f = f (idxList dim v y0) := by
  unfold lsum
  rw [Finset.sum_eq_single y0 (fun y _ hy => h y hy) (by simp)]

variable {lo letterCup dim mat}

/-- **The split cup is the identity pairing** of the indices of the concatenation. -/
theorem mapRep_wordCupSplit (cups : ∀ a, MapRep dim mat (letterCup a) (cupRep 1)) (x y : Word) :
    MapRep dim mat (wordCupSplit lo letterCup x y) (cupRep (x ++ y).length) := by
  rw [wordCupSplit, mapRep_castTarget]
  have rep := mapRep_comp (mapRep_wordCup cups x) ((mapRep_castSource (wordCupSplit_source lo x) _ _).mpr
    (mapRep_tensor (mapRep_tensor (mapRep_id (S := S) (dim := dim) (mat := mat) (x.map lo))
      (mapRep_wordCup cups y)) (mapRep_id ((WordNode.dualWord x).map lo))))
  refine rep.congr fun o i => ?_
  have hi : idxList dim ([] : List (Fin n)) i = [] := rfl
  rw [hi]
  -- the output indices `A Q D` on `x`, on the cup of `y` and on the dual of `x`
  have ho := idxList_append dim (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ((WordNode.dualWord x).map lo) o
  rw [idxList_append dim (x.map lo) ((y ++ WordNode.dualWord y).map lo)] at ho
  rw [ho]
  generalize hya : (appendEquiv dim (x.map lo) ((y ++ WordNode.dualWord y).map lo)
    (appendEquiv dim (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ((WordNode.dualWord x).map lo) o).1).1 = ya
  generalize hyq : (appendEquiv dim (x.map lo) ((y ++ WordNode.dualWord y).map lo)
    (appendEquiv dim (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ((WordNode.dualWord x).map lo) o).1).2 = yq
  generalize hyd : (appendEquiv dim (x.map lo ++ (y ++ WordNode.dualWord y).map lo) ((WordNode.dualWord x).map lo) o).2 = yd
  have lA : (idxList dim (x.map lo) ya).length = x.length := by simp [length_idxList]
  have lQ : (idxList dim ((y ++ WordNode.dualWord y).map lo) yq).length = y.length + y.length := by
    simp [length_idxList, length_dualWord]
  have lD : (idxList dim ((WordNode.dualWord x).map lo) yd).length = x.length := by
    simp [length_idxList, length_dualWord]
  generalize hA : idxList dim (x.map lo) ya = A at lA ⊢
  generalize hD : idxList dim ((WordNode.dualWord x).map lo) yd = D at lD ⊢
  generalize hQ : idxList dim ((y ++ WordNode.dualWord y).map lo) yq = Q at lQ ⊢
  -- the middle sum, over `x xᵛ`, has the one term `A D`
  rw [lsum_congr_word dim (show (x ++ WordNode.dualWord x).map lo = x.map lo ++ (WordNode.dualWord x).map lo by simp)]
  have lProgram : (x.map lo).length = x.length := by simp
  have lP0 : (x.map lo ++ ([] : List (Fin n))).length = x.length := by simp
  have lPQ : (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length = x.length + (y.length + y.length) := by
    simp [length_dualWord]
  have t1 : (A ++ Q ++ D).take (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length = A ++ Q := by
    rw [lPQ, ← lA, ← lQ, ← List.length_append]; exact List.take_left' rfl
  have t2 : (A ++ Q ++ D).drop (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length = D := by
    rw [lPQ, ← lA, ← lQ, ← List.length_append]; exact List.drop_left' rfl
  have t3 : (A ++ Q).take (x.map lo).length = A := by rw [lProgram, ← lA]; exact List.take_left' rfl
  have t4 : (A ++ Q).drop (x.map lo).length = Q := by rw [lProgram, ← lA]; exact List.drop_left' rfl
  -- the summand at an index `a d` of `x xᵛ`
  have summand : ∀ a d : List ℕ, a.length = x.length →
      ((if ((A ++ Q ++ D).take (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length).take (x.map lo).length =
            ((a ++ d).take (x.map lo ++ ([] : List (Fin n))).length).take (x.map lo).length then (1 : K) else 0) *
          cupRep y.length (((A ++ Q ++ D).take (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length).drop
            (x.map lo).length) (((a ++ d).take (x.map lo ++ ([] : List (Fin n))).length).drop (x.map lo).length) *
        if (A ++ Q ++ D).drop (x.map lo ++ (y ++ WordNode.dualWord y).map lo).length =
            (a ++ d).drop (x.map lo ++ ([] : List (Fin n))).length then 1 else 0) *
        cupRep x.length (a ++ d) [] =
      (if A = a then 1 else 0) * (if D = d then 1 else 0) * (cupRep y.length Q [] * cupRep x.length (a ++ d) []) := by
    intro a d la
    have s1 : (a ++ d).take (x.map lo ++ ([] : List (Fin n))).length = a := by
      rw [lP0, ← la]; exact List.take_left' rfl
    have s2 : (a ++ d).drop (x.map lo ++ ([] : List (Fin n))).length = d := by
      rw [lP0, ← la]; exact List.drop_left' rfl
    have s3 : a.take (x.map lo).length = a := List.take_of_length_le (by rw [lProgram, la])
    have s4 : a.drop (x.map lo).length = [] := List.drop_eq_nil_of_le (by rw [lProgram, la])
    rw [t1, t2, t3, t4, s1, s2, s3, s4]
    by_cases h1 : A = a <;> by_cases h2 : D = d <;> simp [h1, h2]
  set y0 := (appendEquiv dim (x.map lo) ((WordNode.dualWord x).map lo)).symm (ya, yd) with hy0def
  have hy0 : idxList dim (x.map lo ++ (WordNode.dualWord x).map lo) y0 = A ++ D := by
    rw [idxList_append, hy0def, Equiv.apply_symm_apply, hA, hD]
  rw [lsum_eq_single dim _ y0]
  · rw [hy0, summand A D lA]
    obtain ⟨B, C, rfl, lB, lC⟩ : ∃ B C : List ℕ, Q = B ++ C ∧ B.length = y.length ∧ C.length = y.length :=
      ⟨Q.take y.length, Q.drop y.length, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
    have hlen : (x ++ y).length = A.length + B.length := by simp [lA, lB]
    simp only [↓reduceIte, one_mul]
    rw [hlen, ← List.append_assoc,
      cupRep_split A B C D (by rw [lA, lD]) (by rw [lB, lC]), lB, lA]
  · intro z hz
    rw [idxList_append, summand _ _ (by simp [length_idxList])]
    have hne : ¬ (A = idxList dim (x.map lo) (appendEquiv dim (x.map lo) ((WordNode.dualWord x).map lo) z).1 ∧
        D = idxList dim ((WordNode.dualWord x).map lo) (appendEquiv dim (x.map lo) ((WordNode.dualWord x).map lo) z).2) := by
      rintro ⟨h1, h2⟩
      apply hz
      rw [← hA] at h1
      rw [← hD] at h2
      have e1 := idxList_injective dim _ h1
      have e2 := idxList_injective dim _ h2
      rw [hy0def, Equiv.eq_symm_apply, e1, e2]
    by_cases h1 : A = idxList dim (x.map lo) (appendEquiv dim (x.map lo) ((WordNode.dualWord x).map lo) z).1
    · have h2 : ¬ D = idxList dim ((WordNode.dualWord x).map lo) (appendEquiv dim (x.map lo) ((WordNode.dualWord x).map lo) z).2 := fun h2 => hne ⟨h1, h2⟩
      simp [h2]
    · simp [h1]

/-- **The cup of a concatenation has the value of the split cup.** -/
theorem value_wordCup_append (cups : ∀ a, MapRep dim mat (letterCup a) (cupRep 1)) (x y : Word) :
    SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (wordCup lo letterCup (x ++ y)) =
      SymPlGH.Evaluation.Odd.Record.Expr.value dim mat (wordCupSplit lo letterCup x y) := by
  ext o i
  rw [mapRep_wordCup cups (x ++ y) o i, mapRep_wordCupSplit cups x y o i]

end Values

end SymPlGH.Record.Direct
