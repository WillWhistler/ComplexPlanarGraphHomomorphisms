module

public import SymPlGH.Evaluation.Odd.Codes.WordCentral
public import SymPlGH.Evaluation.Odd.Codes.FrobWordSwapRegroup

/-!
# The left multiplication by a vector beside the unit of a second word (Section 13)

Section 13.

For an appended word `b ++ a` of codes on their whole spaces, the product of a vector `n` of `b` beside the unit of
`a` with a vector `m ⊗ y` of both parts is `(n m) ⊗ y` (`rightMulM_append_unitRight_mulVec`): the crossing of the
words (`wordSwap`) is multiplicative and carries `n ⊗ 1` to `1 ⊗ n`, where the unit on the first part passes the
second factor (`rightMulM_append_unitLeft`); the crossing is an isometry, so the identity comes back
(`rightMulM_unitRight_mulVec`). On the frame word read along the places this is the left multiplication of a copy
form's word vector by a column of the new word beside the unit of the old word (`leftAction_unitRight_placeMatN`,
`leftAction_unitRight_copyWordVec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
open scoped Matrix Kronecker

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- The vector of an appended word with given vectors on its two parts. -/
abbrev appVec (b a : List σ) (n : F.word b → ℂ) (x : F.word a → ℂ) : F.word (b ++ a) → ℂ :=
  fun q => n (wordAppend _ b a q).1 * x (wordAppend _ b a q).2

/-- The unit of a word, as a vector. -/
abbrev wordUnitVec (a : List σ) : F.word a → ℂ := fun p => mat (F.wordUnit a) p ()

/-- **The product of two vectors of the first part beside the unit of the second.** -/
theorem rightMulM_unitRight_mulVec (b a : List σ) (hc : ∀ s, (F.code s).P = 1) (n m : F.word b → ℂ) :
    rightMulM (F.wordM (b ++ a)) (F.appVec b a m (F.wordUnitVec a)) *ᵥ F.appVec b a n (F.wordUnitVec a) =
      F.appVec b a (rightMulM (F.wordM b) m *ᵥ n) (F.wordUnitVec a) := by
  obtain ⟨C⟩ := F.nonempty_coords
  have hb := F.wordProj_eq_one hc b
  have ha := F.wordProj_eq_one hc a
  have hba := F.wordProj_eq_one hc (b ++ a)
  have hm := wordMul_of_read C (F.wordSwap b a) (wordSwapRead C b a) (read_wordSwap C b a)
  have hR := rightMulM_of_mul (F.wordSwap b a) hm (F.appVec b a m (F.wordUnitVec a))
  have hS : ∀ f : F.word b → ℂ, mat (F.wordSwap b a) *ᵥ F.appVec b a f (F.wordUnitVec a) =
      F.appVec a b (F.wordUnitVec a) f := by
    intro f
    rw [mat_wordSwap_mulVec, hb, Matrix.one_mulVec]
  rw [hS] at hR
  have hU : rightMulM (F.wordM (a ++ b)) (F.appVec a b (F.wordUnitVec a) m) =
      wordKron (1 : Matrix (F.word a) (F.word a) ℂ) (rightMulM (F.wordM b) m) := by
    rw [rightMulM_append_unitLeft, mat_wordUnitRight, ha]
    rfl
  have key : mat (F.wordSwap b a) *ᵥ (rightMulM (F.wordM (b ++ a)) (F.appVec b a m (F.wordUnitVec a)) *ᵥ
      F.appVec b a n (F.wordUnitVec a)) = mat (F.wordSwap b a) *ᵥ
        F.appVec b a (rightMulM (F.wordM b) m *ᵥ n) (F.wordUnitVec a) := by
    rw [Matrix.mulVec_mulVec, ← hR, ← Matrix.mulVec_mulVec, hS, hU, hS, wordKron_mulVec_prod, Matrix.one_mulVec]
  have hiso := wordSwap_adj_mul (F := F) b a
  rw [hba] at hiso
  have e := congrArg (fun v => (mat (F.wordSwap b a))ᴴ *ᵥ v) key
  simp only [Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec] at e
  rwa [← Matrix.mul_assoc, hiso, Matrix.one_mul] at e

/-- The unit of a word is a left unit of the slotwise product, for codes on their whole spaces. -/
theorem rightMulM_mulVec_unitVec (a : List σ) (hc : ∀ s, (F.code s).P = 1) (y : F.word a → ℂ) :
    rightMulM (F.wordM a) y *ᵥ F.wordUnitVec a = y := by
  have hL : frobeniusLeftAction (F.wordM a) (mat (F.wordUnit a)) = 1 :=
    (F.wordM_laws a (F.wordProj_eq_one hc a)).leftUnit
  have h := Fine.leftAction_mul_eq_frobRight_mul (m := F.wordM a) (mat (F.wordUnit a))
    (Matrix.of fun p (_ : Unit) => y p)
  rw [hL, Matrix.one_mul] at h
  ext i
  have e := congrFun (congrFun h i) ()
  simp only [Matrix.of_apply] at e
  rw [e]
  rfl

/-- **The product of a vector of the first part beside the unit of the second with a vector of both parts**:
`(n ⊗ 1)(m ⊗ y) = (n m) ⊗ y`, for codes on their whole spaces. -/
theorem rightMulM_append_unitRight_mulVec (b a : List σ) (hc : ∀ s, (F.code s).P = 1) (n m : F.word b → ℂ)
    (y : F.word a → ℂ) :
    rightMulM (F.wordM (b ++ a)) (F.appVec b a m y) *ᵥ F.appVec b a n (F.wordUnitVec a) =
      F.appVec b a (rightMulM (F.wordM b) m *ᵥ n) y := by
  have hba := F.wordProj_eq_one hc (b ++ a)
  have hb := F.wordProj_eq_one hc b
  have hmy : F.appVec b a m y = fun i => ∑ a', ∑ b', mat (F.wordMul (b ++ a)) i
      ((wordAppend (fun s => (F.code s).H) (b ++ a) (b ++ a)).symm (a', b')) *
        (F.appVec b a m (F.wordUnitVec a) a' * F.appVec b a (F.wordUnitVec b) y b') := by
    funext i
    have h := F.wordMul_append_unitVecs b a m y i
    rw [hba, Matrix.one_mulVec] at h
    exact h.symm
  rw [hmy, rightMulM_wordMul, ← Matrix.mulVec_mulVec, rightMulM_unitRight_mulVec F b a hc n m,
    rightMulM_append_unitLeft, mat_wordUnitRight, hb]
  show wordKron (1 : Matrix (F.word b) (F.word b) ℂ) (rightMulM (F.wordM a) y) *ᵥ _ = _
  rw [wordKron_mulVec_prod, Matrix.one_mulVec, rightMulM_mulVec_unitVec F a hc]

/-- **The left multiplication by a vector of the first part beside the unit of the second** is the left
multiplication of the first part beside the identity of the second, for codes on their whole spaces. -/
theorem leftAction_appCol_unitRight (b a : List σ) (hc : ∀ s, (F.code s).P = 1) (n : Matrix (F.word b) Unit ℂ) :
    frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a n (mat (F.wordUnit a))) =
      wordKron (frobeniusLeftAction (F.wordM b) n) (1 : Matrix (F.word a) (F.word a) ℂ) := by
  refine Fine.ext_of_mul_col fun z => ?_
  have hz : z = ∑ q : F.word b × F.word a, z ((wordAppend _ b a).symm q) () •
      appCol b a (Matrix.single q.1 () 1) (Matrix.single q.2 () 1) := by
    ext p v
    cases v
    rw [Matrix.sum_apply, Finset.sum_eq_single (wordAppend _ b a p)]
    · simp [appCol, Matrix.single_apply]
    · intro q _ hq
      simp only [Matrix.smul_apply, appCol, Matrix.of_apply, Matrix.single_apply, smul_eq_mul]
      by_cases h1 : q.1 = (wordAppend _ b a p).1
      · by_cases h2 : q.2 = (wordAppend _ b a p).2
        · exact absurd (Prod.ext h1 h2) hq
        · simp [h2]
      · simp [h1]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hz, Matrix.mul_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Matrix.mul_smul, Matrix.mul_smul]
  congr 1
  set e1 : Matrix (F.word b) Unit ℂ := Matrix.single q.1 () 1
  set e2 : Matrix (F.word a) Unit ℂ := Matrix.single q.2 () 1
  have hL := Fine.leftAction_mul_eq_frobRight_mul (m := F.wordM (b ++ a))
    (appCol b a n (mat (F.wordUnit a))) (appCol b a e1 e2)
  have hn : (rightMulM (F.wordM b) (fun r => e1 r ()) *ᵥ fun r => n r ()) =
      frobeniusLeftAction (F.wordM b) n *ᵥ fun r => e1 r () := by
    have h := Fine.leftAction_mul_eq_frobRight_mul (m := F.wordM b) n e1
    funext r
    have e := congrFun (congrFun h r) ()
    exact e.symm
  ext p v
  cases v
  calc (frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a n (mat (F.wordUnit a))) * appCol b a e1 e2) p ()
      = (rightMulM (F.wordM (b ++ a)) (F.appVec b a (fun r => e1 r ()) (fun r => e2 r ())) *ᵥ
          F.appVec b a (fun r => n r ()) (F.wordUnitVec a)) p := by
        rw [hL]
        rfl
    _ = F.appVec b a (rightMulM (F.wordM b) (fun r => e1 r ()) *ᵥ fun r => n r ()) (fun r => e2 r ()) p := by
        rw [F.rightMulM_append_unitRight_mulVec b a hc]
    _ = (wordKron (frobeniusLeftAction (F.wordM b) n) (1 : Matrix (F.word a) (F.word a) ℂ) *ᵥ
          F.appVec b a (fun r => e1 r ()) (fun r => e2 r ())) p := by
        have hK := wordKron_mulVec_prod F (frobeniusLeftAction (F.wordM b) n)
          (1 : Matrix (F.word a) (F.word a) ℂ) (fun r => e1 r ()) (fun r => e2 r ())
        rw [show (wordKron (frobeniusLeftAction (F.wordM b) n) (1 : Matrix (F.word a) (F.word a) ℂ) *ᵥ
          F.appVec b a (fun r => e1 r ()) (fun r => e2 r ())) = _ from hK, Matrix.one_mulVec, hn]
    _ = _ := rfl

/-- The reassociation of an appended word beside a carrier. -/
abbrev appRegroup (b a : List σ) (Y : Type) : F.word (b ++ a) × Y ≃ F.word b × (F.word a × Y) :=
  ((wordAppend _ b a).prodCongr (Equiv.refl Y)).trans (Equiv.prodAssoc _ _ Y)

/-- **Centrality at a column of the first part beside the unit of the second, regrouped**: a vector of an appended
word is central at `n ⊗ 1` for the cable of `W` as soon as, regrouped, it is central at `n` for the cable over the
first part of the tensor of the word carrier of the second part with `W`, for codes on their whole spaces. -/
theorem wordCentral_unitRight_of_regroup (b a : List σ) (hc : ∀ s, (F.code s).P = 1) {Y Q : Type} [Fintype Y]
    [DecidableEq Y] (W : F.Carrier Y) (V : Matrix (F.word (b ++ a) × Y) Q ℂ) (n : Matrix (F.word b) Unit ℂ)
    (h : F.WordCentral ((F.codeWordCarrier a).tensor W) b (V.submatrix (F.appRegroup b a Y).symm id) n) :
    F.WordCentral W (b ++ a) V (appCol b a n (mat (F.wordUnit a))) := by
  have hb := F.wordProj_eq_one hc b
  have ha := F.wordProj_eq_one hc a
  have hsub : ∀ {Q' : Type} (A : Matrix (F.word b × (F.word a × Y)) (F.word b × (F.word a × Y)) ℂ)
      (V' : Matrix (F.word (b ++ a) × Y) Q' ℂ),
      A.submatrix (F.appRegroup b a Y) (F.appRegroup b a Y) * V' =
        (A * V'.submatrix (F.appRegroup b a Y).symm id).submatrix (F.appRegroup b a Y) id := by
    intro Q' A V'
    ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
    exact (Fintype.sum_equiv (F.appRegroup b a Y) _ _ (fun k => by simp)).trans rfl
  have hR := cableAct_unitRight_regroup W b a ha (fun r => n r ())
  rw [hb, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_one] at hR
  have hLk : frobeniusLeftAction (F.wordM (b ++ a)) (appCol b a n (mat (F.wordUnit a))) ⊗ₖ (1 : Matrix Y Y ℂ) =
      (frobeniusLeftAction (F.wordM b) n ⊗ₖ (1 : Matrix (F.word a × Y) (F.word a × Y) ℂ)).submatrix
        (F.appRegroup b a Y) (F.appRegroup b a Y) := by
    rw [leftAction_appCol_unitRight F b a hc]
    ext ⟨p, y⟩ ⟨p', y'⟩
    simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, Equiv.prodAssoc_apply, id, Prod.mk.injEq]
    by_cases h1 : (wordAppend _ b a p).2 = (wordAppend _ b a p').2 <;> by_cases h2 : y = y' <;> simp [h1, h2]
  unfold WordCentral at h ⊢
  have hRV : (W.cable (b ++ a))ᴴ * ((1 : Matrix Y Y ℂ) ⊗ₖ rightMulM (F.wordM (b ++ a))
      (fun q => appCol b a n (mat (F.wordUnit a)) q ())) * W.cable (b ++ a) =
        (cableAct ((F.codeWordCarrier a).tensor W) b fun r => n r ()).submatrix (F.appRegroup b a Y)
          (F.appRegroup b a Y) := hR
  rw [hRV, hLk, hsub, hsub]
  unfold cableAct at *
  rw [h]

end FrobCodeFamily

namespace FrameChain

open SymPlGH.Evaluation.Frames FrobCodeFamily CopyFrame SymPlGH.Evaluation.Odd.Fine

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (F : CodeFamily σ) (G : FrobCodeFamily τ) (M : FrobMixedCrossing F.toFrob G) (O : OuterOpening F)
  {b : List (σ ⊕ τ)}

end FrameChain

end SymPlGH.Evaluation.Odd.Codes
