module

public import SymPlGH.Evaluation.Odd.Codes.FrobWordCarrierCable

/-!
# The crossing of two words as a code diagram, and its matrix (Lemma 13.19)

Section 13 (the crossings of the codes), Lemma 13.19 (the cable of a carrier over a word).

`wordSwap w v`: the letters of `v` cross back over `w` one by one, the first first. Its matrix is the cable of the word
carrier of `v` over `w`, on the codes (`mat_wordSwap`): by induction on `v`, the cable of the tensor carrier is the
successive passage of the cables (`Carrier.cable_tensor`), the first letter passing back through `w` is the cable of the
letter (`crossBackPass_eq_cable`), and the identities of the words are absorbed by the diagrams
(`wordProj_crossBackPass`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Codes

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition
open scoped Matrix Kronecker

section Rearrange

variable {H V A B : Type} [Fintype H] [Fintype V] [Fintype A] [Fintype B]

/-- A rearrangement of sums: the identities of the two parts moved onto the other factors. -/
theorem sum_rearrange_left (X : H → V → ℂ) (Ph : H → H → ℂ) (Pv : V → V → ℂ) (Pc : A → ℂ) (Cb : A → H → ℂ)
    (Wq : V → ℂ) :
    ∑ a : A, ∑ h : H, ∑ y : V, Pc a * (∑ h' : H, ∑ y' : V, X h' y' * (Ph h' h * Pv y' y)) * (Cb a h * Wq y) =
      ∑ h' : H, ∑ y' : V, X h' y' * ((∑ a : A, ∑ h : H, Pc a * Ph h' h * Cb a h) * (∑ y : V, Pv y' y * Wq y)) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, a, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, a]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, h', 2, a, 2, h]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h', 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h']; rw [Finset.sum_comm]
  conv_lhs => enter [2, h', 2, y', 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h', 2, y']; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => ?_
  ring

/-- A rearrangement of sums: the passage of the first carrier summed against the identities. -/
theorem sum_rearrange_right (L : H → B → A → ℂ) (X : H → V → ℂ) (Pw : B → ℂ) (Pc : A → ℂ) (Wq : V → ℂ) :
    ∑ x : B, ∑ a : A, ∑ y : V, (∑ h : H, L h x a * X h y) * (Pw x * (Pc a * Wq y)) =
      ∑ h : H, ∑ y : V, X h y * ((∑ x : B, ∑ a : A, L h x a * (Pw x * Pc a)) * Wq y) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  conv_lhs => enter [2, x, 2, a]; rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => enter [2, h, 2, x]; rw [Finset.sum_comm]
  conv_lhs => enter [2, h]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun a _ => ?_
  ring

end Rearrange

namespace FrobCodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : FrobCodeFamily σ)

/-- **The crossing of two words**: the letters of the second word cross back over the first, one by one. -/
def wordSwap (w : List σ) : ∀ v : List σ, (⟨w ++ v⟩ : F.Diag) ⟶ ⟨v ++ w⟩
  | [] => eqToHom (congrArg Diag.mk (List.append_nil w))
  | c :: v => eqToHom (congrArg Diag.mk (List.append_assoc w [c] v).symm) ≫
      ((F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) ≫ F.onRest c (wordSwap w v))

variable {F}

/-- The blocks of the cable of the unit carrier are the identity blocks. -/
theorem cable_unitC_block : ∀ (w : List σ) (a b : F.word w),
    passageBlock ((Carrier.unitC F).cable w) a b = if a = b then 1 else 0
  | [], a, b => by
    rw [Carrier.cable_nil_block]
    exact (ite_eq_left_of_eq_true _ _ (eq_true rfl)).symm
  | s :: w, ⟨u, us⟩, ⟨v, vs⟩ => by
    rw [Carrier.cable_cons_block, Carrier.unitC_pass, coordinateCodeExchange_block, cable_unitC_block w us vs]
    by_cases h₁ : u = v <;> by_cases h₂ : us = vs
    · subst h₁; subst h₂; simp; rfl
    · simp [h₁, h₂]; intro h; exact h₂ (congrArg Prod.snd h)
    · simp [h₁]; intro h; exact h₁ (congrArg Prod.fst h)
    · simp [h₁]; intro h; exact h₁ (congrArg Prod.fst h)

/-- The cable of a code over a word passing back absorbs the identity of the word with the code in front. -/
theorem wordProj_crossBackPass (c : σ) (w : List σ) (a : (F.code c).H) (h' : F.word w) (y : F.word w × (F.code c).H) :
    ∑ a'', ∑ h, (F.code c).P a a'' * F.wordProj w h' h * F.crossBackPass c w (a'', h) y =
      F.crossBackPass c w (a, h') y := by
  have e := congrFun (congrFun (F.wordProj_mul (mat_isDiagram (F.crossBackEnd c w)))
    ((wordHeadEquiv _ c w).symm (a, h'))) ((wordAppend _ w [c]).symm (y.1, (wordHeadEquiv _ c []).symm (y.2, ())))
  rw [Matrix.mul_apply, sum_word_cons] at e
  simp only [wordProj_head_apply] at e
  exact e

variable (F) in
/-- **The matrix of the crossing of two words is the cable of the word carrier of the second over the first**, on the
codes. -/
theorem mat_wordSwap (w : List σ) : ∀ (v : List σ) (pv : F.word v) (pw qw : F.word w) (qv : F.word v),
    mat (F.wordSwap w v) ((wordAppend _ v w).symm (pv, pw)) ((wordAppend _ w v).symm (qw, qv)) =
      ((F.codeWordCarrier v).cable w * (F.wordProj w ⊗ₖ F.wordProj v)) (pv, pw) (qw, qv)
  | [], pv, pw, qw, qv => by
    have hL : mat (F.wordSwap w []) ((wordAppend _ [] w).symm (pv, pw)) ((wordAppend _ w []).symm (qw, qv)) =
        F.wordProj w pw qw := by
      rw [show F.wordSwap w [] = eqToHom (congrArg Diag.mk (List.append_nil w)) ≫ 𝟙 (⟨w⟩ : F.Diag) from
        (Category.comp_id _).symm, mat_eqToHom_comp (List.append_nil w), equivCast_nil]
      show F.wordProj w pw (wordNil _ w ((wordAppend _ w []).symm (qw, qv))) = _
      rw [← wordAppend_nil, Equiv.apply_symm_apply]
    have hc : ∀ (x : F.word w) (u : F.word []),
        (F.codeWordCarrier []).cable w (pv, pw) (x, u) = if pw = x then 1 else 0 := by
      intro x u
      show passageBlock ((Carrier.unitC F).cable w) pw x pv u = _
      rw [cable_unitC_block]
      split_ifs
      · exact one_wordOf_nil pv u
      · rfl
    rw [hL, Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, hc, F.wordProj_nil, one_wordOf_nil, mul_one, ite_mul, zero_mul,
      one_mul]
    rw [Finset.sum_eq_single pw]
    · rw [Finset.sum_eq_single qv (fun h _ hh => absurd (rfl : h = qv) hh)
        (fun hb => absurd (Finset.mem_univ _) hb)]
      simp
    · intro x _ hx
      simp [Ne.symm hx]
    · intro h
      exact absurd (Finset.mem_univ _) h
  | c :: v, ⟨a, pv⟩, pw, qw, ⟨a', qv⟩ => by
    have hK : ∀ (a'' : (F.code c).H) (h : F.word w) (y : F.word v),
        mat (F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag))
          ((wordHeadEquiv _ c (w ++ v)).symm (a'', (wordAppend _ w v).symm (h, y)))
          ((wordAssoc _ w [c] v).symm ((wordAppend _ w (c :: v)).symm (qw, (a', qv)))) =
        F.crossBackPass c w (a'', h) (qw, a') * F.wordProj v y qv := by
      intro a'' h y
      set Q' := (wordAssoc _ w [c] v).symm ((wordAppend _ w (c :: v)).symm (qw, (a', qv)))
      obtain ⟨h1a, h1b, h1c⟩ := wordAppend_assoc (fun s => (F.code s).H) w [c] v Q'
      have hA : wordAppend _ w ([c] ++ v) (wordAssoc _ w [c] v Q') = (qw, (a', qv)) := by
        simp only [Q', Equiv.apply_symm_apply]
        exact Equiv.apply_symm_apply (wordAppend _ w (c :: v)) (qw, (a', qv))
      rw [hA] at h1a h1b h1c
      have hQ1 : (wordAppend _ (w ++ [c]) v Q').1 = (wordAppend _ w [c]).symm (qw, (a', ())) := by
        apply (wordAppend _ w [c]).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h1a h1b
      have hM : wordAppend _ (c :: w) v ((wordHeadEquiv _ c (w ++ v)).symm (a'', (wordAppend _ w v).symm (h, y))) =
          ((a'', h), y) := by
        show ((a'', (wordAppend _ w v ((wordAppend _ w v).symm (h, y))).1),
          (wordAppend _ w v ((wordAppend _ w v).symm (h, y))).2) = _
        rw [Equiv.apply_symm_apply]
      show wordKron (mat (F.crossBackEnd c w)) (F.wordProj v) _ _ = _
      simp only [wordKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
      rw [hM, hQ1, h1c]
      dsimp only
      rfl
    have hL : mat (F.wordSwap w (c :: v)) ((wordAppend _ (c :: v) w).symm ((a, pv), pw))
        ((wordAppend _ w (c :: v)).symm (qw, (a', qv))) =
        ∑ a'', ∑ h, ∑ y, (F.code c).P a a'' *
          (∑ h', ∑ y', (F.codeWordCarrier v).cable w (pv, pw) (h', y') * (F.wordProj w h' h * F.wordProj v y' y)) *
            (F.crossBackPass c w (a'', h) (qw, a') * F.wordProj v y qv) := by
      rw [show (wordAppend _ (c :: v) w).symm ((a, pv), pw) = (a, (wordAppend _ v w).symm (pv, pw)) from rfl]
      rw [show F.wordSwap w (c :: v) = eqToHom (congrArg Diag.mk (List.append_assoc w [c] v).symm) ≫
          ((F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) ≫ F.onRest c (F.wordSwap w v)) from rfl,
        mat_eqToHom_comp (List.append_assoc w [c] v).symm, equivCast_assoc_symm]
      rw [mat_comp]
      show ∑ m, mat (F.onRest c (F.wordSwap w v)) (a, (wordAppend _ v w).symm (pv, pw)) m *
          mat (F.crossBackEnd c w ⊗ₘ 𝟙 (⟨v⟩ : F.Diag)) m
            ((wordAssoc _ w [c] v).symm ((wordAppend _ w (c :: v)).symm (qw, (a', qv)))) = _
      rw [sum_word_cons]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [F.sum_word_append w v]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hK]
      erw [mat_onRest_apply]
      rw [mat_wordSwap w v pv pw h y, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply]
    have hR : ((F.codeWordCarrier (c :: v)).cable w * (F.wordProj w ⊗ₖ F.wordProj (c :: v))) ((a, pv), pw)
        (qw, (a', qv)) =
        ∑ x, ∑ a'', ∑ y, (∑ h, (F.codeLetterCarrier c).cable w (a, h) (x, a'') *
          (F.codeWordCarrier v).cable w (pv, pw) (h, y)) *
            (F.wordProj w x qw * ((F.code c).P a'' a' * F.wordProj v y qv)) := by
      have hct := Carrier.cable_tensor (F.codeLetterCarrier c) (F.codeWordCarrier v) w
      show ∑ xz : F.word w × F.word (c :: v), (F.codeWordCarrier (c :: v)).cable w ((a, pv), pw) xz *
          (F.wordProj w ⊗ₖ F.wordProj (c :: v)) xz (qw, (a', qv)) = _
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sum_word_cons]
      refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun y _ => ?_
      have e := congrFun (congrFun hct ((a, pv), pw)) (x, (a'', y))
      rw [successiveCarrierPassage_apply] at e
      rw [Matrix.kroneckerMap_apply]
      dsimp only
      rw [show F.wordProj (c :: v) ((wordHeadEquiv _ c v).symm (a'', y)) (a', qv) =
        (F.code c).P a'' a' * F.wordProj v y qv from F.wordProj_head_apply c v a'' a' y qv]
      exact congrArg (· * _) e
    rw [hL, hR]
    refine (sum_rearrange_left (fun h' y' => (F.codeWordCarrier v).cable w (pv, pw) (h', y'))
      (fun h' h => F.wordProj w h' h) (fun y' y => F.wordProj v y' y) (fun a'' => (F.code c).P a a'')
      (fun a'' h => F.crossBackPass c w (a'', h) (qw, a')) (fun y => F.wordProj v y qv)).trans ?_
    refine Eq.trans ?_ (sum_rearrange_right (fun h x a'' => (F.codeLetterCarrier c).cable w (a, h) (x, a''))
      (fun h y => (F.codeWordCarrier v).cable w (pv, pw) (h, y)) (fun x => F.wordProj w x qw)
      (fun a'' => (F.code c).P a'' a') (fun y => F.wordProj v y qv)).symm
    refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun y' _ => ?_
    have e1 := wordProj_crossBackPass c w a h' (qw, a')
    have e2 : ∑ y, F.wordProj v y' y * F.wordProj v y qv = F.wordProj v y' qv := by
      have := congrFun (congrFun (F.wordProj_mul (F.isDiagram_wordProj v)) y') qv
      rwa [Matrix.mul_apply] at this
    have e3 : ∑ x, ∑ a'', (F.codeLetterCarrier c).cable w (a, h') (x, a'') * (F.wordProj w x qw * (F.code c).P a'' a') =
        F.crossBackPass c w (a, h') (qw, a') := by
      rw [crossBackPass_eq_cable, Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [Matrix.kroneckerMap_apply]
    simp only [e1, e2, e3]

end FrobCodeFamily

end SymPlGH.Evaluation.Odd.Codes
