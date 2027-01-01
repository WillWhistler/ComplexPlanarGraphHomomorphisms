module

public import SymPlGH.Paper.Section14PlusKeyGateEval
public import SymPlGH.Paper.Section14PlusCrossDualWordSingle
public import SymPlGH.Evaluation.Odd.Record.NaturalCompletion
public import SymPlGH.Evaluation.Odd.Record.LiftedReadRows
public import SymPlGH.Evaluation.Odd.Record.Snake

/-!
# The two lifted snake equations for a genuine cup and cap

The plain snake equations hold for the untyped letter datum. An expression
of natural coupons with no readers acts by the completion of its plain
value, so both equations hold at every lift of the typed reference.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace GateValue

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}

/-- The completion of a plain identity on the same boundary word is the identity. -/
theorem eval_of_natural_one (C : GateData T S) {v : List (Fin n)} (e : Expr S v v)
    (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hf : ForcedBy (fun k => ∀ ρ, R.LiftNatural C.laws T.dim T.σ (T.passage C.laws) C.mat C.A ρ k) e)
    (he : Expr.value T.dim C.mat e = 1) :
    eval C e ℓ h rfl = ids C v := by
  refine ext rfl rfl fun ρ => heq_of_eq ?_
  rw [ids_val]
  change T.unitL C.laws C.mat C.A C.readers C.hr ρ e ℓ = _
  have h₁ := T.isOnes_of_forcedBy C.readers C.ha ρ e hf ℓ (C.consistent e ℓ h ρ)
  rw [T.unitL_eq_conjugate C.ha C.ht e hf ρ ℓ h₁, he, conjugate_one]

private theorem sum_idx_three (dim : Fin n → ℕ) (a b c : Fin n) (F : WordIdx dim [a, b, c] → L.K) :
    ∑ j, F j = ∑ i, ∑ y, ∑ z, F (i, (y, (z, ()))) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_unique _

section Plain
variable {D : RecordDatum L} {U : CouponSignature D.letters}

private theorem plain_snake (hs : D.Snake) (a b : Fin D.letters) (hb : b = D.dual a)
    (dim : Fin D.letters → ℕ) (hd : dim = D.letterDim)
    (mat : ∀ k, Matrix (WordIdx dim (U.output k)) (WordIdx dim (U.input k)) L.K)
    (η : Expr U [] [a, b]) (ε : Expr U [b, a] [])
    (hη : HEq (Expr.value dim mat η) (letterCupMat D a))
    (hε : HEq (Expr.value dim mat ε) (letterCapMat D a)) :
    Expr.value dim mat (u := [a]) (v := [a]) (.comp (.tensor η (.id [a]))
        (.tensor (u := [a]) (v := [a]) (u' := [b, a]) (v' := []) (.id [a]) ε)) = 1 ∧
    Expr.value dim mat (u := [b]) (v := [b]) (.comp (.tensor (.id [b]) η)
        (.tensor (u := [b, a]) (v := []) (u' := [b]) (v' := [b]) ε (.id [b]))) = 1 := by
  subst dim b
  simp only [Expr.value, eq_of_heq hη, eq_of_heq hε]
  constructor
  · ext ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩
    erw [Matrix.mul_apply, sum_idx_three D.letterDim a (D.dual a) a]
    simp [Matrix.one_apply, appendEquiv, letterCupMat, letterCapMat]
    rw [← hs.snake_left a x x']
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · ext ⟨y, ⟨⟩⟩ ⟨y', ⟨⟩⟩
    erw [Matrix.mul_apply, sum_idx_three D.letterDim (D.dual a) a (D.dual a)]
    simp [Matrix.one_apply, appendEquiv, letterCupMat, letterCapMat]
    refine (hs.snake_right a y' y).trans ?_
    by_cases h : y = y'
    · subst y'; rfl
    · simp [h, Ne.symm h]

end Plain

section Lift

variable {D : RecordDatum L} {U : CouponSignature D.letters} {J : LiftedLetters R D.letters H}

/-- The first equation supplies the intermediate cancellation in `dualCross_append`;
the second supplies the empty-word cancellation in `dualCross_nil`. -/
theorem eval_snake (C : GateData J U) (hs : D.Snake) (hd : J.dim = D.letterDim)
    (a b : Fin D.letters) (hb : b = D.dual a)
    (η : Expr U [] [a, b]) (ε : Expr U [b, a] [])
    (ℓη : Expr.Labels R.Perms C.readers η) (ℓε : Expr.Labels R.Perms C.readers ε)
    (hη : LabOne η ℓη) (hε : LabOne ε ℓε)
    (pη : wordPerm J.σ [] = wordPerm J.σ [a, b]) (pε : wordPerm J.σ [b, a] = wordPerm J.σ [])
    (fη : ForcedBy (fun k => ∀ ρ, R.LiftNatural C.laws J.dim J.σ (J.passage C.laws) C.mat C.A ρ k) η)
    (fε : ForcedBy (fun k => ∀ ρ, R.LiftNatural C.laws J.dim J.σ (J.passage C.laws) C.mat C.A ρ k) ε)
    (vη : HEq (Expr.value J.dim C.mat η) (letterCupMat D a))
    (vε : HEq (Expr.value J.dim C.mat ε) (letterCapMat D a)) :
    (eval C η ℓη hη pη ⊠ₗ ids C [a] ≫ₗ ids C [a] ⊠ₗ eval C ε ℓε hε pε) = ids C [a] ∧
    (ids C [b] ⊠ₗ eval C η ℓη hη pη ≫ₗ eval C ε ℓε hε pε ⊠ₗ ids C [b]) = ids C [b] := by
  obtain ⟨hl, hr⟩ := plain_snake hs a b hb J.dim hd C.mat η ε vη vε
  constructor
  · have hx := eval_of_natural_one C (v := [a]) (.comp (.tensor η (.id [a]))
        (.tensor (u := [a]) (v := [a]) (u' := [b, a]) (v' := []) (.id [a]) ε))
      (1, (1, ℓη, 1), (1, 1, ℓε)) ⟨rfl, ⟨rfl, hη, rfl⟩, ⟨rfl, rfl, hε⟩⟩
      ⟨⟨fη, trivial⟩, trivial, fε⟩ hl
    have pm : wordPerm J.σ [a] = wordPerm J.σ [a, b, a] := by
      change wordPerm J.σ ([] ++ [a]) = wordPerm J.σ ([a, b] ++ [a])
      rw [wordPerm_append, wordPerm_append, pη]
    erw [eval_comp C _ _ _ _ pm pm.symm, eval_tensor C _ _ _ _ pη rfl, eval_tensor C _ _ _ _ rfl pε,
      eval_id] at hx
    exact hx
  · have hx := eval_of_natural_one C (v := [b]) (.comp (.tensor (.id [b]) η)
        (.tensor (u := [b, a]) (v := []) (u' := [b]) (v' := [b]) ε (.id [b])))
      (1, (1, 1, ℓη), (1, ℓε, 1)) ⟨rfl, ⟨rfl, rfl, hη⟩, ⟨rfl, hε, rfl⟩⟩
      ⟨⟨trivial, fη⟩, fε, trivial⟩ hr
    have pm : wordPerm J.σ [b] = wordPerm J.σ [b, a, b] := by
      change wordPerm J.σ ([b] ++ []) = wordPerm J.σ ([b] ++ [a, b])
      rw [wordPerm_append, wordPerm_append, pη]
    erw [eval_comp C _ _ _ _ pm pm.symm, eval_tensor C _ _ _ _ rfl pη, eval_tensor C _ _ _ _ pε rfl,
      eval_id] at hx
    exact hx

end Lift


end GateValue
end SymPlGH.Paper.StepsDiscs
