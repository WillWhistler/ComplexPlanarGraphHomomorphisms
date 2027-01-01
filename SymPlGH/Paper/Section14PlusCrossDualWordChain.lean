module

public import SymPlGH.Paper.Section14PlusCrossDualWord

/-! # The typed image of one step in the crossing of a colour and a word -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat)

/-- At the step with word y :: Y the head crossing is typed at the lift before Y,
and the tail crossing is typed at the original right lift. -/
theorem exists_sigma_typedImage_crossChainStep {Y : List (Fin n)} {c y : Fin n}
    (C : OExpr S ([] ++ ([y] ++ [c])) ([c] ++ [y]))
    (M : OExpr S ([] ++ (Y ++ [c])) ([c] ++ Y)) (κ : H) (hc : T.σ c = 1)
    (hC : Expr.Untwisted T.σ C) (hM : Expr.Untwisted T.σ M) :
    ∃ (CS : OExpr R.signature ([] ++ ([T.lo (leftLift T.σ (y :: Y) κ) y] ++ [T.lo (leftLift T.σ Y κ) c]))
          ([T.lo (leftLift T.σ (y :: Y) κ) c] ++ [T.lo (leftLift T.σ (y :: Y) κ) y]))
      (MS : OExpr R.signature ([] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c]))
          ([T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ))),
      (⟨_, _, CS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ Y κ) C hC⟩ ∧
      (⟨_, _, MS⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, LiftedLetters.typedImage I κ M hM⟩ ∧
      (⟨_, _, LiftedLetters.typedImage I κ (crossChainStep C M) ⟨⟨trivial, hM⟩, hC, trivial⟩⟩ :
        Σ u v, OExpr R.signature u v) = ⟨_, _, crossChainStep CS MS⟩ := by
  have ha : leftLift T.σ (y :: Y) κ = (T.σ y)⁻¹ * leftLift T.σ Y κ := by
    simp [leftLift, mul_assoc]
  have h1 : T.word [y, c] (leftLift T.σ [y, c] (leftLift T.σ Y κ)) =
      [T.lo (leftLift T.σ (y :: Y) κ) y, T.lo (leftLift T.σ Y κ) c] := by
    rw [ha]
    simp [LiftedLetters.word, leftLift, hc]
  have h2 : T.word [c, y] (leftLift T.σ [c, y] (leftLift T.σ Y κ)) =
      [T.lo (leftLift T.σ (y :: Y) κ) c, T.lo (leftLift T.σ (y :: Y) κ) y] := by
    rw [ha]
    simp [LiftedLetters.word, leftLift, hc]
  have hl : ∀ ρ : H, leftLift T.σ [c] ρ = ρ := fun ρ => by simp [leftLift, hc]
  have h3 : T.word ([] ++ (Y ++ [c])) (leftLift T.σ ([] ++ (Y ++ [c])) κ) =
      [] ++ (T.word Y (leftLift T.σ Y κ) ++ [T.lo κ c]) := by
    rw [List.nil_append, List.nil_append, T.word_append, leftLift_append, hl, wordPerm_mul_leftLift]
    simp [LiftedLetters.word]
  have h4 : T.word ([c] ++ Y) (leftLift T.σ ([c] ++ Y) κ) =
      [T.lo (leftLift T.σ Y κ) c] ++ T.word Y (leftLift T.σ Y κ) := by
    rw [leftLift_append, hl]
    simp [LiftedLetters.word, hc]
  refine ⟨castSource h1 (castTarget h2 (LiftedLetters.typedImage I (leftLift T.σ Y κ) C hC)),
    castSource h3 (castTarget h4 (LiftedLetters.typedImage I κ M hM)),
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _),
    (Record.Direct.sigma_castSource _ _).trans (Record.Direct.sigma_castTarget _ _), ?_⟩
  unfold crossChainStep
  refine sigma_comp ((sigma_typedImage_tensor I κ (Expr.id [y]) M ⟨trivial, hM⟩).trans
    (sigma_tensor (sigma_id (w' := [T.lo (leftLift T.σ (y :: Y) κ) y]) ?_)
      ((Record.Direct.sigma_castSource h3 _).trans (Record.Direct.sigma_castTarget h4 _)).symm)) ?_
  · rw [leftLift_append, hl, ha]
    simp [LiftedLetters.word, leftLift]
  exact (sigma_typedImage_tensor I κ C (Expr.id Y) ⟨hC, trivial⟩).trans
    (sigma_tensor ((Record.Direct.sigma_castSource h1 _).trans (Record.Direct.sigma_castTarget h2 _)).symm
      (sigma_id rfl))


end SymPlGH.Paper.Section14Record
