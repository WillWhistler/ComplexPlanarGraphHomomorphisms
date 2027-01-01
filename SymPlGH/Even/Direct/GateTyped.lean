module

public import SymPlGH.Even.Direct.GateRange
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Even.Direct.Typed.TypedWordNodes

/-!
# The typed gate of a letter as the gate shape on the typed letters

Lemma 14.37 (the gate of a letter on the enlarged leg), Lemmas 13.25 and 14.37 (the typed images of the entries at a
right lift: a composite keeps the right lift, the first arm of a tensor product is read at the right lift after the
second arm).

The typed image of the gate `gateY` of a letter `y` at a right lift `ρ` is the gate shape `genGate` on the typed
letters, the typed pieces retyped to shared letters (`exists_sigma_typedImage_gateY`): with `s` the permutation of `y`,
the rails of the input, the letter and the dual rail of the cup at `ρ`, the dual letter and the rails of the output at
`s ρ`. The rails have the trivial permutation and the dual letter the inverse one, so these are the only left lifts in
the gate. Likewise the typed left rail passing the letter is the bent passage `bentPass` of the typed cup, rail and cap
(`exists_sigma_typedImage_leftPass`), the typed bent passage of the dual rail is a `bentPass`
(`exists_sigma_typedImage_rotSnake`), and the typed right rail passing the dual letter is the `strandBent` of the typed
rail cup, bent passage and rail cap (`exists_sigma_typedImage_rightPass`), the strand letters of the two sides at
different lifts.

A property of expressions uniform in their words passes along such equalities (`transfer_sigma`): the squares of the
readers (`SquareProp`), the agreement of two readers on a cup or a cap (`OutEqProp`, `InEqProp`), right inverses
(`RightInvProp`) and the factorization or the vanishing of the readers of the output (`FactorProp`, `KillProp`). So the
squares of the typed passages follow from the reader squares of the typed rails and the diagonal laws of the typed cups
and caps (`exists_typedImage_gateY_pieces`), and the range and the kill of the gate shape (`genGate_selOn_range`,
`genGate_selOn_kill`) hold at the typed gate (`typedImage_gateY_selOn_range`, `typedImage_gateY_selOn_kill`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

/-- **A property of expressions uniform in their words passes along an equality of expressions with their words.** -/
theorem transfer_sigma {n : ℕ} {S : CouponSignature n} (Φ : ∀ u v : List (Fin n), OExpr S u v → Prop)
    {u v u' v' : List (Fin n)} {e : OExpr S u v} {e' : OExpr S u' v'}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u', v', e'⟩) (hΦ : Φ u v e) : Φ u' v' e' := by
  cases h
  exact hΦ

section Props

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The map carries the readers at the positions `p` of its input to those at `q` of its output**, at every
consistent label. -/
def SquareProp (p q : ℕ → Option ℕ) (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → R.unitOf laws e ℓ * R.selAtO laws u p = R.selAtO laws v q * R.unitOf laws e ℓ

/-- **The readers at the positions `p` and `q` of the output agree on the image of the map.** -/
def OutEqProp (p q : ℕ → Option ℕ) (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → R.selAtO laws v p * R.unitOf laws e ℓ = R.selAtO laws v q * R.unitOf laws e ℓ

/-- **The readers at the positions `p` and `q` of the input agree before the map.** -/
def InEqProp (p q : ℕ → Option ℕ) (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → R.unitOf laws e ℓ * R.selAtO laws u p = R.unitOf laws e ℓ * R.selAtO laws u q

/-- **The value of the map has a right inverse** at every consistent label. -/
def RightInvProp (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → ∃ W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
    R.unitOf laws e ℓ * W = 1

/-- **The readers at the positions `p` of the output factor through the map.** -/
def FactorProp (p : ℕ → Option ℕ) (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → ∃ Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
    R.selAtO laws v p * (R.unitOf laws e ℓ * Z) = R.selAtO laws v p

/-- **The readers at the positions `p` of the output kill the map.** -/
def KillProp (p : ℕ → Option ℕ) (u v : List (Fin R.letters)) (e : OExpr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → R.selAtO laws v p * R.unitOf laws e ℓ = 0

end Props

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)])
  (cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] [])

/-- **The typed left rail passing a letter is a bent passage** on the typed letters: at the right lift `κ`, of the
typed cup of the letter, the typed passage of the rail through the dual letter and the typed cap of the letter, the
letter and the input rail at `s⁻¹ κ`, the dual letter and the output rail at `κ` (`s` the permutation of the letter). -/
theorem exists_sigma_typedImage_leftPass (y : Letter) (κ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (h : Expr.Untwisted T.σ (leftPass lo A rot cup cap y))
    (hcu : Expr.Untwisted T.σ (cup y)) (hro : Expr.Untwisted T.σ (rot (dualLetter y)))
    (hca : Expr.Untwisted T.σ (cap y)) {aT a'T rT r'T : Fin R.letters}
    (ha : T.lo ((T.σ (lo y))⁻¹ * κ) (lo y) = aT) (ha' : T.lo κ (lo (dualLetter y)) = a'T)
    (hr : T.lo ((T.σ (lo y))⁻¹ * κ) (lo (A, true)) = rT) (hr' : T.lo κ (lo (A, true)) = r'T) :
    ∃ (cupS : OExpr R.signature [] [aT, a'T]) (rotS : OExpr R.signature [a'T, rT] [r'T, a'T])
      (capS : OExpr R.signature [a'T, aT] []),
      (⟨_, _, cupS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, true), lo y] κ) (cup y) hcu⟩ ∧
        (⟨_, _, rotS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo y] κ) (rot (dualLetter y)) hro⟩ ∧
        (⟨_, _, capS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I κ (cap y) hca⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (leftPass lo A rot cup cap y) h⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, bentPass cupS rotS capS⟩ := by
  have l1 : leftLift T.σ [lo y, lo (dualLetter y)] (leftLift T.σ [lo (A, true), lo y] κ) = (T.σ (lo y))⁻¹ * κ := by
    simp [leftLift, hA1, hmate]
  have l2 : leftLift T.σ [lo (A, true), lo y] κ = (T.σ (lo y))⁻¹ * κ := by
    simp [leftLift, hA1]
  have l3 : leftLift T.σ [lo (dualLetter y), lo (A, true)] (leftLift T.σ [lo y] κ) = κ := by
    simp [leftLift, hA1, hmate]
  have l4 : leftLift T.σ [lo (A, true), lo (dualLetter y)] (leftLift T.σ [lo y] κ) = κ := by
    simp [leftLift, hA1, hmate]
  have l5 : leftLift T.σ [lo (dualLetter y), lo y] κ = κ := by
    simp [leftLift, hmate]
  have l6 : leftLift T.σ [lo y] (leftLift T.σ ([lo (A, true), lo (dualLetter y)] ++ [lo y]) κ) =
      (T.σ (lo y))⁻¹ * κ := by
    simp [leftLift, hA1, hmate]
  have l7 : leftLift T.σ [lo y] κ = (T.σ (lo y))⁻¹ * κ := by
    simp [leftLift]
  have l8 : leftLift T.σ [lo y, lo (A, true)] (leftLift T.σ [] κ) = (T.σ (lo y))⁻¹ * κ := by
    simp [leftLift, hA1]
  have wc : T.word [lo y, lo (dualLetter y)] (leftLift T.σ [lo y, lo (dualLetter y)]
      (leftLift T.σ [lo (A, true), lo y] κ)) = [aT, a'T] := by
    rw [← ha, ← ha']
    simp only [LiftedLetters.word, l1, mul_inv_cancel_left]
  have wri : T.word [lo (dualLetter y), lo (A, true)] (leftLift T.σ [lo (dualLetter y), lo (A, true)]
      (leftLift T.σ [lo y] κ)) = [a'T, rT] := by
    rw [← ha', ← hr]
    simp only [LiftedLetters.word, l3, hmate]
  have wro : T.word [lo (A, true), lo (dualLetter y)] (leftLift T.σ [lo (A, true), lo (dualLetter y)]
      (leftLift T.σ [lo y] κ)) = [r'T, a'T] := by
    rw [← ha', ← hr']
    simp only [LiftedLetters.word, l4, hA1, one_mul]
  have wk : T.word [lo (dualLetter y), lo y] (leftLift T.σ [lo (dualLetter y), lo y] κ) = [a'T, aT] := by
    rw [← ha', ← ha]
    simp only [LiftedLetters.word, l5, hmate]
  refine ⟨castTarget wc (LiftedLetters.typedImage I (leftLift T.σ [lo (A, true), lo y] κ) (cup y) hcu),
    castSource wri (castTarget wro (LiftedLetters.typedImage I (leftLift T.σ [lo y] κ) (rot (dualLetter y)) hro)),
    castSource wk (LiftedLetters.typedImage I κ (cap y) hca), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castSource _ _, ?_⟩
  refine sigma_comp ((sigma_typedImage_tensor I κ (cup y) (SymPlGH.Evaluation.Odd.Record.Expr.id
    [lo (A, true), lo y]) h.1).trans (sigma_tensor (u₁' := []) (v₁' := [aT, a'T]) (u₂' := [rT, aT])
      (v₂' := [rT, aT]) (sigma_castTarget _ _).symm (sigma_id ?_)))
    (sigma_comp ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (dualLetter y), lo (A, true)])
        (v := [lo (A, true), lo (dualLetter y)]) (u' := [lo y]) (v' := [lo y]) (rot (dualLetter y))
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y])) h.2.1).trans (sigma_tensor (u₁' := [aT]) (v₁' := [aT])
          (u₂' := [a'T, rT] ++ [aT]) (v₂' := [r'T, a'T] ++ [aT]) (sigma_id ?_)
      ((sigma_typedImage_tensor I κ (rot (dualLetter y)) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y])
        h.2.1.2).trans (sigma_tensor (u₁' := [a'T, rT]) (v₁' := [r'T, a'T]) (u₂' := [aT]) (v₂' := [aT])
          ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm (sigma_id ?_)))))
      ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo y, lo (A, true)]) (cap y)
        h.2.2).trans (sigma_tensor (u₁' := [aT, r'T]) (v₁' := [aT, r'T]) (u₂' := [a'T, aT]) (v₂' := [])
          (sigma_id ?_) (sigma_castSource _ _).symm)))
  · rw [← ha, ← hr]
    simp only [LiftedLetters.word, l2, hA1, one_mul]
  · rw [← ha]
    simp only [LiftedLetters.word, l6]
  · rw [← ha]
    simp only [LiftedLetters.word, l7]
  · rw [← ha, ← hr']
    simp only [LiftedLetters.word, l8, mul_inv_cancel_left]

/-- **The typed bent passage of the dual rail is a bent passage** on the typed letters: at the right lift `κ`, of the
typed cup of the dual letter, the typed passage of the rail through the letter and the typed cap of the dual letter,
the dual letter and the input rail at `s κ`, the letter and the output rail at `κ`. -/
theorem exists_sigma_typedImage_rotSnake (y : Letter) (κ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹) (h : Expr.Untwisted T.σ (rotSnake lo A rot cup cap y))
    (hcu : Expr.Untwisted T.σ (cupDual lo cup y)) (hro : Expr.Untwisted T.σ (rot y))
    (hca : Expr.Untwisted T.σ (capDual lo cap y)) {aT a'T rT r'T : Fin R.letters}
    (ha : T.lo (T.σ (lo y) * κ) (lo (dualLetter y)) = aT) (ha' : T.lo κ (lo y) = a'T)
    (hr : T.lo (T.σ (lo y) * κ) (lo (A, true)) = rT) (hr' : T.lo κ (lo (A, true)) = r'T) :
    ∃ (cupS : OExpr R.signature [] [aT, a'T]) (rotS : OExpr R.signature [a'T, rT] [r'T, a'T])
      (capS : OExpr R.signature [a'T, aT] []),
      (⟨_, _, cupS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, true), lo (dualLetter y)] κ) (cupDual lo cup y)
            hcu⟩ ∧
        (⟨_, _, rotS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (dualLetter y)] κ) (rot y) hro⟩ ∧
        (⟨_, _, capS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I κ (capDual lo cap y) hca⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (rotSnake lo A rot cup cap y) h⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, bentPass cupS rotS capS⟩ := by
  have l1 : leftLift T.σ [lo (dualLetter y), lo y] (leftLift T.σ [lo (A, true), lo (dualLetter y)] κ) =
      T.σ (lo y) * κ := by
    simp [leftLift, hA1, hmate]
  have l2 : leftLift T.σ [lo (A, true), lo (dualLetter y)] κ = T.σ (lo y) * κ := by
    simp [leftLift, hA1, hmate]
  have l3 : leftLift T.σ [lo y, lo (A, true)] (leftLift T.σ [lo (dualLetter y)] κ) = κ := by
    simp [leftLift, hA1, hmate]
  have l4 : leftLift T.σ [lo (A, true), lo y] (leftLift T.σ [lo (dualLetter y)] κ) = κ := by
    simp [leftLift, hA1, hmate]
  have l5 : leftLift T.σ [lo y, lo (dualLetter y)] κ = κ := by
    simp [leftLift, hmate]
  have l6 : leftLift T.σ [lo (dualLetter y)] (leftLift T.σ ([lo (A, true), lo y] ++ [lo (dualLetter y)]) κ) =
      T.σ (lo y) * κ := by
    simp [leftLift, hA1, hmate]
  have l7 : leftLift T.σ [lo (dualLetter y)] κ = T.σ (lo y) * κ := by
    simp [leftLift, hmate]
  have l8 : leftLift T.σ [lo (dualLetter y), lo (A, true)] (leftLift T.σ [] κ) = T.σ (lo y) * κ := by
    simp [leftLift, hA1, hmate]
  have wc : T.word [lo (dualLetter y), lo y] (leftLift T.σ [lo (dualLetter y), lo y]
      (leftLift T.σ [lo (A, true), lo (dualLetter y)] κ)) = [aT, a'T] := by
    rw [← ha, ← ha']
    simp only [LiftedLetters.word, l1, hmate, inv_mul_cancel_left]
  have wri : T.word [lo y, lo (A, true)] (leftLift T.σ [lo y, lo (A, true)]
      (leftLift T.σ [lo (dualLetter y)] κ)) = [a'T, rT] := by
    rw [← ha', ← hr]
    simp only [LiftedLetters.word, l3]
  have wro : T.word [lo (A, true), lo y] (leftLift T.σ [lo (A, true), lo y]
      (leftLift T.σ [lo (dualLetter y)] κ)) = [r'T, a'T] := by
    rw [← ha', ← hr']
    simp only [LiftedLetters.word, l4, hA1, one_mul]
  have wk : T.word [lo y, lo (dualLetter y)] (leftLift T.σ [lo y, lo (dualLetter y)] κ) = [a'T, aT] := by
    rw [← ha', ← ha]
    simp only [LiftedLetters.word, l5]
  refine ⟨castTarget wc (LiftedLetters.typedImage I (leftLift T.σ [lo (A, true), lo (dualLetter y)] κ)
      (cupDual lo cup y) hcu),
    castSource wri (castTarget wro (LiftedLetters.typedImage I (leftLift T.σ [lo (dualLetter y)] κ) (rot y) hro)),
    castSource wk (LiftedLetters.typedImage I κ (capDual lo cap y) hca), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castSource _ _, ?_⟩
  refine sigma_comp ((sigma_typedImage_tensor I κ (cupDual lo cup y) (SymPlGH.Evaluation.Odd.Record.Expr.id
    [lo (A, true), lo (dualLetter y)]) h.1).trans (sigma_tensor (u₁' := []) (v₁' := [aT, a'T]) (u₂' := [rT, aT])
      (v₂' := [rT, aT]) (sigma_castTarget _ _).symm (sigma_id ?_)))
    (sigma_comp ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y)])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo y, lo (A, true)]) (v := [lo (A, true), lo y])
        (u' := [lo (dualLetter y)]) (v' := [lo (dualLetter y)]) (rot y)
        (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y)])) h.2.1).trans
      (sigma_tensor (u₁' := [aT]) (v₁' := [aT]) (u₂' := [a'T, rT] ++ [aT]) (v₂' := [r'T, a'T] ++ [aT])
        (sigma_id ?_)
        ((sigma_typedImage_tensor I κ (rot y) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y)])
          h.2.1.2).trans (sigma_tensor (u₁' := [a'T, rT]) (v₁' := [r'T, a'T]) (u₂' := [aT]) (v₂' := [aT])
            ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm (sigma_id ?_)))))
      ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (dualLetter y), lo (A, true)])
        (capDual lo cap y) h.2.2).trans (sigma_tensor (u₁' := [aT, r'T]) (v₁' := [aT, r'T]) (u₂' := [a'T, aT])
          (v₂' := []) (sigma_id ?_) (sigma_castSource _ _).symm)))
  · rw [← ha, ← hr]
    simp only [LiftedLetters.word, l2, hA1, one_mul]
  · rw [← ha]
    simp only [LiftedLetters.word, l6]
  · rw [← ha]
    simp only [LiftedLetters.word, l7]
  · rw [← ha, ← hr']
    simp only [LiftedLetters.word, l8, hmate, inv_mul_cancel_left]

/-- **The typed right rail passing the dual letter is a bent passage across the rail** on the typed letters: at the
right lift `κ`, of the typed cup of the rail, the typed bent passage of the dual rail and the typed cap of the rail;
the dual letter, the rails of the output and the dual rail of the cup at `s κ`, the rail of the input and the dual
rail of the cap at `κ`. -/
theorem exists_sigma_typedImage_rightPass (y : Letter) (κ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hA2 : T.σ (lo (A, false)) = 1) (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (h : Expr.Untwisted T.σ (rightPass lo A rot cup cap y)) (hcu : Expr.Untwisted T.σ (cup (A, false)))
    (hX : Expr.Untwisted T.σ (rotSnake lo A rot cup cap y)) (hca : Expr.Untwisted T.σ (cap (A, false)))
    {bT AT A'T rT r'T : Fin R.letters}
    (hb : T.lo (T.σ (lo y) * κ) (lo (dualLetter y)) = bT) (hA : T.lo κ (lo (A, false)) = AT)
    (hA' : T.lo (T.σ (lo y) * κ) (lo (A, false)) = A'T) (hr : T.lo κ (lo (A, true)) = rT)
    (hr' : T.lo (T.σ (lo y) * κ) (lo (A, true)) = r'T) :
    ∃ (cupS : OExpr R.signature [] [A'T, r'T]) (XS : OExpr R.signature [r'T, bT] [bT, rT])
      (capS : OExpr R.signature [rT, AT] []),
      (⟨_, _, cupS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (dualLetter y), lo (A, false)] κ) (cup (A, false))
            hcu⟩ ∧
        (⟨_, _, XS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, false)] κ) (rotSnake lo A rot cup cap y) hX⟩ ∧
        (⟨_, _, capS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I κ (cap (A, false)) hca⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I κ (rightPass lo A rot cup cap y) h⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, strandBent cupS XS capS⟩ := by
  have hA1' : T.σ (lo (dualLetter (A, false))) = 1 := hA1
  have l1 : leftLift T.σ [lo (A, false), lo (dualLetter (A, false))]
      (leftLift T.σ [lo (dualLetter y), lo (A, false)] κ) = T.σ (lo y) * κ := by
    simp [leftLift, hA1', hA2, hmate]
  have l2 : leftLift T.σ [lo (dualLetter y), lo (A, false)] κ = T.σ (lo y) * κ := by
    simp [leftLift, hA2, hmate]
  have l3 : leftLift T.σ [lo (A, true), lo (dualLetter y)] (leftLift T.σ [lo (A, false)] κ) = T.σ (lo y) * κ := by
    simp [leftLift, hA1, hA2, hmate]
  have l4 : leftLift T.σ [lo (dualLetter y), lo (A, true)] (leftLift T.σ [lo (A, false)] κ) = T.σ (lo y) * κ := by
    simp [leftLift, hA1, hA2, hmate]
  have l5 : leftLift T.σ [lo (dualLetter (A, false)), lo (A, false)] κ = κ := by
    simp [leftLift, hA1', hA2]
  have l6 : leftLift T.σ [lo (A, false)] (leftLift T.σ ([lo (dualLetter y), lo (A, true)] ++ [lo (A, false)]) κ) =
      T.σ (lo y) * κ := by
    simp [leftLift, hA1, hA2, hmate]
  have l7 : leftLift T.σ [lo (A, false)] κ = κ := by
    simp [leftLift, hA2]
  have l8 : leftLift T.σ [lo (A, false), lo (dualLetter y)] (leftLift T.σ [] κ) = T.σ (lo y) * κ := by
    simp [leftLift, hA2, hmate]
  have wc : T.word [lo (A, false), lo (dualLetter (A, false))] (leftLift T.σ [lo (A, false), lo (dualLetter (A, false))]
      (leftLift T.σ [lo (dualLetter y), lo (A, false)] κ)) = [A'T, r'T] := by
    rw [← hA', ← hr']
    simp only [LiftedLetters.word, l1, hA2, one_mul]
    rfl
  have wri : T.word [lo (A, true), lo (dualLetter y)] (leftLift T.σ [lo (A, true), lo (dualLetter y)]
      (leftLift T.σ [lo (A, false)] κ)) = [r'T, bT] := by
    rw [← hr', ← hb]
    simp only [LiftedLetters.word, l3, hA1, one_mul]
  have wro : T.word [lo (dualLetter y), lo (A, true)] (leftLift T.σ [lo (dualLetter y), lo (A, true)]
      (leftLift T.σ [lo (A, false)] κ)) = [bT, rT] := by
    rw [← hb, ← hr]
    simp only [LiftedLetters.word, l4, hmate, inv_mul_cancel_left]
  have wk : T.word [lo (dualLetter (A, false)), lo (A, false)] (leftLift T.σ [lo (dualLetter (A, false)), lo (A, false)]
      κ) = [rT, AT] := by
    rw [← hr, ← hA]
    simp only [LiftedLetters.word, l5, hA1', one_mul]
    rfl
  refine ⟨castTarget wc (LiftedLetters.typedImage I (leftLift T.σ [lo (dualLetter y), lo (A, false)] κ)
      (cup (A, false)) hcu),
    castSource wri (castTarget wro (LiftedLetters.typedImage I (leftLift T.σ [lo (A, false)] κ)
      (rotSnake lo A rot cup cap y) hX)),
    castSource wk (LiftedLetters.typedImage I κ (cap (A, false)) hca), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castSource _ _, ?_⟩
  refine sigma_comp ((sigma_typedImage_tensor I κ (cup (A, false)) (SymPlGH.Evaluation.Odd.Record.Expr.id
    [lo (dualLetter y), lo (A, false)]) h.1).trans (sigma_tensor (u₁' := []) (v₁' := [A'T, r'T])
      (u₂' := [bT, AT]) (v₂' := [bT, AT]) (sigma_castTarget _ _).symm (sigma_id ?_)))
    (sigma_comp ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)])
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (u := [lo (A, true), lo (dualLetter y)])
        (v := [lo (dualLetter y), lo (A, true)]) (u' := [lo (A, false)]) (v' := [lo (A, false)])
        (rotSnake lo A rot cup cap y) (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)])) h.2.1).trans
      (sigma_tensor (u₁' := [A'T]) (v₁' := [A'T]) (u₂' := [r'T, bT] ++ [AT]) (v₂' := [bT, rT] ++ [AT])
        (sigma_id ?_)
        ((sigma_typedImage_tensor I κ (rotSnake lo A rot cup cap y)
          (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false)]) h.2.1.2).trans
          (sigma_tensor (u₁' := [r'T, bT]) (v₁' := [bT, rT]) (u₂' := [AT]) (v₂' := [AT])
            ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm (sigma_id ?_)))))
      ((sigma_typedImage_tensor I κ (SymPlGH.Evaluation.Odd.Record.Expr.id [lo (A, false), lo (dualLetter y)])
        (cap (A, false)) h.2.2).trans (sigma_tensor (u₁' := [A'T, bT]) (v₁' := [A'T, bT]) (u₂' := [rT, AT])
          (v₂' := []) (sigma_id ?_) (sigma_castSource _ _).symm)))
  · rw [← hb, ← hA]
    simp only [LiftedLetters.word, l2, hmate, inv_mul_cancel_left]
  · rw [← hA']
    simp only [LiftedLetters.word, l6]
  · rw [← hA]
    simp only [LiftedLetters.word, l7]
  · rw [← hA', ← hb]
    simp only [LiftedLetters.word, l8, hA2, one_mul]

/-- **The typed gate of a letter is the gate shape on the typed letters** Lemmas 13.25 and 14.37: at the right lift
`ρ`, with the rails of the input, the letter and the dual rail of the cup at `ρ`, the dual letter and the rails of the
output at `s ρ`; the pieces are the typed left rail passing the letter, the typed cup of the letter, the typed passage
of the middle rail through the dual letter and the typed right rail passing the dual letter, at their right lifts in
the gate. -/
theorem exists_sigma_typedImage_gateY (y : Letter) (ρ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hA2 : T.σ (lo (A, false)) = 1) (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (h : Expr.Untwisted T.σ (gateY lo A rot cup cap y))
    (hlp : Expr.Untwisted T.σ (leftPass lo A rot cup cap y)) (hcu : Expr.Untwisted T.σ (cup y))
    (hmi : Expr.Untwisted T.σ (rot (dualLetter y))) (hrp : Expr.Untwisted T.σ (rightPass lo A rot cup cap y))
    {yT y'T a₀ a₁ b₀ b₁ : Fin R.letters}
    (hy : T.lo ρ (lo y) = yT) (hy' : T.lo (T.σ (lo y) * ρ) (lo (dualLetter y)) = y'T)
    (ha₀ : T.lo ρ (lo (A, true)) = a₀) (ha₁ : T.lo (T.σ (lo y) * ρ) (lo (A, true)) = a₁)
    (hb₀ : T.lo ρ (lo (A, false)) = b₀) (hb₁ : T.lo (T.σ (lo y) * ρ) (lo (A, false)) = b₁) :
    ∃ (lpS : OExpr R.signature [a₀, yT] [yT, a₁]) (cupS : OExpr R.signature [] [yT, y'T])
      (midS : OExpr R.signature [y'T, a₀] [a₁, y'T]) (rpS : OExpr R.signature [y'T, b₀] [b₁, y'T]),
      (⟨_, _, lpS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ)
            (leftPass lo A rot cup cap y) hlp⟩ ∧
        (⟨_, _, cupS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, true)] (leftLift T.σ [lo (A, false)] ρ)) (cup y)
            hcu⟩ ∧
        (⟨_, _, midS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, false)] ρ) (rot (dualLetter y)) hmi⟩ ∧
        (⟨_, _, rpS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I ρ (rightPass lo A rot cup cap y) hrp⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, genGate lpS cupS midS rpS⟩ := by
  have lμ : leftLift T.σ [lo (A, false)] ρ = ρ := by
    simp [leftLift, hA2]
  have llp : leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ = T.σ (lo y) * ρ := by
    simp [leftLift, hA1, hA2, hmate]
  have wlpIn : T.word [lo (A, true), lo y] (leftLift T.σ [lo (A, true), lo y]
      (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ)) = [a₀, yT] := by
    rw [← ha₀, ← hy, llp]
    simp [LiftedLetters.word, leftLift, hA1]
  have wlpOut : T.word [lo y, lo (A, true)] (leftLift T.σ [lo y, lo (A, true)]
      (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ)) = [yT, a₁] := by
    rw [← ha₁, ← hy, llp]
    simp [LiftedLetters.word, leftLift, hA1]
  have wcup : T.word [lo y, lo (dualLetter y)] (leftLift T.σ [lo y, lo (dualLetter y)]
      (leftLift T.σ [lo (A, true)] (leftLift T.σ [lo (A, false)] ρ))) = [yT, y'T] := by
    rw [← hy, ← hy', lμ]
    simp [LiftedLetters.word, leftLift, hA1, hmate]
  have wmiIn : T.word [lo (dualLetter y), lo (A, true)] (leftLift T.σ [lo (dualLetter y), lo (A, true)]
      (leftLift T.σ [lo (A, false)] ρ)) = [y'T, a₀] := by
    rw [← hy', ← ha₀, lμ]
    simp [LiftedLetters.word, leftLift, hA1, hmate]
  have wmiOut : T.word [lo (A, true), lo (dualLetter y)] (leftLift T.σ [lo (A, true), lo (dualLetter y)]
      (leftLift T.σ [lo (A, false)] ρ)) = [a₁, y'T] := by
    rw [← hy', ← ha₁, lμ]
    simp [LiftedLetters.word, leftLift, hA1, hmate]
  have wrpIn : T.word [lo (dualLetter y), lo (A, false)] (leftLift T.σ [lo (dualLetter y), lo (A, false)] ρ) =
      [y'T, b₀] := by
    rw [← hy', ← hb₀]
    simp [LiftedLetters.word, leftLift, hA2, hmate]
  have wrpOut : T.word [lo (A, false), lo (dualLetter y)] (leftLift T.σ [lo (A, false), lo (dualLetter y)] ρ) =
      [b₁, y'T] := by
    rw [← hy', ← hb₁]
    simp [LiftedLetters.word, leftLift, hA2, hmate]
  refine ⟨castSource wlpIn (castTarget wlpOut (LiftedLetters.typedImage I
      (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ) (leftPass lo A rot cup cap y) hlp)),
    castTarget wcup (LiftedLetters.typedImage I (leftLift T.σ [lo (A, true)] (leftLift T.σ [lo (A, false)] ρ))
      (cup y) hcu),
    castSource wmiIn (castTarget wmiOut (LiftedLetters.typedImage I (leftLift T.σ [lo (A, false)] ρ)
      (rot (dualLetter y)) hmi)),
    castSource wrpIn (castTarget wrpOut (LiftedLetters.typedImage I ρ (rightPass lo A rot cup cap y) hrp)),
    (sigma_castSource _ _).trans (sigma_castTarget _ _), sigma_castTarget _ _,
    (sigma_castSource _ _).trans (sigma_castTarget _ _), (sigma_castSource _ _).trans (sigma_castTarget _ _), ?_⟩
  refine sigma_comp ((sigma_typedImage_tensor I ρ _ _ h.1).trans (sigma_tensor (u₁' := [a₀]) (v₁' := [a₀])
      (u₂' := [a₀] ++ [b₀]) (v₂' := [yT, a₁, y'T] ++ [b₀]) (sigma_id ?_)
      ((sigma_typedImage_tensor I ρ _ _ h.1.2).trans (sigma_tensor (u₁' := [a₀]) (v₁' := [yT, a₁, y'T])
        (u₂' := [b₀]) (v₂' := [b₀])
        (sigma_comp ((sigma_typedImage_tensor I (leftLift T.σ [lo (A, false)] ρ) _ _ h.1.2.1.1).trans
            (sigma_tensor (u₁' := []) (v₁' := [yT, y'T]) (u₂' := [a₀]) (v₂' := [a₀]) (sigma_castTarget _ _).symm
              (sigma_id ?_)))
          ((sigma_typedImage_tensor I (leftLift T.σ [lo (A, false)] ρ) _ _ h.1.2.1.2).trans
            (sigma_tensor (u₁' := [yT]) (v₁' := [yT]) (u₂' := [y'T, a₀]) (v₂' := [a₁, y'T]) (sigma_id ?_)
              ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm)))
        (sigma_id ?_)))))
    ((sigma_typedImage_tensor I ρ _ _ h.2).trans (sigma_tensor (u₁' := [a₀, yT]) (v₁' := [yT, a₁])
      (u₂' := [a₁] ++ [y'T, b₀]) (v₂' := [a₁] ++ [b₁, y'T]) ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm
      ((sigma_typedImage_tensor I ρ _ _ h.2.2).trans (sigma_tensor (u₁' := [a₁]) (v₁' := [a₁])
        (u₂' := [y'T, b₀]) (v₂' := [b₁, y'T]) (sigma_id ?_)
        ((sigma_castSource _ _).trans (sigma_castTarget _ _)).symm))))
  · rw [← ha₀]
    simp [LiftedLetters.word, leftLift, hA1, hA2, hmate]
  · rw [← ha₀, lμ]
    simp [LiftedLetters.word, leftLift, hA1]
  · rw [← hy, lμ]
    simp [LiftedLetters.word, leftLift, hA1, hmate]
  · rw [← hb₀]
    simp [LiftedLetters.word, leftLift, hA2]
  · rw [← ha₁]
    simp [LiftedLetters.word, leftLift, hA1, hA2, hmate]

end Typed

/-! ## The range of the typed gate -/

section TypedGate

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws) (lo : Letter → Fin n) (A : ℕ)
  (rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z])
  (cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)])
  (cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] [])

/-- **The typed gate as the gate shape with the squares of its passages** (Lemmas 14.34 and 14.37): the decomposition
of `exists_sigma_typedImage_gateY`, the gate shape forced, the left rail carrying the reader of the letter at `i`, the
middle and right rails carrying the reader of the dual letter at `j`. The squares of the bent passages come from the
reader squares of the typed rails and the diagonal laws of the typed cups and caps at the slot. -/
theorem exists_typedImage_gateY_pieces (y : Letter) (ρ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hA2 : T.σ (lo (A, false)) = 1) (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (h : Expr.Untwisted T.σ (gateY lo A rot cup cap y))
    (hlp : Expr.Untwisted T.σ (leftPass lo A rot cup cap y)) (hcu : Expr.Untwisted T.σ (cup y))
    (hmi : Expr.Untwisted T.σ (rot (dualLetter y))) (hrp : Expr.Untwisted T.σ (rightPass lo A rot cup cap y))
    (hF : Forced R laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h))
    {yT y'T : Fin R.letters} (hy : T.lo ρ (lo y) = yT) (hy' : T.lo (T.σ (lo y) * ρ) (lo (dualLetter y)) = y'T)
    (i j : ℕ)
    (hcupD : ∀ κ hu, OutEqProp R laws (optPos [some i, none]) (optPos [none, some i]) _ _
      (LiftedLetters.typedImage I κ (cup y) hu))
    (hcapD : ∀ κ hu, InEqProp R laws (optPos [some i, none]) (optPos [none, some i]) _ _
      (LiftedLetters.typedImage I κ (cap y) hu))
    (hcupDualD : ∀ κ hu, OutEqProp R laws (optPos [some j, none]) (optPos [none, some j]) _ _
      (LiftedLetters.typedImage I κ (cupDual lo cup y) hu))
    (hcapDualD : ∀ κ hu, InEqProp R laws (optPos [some j, none]) (optPos [none, some j]) _ _
      (LiftedLetters.typedImage I κ (capDual lo cap y) hu))
    (hrotSq : ∀ z k κ hu, SquareProp R laws (optPos [some k, none]) (optPos [none, some k]) _ _
      (LiftedLetters.typedImage I κ (rot z) hu)) :
    ∃ (lpS : OExpr R.signature [T.lo ρ (lo (A, true)), yT] [yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))])
      (cupS : OExpr R.signature [] [yT, y'T])
      (midS : OExpr R.signature [y'T, T.lo ρ (lo (A, true))] [T.lo (T.σ (lo y) * ρ) (lo (A, true)), y'T])
      (rpS : OExpr R.signature [y'T, T.lo ρ (lo (A, false))] [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]),
      (⟨_, _, lpS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ)
            (leftPass lo A rot cup cap y) hlp⟩ ∧
        (⟨_, _, cupS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, true)] (leftLift T.σ [lo (A, false)] ρ)) (cup y)
            hcu⟩ ∧
        (⟨_, _, midS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I (leftLift T.σ [lo (A, false)] ρ) (rot (dualLetter y)) hmi⟩ ∧
        (⟨_, _, rpS⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, LiftedLetters.typedImage I ρ (rightPass lo A rot cup cap y) hrp⟩ ∧
        (⟨_, _, LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h⟩ : Σ u v, OExpr R.signature u v) =
          ⟨_, _, genGate lpS cupS midS rpS⟩ ∧ Forced R laws (genGate lpS cupS midS rpS) ∧
        SquareProp R laws (optPos [none, some i]) (optPos [some i, none]) _ _ lpS ∧
        SquareProp R laws (optPos [some j, none]) (optPos [none, some j]) _ _ midS ∧
        SquareProp R laws (optPos [some j, none]) (optPos [none, some j]) _ _ rpS := by
  obtain ⟨lpS, cupS, midS, rpS, hlpS, hcupS, hmidS, hrpS, hgate⟩ :=
    exists_sigma_typedImage_gateY I lo A rot cup cap y ρ hA1 hA2 hmate h hlp hcu hmi hrp hy hy' rfl rfl rfl rfl
  have hFg : Forced R laws (genGate lpS cupS midS rpS) := transfer_sigma (fun _ _ e => Forced R laws e) hgate hF
  have hFg' := hFg
  obtain ⟨-, hFlp, -, hFrp⟩ := hFg'
  have llp : leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ = T.σ (lo y) * ρ := by
    simp [leftLift, hA1, hA2, hmate]
  have lμ : leftLift T.σ [lo (A, false)] ρ = ρ := by
    simp [leftLift, hA2]
  -- the left rail passing the letter
  obtain ⟨cupL, rotL, capL, hc_l, hrL, hkL, hbL⟩ := exists_sigma_typedImage_leftPass I lo A rot cup cap y
    (leftLift T.σ ([lo (A, true)] ++ [lo (A, false), lo (dualLetter y)]) ρ) hA1 hmate hlp hlp.1.1 hlp.2.1.2.1
    hlp.2.2.2 (aT := yT) (a'T := y'T) (rT := T.lo ρ (lo (A, true))) (r'T := T.lo (T.σ (lo y) * ρ) (lo (A, true)))
    (by rw [llp, inv_mul_cancel_left]; exact hy) (by rw [llp]; exact hy') (by rw [llp, inv_mul_cancel_left])
    (by rw [llp])
  have hFbL : Forced R laws (bentPass cupL rotL capL) :=
    transfer_sigma (fun _ _ e => Forced R laws e) hbL (transfer_sigma (fun _ _ e => Forced R laws e) hlpS hFlp)
  have sqL : SquareProp R laws (optPos [none, some i]) (optPos [some i, none]) _ _ (bentPass cupL rotL capL) :=
    fun ℓ hc => R.bentPass_square laws cupL rotL capL ℓ hc hFbL i
      (transfer_sigma (OutEqProp R laws (optPos [some i, none]) (optPos [none, some i])) hc_l.symm (hcupD _ _))
      (transfer_sigma (InEqProp R laws (optPos [some i, none]) (optPos [none, some i])) hkL.symm (hcapD _ _))
      (transfer_sigma (SquareProp R laws (optPos [some i, none]) (optPos [none, some i])) hrL.symm
        (hrotSq _ i _ _))
  -- the right rail passing the dual letter
  obtain ⟨cupA, XS, capA, hcA, hXS, hkA, hbR⟩ := exists_sigma_typedImage_rightPass I lo A rot cup cap y ρ hA1 hA2
    hmate hrp hrp.1.1 hrp.2.1.2.1 hrp.2.2.2 (bT := y'T) (AT := T.lo ρ (lo (A, false)))
    (A'T := T.lo (T.σ (lo y) * ρ) (lo (A, false))) (rT := T.lo ρ (lo (A, true)))
    (r'T := T.lo (T.σ (lo y) * ρ) (lo (A, true))) hy' rfl rfl rfl rfl
  have hFsb : Forced R laws (strandBent cupA XS capA) :=
    transfer_sigma (fun _ _ e => Forced R laws e) hbR (transfer_sigma (fun _ _ e => Forced R laws e) hrpS hFrp)
  have hFsb' := hFsb
  obtain ⟨⟨-, -⟩, ⟨-, hFX, -⟩, -, -⟩ := hFsb'
  obtain ⟨cupD, rotY, capD, hcD, hrY, hkD, hbX⟩ := exists_sigma_typedImage_rotSnake I lo A rot cup cap y
    (leftLift T.σ [lo (A, false)] ρ) hA1 hmate hrp.2.1.2.1 hrp.2.1.2.1.1.1 hrp.2.1.2.1.2.1.2.1 hrp.2.1.2.1.2.2.2
    (aT := y'T) (a'T := yT) (rT := T.lo (T.σ (lo y) * ρ) (lo (A, true))) (r'T := T.lo ρ (lo (A, true)))
    (by rw [lμ]; exact hy') (by rw [lμ]; exact hy) (by rw [lμ]) (by rw [lμ])
  have hFbX : Forced R laws (bentPass cupD rotY capD) :=
    transfer_sigma (fun _ _ e => Forced R laws e) hbX (transfer_sigma (fun _ _ e => Forced R laws e) hXS hFX)
  have sqX : SquareProp R laws (optPos [none, some j]) (optPos [some j, none]) _ _ (bentPass cupD rotY capD) :=
    fun ℓ hc => R.bentPass_square laws cupD rotY capD ℓ hc hFbX j
      (transfer_sigma (OutEqProp R laws (optPos [some j, none]) (optPos [none, some j])) hcD.symm (hcupDualD _ _))
      (transfer_sigma (InEqProp R laws (optPos [some j, none]) (optPos [none, some j])) hkD.symm (hcapDualD _ _))
      (transfer_sigma (SquareProp R laws (optPos [some j, none]) (optPos [none, some j])) hrY.symm
        (hrotSq _ j _ _))
  have sqXS : SquareProp R laws (optPos [none, some j]) (optPos [some j, none]) _ _ XS :=
    transfer_sigma (SquareProp R laws (optPos [none, some j]) (optPos [some j, none])) (hXS.trans hbX).symm sqX
  have sqR : SquareProp R laws (optPos [some j, none]) (optPos [none, some j]) _ _ (strandBent cupA XS capA) :=
    fun ℓ hc => R.strandBent_square laws cupA XS capA ℓ hc hFsb j sqXS
  exact ⟨lpS, cupS, midS, rpS, hlpS, hcupS, hmidS, hrpS, hgate, hFg,
    transfer_sigma (SquareProp R laws (optPos [none, some i]) (optPos [some i, none])) (hlpS.trans hbL).symm sqL,
    transfer_sigma (SquareProp R laws (optPos [some j, none]) (optPos [none, some j])) hmidS.symm
      (hrotSq _ j _ _),
    transfer_sigma (SquareProp R laws (optPos [some j, none]) (optPos [none, some j])) (hrpS.trans hbR).symm sqR⟩

/-- **The gate covers the readers at the typed gate** (Lemma 14.37): the summed readers of the selected words of the
output of the typed gate, with the letter at the slot `sf` and the dual letter at the slot `sd`, factor through the
gate. From the pieces of `exists_typedImage_gateY_pieces`, the factorization of the readers of the typed cup word at
`(sf, sd)` through the typed cup and right inverses of the typed passages. -/
theorem typedImage_gateY_selOn_range (y : Letter) (ρ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hA2 : T.σ (lo (A, false)) = 1) (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (h : Expr.Untwisted T.σ (gateY lo A rot cup cap y))
    (hlp : Expr.Untwisted T.σ (leftPass lo A rot cup cap y)) (hcu : Expr.Untwisted T.σ (cup y))
    (hmi : Expr.Untwisted T.σ (rot (dualLetter y))) (hrp : Expr.Untwisted T.σ (rightPass lo A rot cup cap y))
    (hF : Forced R laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h))
    {yT y'T : Fin R.letters} (hy : T.lo ρ (lo y) = yT) (hy' : T.lo (T.σ (lo y) * ρ) (lo (dualLetter y)) = y'T)
    (sf : Fin (R.readerCount yT)) (sd : Fin (R.readerCount y'T))
    (hcupD : ∀ κ hu, OutEqProp R laws (optPos [some sf.val, none]) (optPos [none, some sf.val]) _ _
      (LiftedLetters.typedImage I κ (cup y) hu))
    (hcapD : ∀ κ hu, InEqProp R laws (optPos [some sf.val, none]) (optPos [none, some sf.val]) _ _
      (LiftedLetters.typedImage I κ (cap y) hu))
    (hcupDualD : ∀ κ hu, OutEqProp R laws (optPos [some sd.val, none]) (optPos [none, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (cupDual lo cup y) hu))
    (hcapDualD : ∀ κ hu, InEqProp R laws (optPos [some sd.val, none]) (optPos [none, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (capDual lo cap y) hu))
    (hrotSq : ∀ z k κ hu, SquareProp R laws (optPos [some k, none]) (optPos [none, some k]) _ _
      (LiftedLetters.typedImage I κ (rot z) hu))
    (hcupF : ∀ κ hu, FactorProp R laws (optPos [some sf.val, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (cup y) hu))
    (hlpW : ∀ κ hu, Forced R laws (LiftedLetters.typedImage I κ (leftPass lo A rot cup cap y) hu) →
      RightInvProp R laws _ _ (LiftedLetters.typedImage I κ (leftPass lo A rot cup cap y) hu))
    (hmiW : ∀ κ hu, Forced R laws (LiftedLetters.typedImage I κ (rot (dualLetter y)) hu) →
      RightInvProp R laws _ _ (LiftedLetters.typedImage I κ (rot (dualLetter y)) hu))
    (hrpW : ∀ κ hu, Forced R laws (LiftedLetters.typedImage I κ (rightPass lo A rot cup cap y) hu) →
      RightInvProp R laws _ _ (LiftedLetters.typedImage I κ (rightPass lo A rot cup cap y) hu))
    (ℓ : Expr.Labels R.Perms R.readerCount (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h))
    (hc : R.ConsistentNode laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h) ℓ) :
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim (T.word [lo (A, true), lo (A, true), lo (A, false)]
        (leftLift T.σ [lo (A, true), lo (A, true), lo (A, false)] ρ)))
        (R.Reg × WordIdx R.letterDim (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
          (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))) L.K,
      R.selOn laws (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
          (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))
          (EndSelP yT y'T sf sd (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
            (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))) *
          (R.unitOf laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h) ℓ * Z) =
        R.selOn laws (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
          (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))
          (EndSelP yT y'T sf sd (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
            (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))) := by
  obtain ⟨lpS, cupS, midS, rpS, hlpS, hcupS, hmidS, hrpS, hgate, hFg, sqL, sqM, sqR⟩ :=
    exists_typedImage_gateY_pieces I laws lo A rot cup cap y ρ hA1 hA2 hmate h hlp hcu hmi hrp hF hy hy' sf.val sd.val
      hcupD hcapD hcupDualD hcapDualD hrotSq
  have hFg' := hFg
  obtain ⟨⟨-, ⟨⟨-, -⟩, -, hFmid⟩, -⟩, hFlp, -, hFrp⟩ := hFg'
  have key : ∀ ℓ', R.ConsistentNode laws (genGate lpS cupS midS rpS) ℓ' →
      ∃ Z : Matrix (R.Reg × WordIdx R.letterDim ([T.lo ρ (lo (A, true))] ++ ([T.lo ρ (lo (A, true))] ++
          [T.lo ρ (lo (A, false))])))
        (R.Reg × WordIdx R.letterDim ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
          ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))) L.K,
        R.selOn laws ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
            ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))
            (EndSelP yT y'T sf sd ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
              ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))) *
            (R.unitOf laws (genGate lpS cupS midS rpS) ℓ' * Z) =
          R.selOn laws ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
            ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))
            (EndSelP yT y'T sf sd ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
              ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))) :=
    fun ℓ' hc' => R.genGate_selOn_range laws lpS cupS midS rpS ℓ' hc' hFg sf sd sqL sqM sqR
      (transfer_sigma (RightInvProp R laws) hlpS.symm
        (hlpW _ _ (transfer_sigma (fun _ _ e => Forced R laws e) hlpS hFlp)))
      (transfer_sigma (RightInvProp R laws) hmidS.symm
        (hmiW _ _ (transfer_sigma (fun _ _ e => Forced R laws e) hmidS hFmid)))
      (transfer_sigma (RightInvProp R laws) hrpS.symm
        (hrpW _ _ (transfer_sigma (fun _ _ e => Forced R laws e) hrpS hFrp)))
      (transfer_sigma (FactorProp R laws (optPos [some sf.val, some sd.val])) hcupS.symm (hcupF _ _))
  exact transfer_sigma (fun u v e => ∀ ℓ, R.ConsistentNode laws e ℓ →
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
      R.selOn laws v (EndSelP yT y'T sf sd v) * (R.unitOf laws e ℓ * Z) = R.selOn laws v (EndSelP yT y'T sf sd v))
    hgate.symm key ℓ hc

/-- **The typed gate kills the summed readers at different slots** (Lemmas 14.23 and 14.37): the summed readers of the
selected words of the output of the typed gate, with the letter at `sf` and the dual letter at `sd`, kill the gate
when the readers of the typed cup word at `(sf, sd)` kill the typed cup. -/
theorem typedImage_gateY_selOn_kill (y : Letter) (ρ : H) (hA1 : T.σ (lo (A, true)) = 1)
    (hA2 : T.σ (lo (A, false)) = 1) (hmate : T.σ (lo (dualLetter y)) = (T.σ (lo y))⁻¹)
    (h : Expr.Untwisted T.σ (gateY lo A rot cup cap y))
    (hlp : Expr.Untwisted T.σ (leftPass lo A rot cup cap y)) (hcu : Expr.Untwisted T.σ (cup y))
    (hmi : Expr.Untwisted T.σ (rot (dualLetter y))) (hrp : Expr.Untwisted T.σ (rightPass lo A rot cup cap y))
    (hF : Forced R laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h))
    {yT y'T : Fin R.letters} (hy : T.lo ρ (lo y) = yT) (hy' : T.lo (T.σ (lo y) * ρ) (lo (dualLetter y)) = y'T)
    (sf : Fin (R.readerCount yT)) (sd : Fin (R.readerCount y'T))
    (hcupD : ∀ κ hu, OutEqProp R laws (optPos [some sf.val, none]) (optPos [none, some sf.val]) _ _
      (LiftedLetters.typedImage I κ (cup y) hu))
    (hcapD : ∀ κ hu, InEqProp R laws (optPos [some sf.val, none]) (optPos [none, some sf.val]) _ _
      (LiftedLetters.typedImage I κ (cap y) hu))
    (hcupDualD : ∀ κ hu, OutEqProp R laws (optPos [some sd.val, none]) (optPos [none, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (cupDual lo cup y) hu))
    (hcapDualD : ∀ κ hu, InEqProp R laws (optPos [some sd.val, none]) (optPos [none, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (capDual lo cap y) hu))
    (hrotSq : ∀ z k κ hu, SquareProp R laws (optPos [some k, none]) (optPos [none, some k]) _ _
      (LiftedLetters.typedImage I κ (rot z) hu))
    (hcupK : ∀ κ hu, KillProp R laws (optPos [some sf.val, some sd.val]) _ _
      (LiftedLetters.typedImage I κ (cup y) hu))
    (ℓ : Expr.Labels R.Perms R.readerCount (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h))
    (hc : R.ConsistentNode laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h) ℓ) :
    R.selOn laws (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
        (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))
        (EndSelP yT y'T sf sd (T.word [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)]
          (leftLift T.σ [lo y, lo (A, true), lo (A, true), lo (A, false), lo (dualLetter y)] ρ))) *
      R.unitOf laws (LiftedLetters.typedImage I ρ (gateY lo A rot cup cap y) h) ℓ = 0 := by
  obtain ⟨lpS, cupS, midS, rpS, -, hcupS, -, -, hgate, hFg, sqL, sqM, sqR⟩ :=
    exists_typedImage_gateY_pieces I laws lo A rot cup cap y ρ hA1 hA2 hmate h hlp hcu hmi hrp hF hy hy' sf.val sd.val
      hcupD hcapD hcupDualD hcapDualD hrotSq
  have key : ∀ ℓ', R.ConsistentNode laws (genGate lpS cupS midS rpS) ℓ' →
      R.selOn laws ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
          ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))
          (EndSelP yT y'T sf sd ([yT, T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++
            ([T.lo (T.σ (lo y) * ρ) (lo (A, true))] ++ [T.lo (T.σ (lo y) * ρ) (lo (A, false)), y'T]))) *
        R.unitOf laws (genGate lpS cupS midS rpS) ℓ' = 0 :=
    fun ℓ' hc' => R.genGate_selOn_kill laws lpS cupS midS rpS ℓ' hc' hFg sf sd sqL sqM sqR
      (transfer_sigma (KillProp R laws (optPos [some sf.val, some sd.val])) hcupS.symm (hcupK _ _))
  exact transfer_sigma (fun u v e => ∀ ℓ, R.ConsistentNode laws e ℓ →
    R.selOn laws v (EndSelP yT y'T sf sd v) * R.unitOf laws e ℓ = 0) hgate.symm key ℓ hc

end TypedGate

end SymPlGH.Record.Direct
