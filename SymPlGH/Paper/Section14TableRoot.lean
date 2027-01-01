module

public import SymPlGH.Evaluation.Odd.Record.Consistency
public import SymPlGH.Evaluation.Odd.Record.LiftedLetters

/-!
# The list of the root (Lemma 14.34)

The root of a closed expression is read at the section `m^*(h) = π_1^*(h)`, and `π_g π_1^* = [g = 1]`. So the record
of a closed expression, its lifted term with the twisted resolutions read at the root and the character, vanishes at
every labelling whose root list `Expr.top` is not the identity
(`RecordDatum.readRoot_liftTerm_twisted_eq_zero`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record.RecordDatum

open SymPlGH.Evaluation.Odd.Record

variable {L : PlanarCounting.Statement.ExactFieldPresentation} (R : RecordDatum L)

/-- **The record vanishes unless the list of the root is the identity** (the root section `m^*(h) = π_1^*(h)` and
`π_g π_1^* = [g = 1]`): the lifted term of a closed expression with twisted resolutions, read at the root and the
character, is zero at every labelling whose root list is not the identity. -/
theorem readRoot_liftTerm_twisted_eq_zero (laws : R.Laws) {H : Type} [Group H] {A : H → Matrix R.Reg R.Reg L.K}
    {act : H → R.Perms → R.Perms} (hA : TwistLaws R A act) {n : ℕ} {S : CouponSignature n}
    (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
    (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K) (readers : Fin n → ℕ)
    (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K) (ρ : H)
    (e : Expr S [] []) (ℓ : Expr.Labels R.Perms readers e) (hroot : Expr.top e ℓ ≠ 1) :
    Expr.readRoot R.comul R.root R.reading
      (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (twistedResolution R A) readers Θ ρ e ℓ) = 0 := by
  obtain ⟨M, hM⟩ := R.liftTerm_eq_resolve laws dim σ P mat A readers Θ ρ e ℓ
  change Expr.readRoot R.comul R.root R.reading
    (Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (A t) g) readers Θ ρ e ℓ) = 0
  rw [hM, nodeTwist_self, hA.one, R.conjResolution_one]
  change Expr.readRoot (dim := R.letterDim) R.comul R.root R.reading
    (Expr.resolve (R.resolution (Expr.top e ℓ)) M) = 0
  rw [R.readRoot_eq, R.rootValue_resolve laws]
  simp [hroot]

end SymPlGH.Evaluation.Odd.Record.RecordDatum
