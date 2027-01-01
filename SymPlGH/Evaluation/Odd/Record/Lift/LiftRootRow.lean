module

public import SymPlGH.Evaluation.Odd.Record.ProbeLines
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftForced

/-!
# The record of a closed expression at its row at the reading block

Section 12 (the list of the root is `1` in `Z_*`), read at the lifts (Section 14).

The record of a closed expression at a labelling is the root reading of its full row at the block `c₀` on which the
reading is the character (`LiftedLetters.twRecord_eq_rootRead`). It does not vanish exactly when that row does not
vanish and the top list is `1` (`LiftedLetters.twRecord_ne_zero_iff_row`): a nonzero record has the top list `1`
(`LiftedLetters.cons_of_twRecord_ne_zero`), and at the top list `1` the value at the unit is central, so it acts on the
block `c₀` by its coordinate there, which is the record (`LiftedLetters.twRecord_eq_readOf_of_top`,
`MoritaLines.readOf_of_central`); when that coordinate vanishes every line of the column `c₀` is killed and so is the
row.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a}

/-- **The record of a closed expression does not vanish exactly when its row at the reading block does not and its
top list is `1`** (Sections 12 and 14): `c₀` is the block on which the reading is the character. -/
theorem twRecord_ne_zero_iff_row {M : MoritaLines R laws} (W : WordLines M) (hsize : ∀ b, 0 < M.size b)
    (hA : TwistLaws R A act) (hT : TwistsLetters A T laws) {c₀ : Fin M.blocks}
    (h₀ : ∀ c, c ≠ c₀ → R.readOf (M.blockUnit c) = 0) (h₁ : R.readOf (M.blockUnit c₀) = 1)
    (e : Expr S [] []) (ℓ : Expr.Labels R.Perms readers e) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) e ℓ ≠ 0 ↔
      W.fullRowOfL T readers hreaders mat A hsize 1 e ℓ 1 1 [] [] rfl rfl c₀ ≠ 0 ∧ Expr.top e ℓ = 1 := by
  constructor
  · intro h
    refine ⟨fun h0 => h ?_, (T.cons_of_twRecord_ne_zero hA hT e ℓ h).2⟩
    rw [T.twRecord_eq_rootRead W hsize hA h₀ e ℓ, h0]
    exact M.rootRead_zero c₀
  · rintro ⟨hrow, htop⟩ hrec
    apply hrow
    have hTw : R.TwistedBy laws 1 (T.unitL laws mat A readers hreaders 1 e ℓ) := by
      have := T.unitL_twistedBy (laws := laws) (mat := mat) (hreaders := hreaders) hA 1 e ℓ
      rwa [htop, laws.slotAction_one, nodeTwist_self, hA.one, Matrix.one_mul] at this
    have hRL : RightLin (R.regAlgebra laws) (RefPassage.trivial R.Reg L.K) (RefPassage.trivial R.Reg L.K)
        (T.unitL laws mat A readers hreaders 1 e ℓ) :=
      T.unitL_rightLin hA 1 e ℓ
    have hc := isCentral_closedValue T hRL hTw
    -- the coordinate of the central value at the reading block is the record, which vanishes
    have hμ : M.coord (fun s => (T.unitL laws mat A readers hreaders 1 e ℓ *ᵥ twUnitVec (R := R) (T := T)) (s, ()))
        c₀ ⟨0, M.size_pos c₀⟩ ⟨0, M.size_pos c₀⟩ = 0 := by
      rw [← M.readOf_of_central h₁ hc, ← T.twRecord_eq_readOf_of_top hA e ℓ htop]
      exact hrec
    -- so every line of the column `c₀` is killed
    have hline : ∀ (b : Fin M.blocks) (j : Fin (M.size b)),
        T.unitL laws mat A readers hreaders 1 e ℓ *ᵥ W.castLine [] rfl b c₀ j ⟨0, hsize c₀⟩ = 0 := by
      intro b j
      rw [W.castLine_nil b c₀ j ⟨0, hsize c₀⟩]
      split_ifs with hb
      · subst hb
        have hprod := M.prod_unit_of_central hc b j ⟨0, hsize b⟩
        rw [hμ, zero_smul] at hprod
        rw [T.closedValue_leftMul hRL]
        refine funext fun p => ?_
        refine (?_ : _ = R.prod _ (M.unit b j ⟨0, hsize b⟩) p.1).trans (congrFun hprod p.1)
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_unique,
          RecordDatum.leftMul, RecordDatum.prod, Finset.sum_mul]
        rw [Finset.sum_comm]
      · exact Matrix.mulVec_zero _
    funext ⟨⟨b, j⟩, ⟨b', j'⟩, ⟨c', k'⟩⟩
    show W.trueRowL T readers hreaders mat A hsize 1 e ℓ 1 1 [] [] rfl rfl b c₀ j b' c' j' k' = 0
    unfold WordLines.trueRowL
    simp only [mul_one, hA.one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_mulVec]
    show W.coefOf [] rfl (T.unitL laws mat A readers hreaders 1 e ℓ *ᵥ W.castLine [] rfl b c₀ j ⟨0, hsize c₀⟩) b'
      c' j' k' = 0
    rw [hline b j]
    unfold WordLines.coefOf
    simp [RecordDatum.inner]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
