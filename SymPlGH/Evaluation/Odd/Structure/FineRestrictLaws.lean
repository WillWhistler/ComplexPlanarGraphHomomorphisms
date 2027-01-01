module

public import SymPlGH.Core.CyclicCarrierPowers
public import SymPlGH.Core.DoubleHadamardNeutralPassage
public import SymPlGH.Core.HadamardClassIncidencePassage

/-!
# Two identities for the fine carriers (Theorem 15.11, Lemma 15.16)

Theorem 15.11 (the passage through the neutral object is the power of
charge zero), Lemma 15.16 (the cable of the literal exchange and the restricted
neutral passage is unitary).

* `carrierPowerPassage_zero_eq_neutral`: the charged power at grade zero is the neutral passage,
  blockwise `M^* M`.
* `coisometry_of_successive_literal`: if the successive cable of the literal exchange of a nonempty
  code and a passage `U` is a coisometry, so is `U` (the restricted neutral passage of Lemma 15.16 is a
  coisometry because the cable is unitary).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix

variable {X D : Type} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]

/-- **The charged power at grade zero is the neutral passage.** -/
theorem carrierPowerPassage_zero_eq_neutral (T : Matrix (X × D) (D × X) ℂ) :
    carrierPowerPassage T 0 = neutralCodePassage T := by
  ext ⟨y, a⟩ ⟨b, x⟩
  simp [carrierPowerPassage, neutralCodePassage, supportedCarrierPower]

variable {E S : Type} [Fintype E] [DecidableEq E] [Fintype S] [DecidableEq S]

/-- **The second factor of a successive cable with the literal exchange is a coisometry when the
cable is.** -/
theorem coisometry_of_successive_literal [Nonempty E] (U : Matrix (X × S) (S × X) ℂ)
    (h : successiveCablePassage (coordinateCodeExchange (D := E) (X := X)) U *
      (successiveCablePassage (coordinateCodeExchange (D := E) (X := X)) U)ᴴ = 1) :
    U * Uᴴ = 1 := by
  obtain ⟨u⟩ := (inferInstance : Nonempty E)
  have entry : ∀ (y : X) (v : E) (t : S) (x : X) (u' : E) (s : S),
      successiveCablePassage (coordinateCodeExchange (D := E) (X := X)) U (y, (u', s)) ((v, t), x) =
        if u' = v then U (y, s) (t, x) else 0 := by
    intro y v t x u' s
    change (passageBlock (coordinateCodeExchange (D := E) (X := X)) u' v * passageBlock U s t) y x = _
    rw [coordinateCodeExchange_block]
    split_ifs <;> simp [passageBlock]
  ext ⟨y, s⟩ ⟨y', s'⟩
  have := congrFun (congrFun h (y, (u, s))) (y', (u, s'))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, entry,
    Matrix.one_apply, Prod.mk.injEq, true_and] at this
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Prod.mk.injEq]
  rw [← this]
  rw [Finset.sum_eq_single u (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

end SymPlGH.CopyPartition
