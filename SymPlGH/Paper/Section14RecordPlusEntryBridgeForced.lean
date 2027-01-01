module

public import SymPlGH.Paper.Section14RecordPlusEntryBridge
public import SymPlGH.Evaluation.Odd.Record.Consistency

/-!
# Forced labels of natural coupons (Lemma 14.37)

With the resolutions conjugated by a unitary twist, a coupon natural at a lift (`LiftNatural`) has the zero term at
every label but `1` at that lift (`liftTerm_coupon_eq_zero_of_liftNatural`). A coupon natural at every lift therefore
matches, at the mark of the label `1`, every unmarked expression with its matrix as value, and vanishes at every other
mark (`liftEq_forced_of_liftNatural`, `liftZero_forced_of_liftNatural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {d : ℕ} (laws : R.Laws) (dim : Fin n → ℕ) (σ : Fin n → H) (P : H → ∀ a, RefPassage R.Reg (Fin (dim a)) L.K)
  (mat : ∀ k, Matrix (WordIdx dim (S.output k)) (WordIdx dim (S.input k)) L.K)
  (B : H → Matrix R.Reg R.Reg L.K) (readers : Fin n → ℕ)
  (Θ : H → ∀ a, Fin (readers a) → Matrix (R.Reg × WordIdx dim [a]) (R.Reg × WordIdx dim [a]) L.K)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **A natural coupon has the zero term at every label but `1`.** -/
theorem liftTerm_coupon_eq_zero_of_liftNatural (hBu : ∀ t, B t * R.adj (B t) = 1) (ρ : H) (k : Fin S.coupons)
    (hnat : R.LiftNatural laws dim σ P mat B ρ k) (g : R.Perms) (hg : g ≠ 1) :
    Expr.liftTerm (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ ρ
      (Expr.coupon (S := S) k) g = 0 :=
  R.resolve_conj_leftExtend_eq_zero (hBu _) (j := 1)
    (by rw [laws.slotAction_one, Matrix.one_mul]; exact hnat) (Ne.symm hg)

/-- **A coupon natural at every lift matches, at the mark of the label `1`, every unmarked expression with its matrix
as value.** -/
theorem liftEq_forced_of_liftNatural (hBu : ∀ t, B t * R.adj (B t) = 1)
    (complete : ∀ t, ∑ g, R.conjResolution (B t) g = 1) (readers_complete : ∀ l a, ∑ i, Θ l a i = 1)
    (k : Fin S.coupons) (hnat : ∀ ρ, R.LiftNatural laws dim σ P mat B ρ k)
    (e' : Expr S (S.input k) (S.output k)) (hv : Expr.value dim mat e' = mat k) :
    LiftEq (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ code hr
      (Expr.coupon k) [0] [code 1] e' [] [] :=
  liftEq_forced complete readers_complete k 1
    (fun ρ g hg => liftTerm_coupon_eq_zero_of_liftNatural laws dim σ P mat B readers Θ hBu ρ k (hnat ρ) g hg) e' hv

/-- **A coupon natural at every lift vanishes at every mark but that of the label `1`.** -/
theorem liftZero_forced_of_liftNatural (hBu : ∀ t, B t * R.adj (B t) = 1) (k : Fin S.coupons)
    (hnat : ∀ ρ, R.LiftNatural laws dim σ P mat B ρ k) (t : Fin d) (ht : t ≠ code 1) :
    LiftZero (R.regAlgebra laws) dim σ P mat (fun t g => R.conjResolution (B t) g) readers Θ code hr
      (Expr.coupon (S := S) k) [0] [t] :=
  liftZero_forced k 1
    (fun ρ g hg => liftTerm_coupon_eq_zero_of_liftNatural laws dim σ P mat B readers Θ hBu ρ k (hnat ρ) g hg) t ht

end SymPlGH.Paper.Section14Record
