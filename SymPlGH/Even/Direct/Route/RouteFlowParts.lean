module

public import SymPlGH.Even.Direct.RouteWalk.RouteWalkHLeaf
public import SymPlGH.Evaluation.Odd.Record.Even.EvenWalkSpecL

/-!
# The nodes reached by the walk occur in its root, and flow conditions combine

Lemmas 14.34 and 14.37, at the lifts of the letters (Lemma 14.24).

A node the walk reaches from a root occurs in the root (`RouteWalkNode.c_occurs`), so the facts of the island cores
occurring in a text hold at the island cores the walk reaches. The flow condition of the walk at the lifts with two
conditions at the blocks and along the outputs of the island cores holds with their conjunctions where it holds with
each (`flowOutL_and`, `flowIL_and`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)

section Reach

variable {n : ℕ} {S : CouponSignature n} {carries : Fin S.coupons → Bool} {island : CExpr S → Bool}

/-- **A node the walk reaches from a root occurs in the root.** -/
theorem RouteWalkNode.c_occurs {c g : CExpr S} (hg : RouteWalkNode carries island c g) : COccurs g c :=
  RouteWalkNode.prop_of (P := fun g => COccurs g c)
    (fun _ _ _ h => And.intro (COccurs.trans (COccurs.compL COccurs.refl) h)
      (COccurs.trans (COccurs.compR COccurs.refl) h))
    (fun _ _ h => And.intro (COccurs.trans (COccurs.tens_l COccurs.refl) h)
      (COccurs.trans (COccurs.tens_r COccurs.refl) h)) hg COccurs.refl

end Reach

section Flow

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {readers : Fin n → ℕ} {d : ℕ} (code : R.Perms ↪ Fin d) (act : H → R.Perms → R.Perms) (inProgram outP : CExpr S → H)
  (ws : WordProgram)
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))}
  (AL : LiftSelAlg n readers R.Perms H mv) (HoutL : CExpr S → List (Fin d) → ℕ → H → AL.Sel → AL.Sel)
  (carries : Fin S.coupons → Bool) (isIslandC : CExpr S → Bool) (lift : Fin n → H)

/-- **The condition along the outputs of the island cores holds with a conjunction where it holds with each.** -/
theorem flowOutL_and (C₁ C₂ : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (τ : AL.Sel),
      EvenProg.FlowOutL code act inProgram outP ws AL HoutL C₁ c y off ρ τ →
      EvenProg.FlowOutL code act inProgram outP ws AL HoutL C₂ c y off ρ τ →
        EvenProg.FlowOutL code act inProgram outP ws AL HoutL (fun c y off ρ τ => C₁ c y off ρ τ ∧ C₂ c y off ρ τ) c y
          off ρ τ
  | .comp f g, y, off, ρ, τ, h₁, h₂ => And.intro
      (flowOutL_and C₁ C₂ f _ _ _ _ (And.left h₁) (And.left h₂))
      (flowOutL_and C₁ C₂ g _ _ _ _ (And.right h₁) (And.right h₂))
  | .tensor f g, y, off, ρ, τ, h₁, h₂ => And.intro
      (flowOutL_and C₁ C₂ f _ _ _ _ (And.left h₁) (And.left h₂))
      (flowOutL_and C₁ C₂ g _ _ _ _ (And.right h₁) (And.right h₂))
  | .occ _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .read _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .select _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .table _ _ _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .identity _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .cup _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .cap _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂

/-- **The flow condition of the walk at the lifts holds with conjunctions of the conditions where it holds with
each** (at the blocks and along the outputs of the island cores). -/
theorem flowIL_and (C₁ C₂ : CExpr S → List (Fin d) → ℕ → H → R.Perms → H → AL.Sel → Prop)
    (C₁' C₂' : CExpr S → List (Fin d) → ℕ → H → AL.Sel → Prop) :
    ∀ (c : CExpr S) (y : List (Fin d)) (off : ℕ) (ρ : H) (h : R.Perms) (s : H) (σ : AL.Sel),
      EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C₁ C₁' lift c y off ρ h s σ →
      EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC C₂ C₂' lift c y off ρ h s σ →
        EvenProg.FlowIL code act inProgram outP ws AL HoutL carries isIslandC
          (fun c y off ρ h s σ => C₁ c y off ρ h s σ ∧ C₂ c y off ρ h s σ)
          (fun c y off ρ τ => C₁' c y off ρ τ ∧ C₂' c y off ρ τ) lift c y off ρ h s σ
  | .comp f g, y, off, ρ, h, s, σ, h₁, h₂ => by
      cases hi : isIslandC (.comp f g) with
      | true =>
          simp only [EvenProg.FlowIL, hi, ↓reduceIte] at h₁ h₂ ⊢
          exact flowOutL_and code act inProgram outP ws AL HoutL C₁' C₂' _ _ _ _ _ h₁ h₂
      | false =>
          cases ho : occReadNode carries f g with
          | true =>
              simp only [EvenProg.FlowIL, hi, ho, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
              exact And.intro h₁ h₂
          | false =>
              simp only [EvenProg.FlowIL, hi, ho, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ ⊢
              exact And.intro (flowIL_and C₁ C₂ C₁' C₂' f _ _ _ _ _ _ (And.left h₁) (And.left h₂))
                (flowIL_and C₁ C₂ C₁' C₂' g _ _ _ _ _ _ (And.right h₁) (And.right h₂))
  | .tensor f g, y, off, ρ, h, s, σ, h₁, h₂ => And.intro (And.left h₁) (And.intro
      (flowIL_and C₁ C₂ C₁' C₂' f _ _ _ _ _ _ (And.left (And.right h₁)) (And.left (And.right h₂)))
      (flowIL_and C₁ C₂ C₁' C₂' g _ _ _ _ _ _ (And.right (And.right h₁)) (And.right (And.right h₂))))
  | .occ _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .read _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .select _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .table _ _ _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .identity _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .cup _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂
  | .cap _, _, _, _, _, _, _, h₁, h₂ => And.intro h₁ h₂

end Flow

end SymPlGH.Record.Direct
