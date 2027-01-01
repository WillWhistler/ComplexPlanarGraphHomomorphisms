module

public import SymPlGH.Paper.Section14PlusKeyGateNest
public import SymPlGH.Paper.Section14PlusKeyGateReal

/-! # Original expressions are closed under gate operations -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

namespace GateValue
variable {C : GateData T S}


variable {S₀ : CouponSignature n} (C : GateData T S) (φ : Fin S₀.coupons → Fin S.coupons)
  (hi : ∀ k, S.input (φ k) = S₀.input k) (ho : ∀ k, S.output (φ k) = S₀.output k)

def FromSig (a : GateValue C) : Prop :=
  ∃ e : Expr S₀ a.src a.tgt, ∃ (ℓ : Expr.Labels R.Perms C.readers (Expr.mapSig φ hi ho e))
    (h : LabOne _ ℓ) (hp : wordPerm T.σ a.src = wordPerm T.σ a.tgt),
      eval C (Expr.mapSig φ hi ho e) ℓ h hp = a

namespace FromSig
variable {u v : List (Fin n)}

theorem of_eval (e : Expr S₀ u v) (ℓ : Expr.Labels R.Perms C.readers (Expr.mapSig φ hi ho e))
    (h : LabOne _ ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v) :
    FromSig C φ hi ho (eval C (Expr.mapSig φ hi ho e) ℓ h hp) :=
  ⟨e,ℓ,h,hp,rfl⟩

theorem ids (w : List (Fin n)) : FromSig C φ hi ho (GateValue.ids C w) :=
  of_eval C φ hi ho (.id w) (1 : R.Perms) rfl rfl

variable {C φ hi ho} {f g : GateValue C}

theorem at_words (h : FromSig C φ hi ho g) (hs : g.src = u) (ht : g.tgt = v) :
    ∃ e : Expr S₀ u v, ∃ (ℓ : Expr.Labels R.Perms C.readers (Expr.mapSig φ hi ho e))
      (h : LabOne _ ℓ) (hp : wordPerm T.σ u = wordPerm T.σ v),
        eval C (Expr.mapSig φ hi ho e) ℓ h hp = g := by
  subst u v
  exact h

theorem tensor (hf : FromSig C φ hi ho f) (hg : FromSig C φ hi ho g) :
    FromSig C φ hi ho (f ⊠ₗ g) := by
  obtain ⟨a,ℓ,h,p,ef⟩ := hf
  obtain ⟨b,m,k,q,eg⟩ := hg
  have et := eval_tensor C (Expr.mapSig φ hi ho a) (Expr.mapSig φ hi ho b)
    ((1 : R.Perms),ℓ,m) ⟨rfl,h,k⟩ p q
  rw [← ef, ← eg, ← et]
  exact of_eval C φ hi ho (.tensor a b) ((1 : R.Perms),ℓ,m) ⟨rfl,h,k⟩ _

theorem comp (hf : FromSig C φ hi ho f) (hg : FromSig C φ hi ho g) :
    FromSig C φ hi ho (f ≫ₗ g) := by
  by_cases ht : f.tgt = g.src
  · obtain ⟨a,ℓ,h,p,ef⟩ := hf
    obtain ⟨b,m,k,q,eg⟩ := hg.at_words ht.symm rfl
    have ec := eval_comp C (Expr.mapSig φ hi ho a) (Expr.mapSig φ hi ho b)
      ((1 : R.Perms),ℓ,m) ⟨rfl,h,k⟩ p q
    rw [← ef, ← eg, ← ec]
    exact of_eval C φ hi ho (.comp a b) ((1 : R.Perms),ℓ,m) ⟨rfl,h,k⟩ _
  · unfold GateValue.comp
    rw [dite_eq_right ht]
    exact ids C φ hi ho []

end FromSig


end GateValue
end SymPlGH.Paper.StepsDiscs
