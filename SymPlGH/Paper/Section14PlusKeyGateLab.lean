module

public import SymPlGH.Paper.Section14PlusGateOne

/-! # Canonical labels of the two layers of a crossing gate -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {wP wP' l r Cw up vd : List (Fin n)} {eP : Expr S wP wP'} {cupE : Expr S [] Cw}
  {chiE : Expr S (wP' ++ l) (l ++ up)} {ed : Expr S up vd}
  {h₁ : (wP' ++ l) ++ r = wP' ++ Cw}

set_option quotPrecheck false
set_option hygiene false
local notation "𝐘" => wrapYE eP cupE (idsE l) (idsE r) chiE ed h₁
local notation "𝐆" => wrapYGate eP cupE (idsE r) chiE h₁
local notation "𝐐" => bandCastOut (List.append_assoc l up r) 𝐆

def bandCastOutLab {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v) (ℓ : Expr.Labels R.Perms readers e) :
    Expr.Labels R.Perms readers (bandCastOut h e) := by
  subst h
  exact ℓ

theorem bandCastOutLab_one {u v v' : List (Fin n)} (h : v = v') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (hℓ : LabOne e ℓ) : LabOne _ (bandCastOutLab h e ℓ) := by
  subst h
  exact hℓ

private theorem sourceLab_one {u u' v : List (Fin n)} (h : u = u') (e : Expr S u v)
    (ℓ : Expr.Labels R.Perms readers e) (hℓ : LabOne e ℓ) : LabOne _ (castSourceLab h e ℓ) := by
  subst h
  exact hℓ

variable (T act) in
/-- The first two layers of the wrap, with the label forced at the composite. -/
def wrapYGateInLab (ρ : H) (μ : Expr.Labels R.Perms readers 𝐘) : Expr.Labels R.Perms readers 𝐆 :=
  compLab T act ρ (Expr.tensor eP cupE) (castSource h₁ (Expr.tensor chiE (idsE r)))
    μ.2.1 (castSourceLab h₁ _ (castSourceLabInv h₁ _ μ.2.2).2.1)

variable (T act) in
/-- Gate labels with the output reassociated for the identity sandwich. -/
def wrapYGateOutLab (ρ : H) (μ : Expr.Labels R.Perms readers 𝐘) : Expr.Labels R.Perms readers 𝐐 :=
  bandCastOutLab (List.append_assoc l up r) 𝐆 (wrapYGateInLab T act ρ μ)

variable (T) in
theorem wrapYGateInLab_one (hone : ∀ t, act t 1 = 1) (ρ : H) (μ : Expr.Labels R.Perms readers 𝐘)
    (hg : WrapGateOne μ) : LabOne 𝐆 (wrapYGateInLab T act ρ μ) := by
  have hx := sourceLab_one h₁ _ _ hg.2
  refine ⟨?_,hg.1,hx⟩
  unfold wrapYGateInLab compLab
  dsimp only
  rw [hx.top, hg.1.top, hone, mul_one]

variable (T) in
theorem wrapYGateOutLab_one (hone : ∀ t, act t 1 = 1) (ρ : H) (μ : Expr.Labels R.Perms readers 𝐘)
    (hg : WrapGateOne μ) : LabOne 𝐐 (wrapYGateOutLab T act ρ μ) :=
  bandCastOutLab_one _ _ _ (wrapYGateInLab_one T hone ρ μ hg)

end SymPlGH.Paper.StepsDiscs
