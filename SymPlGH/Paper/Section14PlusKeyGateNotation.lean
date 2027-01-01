module

public import SymPlGH.Paper.Section14PlusKeyGateData

/-! # Composition of labelled gate values -/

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


def castWord (T : LiftedLetters R n H) {v v' : List (Fin n)} (h : v = v') :
    Matrix (R.Reg × WordIdx T.dim v') (R.Reg × WordIdx T.dim v) L.K := by
  subst v'
  exact 1

@[simp] theorem castWord_rfl (T : LiftedLetters R n H) (v : List (Fin n)) : castWord T (rfl : v = v) = 1 := rfl

def compOf (a b : GateValue C) (h : a.tgt = b.src) : GateValue C where
  src := a.src
  tgt := b.tgt
  perm := a.perm.trans ((congrArg (wordPerm T.σ) h).trans b.perm)
  value ρ := b.value ρ * castWord T h * a.value ρ
  rep := by
    rcases a with ⟨u,v,pa,A,f,ℓ,hf,eA⟩
    rcases b with ⟨v',w,pb,B,g,m,hg,eB⟩
    change v = v' at h
    subst v'
    refine ⟨.comp f g,(1,ℓ,m),⟨rfl,hf,hg⟩,fun ρ => ?_⟩
    change B ρ * castWord T rfl * A ρ = _
    rw [castWord_rfl, Matrix.mul_one, eA, eB]
    exact (T.unitL_comp C.ha ρ f g (1,ℓ,m) (C.consistent (.comp f g) (1,ℓ,m) ⟨rfl,hf,hg⟩ ρ)).symm

/-- For compatible words this is ordinary matrix composition, in diagrammatic order. -/
def comp (a b : GateValue C) : GateValue C :=
  if h : a.tgt = b.src then a.compOf b h else ids C []

scoped infixr:72 " ⊠ₗ " => GateValue.tensor
scoped infixr:66 " ≫ₗ " => GateValue.comp

variable {a b : GateValue C}

theorem comp_eq (h : a.tgt = b.src) : a ≫ₗ b = a.compOf b h := dite_eq_left h
@[simp] theorem src_comp (h : a.tgt = b.src) : (a ≫ₗ b).src = a.src := by rw [comp_eq h]; rfl
@[simp] theorem tgt_comp (h : a.tgt = b.src) : (a ≫ₗ b).tgt = b.tgt := by rw [comp_eq h]; rfl

end GateValue
end SymPlGH.Paper.StepsDiscs
