module

public import SymPlGH.Paper.Section14PlusKeyGateAssoc
public import SymPlGH.Paper.Section14PlusWrapRawFill

/-! # Values of labelled, untwisted gates at all lifts -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs
open Matrix SymPlGH SymPlGH.Record.Direct SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
variable {L : ExactFieldPresentation} {R : RecordDatum L}
  {n : ℕ} {H : Type} [Group H] {T : LiftedLetters R n H} {S : CouponSignature n}

/-- Fixed data for evaluating gates with a fixed signature. -/
structure GateData (T : LiftedLetters R n H) (S : CouponSignature n) where
  laws : R.Laws
  mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K
  A : H → Matrix R.Reg R.Reg L.K
  act : H → R.Perms → R.Perms
  readers : Fin n → ℕ
  hr : ∀ l a, R.readerCount (T.lo l a) = readers a
  ha : TwistLaws R A act
  ht : TwistsLetters A T laws

variable (C : GateData T S)

namespace GateData

abbrev atLift := T.unitL C.laws C.mat C.A C.readers C.hr

theorem consistent : ∀ {u v} (e : Expr S u v) (ℓ : Expr.Labels R.Perms C.readers e), LabOne e ℓ → ∀ ρ,
    R.LiftConsistentNode C.laws T.dim T.σ (T.passage C.laws) C.mat C.A C.act C.readers ρ e ℓ
  | _, _, .coupon _, _, h, _ => fun _ => h
  | _, _, .id _, _, h, _ => h
  | _, _, .read _, _, h, _ => h
  | _, _, .comp f g, l, h, ρ => by
    obtain ⟨ht, hf, hg⟩ := h
    refine ⟨consistent f _ hf _, consistent g _ hg _, ?_⟩
    rw [ht, hf.top, hg.top, RecordDatum.act_one_right C.laws C.ha, one_mul]
  | _, _, .tensor f g, l, h, ρ => by
    obtain ⟨ht, hf, hg⟩ := h
    refine ⟨consistent f _ hf _, consistent g _ hg _, ?_⟩
    rw [ht, hf.top, hg.top, RecordDatum.act_one_right C.laws C.ha, one_mul]

end GateData

/-- A labelled gate matrix with both boundary words. Equality includes equality of the actual matrices
at every lift. The representation proof is used to put two evaluations side by side. -/
structure GateValue where
  src : List (Fin n)
  tgt : List (Fin n)
  perm : wordPerm T.σ src = wordPerm T.σ tgt
  value : H → Matrix (R.Reg × WordIdx T.dim tgt) (R.Reg × WordIdx T.dim src) L.K
  rep : ∃ (e : Expr S src tgt) (ℓ : Expr.Labels R.Perms C.readers e), LabOne e ℓ ∧
    ∀ ρ, value ρ = C.atLift ρ e ℓ

namespace GateValue

def eval {u v} (e : Expr S u v) (ℓ : Expr.Labels R.Perms C.readers e) (h : LabOne e ℓ)
    (hp : wordPerm T.σ u = wordPerm T.σ v) : GateValue C :=
  ⟨u,v,hp,fun ρ => C.atLift ρ e ℓ, e,ℓ,h, fun _ => rfl⟩

def ids (u : List (Fin n)) : GateValue C := eval C (.id u) 1 rfl rfl

variable {C}
theorem ext {a b : GateValue C} (hs : a.src = b.src) (ht : a.tgt = b.tgt)
    (h : ∀ ρ, HEq (a.value ρ) (b.value ρ)) : a = b := by
  rcases a with ⟨u,v,ha,A,hA⟩
  rcases b with ⟨u',v',hb,B,hB⟩
  change u = u' at hs
  change v = v' at ht
  subst u' v'
  have he : A = B := funext fun ρ => eq_of_heq (h ρ)
  subst B
  rfl

def labelled (a : GateValue C) := a.rep.choose
def labels (a : GateValue C) : Expr.Labels R.Perms C.readers a.labelled := a.rep.choose_spec.choose
theorem one (a : GateValue C) : LabOne a.labelled a.labels := a.rep.choose_spec.choose_spec.1
theorem val_eq (a : GateValue C) (ρ : H) : a.value ρ = C.atLift ρ a.labelled a.labels :=
  a.rep.choose_spec.choose_spec.2 ρ

theorem ids_val (C : GateData T S) (u : List (Fin n)) (ρ : H) : (ids C u).value ρ = (1 : Matrix (R.Reg × WordIdx T.dim u) (R.Reg × WordIdx T.dim u) L.K) :=
  T.unitL_id (laws := C.laws) C.ha ρ u 1 (C.consistent (.id u) _ rfl ρ)

def tensor (a b : GateValue C) : GateValue C :=
  eval C (.tensor a.labelled b.labelled) (1,a.labels,b.labels) ⟨rfl,a.one,b.one⟩
    (by rw [wordPerm_append, wordPerm_append, a.perm, b.perm])

theorem tensor_sq (a b : GateValue C) (ρ : H) :
    GateSq T C.laws ρ (a.value (leftLift T.σ b.tgt ρ)) (b.value ρ) ((a.tensor b).value ρ) := by
  rw [val_eq a, val_eq b]
  exact gateSq_unitL C.ha C.ht ρ a.labelled b.labelled (1,a.labels,b.labels)
    (C.consistent (.tensor a.labelled b.labelled) (1,a.labels,b.labels) ⟨rfl,a.one,b.one⟩ ρ) b.one.top (by rw [nodeTwist_eq, b.perm, mul_inv_cancel, mul_one, inv_mul_cancel])

end GateValue
end SymPlGH.Paper.StepsDiscs
