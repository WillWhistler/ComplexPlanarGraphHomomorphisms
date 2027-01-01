module

public import SymPlGH.Evaluation.Odd.Record.Degree
public import SymPlGH.Evaluation.Odd.Record.ChargedLetters

/-!
# The degree letters of the odd datum (Section 15)

See Section 15. The letters of the odd datum are `l(s, d)` for a shore `s` and a degree `d` on the shore
(`Degree N`), numbered by `Fin (Charged.dLetters N)` (`Charged.dletterEquiv`); the dual of `l(s, d)` is `l(s, -d)`
(`Charged.ddual`), so that only the degree `0` is self-dual, also when two degrees have one charge. A letter is
carried, sorted and read as the charged letter of its shore at its charge (`Charged.chargeOf`): its carrier is
`chargedDCarrier`, and the carriers of a letter and of its dual are mates when those of the charged letters are
(`chargedDMates`). The passages of a resolved frame through the charged letters give those through the degree
letters (`ResolvedLetters.pullback`), with mates for the duals when the charged letters have them
(`ResolvedLetters.Mates.pullback`). A charge has a degree at each end of its window (`Degree.canonOf`), the
canonical degree and the negative of the canonical degree of the negative charge; negation exchanges the two ends.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record SymPlGH.CopyPartition

namespace Degree

variable (N : ℕ)

/-- The degrees numbered by `Fin (2 * degreeBound N + 1)`. -/
def equivFin : Degree N ≃ Fin (2 * degreeBound N + 1) where
  toFun d := d.num
  invFun := ofNum
  left_inv := ofNum_num
  right_inv _ := rfl

/-- The degrees are finitely many. The instance is irreducible, so that comparing two data whose coupons carry degrees
does not unfold it. -/
@[irreducible] instance fintype : Fintype (Degree N) := Fintype.ofEquiv _ (equivFin N).symm

variable {N} [NeZero N]

/-- **The two ends of the window of a charge**: the canonical degree of `u` (`false`) and the negative of the
canonical degree of `−u` (`true`). Both have the charge `u`; they differ only at the charge `N/2` for an even `N`,
and at `N = 1`. The negative of one end is the other end of the negative charge (`neg_canonOf`). -/
def canonOf : Bool → ZMod N → Degree N
  | false, u => canon u
  | true, u => -canon (-u)

/-- The charge of the canonical degree of `u` is `u`. -/
theorem charge_canonOf (f : Bool) (u : ZMod N) : (canonOf f u).charge = u := by
  cases f
  · rfl
  · exact _root_.neg_neg u

/-- The negative of the canonical degree of `(f, u)` is the canonical degree of `(!f, -u)`. -/
theorem neg_canonOf (f : Bool) (u : ZMod N) : -canonOf f u = canonOf (!f) (-u) := by
  cases f
  · show -canon u = -canon (-(-u))
    rw [_root_.neg_neg]
  · exact Degree.neg_neg _

end Degree

namespace Charged

variable (N : ℕ)

/-- The number of the degree letters: two shores, `2 * degreeBound N + 1` degrees on each. -/
abbrev dLetters : ℕ := 2 * (2 * degreeBound N + 1)

/-- The numbering of the degree letters. -/
def dletterEquiv : Fin (dLetters N) ≃ Bool × Degree N :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (Degree.equivFin N).symm)

/-- The letter `l(s, d)`. -/
def dletter (s : Bool) (d : Degree N) : Fin (dLetters N) := (dletterEquiv N).symm (s, d)

/-- The dual letter `l(s, -d)`. -/
def ddual (x : Fin (dLetters N)) : Fin (dLetters N) := dletter N (dletterEquiv N x).1 (-(dletterEquiv N x).2)

/-- The identification of degree letters sends the letter of shore `s` and degree `d` to `(s, d)`. -/
theorem dletterEquiv_dletter (s : Bool) (d : Degree N) : dletterEquiv N (dletter N s d) = (s, d) :=
  (dletterEquiv N).apply_symm_apply _

/-- The degree letter of the shore and degree of a letter is the letter. -/
theorem dletter_dletterEquiv (x : Fin (dLetters N)) :
    dletter N (dletterEquiv N x).1 (dletterEquiv N x).2 = x :=
  (dletterEquiv N).symm_apply_apply x

/-- The dual of the degree letter of degree `d` has degree `-d`. -/
theorem ddual_dletter (s : Bool) (d : Degree N) : ddual N (dletter N s d) = dletter N s (-d) := by
  unfold ddual
  rw [dletterEquiv_dletter]

/-- **The duality of the degree letters is an involution.** -/
theorem ddual_ddual (x : Fin (dLetters N)) : ddual N (ddual N x) = x := by
  conv_rhs => rw [← dletter_dletterEquiv N x]
  unfold ddual
  rw [dletterEquiv_dletter, Degree.neg_neg]

variable [NeZero N]

/-- **The charged letter of a degree letter**: the letter of its shore at its charge. -/
def chargeOf (x : Fin (dLetters N)) : Fin (2 * N) := letter N (dletterEquiv N x).1 (dletterEquiv N x).2.charge

/-- The charge letter of a degree letter is the letter of its shore and charge. -/
theorem chargeOf_dletter (s : Bool) (d : Degree N) : chargeOf N (dletter N s d) = letter N s d.charge := by
  unfold chargeOf
  rw [dletterEquiv_dletter]

/-- The charged letter of the dual letter is the dual of the charged letter. -/
theorem chargeOf_ddual (x : Fin (dLetters N)) : chargeOf N (ddual N x) = dual N (chargeOf N x) := by
  conv_lhs => rw [← dletter_dletterEquiv N x]
  rw [ddual_dletter, chargeOf_dletter, Degree.charge_neg]
  unfold dual chargeOf
  rw [show letterEquiv N (letter N (dletterEquiv N x).1 (dletterEquiv N x).2.charge) =
    ((dletterEquiv N x).1, (dletterEquiv N x).2.charge) from (letterEquiv N).apply_symm_apply _]

end Charged

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {q : ℕ} (N : ℕ) [NeZero N]
  (V W : ℕ → F.Carrier (Fin q))

/-- **The carrier of a degree letter**: the carrier of its charged letter. -/
def chargedDCarrier (x : Fin (Charged.dLetters N)) : F.Carrier (Fin q) := chargedCarrier N V W (Charged.chargeOf N x)

/-- The carrier of `l(s, d)` is the carrier of the shore `s` at the grade of the charge of `d`. -/
theorem chargedDCarrier_eq (x : Fin (Charged.dLetters N)) :
    chargedDCarrier N V W x = if (Charged.dletterEquiv N x).1 then
      V (Charged.grade N (Charged.dletterEquiv N x).2.charge) else W (Charged.dletterEquiv N x).2.charge.val := by
  unfold chargedDCarrier chargedCarrier Charged.chargeOf Charged.letter
  rw [Equiv.apply_symm_apply]

/-- The carrier of `l(s, d)` is the carrier of the charged letter of `s` at the charge of `d`. -/
theorem chargedDCarrier_dletter (s : Bool) (d : Degree N) :
    chargedDCarrier N V W (Charged.dletter N s d) = chargedCarrier N V W (Charged.letter N s d.charge) := by
  unfold chargedDCarrier
  rw [Charged.chargeOf_dletter]

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Evaluation.Frames.ResolvedLetters

variable {Γ : Type} [Group Γ] [Fintype Γ] [DecidableEq Γ] {k : ℕ} {Fr : ResolvedFrame Γ k} {m n : ℕ}
  {dim : Fin n → ℕ}

/-- **The passages through letters read through a map of the letters.** -/
def pullback (Lt : ResolvedLetters Fr n dim) (f : Fin m → Fin n) : ResolvedLetters Fr m (fun a => dim (f a)) where
  pass a := Lt.pass (f a)
  unitary_left a := Lt.unitary_left (f a)
  unitary_right a := Lt.unitary_right (f a)
  pass_mul a := Lt.pass_mul (f a)
  pass_unit a := Lt.pass_unit (f a)
  pass_slotAction a := Lt.pass_slotAction (f a)

/-- **The duals are the mates through a map of the letters** that carries a duality `dual'` to a duality `dual` whose
duals are the mates. -/
theorem Mates.pullback {q : ℕ} {Lt : ResolvedLetters Fr n (fun _ => q)} {dual : Fin n → Fin n}
    (mates : Lt.Mates dual (fun _ => rfl)) (f : Fin m → Fin n) {dual' : Fin m → Fin m}
    (hf : ∀ a, f (dual' a) = dual (f a)) : (Lt.pullback f).Mates dual' (fun _ => rfl) := by
  intro a y₂ v t y
  show Lt.pass (f (dual' a)) (y₂, v) (t, y) = _
  rw [hf a]
  exact mates (f a) y₂ v t y

end SymPlGH.Evaluation.Frames.ResolvedLetters
