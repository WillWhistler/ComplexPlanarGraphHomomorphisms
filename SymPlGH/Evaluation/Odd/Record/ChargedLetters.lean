module

public import SymPlGH.Even.Record.EvenOldTable

/-!
# The charge-typed letters of the odd datum (Lemmas 15.7 and 15.17)

Lemma 15.7 (multiply the two coordinate entries using the signed coordinate product, adding
their charges modulo h), Lemma 15.17. The letters of the odd datum are `l(s, u)`
for a shore `s` and a grade `u` modulo the period `N` of the charged carriers, numbered by `Fin (2 * N)`
(`chargedLetter`); the dual of `l(s, u)` is `l(s, −u)` (`chargedDual`). The letter `l(s, u)` is
carried by the charged carrier of the shore (`chargedCarrier`, from carrier families `V`, `W` of every
grade). Carriers at grades of sum `≡ 0` being mates, the letters and
their duals are mates (`chargedMates`). The right letter `l(R, u)` is carried by the right carrier
at grade `−u`, the left letter `l(L, u)` by the left carrier at grade `+u` (`P_L^n`, `Q_L^{(N−1)n}`
pass the left strand of current `+n`; the source turn `V_{(R,−1)} → V_{(L,1)}` of D.6.3).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Even.Record

namespace Charged

variable (N : ℕ) [NeZero N]

/-- The numbering of the charged letters. -/
def letterEquiv : Fin (2 * N) ≃ Bool × ZMod N :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv (ZMod.finEquiv N).toEquiv)

/-- The letter `l(s, u)`. -/
def letter (s : Bool) (u : ZMod N) : Fin (2 * N) := (letterEquiv N).symm (s, u)

/-- The grade of the carrier of a letter of charge `u`. -/
def grade (u : ZMod N) : ℕ := (-u).val

/-- The dual letter `l(s, −u)`. -/
def dual (x : Fin (2 * N)) : Fin (2 * N) := letter N (letterEquiv N x).1 (-(letterEquiv N x).2)

/-- The grades of `u` and `-u` add to `0` modulo `N`. -/
theorem grade_add_neg (u : ZMod N) : (grade N u + grade N (-u)) % N = 0 := by
  unfold grade
  rw [neg_neg, ← ZMod.val_add, neg_add_cancel, ZMod.val_zero]

end Charged

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {q : ℕ} (N : ℕ) [NeZero N]
  (V W : ℕ → F.Carrier (Fin q))

/-- **The carrier of a charged letter**: the right carrier at grade `−u` (`s = true`) or the left
carrier at grade `u`. -/
def chargedCarrier (x : Fin (2 * N)) : F.Carrier (Fin q) :=
  if (Charged.letterEquiv N x).1 then V (Charged.grade N (Charged.letterEquiv N x).2)
  else W (Charged.letterEquiv N x).2.val

/-- **The charged letters and their duals are mates**, when the carriers at grades of sum `≡ 0`
are. -/
theorem chargedMates
    (mateV : ∀ n m, (n + m) % N = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((V m).pass s) j l =
      ((passageBlock ((V n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _))
    (mateW : ∀ n m, (n + m) % N = 0 → ∀ (s : σ) (j l : F.X s), passageBlock ((W m).pass s) j l =
      ((passageBlock ((W n).pass s) l j)ᵀ).submatrix (Equiv.refl _) (Equiv.refl _)) :
    MateCarriers (2 * N) (fun _ => q) (chargedCarrier N V W) (Charged.dual N) (fun _ => rfl) := by
  intro x s j l
  have hd : Charged.letterEquiv N (Charged.dual N x) =
      ((Charged.letterEquiv N x).1, -(Charged.letterEquiv N x).2) := by
    simp [Charged.dual, Charged.letter]
  have hsum := Charged.grade_add_neg N (Charged.letterEquiv N x).2
  unfold chargedCarrier
  rw [hd]
  dsimp only
  split_ifs
  · exact mateV _ _ hsum s j l
  · have hsum' : ((Charged.letterEquiv N x).2.val + (-(Charged.letterEquiv N x).2).val) % N = 0 := by
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    exact mateW _ _ hsum' s j l

end SymPlGH.Evaluation.Odd.Record
