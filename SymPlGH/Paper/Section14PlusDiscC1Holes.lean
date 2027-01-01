module

public import SymPlGH.Paper.Section14PlusDiscC1Chain

/-!
# The values of the discs of an arrangement of a code at their stations (Lemma 14.50, in the proof of Lemma 14.36)

The values of the discs inside an arrangement of a code (`c1Vals` at `decodeArr`) are, disc by disc from the left, the
station rows of the discs of the filling at their lifts (`c1HoleRows`), each read at its station (`c1HoleSts`): the
left block of the numbered fronts to its right at the station of the arrangement.

* `c1HoleRows`, `c1HoleSts`: the station rows of the discs at every station and the stations of the discs;
* `c1Vals_decodeArr`: **the values of the discs are their station rows at their stations**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open Matrix SymPlGH SymPlGH.Evaluation.Odd.Record SymPlGH.Paper.StepsDiscs
open PlanarCounting.Statement (ExactFieldPresentation)

/-- Appending two families of maps and two families of arguments pointwise. -/
theorem fin_append_apply₂ {a b : ℕ} {X Y : Type} (f : Fin a → X → Y) (g : Fin b → X → Y) (x : Fin a → X)
    (y : Fin b → X) : (fun j => Fin.append f g j (Fin.append x y j)) = Fin.append (fun j => f j (x j)) fun j => g j (y j) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]
  · simp only [Fin.append_right]

section Lifted

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {M : MoritaLines R laws}
  {hsize : ∀ b, 0 < M.size b} (ML : MultLines M hsize) {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) {readers : Fin n → ℕ} (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a)
  (act : H → R.Perms → R.Perms)

/-- **The station rows of the discs of an arrangement of a code** at the right lift `ρ`, from the left: the station
row of the disc of the filling at its lift (the left lift of the fronts to its right) at every station. -/
def c1HoleRows (ρ : H) : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → (decodeArr S l t).2.2.Filling readers R.Perms →
      Fin (decodeArr S l t).2.2.holes → Fin M.blocks → M.PRow
  | [], _, _, _ => fun j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab, x =>
      Fin.append (fun _ b => stationRow ML T mat A readers hreaders (leftLift T.σ (decodeArr S l t).2.1 ρ) x.1.1 x.1.2
          lab.2.1.2.1 lab.2.1.2.2 b)
        (c1HoleRows ρ l t lab.2.2 x.2)
  | .leg _ _ :: l, t, lab, x => Fin.append (fun j => Fin.elim0 j) (c1HoleRows ρ l t lab.2.2 x.2)

/-- **The stations of the discs of an arrangement of a code** at the right lift `ρ` and the station `c`, from the
left: the left block of the numbered fronts to the right of the disc at `c`. -/
def c1HoleSts (ρ : H) (c : Fin M.blocks) : (l : List (ArrItem n)) → (t : List (List (Fin n))) →
    (decodeArr S l t).2.2.Local readers R.Perms → Fin (decodeArr S l t).2.2.holes → Fin M.blocks
  | [], _, _ => fun j => Fin.elim0 j
  | .hole _ _ _ _ :: l, t, lab =>
      Fin.append (fun _ => (M.leftOf (T.selWord readers hreaders ((decodeArr S l t).2.2.tsel lab.2.2)
          (leftLift T.σ (decodeArr S l t).2.1 ρ)) c).getD c)
        (c1HoleSts ρ c l t lab.2.2)
  | .leg _ _ :: l, t, lab => Fin.append (fun j => Fin.elim0 j) (c1HoleSts ρ c l t lab.2.2)

/-- **The values of the discs of an arrangement of a code are their station rows at their stations.** -/
theorem c1Vals_decodeArr : ∀ (ρ : H) (c : Fin M.blocks) (l : List (ArrItem n)) (t : List (List (Fin n)))
    (lab : (decodeArr S l t).2.2.Local readers R.Perms) (x : (decodeArr S l t).2.2.Filling readers R.Perms),
    c1Vals ML T mat A readers hreaders ρ c (decodeArr S l t).2.2 lab x =
      fun j => c1HoleRows ML T mat A hreaders ρ l t lab x j (c1HoleSts T hreaders ρ c l t lab j)
  | _, _, [], _, _, _ => funext fun j => Fin.elim0 j
  | ρ, c, .hole _ _ _ _ :: l, t, lab, x => by
      change Fin.append _ (c1Vals ML T mat A readers hreaders ρ c (decodeArr S l t).2.2 lab.2.2 x.2) = _
      rw [c1Vals_decodeArr ρ c l t lab.2.2 x.2]
      refine Eq.trans ?_ (fin_append_apply₂ _ _ _ _).symm
      rfl
  | ρ, c, .leg _ _ :: l, t, lab, x => by
      change Fin.append _ (c1Vals ML T mat A readers hreaders ρ c (decodeArr S l t).2.2 lab.2.2 x.2) = _
      rw [c1Vals_decodeArr ρ c l t lab.2.2 x.2]
      refine Eq.trans ?_ (fin_append_apply₂ _ _ _ _).symm
      congr 1
      funext j
      exact Fin.elim0 j

end Lifted

end SymPlGH.Paper.Section14Record
