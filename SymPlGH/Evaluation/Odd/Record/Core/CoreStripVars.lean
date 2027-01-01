module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreWtReadings

/-!
# The places of the readings of the letters from the readings of the variables

Lemmas 14.36 and 14.37, with the quotient lemma, Lemma 12.4; the readers of a word subdivision are variables
of the tuple (Lemma 14.34).

When the readings of the far and the dual letter of every letter of a word subdivision are readings of variables of the
tuple (their values the codes of the shape `.closure 1`, their labels the code of the value `([Y p], 0, [])` of the
variable `p` of the tuple `Y`), and the variable of a reader is the code of the reader among the codes of the visit,
the readings are at their places in the form of `CoreStripPlaces` (`coreStripPlaces_of_vars`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt)

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q r : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {D : (Fin N → Fin q) → Prop}
  {localL stripL leafL : ℕ → Bool} {nC : ℕ} {carries : Fin S.coupons → Bool} {Kmax Omax : ℕ}

/-- **Every code gives a value of the shape `.closure 1`**, when the closures have at least one code. -/
theorem mem_shapeValues_closure_one (hK1 : 1 ≤ Kmax) (c : Fin d) :
    (([c], 0, []) : CoreValue readers d) ∈ shapeValues readers d (CoreShape.closure 1 : CoreShape Kmax Omax) := by
  refine List.mem_map.mpr ⟨_, TreeFold.mem_allWords _ _ _ (fun x _ => List.mem_finRange x) ?_, rfl⟩
  simp only [List.length_singleton, Fin.val_one']
  rw [Nat.mod_eq_of_lt (by omega)]

end SymPlGH.Evaluation.Odd.Record
