module

public import SymPlGH.Evaluation.Odd.Record.LegCopies
public import SymPlGH.Evaluation.Odd.Record.Even.EvenEvalCompressed

/-!
# The legs of the labellings of the text commute with the operation

Lemma 14.36 (in the proof of preservation the supports are pulled back through the positions and
lists of `v`, slot images of group words, which commute with `φ_κ`), Lemma 14.34 (the
variables of the text and the positions at the word nodes), read in the labelled frame of Lemmas 13.25 and 13.27.

The coordinates of a labelling of the text that consistency does not fix are the coordinates `ps` of the variables of
the text and the coordinates `wc` of the turn slots of the word nodes. A family of labellings that reads, at every
tuple of a domain, the tuple `y` at the variables and the turn tuple `τ` at the turn slots (`Agrees`) has commuting
legs (`LiftedLetters.commutingLegs_of_agrees`) as soon as the legs of every variable are copies of a block of the
tuples and the legs of every turn slot commute with the operation.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)

namespace LiftedLetters

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws} {readers : Fin n → ℕ} {q d : ℕ} (CL : RecordCodeLegs R laws q)
  (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)
  (mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K)
  (A : H → Matrix R.Reg R.Reg L.K) (op : Fin q → Fin q → Fin q → Fin q)

/-- **The legs of a family of labellings of the text commute with the operation** (Lemma 14.36):
when every coordinate not
fixed by consistency is a variable or a turn slot, the family reads the tuple `y` at the variables and the turn tuple
`τ` at the turn slots on `D`, the legs of every variable are a copy of a block of the tuples, and the legs of every
turn slot commute with the operation on `D`. -/
theorem commutingLegs_of_agrees (ρ : H) {u v : List (Fin n)} (e : Expr S u v) (ps wc : List ℕ) {N : ℕ}
    (D : (Fin N → Fin q) → Prop) (lab : (Fin N → Fin q) → Expr.Labels R.Perms readers e)
    (y τ : (Fin N → Fin q) → List (Fin d))
    (hag : ∀ z, D z → Agrees code hr e (lab z) ps (y z) ∧ Agrees code hr e (lab z) wc (τ z))
    (hcov : ∀ j, j < Expr.arity e → ¬ T.FreeCoord laws mat A ρ e j → j ∈ ps ∨ j ∈ wc)
    (hvar : ∀ i (hi : i < ps.length), ∃ π : Fin (CL.legWidth (T.kindAt ρ e ps[i])) → Fin N, ∀ z, D z →
      ∃ t, (y z)[i]? = some t ∧ CL.atomBlock code (T.kindAt ρ e ps[i]) t = some (fun k => z (π k)))
    (hturn : ∀ m (hm : m < wc.length), ∃ B : (Fin N → Fin q) → Fin (CL.legWidth (T.kindAt ρ e wc[m])) → Fin q,
      (∀ z₁ z₂ z₃, D z₁ → D z₂ → D z₃ →
        B (combineTuple op z₁ z₂ z₃) = fun k => op (B z₁ k) (B z₂ k) (B z₃ k)) ∧
      ∀ z, D z → ∃ t, (τ z)[m]? = some t ∧ CL.atomBlock code (T.kindAt ρ e wc[m]) t = some (B z)) :
    T.CommutingLegs CL code hr mat A op ρ e D lab := by
  intro j hj hfree
  rcases hcov j hj hfree with hjp | hjw
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hjp
    obtain ⟨π, hπ⟩ := hvar i hi
    refine ⟨fun z k => z (π k), fun z₁ z₂ z₃ _ _ _ => rfl, fun z hz => ?_⟩
    obtain ⟨t, ht, hb⟩ := hπ z hz
    refine ⟨t, ?_, hb⟩
    have h1 := (List.forall₂_iff_get.mp (hag z hz).1).2 i hi (by
      rw [← (List.forall₂_iff_get.mp (hag z hz).1).1]; exact hi)
    simp only [List.get_eq_getElem] at h1
    rw [h1, ← List.getElem?_eq_getElem, ht]
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hjw
    obtain ⟨B, hBc, hB⟩ := hturn m hm
    refine ⟨B, hBc, fun z hz => ?_⟩
    obtain ⟨t, ht, hb⟩ := hB z hz
    refine ⟨t, ?_, hb⟩
    have h1 := (List.forall₂_iff_get.mp (hag z hz).2).2 m hm (by
      rw [← (List.forall₂_iff_get.mp (hag z hz).2).1]; exact hm)
    simp only [List.get_eq_getElem] at h1
    rw [h1, ← List.getElem?_eq_getElem, ht]

end LiftedLetters

end SymPlGH.Evaluation.Odd.Record
