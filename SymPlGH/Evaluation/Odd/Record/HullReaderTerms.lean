module

public import SymPlGH.Evaluation.Odd.Record.HullTermsTree
public import SymPlGH.Evaluation.Odd.Record.VerificationPieces
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralAct
public import SymPlGH.Core.ListTakeDrop

/-!
# The readers of a tree state at the hull of a group

See Section 15.

For a tree state without grows on a word of pieces `U`, the term read by the readers of `U` factors at the hull of
every nonempty group of its vertices as `(Θ_L ⊗ (Θ_M ∘ termOf tb ℓb) ⊗ Θ_{R'}) ∘ y` (`readerHull_of_flat`): `L`, `M`,
`R'` are the pieces before, in and after the hull, `tb` is a tree state without grows on the hull, and `y` is
right-linear. The readers of `U` are the tensor product of the readers of the three parts (`readerWord_append`), and
they pass the interval term by the interchange law.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Bend HullProduct

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- The three parts of a word read as a mapped word are the images of its three parts. -/
theorem map_parts_of_append {α β : Type} (f : α → β) {U : List α} {a₁ M a₂ : List β} (hw : a₁ ++ M ++ a₂ = U.map f) :
    a₁ = (U.take a₁.length).map f ∧ M = ((U.drop a₁.length).take M.length).map f ∧
      a₂ = (U.drop (a₁.length + M.length)).map f := by
  have hn : (a₁ ++ M).length = a₁.length + M.length := List.length_append
  refine ⟨?_, ?_, ?_⟩
  · have e := congrArg (List.take a₁.length) hw
    rw [List.append_assoc, List.take_left' rfl, ← List.map_take] at e
    exact e
  · have e := congrArg (fun l => (l.drop a₁.length).take M.length) hw
    simp only [List.append_assoc, List.drop_left' rfl, List.take_left' rfl, ← List.map_drop, ← List.map_take] at e
    exact e
  · have e := congrArg (List.drop (a₁.length + M.length)) hw
    rw [List.drop_left' hn, ← List.map_drop] at e
    exact e

/-- A word is the concatenation of its three parts at an interval. -/
theorem take_append_take_drop {α : Type} (U : List α) (lo len : ℕ) :
    U.take lo ++ (U.drop lo).take len ++ U.drop (lo + len) = U :=
  SymPlGH.Core.take_append_take_drop U lo len

variable {p : ℕ} {base : Fin p → Fin R.letters} (rd : R.PieceReaders base) (hrb : ∀ a, R.OBimod laws (rd a))

include hrb in
/-- **The readers of a tree state factor at the hull of every nonempty group of its vertices** (Section 15): the
reader-projected term of a tree state without grows on `U` is `(Θ_L ⊗ (Θ_M ∘ termOf tb ℓb) ⊗ Θ_{R'}) ∘ y`, up to the
word casts, with `L`, `M`, `R'` the pieces before, in and after the hull of the positions of the vertex, `tb` a tree
state without grows on the hull and `y` right-linear. -/
theorem readerHull_of_flat (act : R.Perms → Fin R.letters → ℕ → ℕ) (U : List (Fin p))
    {t : Expr R.signature [] (U.map base)} (ht : IsFlatTreeState t) (ℓ : Expr.Labels R.Perms R.readerCount t)
    {x : TreeVertex R.signature R.Perms} (hx : x ∈ treeVertices act t ℓ) (hne : x.positions ≠ []) :
    ∃ (tb : Expr R.signature [] (((U.drop (lo x.positions)).take (len x.positions)).map base))
      (ℓb : Expr.Labels R.Perms R.readerCount tb)
      (y : R.OMap [] ((U.take (lo x.positions)).map base ++ [] ++
        (U.drop (lo x.positions + len x.positions)).map base)),
      IsFlatTreeState tb ∧ R.OLin laws y ∧
      HEq (ocomp laws (readerWord laws rd U) (termOf R laws t ℓ))
        (ocomp laws (otensor laws (otensor laws (readerWord laws rd (U.take (lo x.positions)))
            (ocomp laws (readerWord laws rd ((U.drop (lo x.positions)).take (len x.positions)))
              (termOf R laws tb ℓb)))
          (readerWord laws rd (U.drop (lo x.positions + len x.positions)))) y) := by
  obtain ⟨a₁, M, a₂, tb, ℓb, y, htb, h1, h2, hw, hy, hT⟩ := hullFact_of_flat (laws := laws) act ht ℓ x hx hne
  obtain ⟨e1, e2, e3⟩ := map_parts_of_append base hw
  rw [h1] at e1 e2 e3
  rw [h2] at e2 e3
  subst e1 e2 e3
  refine ⟨tb, ℓb, y, htb, hy, ?_⟩
  have hU : U = U.take (lo x.positions) ++ (U.drop (lo x.positions)).take (len x.positions) ++
      U.drop (lo x.positions + len x.positions) := (take_append_take_drop U _ _).symm
  have hR : HEq (readerWord laws rd U)
      (otensor laws (otensor laws (readerWord laws rd (U.take (lo x.positions)))
        (readerWord laws rd ((U.drop (lo x.positions)).take (len x.positions))))
        (readerWord laws rd (U.drop (lo x.positions + len x.positions)))) :=
    (congr_arg_heq (readerWord laws rd) hU).trans ((readerWord_append rd _ _).trans
      (heq_otensor (by simp) (by simp) rfl rfl (readerWord_append rd _ _) HEq.rfl))
  have hmap : U.map base = (U.take (lo x.positions)).map base ++
      ((U.drop (lo x.positions)).take (len x.positions)).map base ++
        (U.drop (lo x.positions + len x.positions)).map base := by
    conv_lhs => rw [hU]
    simp
  refine (heq_ocomp (laws := laws) rfl hmap hmap hR hT).trans (heq_of_eq ?_)
  have hRM := obimod_readerWord_of laws hrb ((U.drop (lo x.positions)).take (len x.positions))
  have hRR := obimod_readerWord_of laws hrb (U.drop (lo x.positions + len x.positions))
  rw [ocomp_assoc]
  unfold gapIns
  rw [otensor_ocomp laws _ _ _ _ (olin_otensor (olin_oid _) (olin_termOf laws tb ℓb)) hRR.2.1,
    otensor_ocomp laws _ _ _ _ (olin_oid _) hRM.2.1, ocomp_oid_right, ocomp_oid_right]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
