module

public import SymPlGH.Evaluation.Odd.Record.Cut.CutWordMul

/-!
# Crossings and adjacent exchanges of open-end elements

Lemma 15.24 (an adjacent exchange; the two cabled symmetries are inverses by
Lemma 15.16 and faithfulness on `e`; the endomorphism algebra of a word is the
ordered product of the letter algebras by the supplied crossings), Lemma 15.16 (`ω` is faithful).

For open-end elements (`IsOE`) of words of pieces, with `u_b` the uncut unit state of the letter `b`:

* `sMul_sTen_sTen` (L4a): `(x₁ ⊗ y₁)(x₂ ⊗ y₂) = (x₁ x₂) ⊗ (y₁ y₂)` when `x₂` crosses `y₁` unchanged.
* `moveBlock0_sTen_unit` (L4b): `moveBlock0 ν [b] (u_b ⊗ x) = x ⊗ u_b`.
* `moveBlock0_sTen_cut` (L4c): `moveBlock0 ν [b] (g ⊗ e s₀) = e s₀ ⊗ g` for a neutral state `s₀` of `ν`.
* `exchange_sTen` (L5 (iii)): the neutral exchange of the letters `a c` between the neutral projections of `P` and
  `Q` sends `y_P ⊗ (y_{ac} ⊗ y_Q)` to `y_P ⊗ (symm0_{a c} y_{ac} ⊗ y_Q)` for a right-linear state `y_{ac}` of `[a, c]`.
* `symm0_sTen_unit_left` (L5 (iv)): `symm0_{a c} (u_a ⊗ y) = y ⊗ u_a`;
  `symm0_sTen_unit_right_cut`: `e symm0_{a c} (y ⊗ u_c) = e (u_c ⊗ y)`, by the involution of the symmetry at `e`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **(L4a) The product of tensor products of open-end elements** (Section 15): when `x₂` is carried left past `y₁`
unchanged, `(x₁ ⊗ y₁)(x₂ ⊗ y₂) = (x₁ x₂) ⊗ (y₁ y₂)`. -/
theorem sMul_sTen_sTen (ν μ : List (Fin V.pieces)) {x₁ x₂ : V.St laws ν} {y₁ y₂ : V.St laws μ}
    (hx₁ : V.IsOE ν x₁) (hx₂ : V.IsOE ν x₂) (hy₁ : V.IsOE μ y₁) (hy₂ : V.IsOE μ y₂)
    (hcross : ocomp laws (V.moveBlock0 ν μ) (V.sTen y₁ x₂) = V.sTen x₂ y₁) :
    V.sMul (ν ++ μ) (V.sTen x₁ y₁) (V.sTen x₂ y₂) = V.sTen (V.sMul ν x₁ x₂) (V.sMul μ y₁ y₂) :=
  V.wordMul0_append_states ν μ hx₁.2.1 hx₂.2.1 hy₁.2.1 hx₁.2.2 hy₂.2.2 hcross

/-- **(L4b) The unit of a letter crosses an open-end element unchanged**: `moveBlock0 ν [b] (u_b ⊗ x) = x ⊗ u_b`. -/
theorem moveBlock0_sTen_unit (ν : List (Fin V.pieces)) (b : Fin V.pieces) {x : V.St laws ν} (hx : V.IsOE ν x) :
    ocomp laws (V.moveBlock0 ν [b]) (V.sTen (RecordDatum.unitState laws V.proj [b]) x) =
      V.sTen x (RecordDatum.unitState laws V.proj [b]) :=
  V.moveBlock0_states ν [b] (V.obimod_neutral (V.unitJ_neutral [b])) (V.projWord_ocomp_neutral (V.unitJ_neutral [b]))
    (fun a => V.passLetter_state_neutral a (V.unitJ_neutral [b])) hx

/-- **(L4c) An open-end element of a letter crosses a neutral state cut by `e`** (Lemma 15.24, by the involution
of the cabled symmetry at `e`): `moveBlock0 ν [b] (g ⊗ e s₀) = e s₀ ⊗ g`. -/
theorem moveBlock0_sTen_cut (ν : List (Fin V.pieces)) (b : Fin V.pieces) {s₀ : V.St laws ν}
    (hs₀ : s₀ ∈ V.neutral [] ν) {g : V.St laws [b]} (hg : V.IsOE [b] g) :
    ocomp laws (V.moveBlock0 ν [b]) (V.sTen g (ocut R V.comp s₀)) = V.sTen (ocut R V.comp s₀) g :=
  V.moveBlock0_cross_cut ν b hs₀ hg

/-- **(L5 (iii)) An adjacent exchange acts on the two exchanged factors** (Section 15): the neutral exchange of the
letters `a c` between the neutral projections of `P` and `Q` sends `y_P ⊗ (y_{ac} ⊗ y_Q)` to
`y_P ⊗ (symm0_{a c} y_{ac} ⊗ y_Q)`, for open-end elements `y_P`, `y_Q` and a right-linear state `y_{ac}` of `[a, c]`. -/
theorem exchange_sTen (P Q : List (Fin V.pieces)) (a c : Fin V.pieces) (yP : V.St laws P) (yac : V.St laws [a, c])
    (yQ : V.St laws Q) (hP : V.IsOE P yP) (hac : R.OLin laws yac) (hQ : V.IsOE Q yQ) :
    ocomp laws (ocast R (jflat_append V.base P (a :: c :: Q)).symm (jflat_append V.base P (c :: a :: Q)).symm
        (otensor laws (projWord laws V.proj P)
          (ocast R (jflat_append V.base [a, c] Q).symm (jflat_append V.base [c, a] Q).symm
            (otensor laws (V.symm0 a c) (projWord laws V.proj Q)))))
      (V.sTen yP (V.sTen yac yQ)) =
    V.sTen yP (V.sTen (ocomp laws (V.symm0 a c) yac) yQ) := by
  have hPQ := V.obimod_projWord0 Q
  have hM : R.OBimod laws (ocast R (jflat_append V.base [a, c] Q).symm (jflat_append V.base [c, a] Q).symm
      (otensor laws (V.symm0 a c) (projWord laws V.proj Q))) :=
    obimod_ocast _ _ (obimod_otensor (V.obimod_neutral (V.neutral_symm a c)) hPQ)
  -- the inner exchange
  have hin : ocomp laws (ocast R (jflat_append V.base [a, c] Q).symm (jflat_append V.base [c, a] Q).symm
      (otensor laws (V.symm0 a c) (projWord laws V.proj Q))) (V.sTen yac yQ) =
      V.sTen (ocomp laws (V.symm0 a c) yac) yQ := by
    unfold sTen
    rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ hac hPQ.2.1, hQ.2.2]
  rw [← hin]
  apply eq_of_heq
  refine (heq_ocomp rfl (jflat_append V.base P (a :: c :: Q)) (jflat_append V.base P (c :: a :: Q))
    (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
  rw [otensor_ocomp laws _ _ _ _ hP.2.1 hM.2.1, hP.2.2]
  exact (heq_ocast _ _ _).symm

/-- **(L5 (iv)) The unit of the passed letter crosses an open-end element**: `symm0_{a c} (u_a ⊗ y) = y ⊗ u_a`. -/
theorem symm0_sTen_unit_left (a c : Fin V.pieces) {y : V.St laws [c]} (hy : V.IsOE [c] y) :
    ocomp laws (V.symm0 a c) (V.sTen (RecordDatum.unitState laws V.proj [a]) y) =
      V.sTen y (RecordDatum.unitState laws V.proj [a]) := by
  have h := V.mlc_states c [a] (V.obimod_neutral (V.unitJ_neutral [a]))
    (V.projWord_ocomp_neutral (V.unitJ_neutral [a])) (V.passLetter_state_neutral c (V.unitJ_neutral [a])) hy
  rw [V.mlc_single c a] at h
  exact h

/-- **(L5 (iv)) The unit of the moving letter crosses an open-end element at the component `e`**:
`e symm0_{a c} (y ⊗ u_c) = e (u_c ⊗ y)`, from `symm0_{c a} (u_c ⊗ y) = y ⊗ u_c` and the involution of the symmetry at
`e` (`symm0_invol_cut`). -/
theorem symm0_sTen_unit_right_cut (a c : Fin V.pieces) {y : V.St laws [a]} (hy : V.IsOE [a] y) :
    ocut R V.comp (ocomp laws (V.symm0 a c) (V.sTen y (RecordDatum.unitState laws V.proj [c]))) =
      ocut R V.comp (V.sTen (RecordDatum.unitState laws V.proj [c]) y) := by
  have hP : ocomp laws (projWord laws V.proj [c, a]) (V.sTen (RecordDatum.unitState laws V.proj [c]) y) =
      V.sTen (RecordDatum.unitState laws V.proj [c]) y :=
    (V.isOE_sTen [c] [a] _ y (V.isOE_unitJ [c]) hy).2.2
  rw [← V.symm0_sTen_unit_left c a hy, ocomp_assoc, ocut_ocomp, V.symm0_invol_cut c a, ← ocut_ocomp, hP]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
