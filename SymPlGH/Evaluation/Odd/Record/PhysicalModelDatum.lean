module

public import SymPlGH.Evaluation.Odd.Record.PhysicalSlots

/-!
# The code datum: a record datum on the regular lists of codes

See Section 13. For sorts `S` with `n s` slots each, the codes `D_s` with `n s` points,
the full frame `A = ⊗_slots D` and its regular summand `K`, spanned by the regular lists; a regular list
is a slot permutation `k`, the list `slot (s, i) ↦ k_s(i)`. On `K` the product is the slotwise product
(`e_k e_{k'} = [k = k'] e_k`), the unit the sum of the regular lists, the slot permutation `g` acts by
`e_k ↦ e_{k g}`, one letter is a line of the code of the sort `a₀` passing the reference by the flip,
its readers are `Θ_i (e_k ⊗ e_y) = [k_{a₀}(i) = y] e_k ⊗ e_y`, the root is the unit and the character
is the evaluation at the identity list.

`codeDatum S n a₀` with `codeLaws`: a record datum with all its identities, over the rationals.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- The rationals as an exact field presentation. -/
abbrev rationalPresentation : ExactFieldPresentation where
  K := ℚ
  field := inferInstance
  algebra := inferInstance
  dimension := 1
  coordinates := (LinearEquiv.piUnique ℚ (fun _ : Fin 1 => ℚ)).symm
  intoQbar := algebraMap ℚ PlanarCounting.Statement.Qbar

namespace CodeModel

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

/-- The regular lists, numbered. -/
abbrev listOf : Fin (Fintype.card (SlotPerm n)) ≃ SlotPerm n := (Fintype.equivFin (SlotPerm n)).symm

variable {S n}

/-- The list `k g`. -/
def shift (i : Fin (Fintype.card (SlotPerm n))) (g : SlotPerm n) : Fin (Fintype.card (SlotPerm n)) :=
  (listOf S n).symm (listOf S n i * g)
/-- The slot permutation of a shifted index is the product of the slot permutation of the index with
`g`. -/
theorem listOf_shift (i : Fin (Fintype.card (SlotPerm n))) (g : SlotPerm n) :
    listOf S n (shift i g) = listOf S n i * g := by
  simp [shift]

/-- Shifting is injective in the permutation. -/
theorem shift_inj (i : Fin (Fintype.card (SlotPerm n))) (g g' : SlotPerm n) :
    shift i g = shift i g' ↔ g = g' := by
  constructor
  · intro h
    have := congrArg (listOf S n) h
    rw [listOf_shift, listOf_shift] at this
    exact mul_left_cancel this
  · rintro rfl
    rfl


end CodeModel

open CodeModel

variable (S : Type) [Fintype S] [DecidableEq S] (n : S → ℕ) (a₀ : S)

/-- **The code datum.** -/
abbrev codeDatum : RecordDatum rationalPresentation where
  sorts := S
  slots := n
  rdim := Fintype.card (SlotPerm n)
  mul := Matrix.of fun i ab => if ab.1 = i ∧ ab.2 = i then 1 else 0
  unit _ := 1
  slotAction g := Matrix.of fun i j => if j = shift i g then 1 else 0
  letters := 1
  letterDim _ := n a₀
  dual a := a
  letterSort _ := a₀
  passage _ := Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
  reader _ i := Matrix.of fun p p' => if p = p' ∧ listOf S n p.1 a₀ i = p.2 then 1 else 0
  coupons := 0
  couponIn k := k.elim0
  couponOut k := k.elim0
  coupon k := k.elim0
  cup _ := Matrix.of fun x _ => if x.1 = x.2.1 then 1 else 0
  cap _ := Matrix.of fun _ x => if x.1 = x.2.1 then 1 else 0
  root _ := 1
  reading i := if listOf S n i = 1 then 1 else 0
  conj := RingHom.id ℚ

end SymPlGH.Evaluation.Odd.Record
