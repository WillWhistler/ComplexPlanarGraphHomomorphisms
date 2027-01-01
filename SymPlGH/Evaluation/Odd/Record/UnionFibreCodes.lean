module

public import SymPlGH.Even.Direct.WordTabSegment

/-!
# The values of the fibres of the unions read from an injective code

Lemma 14.36 (the decoration clause: the fibre `{τ = k}` of the top label).

The fibres of a union are numbered by an equivalence of a finite type of members and carry the codes of the members.
When the label at a tuple is the code of a member, it is the code of the member numbered `m` exactly when `m` is the
number of that member (`code_eq_symm_iff`), the premise `hcode` of the closure of the unions (`label_code_iff`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

section Codes

variable {G : Type} [Fintype G] {r : ℕ} (c : G → Fin r) (hc : Function.Injective c)

include hc in
/-- **The code of a member is the code of the member numbered `m` exactly when `m` is its number.** -/
theorem code_eq_symm_iff (g : G) (m : Fin (Fintype.card G)) :
    c g = c ((Fintype.equivFin G).symm m) ↔ m = Fintype.equivFin G g := by
  constructor
  · intro h
    rw [hc h, Equiv.apply_symm_apply]
  · rintro rfl
    rw [Equiv.symm_apply_apply]

include hc in
/-- **A label that is the code of a member reads the number of the member** among the codes of the numbered
members. -/
theorem label_code_iff {Z : Type} (lab : Z → Fin r) (g : Z → G) (hlab : ∀ z, lab z = c (g z)) (z : Z)
    (m : Fin (Fintype.card G)) :
    lab z = c ((Fintype.equivFin G).symm m) ↔ m = Fintype.equivFin G (g z) := by
  rw [hlab z]
  exact code_eq_symm_iff c hc (g z) m

end Codes

end SymPlGH.Evaluation.Odd.Record
