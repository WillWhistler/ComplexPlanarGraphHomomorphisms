module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreShapes

/-!
# The values of the readings of the nested fold of an island core at a tuple

Lemma 14.36 (the readings at the local legs are positions and
lists), Lemma 14.37, with the quotient lemma of Lemma 12.4.

At a tuple every reading of the nested fold of a core takes a value of its shape (`CoreShape`): the input letter of the
core (`coreInValue`); the labels of its closure (`coreClosureValue`); the labels and the code of the label of a local
composite (`coreLocalValue`); the labels, the code of the label and the denotation of the selected output word of a leaf
at the lifts (`coreLeafValue`). The labels of a node are the codes of its variables followed by its turn tuple, the
slots read at its word coordinates (the positions of Lemma 14.36): the closure, the local coupons and the leaf coupons
are tables, without variables, read through their turn tuples alone. The value lies in the values of the shape when
the number of the labels and the length of the output word are those of the shape (`coreInValue_mem`,
`coreClosureValue_mem`, `coreLocalValue_mem`, `coreLeafValue_mem`), so its code (`valueCode`) is below the number of
the values of the shape and determines the value. The label is stored through its code and read back by `coreTwistOf`
(`coreTwistOf_code`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)

section Values

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n}
  {H : Type} {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} (code : R.Perms ↪ Fin d)

/-- The value of the input letter of a core: the letter as a selected word. -/
def coreInValue (s : Σ a : Fin n, Fin (readers a)) : CoreValue readers d := ([], 0, [s])

/-- The value of the closure `cl` of a core at a tuple: the codes of its variables followed by its turn tuple `τ`. -/
def coreClosureValue (v : CoreVisit.Of Wk) (cl : CExpr S) (τ : List (Fin d)) (z : Fin N → Fin q) :
    CoreValue readers d :=
  ((v.row.y z).take (nVars cl) ++ τ, 0, [])

/-- The value of a local composite with local coupon `f` at a tuple: the codes of `f` followed by its turn tuple `τ`,
and the code of the twist. -/
def coreLocalValue (w : CoreVisit.Of Wk) (f : CExpr S) (τ : List (Fin d)) (z : Fin N → Fin q) : CoreValue readers d :=
  ((w.row.y z).take (nVars f) ++ τ, (code (w.tw z) : ℕ), [])

/-- The value of a leaf at a tuple: its codes followed by its turn tuple `τ`, the code of its twist and its selected
output word. -/
def coreLeafValue (w : CoreVisit.Of Wk) (τ : List (Fin d)) (z : Fin N → Fin q) : CoreValue readers d :=
  (w.row.y z ++ τ, (code (w.tw z) : ℕ), (Wk.AL z).den (w.sv z))

/-- **The twist of a code stored as a number**: the twist with that code, `1` at the numbers that are no code. -/
def coreTwistOf (k : ℕ) : R.Perms :=
  if h : k < d then (Expr.decodePerm code ⟨k, h⟩).getD 1 else 1

/-- **The twist stored through its code is read back.** -/
theorem coreTwistOf_code (g : R.Perms) : coreTwistOf code (code g : ℕ) = g := by
  simp only [coreTwistOf, (code g).isLt, ↓reduceDIte, Fin.eta, Expr.decodePerm_code, Option.getD_some]

variable {Kmax Omax : ℕ}

/-- The input values of a core are values. -/
theorem coreInValue_mem (s : Σ a : Fin n, Fin (readers a)) :
    coreInValue (d := d) s ∈ shapeValues readers d (CoreShape.inLetter : CoreShape Kmax Omax) :=
  List.mem_map.mpr ⟨s, mem_readerSlotList readers s, rfl⟩

/-- The closure values of a core are values. -/
theorem coreClosureValue_mem (v : CoreVisit.Of Wk) (cl : CExpr S) (τ : List (Fin d)) (z : Fin N → Fin q)
    (k : Fin (Kmax + 1)) (hk : ((v.row.y z).take (nVars cl) ++ τ).length = k) :
    coreClosureValue v cl τ z ∈ shapeValues readers d (CoreShape.closure k : CoreShape Kmax Omax) :=
  List.mem_map.mpr ⟨_, TreeFold.mem_allWords _ _ _ (fun x _ => List.mem_finRange x) hk, rfl⟩

/-- The local values of a core are values. -/
theorem coreLocalValue_mem (w : CoreVisit.Of Wk) (f : CExpr S) (τ : List (Fin d)) (z : Fin N → Fin q)
    (k : Fin (Kmax + 1)) (hk : ((w.row.y z).take (nVars f) ++ τ).length = k) :
    coreLocalValue code w f τ z ∈ shapeValues readers d (CoreShape.local k : CoreShape Kmax Omax) := by
  simp only [shapeValues, coreLocalValue, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, TreeFold.mem_allWords _ _ _ (fun x _ => List.mem_finRange x) hk, _, (code (w.tw z)).isLt, rfl⟩

/-- The leaf values of a core are values. -/
theorem coreLeafValue_mem (w : CoreVisit.Of Wk) (τ : List (Fin d)) (z : Fin N → Fin q) (k : Fin (Kmax + 1))
    (m : Fin (Omax + 1)) (hk : (w.row.y z ++ τ).length = k) (hm : ((Wk.AL z).den (w.sv z)).length = m) :
    coreLeafValue code w τ z ∈ shapeValues readers d (CoreShape.leaf k m : CoreShape Kmax Omax) := by
  simp only [shapeValues, coreLeafValue, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨_, TreeFold.mem_allWords _ _ _ (fun x _ => List.mem_finRange x) hk, _, (code (w.tw z)).isLt, _,
    TreeFold.mem_allWords _ _ _ (fun x _ => mem_readerSlotList readers x) hm, rfl⟩

end Values

end SymPlGH.Evaluation.Odd.Record
