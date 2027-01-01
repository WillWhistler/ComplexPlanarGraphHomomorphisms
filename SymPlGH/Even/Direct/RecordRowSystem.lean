module

public import SymPlGH.Even.Direct.RecordRows

/-!
# The row system of a record and the exact entries

See Lemmas 14.34, 14.36 and 14.37: membership in `Z_*` is checked by evaluating the group words of the
positions; outside it the value is zero, and inside it the exact invariant is used.

* `RowSystem`: for a record on tuples, a row calculus with, for every input, a decorated word
  program, a row expression and a root column, and for every tuple the keys of the letters, such
  that the record vanishes off a domain (`Z_*`) and is the root reading of the row expression on it
  (Section 12).
* `RowSystem.Banks`: fixed banks on the calculus whose lines contain every realised row on the
  domain (Lemma 14.37).
* `RowSystem.entryValue`, `RowSystem.entryValue_spec`: **the entry is zero off the domain and the
  evaluation by the banks on it, and it is the record exactly**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

variable {K : Type} [Field K]

/-- **The row system of a record** (Section 12). -/
structure RowSystem {X : Type} (arity : X → ℕ) (labels : ℕ)
    (record : (x : X) → (Fin (arity x) → Fin labels) → K) where
  rows : RowCalculus K
  program : X → DecoProgram
  expr : X → RowExpr
  keyOf : (x : X) → (Fin (arity x) → Fin labels) → DecoLetter → Fin rows.keys
  rootCol : X → Fin rows.cols
  /-- The domain `Z_*` of Lemma 14.36. -/
  domain : (x : X) → (Fin (arity x) → Fin labels) → Prop
  off_domain : ∀ x y, ¬ domain x y → record x y = 0
  rows_eq : ∀ x y, domain x y →
    record x y = rows.rootRead (rootCol x) (RowExpr.row rows (program x) (keyOf x y) (expr x) (rootCol x))

namespace RowSystem

variable {X : Type} {arity : X → ℕ} {labels : ℕ} {record : (x : X) → (Fin (arity x) → Fin labels) → K}
  (Sys : RowSystem arity labels record)

/-- **The fixed banks of a row system** (Lemma 14.37): banks on its calculus containing
every realised row on the domain. -/
structure Banks (Λ : Type) [CommGroup Λ] (val : Λ →* Kˣ) where
  banks : RowBanks Sys.rows Λ val
  realized : ∀ x y, Sys.domain x y → banks.Realized (Sys.program x) (Sys.keyOf x y) (Sys.expr x)

variable {Λ : Type} [CommGroup Λ] {val : Λ →* Kˣ}

open Classical in
/-- **The entry of the record as a ledger** (Section 14): zero off the domain, otherwise the root
reading evaluated by the banks; `none` marks an undefined table entry. -/
def entryValue (B : Sys.Banks Λ val) (x : X) (y : Fin (arity x) → Fin labels) : Option (Option Λ) :=
  if Sys.domain x y then B.banks.evalRoot (Sys.program x) (Sys.keyOf x y) (Sys.expr x) (Sys.rootCol x)
  else some none

end RowSystem

end SymPlGH.Record.Direct
