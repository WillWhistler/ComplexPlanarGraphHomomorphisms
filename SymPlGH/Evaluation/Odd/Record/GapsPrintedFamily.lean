module

public import SymPlGH.Evaluation.Odd.Record.GapMembersProgram
public import SymPlGH.Evaluation.Odd.Record.ParityCapStep
public import SymPlGH.Evaluation.Odd.Record.ParityPairProgram

/-!
# The components at the gaps of a family with finitely many members are printed

Lemma 15.24 (the vertex table records the component reached at its gap) and Theorem 15.20.

For a family of verification components with finitely many members, numbered by `Fin m`, the members keyed at the
vertices and at the caps of a shaped input from the member chosen by its top label (`famTreeGaps`, `famCapGaps`)
are printed by one program for all shaped inputs (`gapsPrinted_of_finite`, the statement `GapsPrinted`). The maps of
member numbers are coded by naturals (`mapCode`); the tables of the member readings move them by the slot
permutations of the labels (`familyTables`). The reading of the tree state gives the map from the chosen member to
the member at each vertex (`gapCodes_family`, against `treeGapsOf`), the reading of the cap system the map at each cap
(`capRun_family`, against `capGapsOf`), and finite tables give the member of the top label and the code of the
component at each map (`gapsProgram`). Only the finiteness of the members and the moves of the members by the labels
enter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open PlanarCounting.Statement (ExactFieldPresentation)
open TreeFold (Entry VCode)

local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "NN" => prodBitEncoding natBitEncoding natBitEncoding
local notation "TKB" => prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)
local notation "TLP" =>
  prodBitEncoding (listBitEncoding (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding)))
    (listBitEncoding natBitEncoding)

namespace GapFold

section Generic

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ} {d : ℕ}
  (T : GTables) (code : G ↪ Fin d)

end Generic

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- The label of a label code. -/
def labelOf {d : ℕ} (code : R.Perms ↪ Fin d) (c : ℕ) : Option R.Perms :=
  if h : c < d then Expr.decodePerm code ⟨c, h⟩ else none

section Members

variable {ι : Type} {m : ℕ} (eι : ι ≃ Fin m) (mv : R.Perms → ι → ι)

variable (m) in
/-- The number of maps of member numbers. -/
abbrev mapCount : ℕ := Fintype.card (Fin m → Fin m)

/-- **The code of a map of member numbers.** -/
def mapCode (F : Fin m → Fin m) : ℕ := (Fintype.equivFin (Fin m → Fin m) F).val

/-- The map of member numbers with a code. -/
def mapOf (f : ℕ) (h : f < mapCount m) : Fin m → Fin m := (Fintype.equivFin (Fin m → Fin m)).symm ⟨f, h⟩

variable {d : ℕ} (code : R.Perms ↪ Fin d)

end Members

section Program

end Program

end GapFold

namespace VerificationData

open GapFold

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

end VerificationData

end SymPlGH.Evaluation.Odd.Record
