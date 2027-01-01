module

public import SymPlGH.Problem.CaiChenAdaptive.CaiChenAdaptiveExactMissContinuation

/-!
# An exact adaptive miss from a checked support frame

The public support frame and scalar program determine the selected
weighted ray and its cache lookup. Under a recursive completion
contract, a lookup miss yields one exact cache insertion. The
recursive client, its shared TM2 layout, and the call tree of a
complete run are inputs.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Core
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private abbrev F (d : ℕ) := finBitEncoding d
private abbrev Row (d : ℕ) := listBitEncoding (F d)
private abbrev Rows (d : ℕ) := listBitEncoding (Row d)
private abbrev Cache (d : ℕ) := listBitEncoding (Rows d)
private abbrev Frame (d : ℕ) :=
  prodBitEncoding (listBitEncoding unitBitEncoding)
    (Rows d)
private noncomputable abbrev Registry {d : ℕ}
    (P : Presentation d) :=
  listBitEncoding (listBitEncoding P.bitEncoding)
private noncomputable abbrev Base {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (checkedRawCSPBitEncoding L)
    natBitEncoding
private noncomputable abbrev Request {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Base P L)
    (prodBitEncoding (Frame d) (Row d))
private noncomputable abbrev Source {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding
    (prodBitEncoding (Request P L) (Cache d))
    (Registry P)
private noncomputable abbrev Answer {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (optionBitEncoding (Row d))
    (prodBitEncoding (Registry P)
      (prodBitEncoding natBitEncoding
        (optionBitEncoding (Row d))))
private noncomputable abbrev BranchInput {d : ℕ}
    (P : Presentation d)
    (L : WeightedLanguage P.K d) :=
  prodBitEncoding (Source P L) (Answer P)
private noncomputable abbrev Result {d : ℕ}
    (P : Presentation d) :=
  prodBitEncoding (Registry P)
    (prodBitEncoding (Cache d) (Row d))

end SymPlGH.Problem.CaiChen
