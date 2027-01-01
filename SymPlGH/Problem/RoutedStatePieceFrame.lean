module

public import SymPlGH.Problem.RoutedBinaryStates
public import SymPlGH.Problem.Record.RecordProductFrame
public import SymPlGH.Problem.Record.RecordSharedLabelFrame

/-!
# A joined frame for one routed state piece

The local choices are fixed on a piece. The two child frames
carry their own disjoint occurrences. The physical tie list
identifies the shared sites after the independent product.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Complexity.Structured

abbrev OccurrenceTies := List (ℕ × ℕ)
abbrev occurrenceTieBits : BitEncoding OccurrenceTies :=
  listBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)

variable {d n : ℕ}

/-- A chosen local word and the two actual child frames give
one physical candidate for the parent frame. -/
abbrev RoutedStatePieceInput (d : ℕ) :=
  (List (Fin d) × (RecordFrameCode d × RecordFrameCode d)) × OccurrenceTies

/-- The bit encoding of `RoutedStatePieceInput d`. -/
abbrev routedStatePieceBits (d : ℕ) : BitEncoding (RoutedStatePieceInput d) :=
  prodBitEncoding
    (prodBitEncoding (listBitEncoding (finBitEncoding d))
      (prodBitEncoding (recordFrameCodeBits d) (recordFrameCodeBits d)))
    occurrenceTieBits

/-- The product of the two frame lists is formed before the
actual repeated occurrence equalities are imposed. -/
def routedStatePieceFrameProgram (d : ℕ) (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d) :
    Program (RoutedStatePieceInput d) (RecordFrameCode d) (routedStatePieceBits d) (recordFrameCodeBits d) := by
  let D := finBitEncoding d
  let Word := listBitEncoding D
  let F := recordFrameCodeBits d
  let Children := prodBitEncoding F F
  let Piece := prodBitEncoding Word Children
  let data := projectFirst Piece occurrenceTieBits
  let labels := (projectFirst Word Children).comp data
  let children := (appendRecordFrameProgram d).comp ((projectSecond Word Children).comp data)
  let markers := (mapFramedList (constant D unitBitEncoding ())).comp labels
  let localFrame := markers.fanout ((singletonFramedList Word).comp labels)
  let independent := (appendRecordFrameProgram d).comp (localFrame.fanout children)
  exact (recordSharedLabelFrameProgram d fallback op).comp
    (independent.fanout (projectSecond Piece occurrenceTieBits))

/-- The state piece frame joins the local frames under the shared labels. -/
@[simp] theorem routedStatePieceFrameProgram_run {d : ℕ}
    (fallback : Fin d) (op : Fin d → Fin d → Fin d → Fin d)
    (labels : List (Fin d)) (l r : RecordFrameCode d) (ties : OccurrenceTies) :
    (routedStatePieceFrameProgram d fallback op).run ((labels,(l,r)),ties) =
      (recordSharedLabelFrameProgram d fallback op).run
        ((appendRecordFrameProgram d).run
          ((List.replicate labels.length (),[labels]),(appendRecordFrameProgram d).run (l,r)),ties) := by
  have markers : (constant (finBitEncoding d) unitBitEncoding ()).run = fun _ => () :=
    funext fun x => constant_run _ _ _ x
  simp [routedStatePieceFrameProgram,markers]

variable {Beta Gamma L R : Type*} {locals leftArity rightArity : ℕ}
variable (left : (Fin leftArity → Fin d) → Beta → Option L)
variable (right : (Fin rightArity → Fin d) → Gamma → Option (Beta × R))
variable (column : Gamma)
variable (key : (Fin locals → Fin d) × (L × (Beta × R)))

end SymPlGH.Record
