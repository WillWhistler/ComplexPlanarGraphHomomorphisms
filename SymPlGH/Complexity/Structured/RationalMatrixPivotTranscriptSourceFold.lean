module

public import SymPlGH.Complexity.Structured.RationalMatrixPivotTranscriptStepProgram
public import SymPlGH.Complexity.Structured.CappedThreadFold
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Source-paid rational Gaussian fold with printed pivot columns

The complete initial matrix and supplied column schedule print a unary
cap before the physical fold. The capped host is polynomial-time on all
encoded inputs. Exactness needs a bound on the ordinary transcript
state at each prefix; that mathematical bound is proved separately.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

private abbrev QL := listBitEncoding ratBitEncoding
private abbrev QLL := listBitEncoding QL
private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev GaussianState := prodBitEncoding N QLL
private abbrev TranscriptState := prodBitEncoding GaussianState NL
private abbrev Source := inputEncoding GaussianState N

end SymPlGH.Complexity.Structured
