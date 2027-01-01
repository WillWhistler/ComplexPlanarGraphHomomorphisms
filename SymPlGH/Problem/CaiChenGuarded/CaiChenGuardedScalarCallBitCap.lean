module

public import SymPlGH.Problem.CaiChenGuarded.CaiChenGuardedScalarReturnFrameBitCap

/-!
# Source-relative byte cap for a guarded scalar call

The runtime call carries the original checked CSP, completed packet
stack, active level, prefix, and one finite-domain colour. The stack
byte invariant is the only nonlocal size input to this calculation.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH
open SymPlGH.Statement
open SymPlGH.Complexity.Structured

private theorem natBitEncoding_size_le_self
    (value : ℕ) : natBitEncoding.size value ≤ value := by
  induction value with
  | zero =>
      rw [natBitEncoding_size_eq_natSize]
      decide
  | succ value ih =>
      have h := natBitEncoding_size_succ_le value
      omega

/-- Direct framed-product byte allowance for one source-bearing
scalar call. -/
def guardedScalarCallBitBudget
    (d sourceBits stackBound : ℕ) : ℕ :=
  2 * sourceBits + 1 +
    (2 * stackBound + 1 +
      (2 * sourceBits + 1 +
        (2 * (2 * (sourceBits *
          (finBitEncodingUniformBound d + 1) + 1)) +
            1 + finBitEncodingUniformBound d)))

/-- If the stack has size at most `stackBound` and the level and prefix length are at most the
    input size, the guarded scalar call has size at most the call bit budget. -/
theorem guardedScalarCall_size_le
    {d : ℕ} (P : Presentation d)
    (L : WeightedLanguage P.K d)
    (input : CheckedRawCSP L)
    (stack : OriginalMarginalPacketStack P L)
    (level : ℕ) (pre : List (Fin d))
    (colour : Fin d)
    (stackBound : ℕ)
    (hstack : (originalMarginalPacketStackEncoding P L).size
      stack ≤ stackBound)
    (hlevel : level ≤
      (checkedRawCSPBitEncoding L).size input)
    (hpre : pre.length ≤
      (checkedRawCSPBitEncoding L).size input) :
    (stackScalarRuntimeContextEncoding P L).size
      (input, (stack, (level, (pre, colour)))) ≤
      guardedScalarCallBitBudget d
        ((checkedRawCSPBitEncoding L).size input)
        stackBound := by
  let S := (checkedRawCSPBitEncoding L).size input
  let F := finBitEncodingUniformBound d
  have hlevelBits : natBitEncoding.size level ≤ S :=
    (natBitEncoding_size_le_self level).trans hlevel
  have hpreBits :
      (listBitEncoding (finBitEncoding d)).size pre ≤
        2 * (S * (F + 1) + 1) := by
    have h := finListBitEncoding_size_le_uniformBound d pre
    exact h.trans (by gcongr)
  have hcolour := finBitEncoding_size_le_uniformBound
    d colour
  simp only [stackScalarRuntimeContextEncoding,
    stackIndexedSuccessorContextEncoding,
    prodBitEncoding_size]
  unfold guardedScalarCallBitBudget
  dsimp only [S, F] at *
  omega

end SymPlGH.Problem.CaiChen
