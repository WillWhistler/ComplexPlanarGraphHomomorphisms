module

public import SymPlGH.Statement.FieldSizedLedgerValue
public import SymPlGH.Statement.FieldLedgerEquality
public import SymPlGH.Complexity.Structured.PhysicalMonomialBudget

/-!
# Pay for a ledger using the length bound of its exact answer

The input word and its certified output length bound pay for
materializing the free powers. This applies to fixed graph and
fielded graph languages with their respective value encodings.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Statement

open SymPlGH.Complexity SymPlGH.Complexity.Structured
open scoped NumberField

variable {d k : ℕ} (P : Presentation d) [NumberField P.K]

/-- Recover a compressed ledger whenever it denotes an answer with a
known polynomial bound in the original input encoding. -/
theorem Presentation.exists_ledgerOutputProgram_of_outputSize {Input : Type}
    (bits : BitEncoding Input) (target : Input → P.K)
    (paid : PolynomialOutputSize bits P.bitEncoding target)
    (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 P.K))) (finite : S.Finite)
    (g : Fin k → S.unit P.K)
    (independent : ∀ b : Fin k → ℤ, IsOfFinOrder (((∏ i, g i ^ b i : S.unit P.K).val) : P.K) → b = 0) :
    ∃ read : Program (Input × FieldLedgerValue P k) P.K
        (prodBitEncoding bits (P.fieldLedgerValueBits k)) P.bitEncoding,
      ∀ i ledger, FieldLedgerValue.denote P (fun j => (g j).val) ledger = target i →
        read.run (i,ledger) = target i := by
  obtain ⟨C,power,bound⟩ := paid
  obtain ⟨D,height⟩ := P.exists_logHeight_le_bitSize
  obtain ⟨convert,exactRead⟩ := P.exists_sizedLedgerValueProgram S finite g independent
  let ledgerBits := P.fieldLedgerValueBits k
  let cap := unaryMarkers.comp (physicalMonomialBudget bits (D*(C+1)) power)
  let allowance := cap.comp (projectFirst bits ledgerBits)
  let readLedger := projectSecond bits ledgerBits
  refine ⟨convert.comp (allowance.fanout readLedger),fun i ledger represents => ?_⟩
  change convert.run (cap.run i,ledger.1,ledger.2) = _
  apply exactRead _ _ _ _ _ represents
  have capLength : (cap.run i).length = (D*(C+1))*(bits.size i+1)^power := by
    simp [cap,unaryMarkers]
  rw [capLength]
  refine (height _).trans ?_
  have enough : 1 ≤ (bits.size i+1)^power :=
    Nat.succ_le_of_lt (pow_pos (Nat.succ_pos _) _)
  apply Nat.cast_le.mpr
  calc
    D*(P.bitEncoding.size (target i)+1) ≤ D*(C*(bits.size i+1)^power + (bits.size i+1)^power) :=
      Nat.mul_le_mul_left D (Nat.add_le_add (bound i) enough)
    _ = (D*(C+1))*(bits.size i+1)^power := by rw [Nat.mul_assoc D (C+1),Nat.add_mul,Nat.one_mul]

end SymPlGH.Statement
