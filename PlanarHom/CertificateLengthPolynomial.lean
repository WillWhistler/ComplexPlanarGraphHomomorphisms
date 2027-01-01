module

public import PlanarHom.SourceUnaryRecode
public import PlanarHom.MachinePairing
public import SymPlGH.Complexity.Structured.FixedNaturalPolynomialEval

/-!
# Physical certificate-length preparation

The source certificate generator expects a unary word of length `p.eval n`.
The local fixed-polynomial machine is used through two proved linear recoders,
so no host-language evaluation is charged as a single TM2 step.
-/

@[expose] public section

namespace PlanarHom.CertificateLengthPolynomial

open PlanarHom.Complexity
open SymPlGH.Complexity.Structured

abbrev U_certificateLengthPolynomial := SymPlGH.unaryNatBitEncoding

/-- The local fixed-polynomial program is an actual source-interface FP
computer when both sides use the local unary word. -/
theorem fp_local_eval (p : Polynomial ℕ) :
    FP (BitEncoding.ofLocal U_certificateLengthPolynomial) (BitEncoding.ofLocal U_certificateLengthPolynomial)
      (fun n => p.eval n) := by
  let program := (fixedNaturalPolynomialEval p).transport
    (fun n => p.eval n) (fixedNaturalPolynomialEval_run p)
  change Nonempty (Turing.TM2ComputableInPolyTime
    U_certificateLengthPolynomial.encode U_certificateLengthPolynomial.encode (fun n => p.eval n))
  exact program.polytime

/-- Any fixed natural-coefficient polynomial is evaluated in the source's
unary word format by standard polynomial-time TM2 code. -/
theorem fp_eval (p : Polynomial ℕ) :
    FP BitEncoding.unaryNat BitEncoding.unaryNat
      (fun n => p.eval n) := by
  have h := (LocalUnaryRecode.fp_recode.comp (fp_local_eval p)).comp
    SourceUnaryRecode.fp_recode
  simpa only [Function.comp_def, id_eq] using h

/-- Preparation keeps the original input and prints its fixed polynomial
certificate length in the source framing. -/
theorem fp_preparation (p : Polynomial ℕ) :
    FP BitEncoding.bits (BitEncoding.bits.prod BitEncoding.unaryNat)
      (fun x : Bits => (x, p.eval x.length)) := by
  have hlength : FP BitEncoding.bits BitEncoding.unaryNat
      (fun x : Bits => x.length) :=
    ⟨InputLengthMachine.computer BitEncoding.bits⟩
  exact (fp_id BitEncoding.bits).pair (hlength.comp (fp_eval p))

end PlanarHom.CertificateLengthPolynomial
