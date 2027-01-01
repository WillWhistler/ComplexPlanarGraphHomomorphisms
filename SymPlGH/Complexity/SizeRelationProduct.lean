module

public import SymPlGH.Complexity.PolynomialBound
public import SymPlGH.Encoding.Product

/-!
# Pairing polynomial output-size relations

Two output words of polynomial size can be framed together with
polynomial size. This is the representation-level counterpart of
structured program fanout; it does not require either function to be
computable.
-/

@[expose] public section

namespace SymPlGH.Complexity

/-- If two maps have polynomial output size, so does the map sending an input to the pair of their
    outputs. -/
theorem PolynomialOutputSize.fanout
    {Input First Second : Type*}
    {inputEncoding : BitEncoding Input}
    {firstEncoding : BitEncoding First}
    {secondEncoding : BitEncoding Second}
    {first : Input → First} {second : Input → Second}
    (hfirst : PolynomialOutputSize inputEncoding firstEncoding first)
    (hsecond : PolynomialOutputSize inputEncoding secondEncoding second) :
    PolynomialOutputSize inputEncoding
      (prodBitEncoding firstEncoding secondEncoding)
      (fun input => (first input, second input)) := by
  obtain ⟨firstBound, hfirstBound⟩ :=
    PolynomiallyBoundedBy.exists_polynomial_majorant hfirst
  obtain ⟨secondBound, hsecondBound⟩ :=
    PolynomiallyBoundedBy.exists_polynomial_majorant hsecond
  apply PolynomialOutputSize.of_polynomial_bound
    (2 * firstBound + 1 + secondBound)
  intro input
  have h1 := hfirstBound input
  have h2 := hsecondBound input
  rw [prodBitEncoding_size]
  simp [Polynomial.eval_add, Polynomial.eval_mul] at *
  omega

end SymPlGH.Complexity
