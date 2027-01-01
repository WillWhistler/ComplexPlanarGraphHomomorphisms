module

public import SymPlGH.Problem.Binary.BinaryNondegenerateWitness

/-!
# Binary exceptional shapes under coefficient embeddings

The rank-two shape obstruction is naturally proved over the algebraic
closure. The actual fixed-signature counting source uses one finite
exact field. The structural operations below commute with a field
homomorphism, allowing an exceptional shape in that field to be sent
to one in the algebraic closure.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Polynomial
open SymPlGH.Statement
open SymPlGH.Problem.Holographic
open PlanarCounting.Statement
open SymPlGH.Reduction.Exact
open PlanarHom.Complexity

variable {K L : Type} [Field K] [Field L]

/-- The generating polynomial of a mapped signature is the mapped generating polynomial. -/
theorem binarySignatureGeneratingPolynomial_map
    (ψ : K →+* L) (f : Statement.Signature K 2) :
    binarySignatureGeneratingPolynomial (Signature.map ψ f) =
      (binarySignatureGeneratingPolynomial f).map ψ := by
  simp only [binarySignatureGeneratingPolynomial, Signature.map,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_C]
  apply Finset.sum_congr rfl
  intro x _
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  apply Finset.prod_congr rfl
  intro j _
  split_ifs <;> simp

/-- Being a two-power image is preserved by a field embedding. -/
theorem IsBinaryTwoPowerImage.map
    (ψ : K →+* L) (f : Statement.Signature K 2)
    (h : IsBinaryTwoPowerImage f) :
    IsBinaryTwoPowerImage (Signature.map ψ f) := by
  obtain ⟨T, alpha, beta, coefficient, htable⟩ := h
  refine ⟨T.map ψ, ψ ∘ alpha, ψ ∘ beta,
    ψ ∘ coefficient, ?_⟩
  funext x
  change ψ (f.table x) =
    (leftSignature (T.map ψ)
      (binaryPowerSignature (ψ ∘ alpha) (ψ ∘ beta)
        (ψ ∘ coefficient) f.arity)).table x
  rw [congrFun htable x]
  simp [leftSignature, binaryPowerSignature,
    Matrix.map, Function.comp_def, map_sum, map_prod,
    map_mul, map_pow]

/-- Being a coordinate-marked image is preserved by a field embedding. -/
theorem IsBinaryCoordinateMarkedImage.map
    (ψ : K →+* L) (f : Statement.Signature K 2)
    (h : IsBinaryCoordinateMarkedImage f) :
    IsBinaryCoordinateMarkedImage (Signature.map ψ f) := by
  obtain ⟨T, hunit, base, mark, htable⟩ := h
  refine ⟨T.map ψ, ?_, base, ψ ∘ mark, ?_⟩
  · change IsUnit (ψ.mapMatrix T).det
    rw [← RingHom.map_det ψ T]
    exact hunit.map ψ
  · funext x
    change ψ (f.table x) =
      (leftSignature (T.map ψ)
        (binaryMarkedSignature (binaryKronecker base)
          (ψ ∘ mark) f.arity)).table x
    rw [congrFun htable x]
    simp only [leftSignature, binaryMarkedSignature,
      Function.comp_def, Matrix.map, map_sum, map_prod, map_mul]
    apply Finset.sum_congr rfl
    intro input _
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    apply Finset.sum_congr rfl
    intro marked _
    apply Finset.prod_congr rfl
    intro j _
    split_ifs <;> simp [binaryKronecker]

/-- Satisfying the order-two recurrence is preserved by a field embedding. -/
theorem InBinaryRecurrenceTwo.map
    (ψ : K →+* L) (phase : K) (f : Statement.Signature K 2)
    (h : InBinaryRecurrenceTwo phase f) :
    InBinaryRecurrenceTwo (ψ phase) (Signature.map ψ f) := by
  obtain ⟨hsym, hrec⟩ := h
  constructor
  · intro x y hcount
    exact congrArg ψ (hsym x y hcount)
  · intro k hk
    have h := congrArg ψ (hrec k hk)
    simpa [Signature.map, binarySignatureCoordinate,
      map_add, map_mul, map_pow, map_ofNat] using h

/-- The high-multiplicity phase shape is preserved by a field embedding. -/
theorem InBinaryPhaseHighMultiplicity.map
    (ψ : K →+* L) (phase : K) (f : Statement.Signature K 2)
    (h : InBinaryPhaseHighMultiplicity phase f) :
    InBinaryPhaseHighMultiplicity (ψ phase) (Signature.map ψ f) := by
  obtain ⟨l, hlarge, hdiv⟩ := h
  refine ⟨l, hlarge, ?_⟩
  have hmap := Polynomial.map_dvd ψ hdiv
  rw [← binarySignatureGeneratingPolynomial_map ψ f] at hmap
  simpa [Polynomial.map_pow, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] using hmap

/-- Every exceptional binary shape is preserved by a field embedding. -/
theorem IsBinaryExceptionalShape.map
    (ψ : K →+* L) (phase : K) (f : Statement.Signature K 2)
    (h : IsBinaryExceptionalShape phase f) :
    IsBinaryExceptionalShape (ψ phase) (Signature.map ψ f) := by
  rcases h with hsmall | hhigh | hrec | htwo | hmarked
  · exact Or.inl hsmall
  · exact Or.inr (Or.inl (hhigh.map ψ phase f))
  · exact Or.inr (Or.inr (Or.inl (hrec.map ψ phase f)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (htwo.map ψ f))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hmarked.map ψ f))))

end SymPlGH.GHStatement
