module

public import SymPlGH.Complexity.Structured.GaussianPairBlocks
public import SymPlGH.Complexity.Structured.GaussianPairListProduct
public import SymPlGH.Complexity.Structured.FramedListMap
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# Costed assembly of supplied Boolean quadratic block factors

The input explicitly supplies unary `Fin 4` tags and ordered pairs of
hyperbolic `Fin 4` tags. Finite lookup produces exact Gaussian integer
factors, and the separately costed Gaussian-pair fold multiplies them.
The output is one signed binary integer pair. This theorem does not
produce a normal-form decomposition from a compact quadratic table.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Core

/-- The bit encoding of `List (Fin 4) × List (Fin 4 × Fin 4)`. -/
abbrev gaussianBlockInputEncoding :
    BitEncoding
      (List (Fin 4) × List (Fin 4 × Fin 4)) :=
  prodBitEncoding
    (listBitEncoding phase4BitEncoding)
    (listBitEncoding
      (prodBitEncoding phase4BitEncoding phase4BitEncoding))

/-- The block factors of the unary tags and of the tag pairs. -/
def gaussianBlockFactors
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    List GaussianPair :=
  unary.map gaussianUnaryBlock ++
    pairs.map (fun tags =>
      gaussianHyperbolicBlock tags.1 tags.2)

/-- Two framed input lists are mapped to Gaussian-pair factors and
appended without flattening or hiding the source cost. -/
noncomputable def gaussianBlockFactorsProgram :
    Program
      (List (Fin 4) × List (Fin 4 × Fin 4))
      (List GaussianPair)
      gaussianBlockInputEncoding
      (listBitEncoding gaussianPairEncoding) :=
  (appendFramedList gaussianPairEncoding).comp
    ((mapFramedList gaussianUnaryBlockProgram).parallel
      (mapFramedList gaussianHyperbolicBlockProgram))

/-- The program lists the Gaussian factors of the unary and pair tags. -/
@[simp] theorem gaussianBlockFactorsProgram_run
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    gaussianBlockFactorsProgram.run (unary, pairs) =
      gaussianBlockFactors unary pairs := rfl

/-- The product of the block factors. -/
def gaussianBlockProduct
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    GaussianPair :=
  gaussianPairListProduct
    (gaussianBlockFactors unary pairs)

/-- Exact binary-pair product program for physically supplied
quadratic block tags. -/
noncomputable def gaussianBlockProductProgram :
    Program
      (List (Fin 4) × List (Fin 4 × Fin 4))
      GaussianPair
      gaussianBlockInputEncoding
      gaussianPairEncoding := by
  exact
    (gaussianPairListProductProgram.comp
      gaussianBlockFactorsProgram).transport
        (fun input =>
          gaussianBlockProduct input.1 input.2)
        (by rintro ⟨unary, pairs⟩; rfl)

/-- The program computes the product of the Gaussian block factors. -/
@[simp] theorem gaussianBlockProductProgram_run
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    gaussianBlockProductProgram.run (unary, pairs) =
      gaussianBlockProduct unary pairs := rfl

/-- Evaluation in any supplied fourth-root ring equals the exact
phase-sensitive product of all unary and hyperbolic block sums. -/
theorem gaussianBlockProduct_value
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (unary : List (Fin 4))
    (pairs : List (Fin 4 × Fin 4)) :
    gaussianPairValue ι
        (gaussianBlockProduct unary pairs) =
      (unary.map (fun tag =>
        1 + fourthPhase ι (tag.val : ZMod 4))).prod *
      (pairs.map (fun tags =>
        booleanHyperbolicBlock ι
          (tags.1.val : ZMod 4)
          (tags.2.val : ZMod 4))).prod := by
  rw [gaussianBlockProduct,
    gaussianPairListProduct_value ι hι]
  simp only [gaussianBlockFactors,
    List.map_append, List.prod_append,
    List.map_map, Function.comp_def,
    gaussianUnaryBlock_value ι hι,
    gaussianHyperbolicBlock_value ι hι]

end SymPlGH.Complexity.Structured
