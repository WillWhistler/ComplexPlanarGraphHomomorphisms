module

public import SymPlGH.Complexity.Structured.GaussianPairArithmetic
public import SymPlGH.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic.Ring

/-!
# Costed product of framed Gaussian integer pairs

The `L¹` height `|a|+|b|` is submultiplicative. Its binary size is
linearly equivalent to the explicit two-integer encoding size. Thus
every prefix product of an arbitrary physically framed factor list
has a linear-size accumulator. This invariant supplies the generic
threaded-list TM2 with a uniform polynomial time bound.
-/

@[expose] public section

namespace SymPlGH.Complexity.Structured

open SymPlGH.Complexity.TM2ThreadedListFold

/-- The height `|a| + |b|` of a Gaussian pair. -/
def gaussianPairHeight (pair : GaussianPair) : ℕ :=
  pair.1.natAbs + pair.2.natAbs

/-- The `L¹` height of a product of Gaussian pairs is at most the product of the heights. -/
theorem gaussianPairHeight_mul_le
    (left right : GaussianPair) :
    gaussianPairHeight
      (gaussianPairMul left right) ≤
        gaussianPairHeight left *
          gaussianPairHeight right := by
  obtain ⟨a, b⟩ := left
  obtain ⟨c, d⟩ := right
  have hreal := Int.natAbs_sub_le (a * c) (b * d)
  have himag := Int.natAbs_add_le (a * d) (b * c)
  simp only [Int.natAbs_mul] at hreal himag
  change (a * c - b * d).natAbs +
      (a * d + b * c).natAbs ≤
        (a.natAbs + b.natAbs) *
          (c.natAbs + d.natAbs)
  calc
    _ ≤ (a.natAbs * c.natAbs +
          b.natAbs * d.natAbs) +
        (a.natAbs * d.natAbs +
          b.natAbs * c.natAbs) :=
      Nat.add_le_add hreal himag
    _ = _ := by ring

private theorem integerSize_le_natAbsSize_add_one
    (value : ℤ) :
    intBitEncoding.size value ≤
      Nat.size value.natAbs + 1 := by
  cases value with
  | ofNat magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      change (Computability.encodeNat magnitude).length + 1 ≤
        Nat.size magnitude + 1
      omega
  | negSucc magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      have hsize : Nat.size magnitude ≤
          Nat.size (magnitude + 1) := by
        simpa [Nat.succ_eq_add_one] using
          Nat.size_le_size (Nat.le_succ magnitude)
      simp only [Int.natAbs_negSucc,
        intBitEncoding_size_negSucc,
        hencode, Nat.succ_eq_add_one]
      omega

private theorem natAbsSize_le_integerSize
    (value : ℤ) :
    Nat.size value.natAbs ≤
      intBitEncoding.size value := by
  cases value with
  | ofNat magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      change Nat.size magnitude ≤
        (Computability.encodeNat magnitude).length + 1
      omega
  | negSucc magnitude =>
      have hencode :
          (Computability.encodeNat magnitude).length =
            Nat.size magnitude :=
        natBitEncoding_size_eq_natSize magnitude
      have hsize :=
        natBitEncoding_size_succ_le magnitude
      simp only [Int.natAbs_negSucc,
        intBitEncoding_size_negSucc,
        hencode, Nat.succ_eq_add_one]
      simpa only [natBitEncoding_size_eq_natSize]
        using hsize

/-- The encoded size of a Gaussian pair is at most `3 s + 4`, where `s` is the bit size of its
    height. -/
theorem gaussianPairSize_le_heightSize
    (pair : GaussianPair) :
    gaussianPairEncoding.size pair ≤
      3 * Nat.size (gaussianPairHeight pair) + 4 := by
  have ha := integerSize_le_natAbsSize_add_one pair.1
  have hb := integerSize_le_natAbsSize_add_one pair.2
  have hma := Nat.size_le_size
    (Nat.le_add_right pair.1.natAbs pair.2.natAbs)
  have hmb := Nat.size_le_size
    (Nat.le_add_left pair.2.natAbs pair.1.natAbs)
  simp only [gaussianPairHeight,
    gaussianPairEncoding, prodBitEncoding_size] at ⊢
  omega

/-- The bit size of the height of a Gaussian pair is at most its encoded size. -/
theorem gaussianPairHeightSize_le_size
    (pair : GaussianPair) :
    Nat.size (gaussianPairHeight pair) ≤
      gaussianPairEncoding.size pair := by
  have hsum := natBitEncoding_size_add_le
    pair.1.natAbs pair.2.natAbs
  have ha := natAbsSize_le_integerSize pair.1
  have hb := natAbsSize_le_integerSize pair.2
  simp only [natBitEncoding_size_eq_natSize] at hsum
  simp only [gaussianPairHeight,
    gaussianPairEncoding, prodBitEncoding_size] at ⊢
  omega

/-- The bit size of the height of a product is at most the sum of the bit sizes of the heights. -/
theorem gaussianPairMul_heightSize_le
    (left right : GaussianPair) :
    Nat.size
      (gaussianPairHeight
        (gaussianPairMul left right)) ≤
      Nat.size (gaussianPairHeight left) +
        Nat.size (gaussianPairHeight right) := by
  have hheight := Nat.size_le_size
    (gaussianPairHeight_mul_le left right)
  have hmul := natBitEncoding_size_mul_le
    (gaussianPairHeight left)
      (gaussianPairHeight right)
  simp only [natBitEncoding_size_eq_natSize] at hmul
  exact hheight.trans hmul

/-- The height bit size of a product fold is at most that of the initial pair plus the token count
    of the list. -/
theorem gaussianPairProductFold_heightSize_le
    (initial : GaussianPair)
    (entries : List GaussianPair) :
    Nat.size
      (gaussianPairHeight
        (entries.foldl
          (fun state entry => gaussianPairMul state entry)
          initial)) ≤
      Nat.size (gaussianPairHeight initial) +
        listEncodingTokenCount gaussianPairEncoding entries := by
  induction entries generalizing initial with
  | nil => simp [listEncodingTokenCount]
  | cons entry entries ih =>
      have hstep := gaussianPairMul_heightSize_le
        initial entry
      have hentry := gaussianPairHeightSize_le_size entry
      have htail := ih (gaussianPairMul initial entry)
      simp only [List.foldl_cons,
        listEncodingTokenCount] at ⊢
      omega

/-- Every prefix accumulator is linearly bounded by the complete
physical input word, including an arbitrary initial pair. -/
theorem gaussianPairProductStep_prefixBound :
    IntermediateStateSizeBound
      gaussianPairEncoding gaussianPairEncoding
      (fun input : GaussianPair × GaussianPair =>
        gaussianPairMul input.1 input.2)
      (monomialMajorant 16 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount gaussianPairEncoding consumed ≤
        listEncodingTokenCount gaussianPairEncoding entries := by
    have happend := listBitEncoding_size_append
      gaussianPairEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount gaussianPairEncoding
          remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hheight := gaussianPairProductFold_heightSize_le
    initial consumed
  have hinitial :=
    gaussianPairHeightSize_le_size initial
  have hresult := gaussianPairSize_le_heightSize
    (stateAfter
      (fun input : GaussianPair × GaussianPair =>
        gaussianPairMul input.1 input.2)
      initial consumed)
  simp only [gaussianPairEncoding] at hprefix hheight
  simp only [stateAfter] at hresult
  simp only [gaussianPairEncoding,
    prodBitEncoding_size] at hresult hinitial
  simp only [stateAfter] at ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, gaussianPairEncoding,
    prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  omega

/-- Generic costed fold of an arbitrary framed Gaussian-pair list. -/
noncomputable def gaussianPairProductFoldProgram :
    Program
      (GaussianPair × List GaussianPair)
      GaussianPair
      (inputEncoding gaussianPairEncoding
        gaussianPairEncoding)
      gaussianPairEncoding :=
  threadedListFold
    gaussianPairEncoding gaussianPairEncoding
    gaussianPairMultiplicationProgram
    16 1 gaussianPairProductStep_prefixBound

/-- The exact product defined by the checked left fold. -/
def gaussianPairListProduct
    (entries : List GaussianPair) : GaussianPair :=
  entries.foldl gaussianPairMul (1, 0)

/-- Decoding the binary pair product in any supplied fourth-root ring
gives the ordinary product of the decoded factors. -/
theorem gaussianPairListProduct_value
    {K : Type*} [CommRing K]
    (ι : K) (hι : ι ^ 2 = -1)
    (entries : List GaussianPair) :
    gaussianPairValue ι (gaussianPairListProduct entries) =
      (entries.map (gaussianPairValue ι)).prod := by
  have fold_value (initial : GaussianPair)
      (factors : List GaussianPair) :
      gaussianPairValue ι
          (factors.foldl gaussianPairMul initial) =
        gaussianPairValue ι initial *
          (factors.map (gaussianPairValue ι)).prod := by
    induction factors generalizing initial with
    | nil => simp
    | cons factor factors ih =>
        rw [List.foldl_cons, ih,
          gaussianPairValue_mul ι hι,
          List.map_cons, List.prod_cons]
        ring
  simpa [gaussianPairListProduct,
    gaussianPairValue] using fold_value (1, 0) entries

/-- Exact polynomial-time product of a physically framed list of
binary Gaussian integer pairs. -/
noncomputable def gaussianPairListProductProgram :
    Program (List GaussianPair) GaussianPair
      (listBitEncoding gaussianPairEncoding)
      gaussianPairEncoding := by
  let E := listBitEncoding gaussianPairEncoding
  let initial := constant E gaussianPairEncoding (1, 0)
  exact (gaussianPairProductFoldProgram.comp
    (initial.fanout (Program.identity E))).transport
      gaussianPairListProduct (fun _ => rfl)

/-- The program computes the product of a list of Gaussian pairs. -/
@[simp] theorem gaussianPairListProductProgram_run
    (entries : List GaussianPair) :
    gaussianPairListProductProgram.run entries =
      gaussianPairListProduct entries := rfl

end SymPlGH.Complexity.Structured
