module

public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualIndicatorDescent
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateActualArityReduction
public import SymPlGH.Bridge.Palette.PaletteJuxtapositionPairing
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Passing from either parity class to an even planar table

A fixed suffix substitutes constants in the Boolean support rows and
the affine parity forms. Two actual copies side by side have even
support. Fixing one copy to a supported word and removing its scalar
recovers the original signature.
-/

@[expose] public section

namespace SymPlGH.GHStatement

open SymPlGH.Statement SymPlGH.Core

private theorem bits_append {m n : ℕ} (a : Fin m → Fin 2) (b : Fin n → Fin 2) :
    binaryWordBits (Fin.append a b) = Fin.append (binaryWordBits a) (binaryWordBits b) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [binaryWordBits]

private theorem coefficientLinear_append {m n : ℕ}
    (row : Fin (m + n) → ZMod 2) (a : Fin m → ZMod 2) (b : Fin n → ZMod 2) :
    affineCoefficientLinear row (Fin.append a b) =
      affineCoefficientLinear (row ∘ Fin.castAdd n) a +
        affineCoefficientLinear (row ∘ Fin.natAdd m) b := by
  simp [affineCoefficientLinear, Fin.sum_univ_add]

private def fixSuffixRow {m n : ℕ} (b : Fin n → Fin 2)
    (row : (Fin (m + n) → ZMod 2) × ZMod 2) : (Fin m → ZMod 2) × ZMod 2 :=
  (row.1 ∘ Fin.castAdd n, row.2 - affineCoefficientLinear (row.1 ∘ Fin.natAdd m) (binaryWordBits b))

private theorem fixSuffixRows_support {m n : ℕ}
    (a : Fin m → Fin 2) (b : Fin n → Fin 2) (rows : List ((Fin (m + n) → ZMod 2) × ZMod 2)) :
    BinaryAffineSupport rows (Fin.append a b) ↔ BinaryAffineSupport (rows.map (fixSuffixRow b)) a := by
  have rowRead (row : (Fin (m + n) → ZMod 2) × ZMod 2) :
      binaryAffineRowEval row.1 (Fin.append a b) = row.2 ↔
        binaryAffineRowEval (fixSuffixRow b row).1 a = (fixSuffixRow b row).2 := by
    simp only [binaryAffineRowEval_eq_coefficientLinear, bits_append, coefficientLinear_append, fixSuffixRow]
    exact ⟨eq_sub_of_add_eq, fun h => by rw [h, sub_add_cancel]⟩
  constructor
  · intro all row h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp h
    exact (rowRead old).mp (all old mem)
  · intro all row h
    exact (rowRead row).mpr (all _ (List.mem_map.mpr ⟨row, h, rfl⟩))

private def fixSuffixTerm {m n : ℕ} (b : Fin n → ZMod 2)
    (term : AffineParityCoefficientTerm (m + n)) : AffineParityCoefficientTerm m :=
  ⟨term.coeff ∘ Fin.castAdd n, affineCoefficientLinear (term.coeff ∘ Fin.natAdd m) b + term.offset⟩

private theorem fixSuffixTerms_exponent {m n : ℕ} (a : Fin m → ZMod 2) (b : Fin n → ZMod 2)
    (terms : List (AffineParityCoefficientTerm (m + n))) :
    affineCoefficientRawExponent (terms.map (fixSuffixTerm b)) a =
      affineCoefficientRawExponent terms (Fin.append a b) := by
  unfold affineCoefficientRawExponent
  refine Fintype.sum_equiv (finCongr (by simp)) _ _ (fun i => ?_)
  simp only [List.get_eq_getElem, List.getElem_map, finCongr_apply, Fin.val_cast,
    fixSuffixTerm, coefficientLinear_append, add_assoc]

/-- Fixing the ordered suffix of an affine table preserves its
affine representation with the same scalar. -/
theorem IsCFGWBinaryAffine.fix_suffix {K : Type} [Field K] (i : K) {m n : ℕ}
    (f : (Fin (m + n) → Fin 2) → K)
    (affine : IsCFGWBinaryAffine i (⟨m + n, f⟩ : Statement.Signature K 2))
    (suffix : Fin n → Fin 2) :
    IsCFGWBinaryAffine i (⟨m, fun word => f (Fin.append word suffix)⟩ : Statement.Signature K 2) := by
  obtain ⟨scale, rows, terms, table⟩ := affine
  refine ⟨scale, rows.map (fixSuffixRow suffix), terms.map (fixSuffixTerm (binaryWordBits suffix)),
    fun word => ?_⟩
  change f (Fin.append word suffix) = _
  have exactTable := table (Fin.append word suffix)
  change f (Fin.append word suffix) = _ at exactTable
  rw [exactTable, fixSuffixRows_support, fixSuffixTerms_exponent, bits_append]

end SymPlGH.GHStatement

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryOneSupport binarySupportEquiv binaryWordOfSupport)
open scoped BigOperators

theorem colourWord_double (m : ℕ) :
    Fin.append (fun _ : Fin m => false) (fun _ : Fin m => false) = (fun _ => false) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Fin.append_left _ _ j
  · exact Fin.append_right _ _ j

private theorem booleanHammingWeight_split {m n : ℕ} (word : Fin (m + n) → Fin 2) :
    booleanHammingWeight word =
      booleanHammingWeight (word ∘ Fin.castAdd n) + booleanHammingWeight (word ∘ Fin.natAdd m) := by
  simp [booleanHammingWeight, Fin.sum_univ_add]

/-- Two literal copies in consecutive intervals of one all-right boundary. -/
def caiFuActualParityDouble {K : Type} [Field K] {palette : Palette K 2} {m : ℕ}
    (source : PaletteFormalBoundary palette (fun _ : Fin m => false)) :
    PaletteFormalBoundary palette (fun _ : Fin (m + m) => false) :=
  (source.juxtapose source).relabelColour (colourWord_double m)

/-- The parity double of a boundary is the product of its values on the first and the second half
    of the word. -/
theorem caiFuActualParityDouble_value {K : Type} [Field K] {palette : Palette K 2} {m : ℕ}
    (source : PaletteFormalBoundary palette (fun _ : Fin m => false))
    (word : Fin (m + m) → Fin 2) :
    (caiFuActualParityDouble source).sourceValue word =
      source.sourceValue (word ∘ Fin.castAdd m) * source.sourceValue (word ∘ Fin.natAdd m) := by
  rw [caiFuActualParityDouble, PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_juxtapose]
  rfl

/-- The parity double of a boundary supported on words of a single parity vanishes on every word of
    odd weight. -/
theorem caiFuActualParityDouble_evenSupport {K : Type} [Field K] {palette : Palette K 2} {m : ℕ}
    (source : PaletteFormalBoundary palette (fun _ : Fin m => false))
    (parity : Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ parity.val → source.sourceValue word = 0)
    (word : Fin (m + m) → Fin 2) (odd : booleanHammingWeight word % 2 ≠ 0) :
    (caiFuActualParityDouble source).sourceValue word = 0 := by
  rw [caiFuActualParityDouble_value]
  let a := word ∘ Fin.castAdd m
  let b := word ∘ Fin.natAdd m
  by_cases ha : booleanHammingWeight a % 2 = parity.val
  · by_cases hb : booleanHammingWeight b % 2 = parity.val
    · exfalso
      apply odd
      rw [booleanHammingWeight_split, Nat.add_mod, ha, hb]
      fin_cases parity <;> decide
    · rw [supported b hb, mul_zero]
  · rw [supported a ha, zero_mul]

/-- Two same-parity copies retain a literal affine obstruction. -/
theorem caiFuActualParityDouble_nonaffineEven (P : Presentation 2) (m : ℕ)
    (source : PaletteFormalBoundary P.palette (fun _ : Fin m => false))
    (parity : Fin 2)
    (paritySupport : ∀ word, booleanHammingWeight word % 2 ≠ parity.val → source.sourceValue word = 0)
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P source)) :
    ∃ child : PaletteFormalBoundary P.palette (fun _ : Fin (m + m) => false),
      (∀ word, booleanHammingWeight word % 2 ≠ 0 → child.sourceValue word = 0) ∧
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature P child) := by
  let child := caiFuActualParityDouble source
  refine ⟨child, caiFuActualParityDouble_evenSupport source parity paritySupport, ?_⟩
  · intro affine
    apply outside
    obtain ⟨anchor, nonzero⟩ : ∃ anchor, source.sourceValue anchor ≠ 0 := by
      by_contra! zero
      exact outside ⟨0, [], [], fun word => by
        simp [caiFuComplexBoundarySignature, zero word, SymPlGH.GHStatement.BinaryAffineSupport]⟩
    let emb := presentationComplexEmbedding P
    let f := caiFuComplexBoundarySignature P child
    let slice : SymPlGH.Statement.Signature ℂ 2 := ⟨m, fun x => f.table (Fin.append x anchor)⟩
    have restricted : IsCFGWBinaryAffine Complex.I slice :=
      IsCFGWBinaryAffine.fix_suffix Complex.I f.table affine anchor
    have recovered := restricted.divide Complex.I slice (emb (source.sourceValue anchor))
    have exactValue (x : Fin m → Fin 2) :
        f.table (Fin.append x anchor) / emb (source.sourceValue anchor) = emb (source.sourceValue x) := by
      change emb (child.sourceValue (Fin.append x anchor)) / emb (source.sourceValue anchor) = _
      rw [caiFuActualParityDouble_value, map_mul]
      have first : Fin.append x anchor ∘ Fin.castAdd m = x := by funext j; simp
      have last : Fin.append x anchor ∘ Fin.natAdd m = anchor := by
        funext j
        exact Fin.append_right x anchor j
      rw [first, last, mul_div_cancel_right₀ _ ((map_ne_zero emb).mpr nonzero)]
    change IsCFGWBinaryAffine Complex.I
      (⟨m, fun x => f.table (Fin.append x anchor) / emb (source.sourceValue anchor)⟩ :
        SymPlGH.Statement.Signature ℂ 2) at recovered
    rw [funext exactValue] at recovered
    exact recovered

/-- Restricting the second copy to any nonzero coefficient recovers
the first copy's matchgate identities up to a nonzero scalar. -/
theorem caiFuActualParityDouble_outsideMatchgate
    {K : Type} [Field K] {palette : Palette K 2} {m : ℕ}
    (source : PaletteFormalBoundary palette (fun _ : Fin m => false))
    (outside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source)) :
    ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients (caiFuActualParityDouble source)) := by
  classical
  intro inside
  apply outside
  obtain ⟨anchor, nonzero⟩ : ∃ anchor, source.sourceValue anchor ≠ 0 := by
    by_contra! zero
    apply outside
    intro first second
    simp [caiFuActualMatchgateCoefficients, zero]
  let before : Fin m ↪o Fin (m + m) := Fin.castAddOrderEmb m
  let after : Fin m ↪ Fin (m + m) := Fin.natAddEmb m
  let fixed := (binaryOneSupport anchor).map after
  have distinct (i j : Fin m) : before i ≠ after j := by
    intro same
    have index := congrArg Fin.val same
    change i.val = m + j.val at index
    omega
  have apart (i : Fin m) : before i ∉ fixed := by
    intro mem
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp mem
    exact distinct i j eq.symm
  have readBefore (s : Finset (Fin m)) (i : Fin m) :
      before i ∈ s.map before.toEmbedding ∪ fixed ↔ i ∈ s := by
    have mapped := Finset.mem_map' before.toEmbedding (a := i) (s := s)
    change before i ∈ s.map before.toEmbedding ↔ i ∈ s at mapped
    rw [Finset.mem_union, mapped, or_iff_left (apart i)]
  have readAfter (s : Finset (Fin m)) (i : Fin m) :
      after i ∈ s.map before.toEmbedding ∪ fixed ↔ i ∈ binaryOneSupport anchor := by
    have absent : after i ∉ s.map before.toEmbedding := by
      intro mem
      obtain ⟨j, _, eq⟩ := Finset.mem_map.mp mem
      exact distinct j i eq
    rw [Finset.mem_union, or_iff_right absent]
    exact Finset.mem_map' after
  have restore : (fun s : Finset (Fin m) => (source.sourceValue anchor)⁻¹ *
      caiFuActualMatchgateCoefficients (caiFuActualParityDouble source) (s.map before.toEmbedding ∪ fixed)) =
      caiFuActualMatchgateCoefficients source := by
    funext s
    let occupied := s.map before.toEmbedding ∪ fixed
    have first : binaryWordOfSupport occupied ∘ Fin.castAdd m = binaryWordOfSupport s := by
      funext i
      change (if before i ∈ occupied then 1 else 0) = if i ∈ s then 1 else 0
      simp only [occupied, readBefore]
    have second : binaryWordOfSupport occupied ∘ Fin.natAdd m = anchor := by
      have h : binaryWordOfSupport occupied ∘ Fin.natAdd m = binaryWordOfSupport (binaryOneSupport anchor) := by
        funext i
        change (if after i ∈ occupied then 1 else 0) =
          if i ∈ binaryOneSupport anchor then 1 else 0
        simp only [occupied, readAfter]
      exact h.trans ((binarySupportEquiv m).left_inv anchor)
    change (source.sourceValue anchor)⁻¹ *
      (caiFuActualParityDouble source).sourceValue (binaryWordOfSupport occupied) =
      source.sourceValue (binaryWordOfSupport s)
    rw [caiFuActualParityDouble_value, first, second, mul_comm _ (source.sourceValue anchor),
      ← mul_assoc, inv_mul_cancel₀ nonzero, one_mul]
  exact restore ▸ (inside.restrict before fixed apart).scale (source.sourceValue anchor)⁻¹

end SymPlGH.Bridge
