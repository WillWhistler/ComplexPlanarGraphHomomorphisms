module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceRightRowReadout
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualDSquaredPrefixPath
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateEvenNormalizationEQcTwo
public import SymPlGH.Bridge.Challenge.ChallengeSemantics
public import SymPlGH.Problem.Binary.BinaryAffineXorShift

/-!
# Normalize an even matchgate obstruction by fixed adjacent masks

The prefix-selected sectors act on a named right table by one literal
Boolean translation. The ordered matchgate equations are invariant
under that translation.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (binaryWordOfSupport binaryOneCount_wordOfSupport binaryOneCount_xor_mod_two
  binaryXor binaryXorShiftSignature IsCFGWBinaryAffine isCFGWBinaryAffine_xorShift_iff)

private theorem adjacentPathMask_count (n : ℕ) (edges : List (Fin (n + 1))) (port : Fin (n + 2)) :
    (caiFuAdjacentPathMask n edges port).val =
      ((edges.map Fin.val).countP (fun edge => decide (port.val = edge ∨ port.val = edge + 1))) % 2 := by
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    by_cases hit : port.val = edge.val ∨ port.val = edge.val + 1
    · simp only [caiFuAdjacentPathMask, binaryXor, caiFuAdjacentPairMask, hit, ite_true,
        Fin.val_add, List.map_cons, List.countP_cons, decide_true,
        ih]
      omega
    · simp [caiFuAdjacentPathMask, binaryXor, caiFuAdjacentPairMask, hit, ih]

private theorem selectedEdgesPortBit_adjacentPath (n : ℕ) (edges : List (Fin (n + 1)))
    (port : Fin (n + 2)) (bit : Fin 2) :
    caiFuSelectedEdgesPortBit (edges.map Fin.val) port.val bit =
      bit + caiFuAdjacentPathMask n edges port := by
  let mask := caiFuAdjacentPathMask n edges port
  have value := adjacentPathMask_count n edges port
  by_cases zero : mask = 0
  · have h := congrArg Fin.val zero
    change (caiFuAdjacentPathMask n edges port).val = 0 at h
    rw [value] at h
    change caiFuSelectedEdgesPortBit (edges.map Fin.val) port.val bit = bit + mask
    rw [caiFuSelectedEdgesPortBit, ite_eq_left h, zero, add_zero]
  · have one : mask = 1 := by omega
    have h := congrArg Fin.val one
    change (caiFuAdjacentPathMask n edges port).val = 1 at h
    rw [value] at h
    have flip : ∀ b : Fin 2, caiFuPairFlipBit b = b + 1 := by decide
    change caiFuSelectedEdgesPortBit (edges.map Fin.val) port.val bit = bit + mask
    rw [caiFuSelectedEdgesPortBit, ite_eq_right (by rw [h]; decide), one, flip]

/-- The selected sectors are exactly the XOR shift by the given even word. -/
theorem caiFuSelectedEdgesSignature_prefix_eq_xor {K : Type} (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → K) (point : Fin (n + 2) → Fin 2)
    (even : booleanHammingWeight point % 2 = 0) :
    caiFuSelectedEdgesSignature (⟨n + 2, table⟩ : SymPlGH.Statement.Signature K 2)
      ((caiFuPrefixSelectedEdges n point).map Fin.val) =
        binaryXorShiftSignature ⟨n + 2, table⟩ point := by
  apply congrArg (fun values => (⟨n + 2, values⟩ : SymPlGH.Statement.Signature K 2))
  funext word
  change table (fun port => caiFuSelectedEdgesPortBit ((caiFuPrefixSelectedEdges n point).map Fin.val)
    port.val (word port)) = table (binaryXor word point)
  congr 1
  funext port
  rw [selectedEdgesPortBit_adjacentPath, caiFuPrefixSelectedEdges_mask_eq_point n point even]
  rfl

/-- The selected fixed table has a nonzero vacuum, even support, and
the same matchgate obstruction as the original even table. -/
theorem caiFuSelectedEdgesSignature_prefix_nonmatchgate {K : Type} [Field K] (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → K) (point : Fin (n + 2) → Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ 0 → table word = 0)
    (nonzero : table point ≠ 0)
    (outside : ¬ CaiFuMatchgateIdentities (fun support => table (binaryWordOfSupport support))) :
    let shifted := caiFuSelectedEdgesSignature (⟨n + 2, table⟩ : SymPlGH.Statement.Signature K 2)
      ((caiFuPrefixSelectedEdges n point).map Fin.val)
    shifted.table (fun _ => 0) ≠ 0 ∧
      CaiFuCoefficientEvenParity (fun support => shifted.table (binaryWordOfSupport support)) ∧
        ¬ CaiFuMatchgateIdentities (fun support => shifted.table (binaryWordOfSupport support)) := by
  have even : booleanHammingWeight point % 2 = 0 := by
    by_contra h
    exact nonzero (supported point h)
  rw [caiFuSelectedEdgesSignature_prefix_eq_xor n table point even]
  let translated := fun word => table (binaryXor word point)
  change translated (fun _ => 0) ≠ 0 ∧
    CaiFuCoefficientEvenParity (fun support => translated (binaryWordOfSupport support)) ∧
      ¬ CaiFuMatchgateIdentities (fun support => translated (binaryWordOfSupport support))
  refine ⟨?_, ?_, ?_⟩
  · have atZero : binaryXor (fun _ => 0) point = point := funext fun port => zero_add (point port)
    simpa only [translated, atZero] using nonzero
  · intro support odd
    apply supported
    have weight : booleanHammingWeight (binaryWordOfSupport support) % 2 = 1 := by
      rw [caiFuHammingWeight_eq_binaryOneCount, binaryOneCount_wordOfSupport]
      exact Nat.odd_iff.mp odd
    have parity := binaryOneCount_xor_mod_two (binaryWordOfSupport support) point
    simp only [← caiFuHammingWeight_eq_binaryOneCount] at parity
    omega
  · exact fun h => outside ((caiFuXorShift_matchgate_iff table translated point 1 one_ne_zero
      (by intro word; simp [translated])).mp h)

/-- The same fixed translation preserves the literal complex affine
class in the original exact presentation. -/
theorem caiFuSelectedEdgesSignature_prefix_literalAffine_iff
    (P : Presentation 2) (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → P.K) (point : Fin (n + 2) → Fin 2)
    (even : booleanHammingWeight point % 2 = 0) :
    let sig : SymPlGH.Statement.Signature P.K 2 := ⟨n + 2, table⟩
    let shifted := caiFuSelectedEdgesSignature sig ((caiFuPrefixSelectedEdges n point).map Fin.val)
    IsCFGWBinaryAffine Complex.I (shifted.map (presentationComplexEmbedding P)) ↔
      IsCFGWBinaryAffine Complex.I (sig.map (presentationComplexEmbedding P)) := by
  let sig : SymPlGH.Statement.Signature P.K 2 := ⟨n + 2, table⟩
  change IsCFGWBinaryAffine Complex.I
    ((caiFuSelectedEdgesSignature sig ((caiFuPrefixSelectedEdges n point).map Fin.val)).map
      (presentationComplexEmbedding P)) ↔ _
  rw [caiFuSelectedEdgesSignature_prefix_eq_xor n table point even]
  change IsCFGWBinaryAffine Complex.I
    (binaryXorShiftSignature (sig.map (presentationComplexEmbedding P)) point) ↔ _
  exact isCFGWBinaryAffine_xorShift_iff Complex.I (sig.map (presentationComplexEmbedding P)) point

end SymPlGH.Bridge
