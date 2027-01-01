module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAllOccurrenceFixedRoster
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuMatchgateSelectedNormalization
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuTheorem57NamedSources

/-!
# Hardness on the fixed roster with the normalized right label

Only the selected label is translated. An affine obstruction at that
label survives the translation, and obstructions at other labels
keep their original ordered tables.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem SymPlGH.Core.CaiFu
open SymPlGH.GHStatement (IsCFGWBinaryAffine binaryWordOfSupport)

/-- Translating the selected even nonmatchgate to a nonzero vacuum
makes the bounded parity presentation hard, retaining the witness
for the affine obstruction on its actual named roster. -/
theorem caiFuTheorem57_selectedEven_structuredHard
    (P : Presentation 2) (n : ℕ)
    (table : (Fin (n + 2) → Fin 2) → P.K)
    (target : Fin P.palette.right.length)
    (lookup : P.palette.right.get target = ⟨n + 2, table⟩)
    (point : Fin (n + 2) → Fin 2)
    (supported : ∀ word, booleanHammingWeight word % 2 ≠ 0 → table word = 0)
    (nonzero : table point ≠ 0)
    (notMatchgate : ¬ CaiFuMatchgateIdentities (fun s => table (binaryWordOfSupport s)))
    (affineLabel : Fin P.palette.right.length) (parity : Fin 2)
    (affineSupport : let sig := P.palette.right.get affineLabel; ∀ word,
      booleanHammingWeight word % 2 ≠ parity.val → sig.table word = 0)
    (notAffine : ¬ IsCFGWBinaryAffine Complex.I
      ((P.palette.right.get affineLabel).map (presentationComplexEmbedding P))) :
    let edges := (caiFuPrefixSelectedEdges n point).map Fin.val
    CaiFuStructuredPlanarHard (caiFuBoundedEQcPresentation (caiFuSelectedEdgesPresentation P target edges) 2) := by
  let edges := (caiFuPrefixSelectedEdges n point).map Fin.val
  let Q := caiFuSelectedEdgesPresentation P target edges
  let B := caiFuBoundedEQcPresentation Q 2
  let _ : CharZero B.K := algebraRat.charZero B.K
  let lift (i : Fin P.palette.right.length) : Fin B.palette.right.length :=
    ⟨i.val, by
      change i.val < (caiFuSelectedEdgesRightRoster P.palette.right target edges).length
      simpa only [caiFuSelectedEdgesRightRoster_length] using i.isLt⟩
  let normalized : SymPlGH.Statement.Signature P.K 2 :=
    caiFuSelectedEdgesSignature ⟨n + 2, table⟩ edges
  have read (i : Fin P.palette.right.length) :
      B.palette.right.get (lift i) =
        if i = target then caiFuSelectedEdgesSignature (P.palette.right.get i) edges
        else P.palette.right.get i :=
    caiFuSelectedEdgesRightRoster_get P.palette.right target i edges
  have targetRead : B.palette.right.get (lift target) = normalized := by
    rw [read, ite_eq_left rfl, lookup]
  let source := caiFuActualRightSourceBoundary B.palette (lift target) (n + 2)
    (congrArg SymPlGH.Statement.Signature.arity targetRead)
  have source_read : source.sourceValue = normalized.table :=
    caiFuNamedRightBoundary_value_of_lookup B (lift target) normalized targetRead
  obtain ⟨vacuum, even, outside⟩ :=
    caiFuSelectedEdgesSignature_prefix_nonmatchgate n table point supported nonzero notMatchgate
  have coeff : caiFuActualMatchgateCoefficients source = fun s => normalized.table (binaryWordOfSupport s) :=
    funext fun s => congrFun source_read (binaryWordOfSupport s)
  have vac : caiFuActualMatchgateCoefficients source ∅ ≠ 0 := by
    have zeroWord : binaryWordOfSupport (∅ : Finset (Fin (n + 2))) = (fun _ => 0) := by
      funext i
      simp [binaryWordOfSupport]
    have readVacuum : caiFuActualMatchgateCoefficients source ∅ = normalized.table (fun _ => 0) :=
      (congrFun source_read (binaryWordOfSupport ∅)).trans (congrArg normalized.table zeroWord)
    exact fun zero => vacuum (readVacuum.symm.trans zero)
  have sourceEven : CaiFuCoefficientEvenParity (caiFuActualMatchgateCoefficients source) := by
    rw [coeff]
    exact even
  have sourceOutside : ¬ CaiFuMatchgateIdentities (caiFuActualMatchgateCoefficients source) := by
    rw [coeff]
    exact outside
  let dispatch := caiFuTheorem57_evenVacuum_structuredHard_of_namedNonaffine B
    (caiFuBoundedEQcZeroPin Q.palette.right 2)
    (caiFuBoundedEQcEvenParity Q.palette.right 2 1 (by decide))
    (caiFuBoundedEQcEvenParity Q.palette.right 2 2 (by decide))
    (n + 2) source sourceEven vac sourceOutside
  by_cases same : affineLabel = target
  · subst affineLabel
    apply dispatch (lift target) 0
    · change ∀ word : Fin (B.palette.right.get (lift target)).arity → Fin 2,
          booleanHammingWeight word % 2 ≠ 0 → (B.palette.right.get (lift target)).table word = 0
      rw [targetRead]
      intro word odd
      change Fin (n + 2) → Fin 2 at word
      change booleanHammingWeight word % 2 ≠ 0 at odd
      have sector : booleanHammingWeight word % 2 = 1 := by omega
      exact (congrFun source_read word).symm.trans (sourceEven.actual_even_bits source word sector)
    · rw [targetRead]
      intro inside
      apply notAffine
      rw [lookup]
      have pointEven : booleanHammingWeight point % 2 = 0 :=
        by_contra fun bad => nonzero (supported point bad)
      exact (caiFuSelectedEdgesSignature_prefix_literalAffine_iff P n table point pointEven).mp inside
  · have affineRead : B.palette.right.get (lift affineLabel) = P.palette.right.get affineLabel := by
      rw [read, ite_eq_right same]
    apply dispatch (lift affineLabel) parity
    · rw [affineRead]
      exact affineSupport
    · rw [affineRead]
      exact notAffine

end SymPlGH.Bridge
