module

public import SymPlGH.Problem.Binary.BinaryUnaryCSP

/-!
# Local factors of the checked binary/unary CSP code

Each copied ordered occurrence has exactly the factor assigned by the
mixed evaluator. This is the local step in comparing the two finite
partition sums.
-/

@[expose] public section

namespace SymPlGH.GHStatement
open PlanarCounting.Statement
open PlanarHom.Complexity
open SymPlGH.Problem
open SymPlGH.Problem.CSP
noncomputable section
variable {q labels : ℕ} {P : Presentation q}
  {weight : Fin q → ℕ → P.field.K}
  (D : FiniteDegreeWeightPalette P weight labels)
/-- Index of an edge occurrence in the combined constraint list. -/
def binaryUnaryEdgeIndex (g : MixedCode) (i : Fin g.edges.length) :
    Fin (mixedToBinaryUnaryRaw g).constraints.length :=
  ⟨i.val, by simp [mixedToBinaryUnaryRaw]; omega⟩
/-- Each binary occurrence contributes its original edge matrix entry. -/
theorem mixedToBinaryUnaryRaw_edgeFactor (g : MixedCode) (hg : g.Valid 1 labels)
    (σ : Fin g.vertices → Fin q) (i : Fin g.edges.length) :
    let code := mixedToBinaryUnaryRaw g
    let hwell := mixedToBinaryUnaryRaw_wellFormed g hg
    (binaryUnaryLanguage D).signature
      (code.labelAt hwell (binaryUnaryEdgeIndex g i))
      (fun port => σ (code.variableAt hwell (binaryUnaryEdgeIndex g i) port)) =
    MixedCode.binaryValue g.vertices 1 (fun _ : Fin 1 => P.interaction.table) σ
      (g.edges.get i) := by
  have hv := hg.1 (g.edges.get i) (List.get_mem _ _)
  have hz : (g.edges.get i).2.2 = 0 := by omega
  simp only [List.get_eq_getElem] at hv hz
  have hwell : (mixedToBinaryUnaryRaw g).WellFormed
      (binaryUnaryLanguage D).toIndexedArityFamily :=
    mixedToBinaryUnaryRaw_wellFormed g hg
  let M : Fin 1 → Matrix (Fin q) (Fin q) P.field.K :=
    fun _ => P.interaction.table
  let σ' : Fin (mixedToBinaryUnaryRaw g).variableCount → Fin q := σ
  change (binaryUnaryLanguage D).signature
      ((mixedToBinaryUnaryRaw g).labelAt hwell (binaryUnaryEdgeIndex g i))
      (fun port => σ' ((mixedToBinaryUnaryRaw g).variableAt
        hwell (binaryUnaryEdgeIndex g i) port)) =
    MixedCode.binaryValue g.vertices 1 M σ (g.edges.get i)
  have hitem : (mixedToBinaryUnaryRaw g).constraintAt (binaryUnaryEdgeIndex g i) =
      ({ label := 0, scope := [g.edges[i.val].1, g.edges[i.val].2.1] } : RawConstraint) := by
    simp [RawInstance.constraintAt, SymPlGH.Encoding.Table.entry,
      binaryUnaryEdgeIndex, mixedToBinaryUnaryRaw]
  have hlabel :
      (mixedToBinaryUnaryRaw g).labelAt
        hwell (binaryUnaryEdgeIndex g i) =
          (0 : Fin (labels+1)) := by
    apply Fin.ext
    simp [RawInstance.labelAt, hitem]
  rw [binaryUnaryLanguage_binary D _ hlabel]
  simp [RawInstance.variableAt,
    SymPlGH.Encoding.Table.boundedEntry,
    SymPlGH.Encoding.Table.entry,
    hitem, MixedCode.binaryValue, hz, hv]
  rfl
/-- Index of a unary occurrence in the combined constraint list. -/
def binaryUnaryUnaryIndex (g : MixedCode) (i : Fin g.unaries.length) :
    Fin (mixedToBinaryUnaryRaw g).constraints.length :=
  ⟨g.edges.length + i.val, by simp [mixedToBinaryUnaryRaw]⟩
/-- Each unary occurrence contributes its original vertex table entry. -/
theorem mixedToBinaryUnaryRaw_unaryFactor (g : MixedCode) (hg : g.Valid 1 labels)
    (σ : Fin g.vertices → Fin q) (i : Fin g.unaries.length) :
    let code := mixedToBinaryUnaryRaw g
    let hwell := mixedToBinaryUnaryRaw_wellFormed g hg
    (binaryUnaryLanguage D).signature
      (code.labelAt hwell (binaryUnaryUnaryIndex g i))
      (fun port => σ (code.variableAt hwell (binaryUnaryUnaryIndex g i) port)) =
    MixedCode.unaryValue g.vertices labels D.unary σ
      (g.unaries.get i) := by
  have hv := hg.2 (g.unaries.get i) (List.get_mem _ _)
  simp only [List.get_eq_getElem] at hv
  have hwell : (mixedToBinaryUnaryRaw g).WellFormed
      (binaryUnaryLanguage D).toIndexedArityFamily :=
    mixedToBinaryUnaryRaw_wellFormed g hg
  let σ' : Fin (mixedToBinaryUnaryRaw g).variableCount → Fin q := σ
  let U : Fin labels → Fin q → P.field.K := D.unary
  change (binaryUnaryLanguage D).signature
      ((mixedToBinaryUnaryRaw g).labelAt hwell (binaryUnaryUnaryIndex g i))
      (fun port => σ' ((mixedToBinaryUnaryRaw g).variableAt
        hwell (binaryUnaryUnaryIndex g i) port)) =
    MixedCode.unaryValue g.vertices labels U σ (g.unaries.get i)
  have hitem : (mixedToBinaryUnaryRaw g).constraintAt (binaryUnaryUnaryIndex g i) =
      ({ label := g.unaries[i.val].2 + 1,
         scope := [g.unaries[i.val].1] } : RawConstraint) := by
    simp [RawInstance.constraintAt, SymPlGH.Encoding.Table.entry,
      binaryUnaryUnaryIndex, mixedToBinaryUnaryRaw]
  let chosen : Fin labels := ⟨g.unaries[i.val].2, hv.2⟩
  have hlabel :
      (mixedToBinaryUnaryRaw g).labelAt hwell (binaryUnaryUnaryIndex g i) =
        chosen.succ := by
    apply Fin.ext
    simp [RawInstance.labelAt, hitem, chosen, Fin.succ]
  rw [binaryUnaryLanguage_unary D chosen _ hlabel]
  simp [RawInstance.variableAt,
    SymPlGH.Encoding.Table.boundedEntry,
    SymPlGH.Encoding.Table.entry,
    hitem, MixedCode.unaryValue, hv, U, chosen]
  rfl

end
end SymPlGH.GHStatement
