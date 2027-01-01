module

public import SymPlGH.Core.PositiveAffineTorusRelation
public import SymPlGH.Problem.Actual.ActualCrossAdjoint
public import SymPlGH.Statement.QbarNormPhase

/-!
# The original modulus belongs to the saturated cross family

The Laurent character of the modulus is the modulus of the
original character. An actual edge makes the latter torsion,
so its positive modulus is one.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.TwinPhaseCompletionData

open PlanarCounting.Statement SymPlGH SymPlGH.Bridge
open SymPlGH.Statement (qbarComplexNorm qbarComplexNorm_embed)
open scoped Classical BigOperators

variable {F : ExactFieldPresentation} {l r c d : ℕ} (D : TwinPhaseCompletionData F l r c d)
local notation "Dom" => crossDomains l r

/-- A unit of finite multiplicative order has exact modulus one. -/
theorem exactNormUnit_eq_one_of_finiteOrder {a : Qbarˣ} (order : IsOfFinOrder a) :
    Units.map qbarComplexNorm.toMonoidHom a = 1 := by
  obtain ⟨n,positive,period⟩ := order.exists_pow_eq_one
  have embeddedPower : qbarComplexEmbedding (a : Qbar) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val,period,Units.val_one,map_one]
  have norm := Complex.norm_eq_one_of_pow_eq_one embeddedPower positive.ne'
  apply Units.ext
  apply qbarComplexEmbedding.injective
  change qbarComplexEmbedding (qbarComplexNorm (a : Qbar)) = qbarComplexEmbedding 1
  rw [qbarComplexNorm_embed,norm,Complex.ofReal_one,map_one]

set_option backward.isDefEq.respectTransparency false in
/-- For a zero-free core, the complex norms of the dressed base table form a unit table respecting
    the actual cross relations. -/
theorem exists_dressedBaseModulus_saturated (zeroFree : ∀ i j, D.core i j ≠ 0) :
    ∃ modulus : Dom 0 × Dom 1 → Qbarˣ,
      D.RespectsActualCrossRelations modulus ∧
      ∀ x y, (modulus (x,y) : Qbar) = qbarComplexNorm (D.dressedCrossTable 1 x y) := by
  let opposite : (0 : Fin 2) ≠ 1 := by decide
  let edge : ActualBipartiteBinary 0 1 := ActualBipartiteBinary.primitive opposite
  have support (x : Dom 0) (y : Dom 1) : D.actualBinaryValue edge x.val y.val ≠ 0 := by
    change D.actualBinaryValue (ActualBipartiteBinary.primitive opposite) x.val y.val ≠ 0
    rw [D.actualBinaryValue_primitive]
    exact D.nativeTable_zeroFree zeroFree x y
  let A := D.actualCrossUnitTable ⟨edge,support⟩
  let modulus (p : Dom 0 × Dom 1) := Units.map qbarComplexNorm.toMonoidHom (A p)
  refine ⟨modulus,?_,fun x y => ?_⟩
  · intro e torsion
    change torusCharacter e (fun i => Units.map qbarComplexNorm.toMonoidHom (A i)) = 1
    rw [torusCharacter_map e (Units.map qbarComplexNorm.toMonoidHom) A]
    exact exactNormUnit_eq_one_of_finiteOrder (torsion ⟨edge,support⟩)
  · change qbarComplexNorm (F.intoQbar (D.actualBinaryValue
      (ActualBipartiteBinary.primitive opposite) x.val y.val)) =
      qbarComplexNorm (F.intoQbar (D.nativeTable x.val y.val) * ((1 : Qbarˣ) : Qbar))
    rw [D.actualBinaryValue_primitive,Units.val_one,mul_one]

end SymPlGH.TwoSorted.TwinPhaseCompletionData
