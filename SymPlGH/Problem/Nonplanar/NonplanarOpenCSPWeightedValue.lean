module

public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPRaw
public import SymPlGH.Problem.Nonplanar.NonplanarCSPPowerEncoding

/-!
# Open-CSP substitution with an outer-assignment weight

Ordinary constraints in a mixed source contribute a factor depending
only on its original variables. The checked numeric OpenCSP writer
preserves that factor while summing over witness internals.
-/

@[expose] public section

namespace SymPlGH.Problem

open CSP
open scoped Classical BigOperators

/-- The checked OpenCSP code has the same assignment weight as the
semantic substituted instance after the exact numbered-variable map. -/
theorem openCSPSubstitutionCheckedCode_assignmentWeight_equiv
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (assignment : Fin
      (openCSPSubstitutionVariableCount source.val W) → Fin d) :
    ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
      L (openCSPSubstitutionCheckedCode source W).property).assignmentWeight
        assignment =
      ((RawInstance.fixedTableCSP (d := d) source).substitute W).assignmentWeight
          (openCSPSubstitutionAssignmentEquiv source W assignment) := by
  let raw := openCSPSubstitutionRawCode source W
  have hleft :
      ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
        L (openCSPSubstitutionCheckedCode source W).property).assignmentWeight
          assignment =
        ∏ slot : Fin raw.constraints.length,
          L.signature (raw.labelAt
            (openCSPSubstitutionRawCode_wellFormed source W) slot)
            (fun port => assignment (raw.variableAt
              (openCSPSubstitutionRawCode_wellFormed source W)
              slot port)) := by
    rfl
  have hright :
      ((RawInstance.fixedTableCSP (d := d) source).substitute W).assignmentWeight
            (openCSPSubstitutionAssignmentEquiv source W assignment) =
        ∏ pair : Fin source.val.constraints.length × W.Constraint,
          L.signature (W.label pair.2)
            (fun port =>
              (openCSPSubstitutionAssignmentEquiv source W assignment)
                (Sum.elim
                  (fun boundary =>
                    Sum.inl (source.val.variableAt source.property
                      pair.1 boundary))
                  (fun internal => Sum.inr (pair.1, internal))
                  (W.variableAt pair.2 port))) := by
    unfold CSP.WeightedInstance.assignmentWeight
      CSP.WeightedInstance.localAssignment
    dsimp only [FixedTableCSP.substitute]
    apply Finset.prod_congr rfl
    intro pair _
    congr 1
    funext port
    cases W.variableAt pair.2 port <;> rfl
  rw [hleft, hright]
  let hcons : raw.constraints.length =
      openCSPSubstitutionConstraintCount source.val W := by
        simp [raw]
  let econ : Fin raw.constraints.length ≃
      Fin source.val.constraints.length × W.Constraint :=
    (finCongr hcons).trans
      (openCSPSubstitutionConstraintEquiv source.val W)
  refine Finset.prod_equiv econ (by intro; simp) ?_
  intro slot _
  let numbered : Fin
      (openCSPSubstitutionConstraintCount source.val W) :=
    finCongr hcons slot
  have hslot : slot = ⟨numbered.val, by simp [raw, hcons]⟩ := by
    apply Fin.ext
    rfl
  conv_lhs => rw [hslot]
  have hlocal := openCSPSubstitution_localWeight source W
    assignment numbered
  let pair := openCSPSubstitutionConstraintEquiv source.val W numbered
  have hright :
      (fun port =>
        (openCSPSubstitutionAssignmentEquiv source W assignment)
          (Sum.elim
            (fun boundary => Sum.inl
              (source.val.variableAt source.property
                pair.1 boundary))
            (fun internal => Sum.inr (pair.1, internal))
            (W.variableAt pair.2 port))) =
        (fun port =>
          assignment
            (openCSPSubstitutionVariable source W pair.1
              (W.variableAt pair.2 port))) := by
    funext port
    rw [openCSPSubstitutionVariable_eq_equiv]
    rfl
  dsimp only at hlocal
  have hecon : econ slot = pair := rfl
  rw [hecon]
  rw [hright]
  rw [hright] at hlocal
  simpa only [raw, pair] using hlocal

/-- An arbitrary factor on the source assignment survives the exact
numeric OpenCSP substitution. -/
theorem openCSPSubstitutionCheckedCode_weightedValue
    {F : Type*} [Field F] {d arity : ℕ}
    {L : WeightedLanguage F d}
    (source : RawInstance.CheckedInstance (fixedTableFamily arity))
    (W : OpenCSPWitness L arity)
    (outerWeight : (Fin source.val.variableCount → Fin d) → F) :
    (∑ assignment : Fin
        (openCSPSubstitutionVariableCount source.val W) → Fin d,
      outerWeight (fun v => assignment (Fin.castAdd _ v)) *
      ((openCSPSubstitutionCheckedCode source W).val.denoteWeighted
        L (openCSPSubstitutionCheckedCode source W).property).assignmentWeight
          assignment) =
      ∑ outer : Fin source.val.variableCount → Fin d,
        outerWeight outer *
          ∏ c : Fin source.val.constraints.length,
            W.value (outer ∘ source.val.variableAt source.property c) := by
  let e :
      (Fin (openCSPSubstitutionVariableCount source.val W) → Fin d) ≃
        (Fin source.val.variableCount → Fin d) ×
          (Fin source.val.constraints.length → W.Internal → Fin d) :=
    (openCSPSubstitutionAssignmentEquiv source W).trans
      ((RawInstance.fixedTableCSP (d := d) source).substitutionAssignmentEquiv W)
  calc
    _ = ∑ pair : (Fin source.val.variableCount → Fin d) ×
          (Fin source.val.constraints.length → W.Internal → Fin d),
        outerWeight pair.1 *
          ∏ c : Fin source.val.constraints.length,
            W.weight (fun port =>
                pair.1 (source.val.variableAt source.property c port))
              (pair.2 c) := by
      refine Finset.sum_equiv e (by intro; simp) ?_
      intro assignment _
      rw [openCSPSubstitutionCheckedCode_assignmentWeight_equiv]
      rw [(RawInstance.fixedTableCSP (d := d) source).assignmentWeight_substitute W
          (openCSPSubstitutionAssignmentEquiv source W assignment)]
      congr 1
    _ = ∑ outer : Fin source.val.variableCount → Fin d,
          outerWeight outer *
            ∏ c : Fin source.val.constraints.length,
              W.value (outer ∘ source.val.variableAt source.property c) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro outer _
      dsimp only [Prod.fst, Prod.snd]
      rw [← Finset.mul_sum]
      congr 1
      simp only [OpenCSPWitness.value]
      rw [Fintype.prod_sum]
      rfl
    _ = _ := rfl

end SymPlGH.Problem
