module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedPhysicalOrdinaryRank

/-!
# The ordinary mixed row at its exact filtered source rank

The physical row-rank theorem identifies a numeric address. The list
lemma here reads the row at that address from the mixed writer's
ordinary prefix, even if earlier constraints have repeated labels or
identical scopes.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP

/-- At the number of earlier accepted entries, a Boolean filter reads
the selected accepted entry itself. -/
theorem list_filter_getElemAt_prefix
    {α : Type*} (items : List α) (predicate : α → Prop)
    [DecidablePred predicate]
    (index : Fin items.length)
    (haccept : predicate (items.get index)) :
    (items.filter predicate)[
      ((items.take index.val).filter predicate).length]? =
        some (items.get index) := by
  have hsplit : items = items.take index.val ++
      items.get index :: items.drop (index.val + 1) := by
    calc
      items = items.take index.val ++ items.drop index.val :=
        (List.take_append_drop index.val items).symm
      _ = items.take index.val ++
          items.get index :: items.drop (index.val + 1) := by
        simpa only [List.get_eq_getElem] using
          congrArg (items.take index.val ++ ·)
            (List.drop_eq_getElem_cons index.isLt)
  have hfilter : items.filter predicate =
      (items.take index.val).filter predicate ++
        items.get index ::
          (items.drop (index.val + 1)).filter predicate := by
    calc
      items.filter predicate =
          (items.take index.val ++
            items.get index :: items.drop (index.val + 1)).filter predicate :=
        congrArg (List.filter predicate) hsplit
      _ = (items.take index.val).filter predicate ++
          items.get index ::
            (items.drop (index.val + 1)).filter predicate := by
        rw [List.filter_append]
        congr 1
        exact List.filter_cons_of_pos (decide_eq_true haccept)
  rw [hfilter]
  rw [List.getElem?_append_right (by omega)]
  simp

/-- The target mixed numeric writer's unchanged ordinary row at the
filtered rank is exactly the original source constraint, with full
ordered scope. -/
theorem caiFuMixedRaw_ordinaryAt_sourcePrefixRank
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (input : CheckedRawCSP (caiFuCor76MixedLanguage P table))
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (occ : Fin input.val.constraints.length)
    (hordinary : (input.val.constraintAt occ).label <
      P.palette.right.length) :
    (caiFuMixedRawCheckedCode P table input W).val.constraints[
      ((input.val.constraints.take occ.val).filter
        (fun item => item.label ≠ P.palette.right.length)).length]? =
        some (input.val.constraintAt occ) := by
  have haccept :
      (input.val.constraints.get occ).label ≠ P.palette.right.length := by
    have hlabel : (input.val.constraints.get occ).label <
        P.palette.right.length := by
      simpa [RawInstance.constraintAt, Encoding.Table.entry,
        Encoding.Table.boundedEntry] using hordinary
    exact hlabel.ne
  have hfilter := list_filter_getElemAt_prefix
    input.val.constraints
    (fun item => item.label ≠ P.palette.right.length) occ haccept
  change (rawMixedOpenCSPCode P.palette.right.length W input.val).constraints[
      ((input.val.constraints.take occ.val).filter
        (fun item => item.label ≠ P.palette.right.length)).length]? = _
  rw [rawMixedOpenCSPCode_constraints]
  have hleft :
      ((input.val.constraints.take occ.val).filter
        (fun item => item.label ≠ P.palette.right.length)).length <
      (input.val.constraints.filter
        (fun item => item.label ≠ P.palette.right.length)).length := by
    exact (List.getElem?_eq_some_iff.mp hfilter).1
  rw [List.getElem?_append_left hleft]
  simpa [RawInstance.constraintAt, Encoding.Table.entry,
    Encoding.Table.boundedEntry] using hfilter

/-- The final physical row for an ordinary mixed source occurrence
has the same numeric right-row address as the exact checked target
writer, where that writer reads the original constraint and its full
ordered scope. -/
theorem caiFuMixedOrdinary_physicalNumericRow
    (P Q : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K)
    (hsig : Statement.Signature Q.K 2)
    (input : FixedLanguageRawPlanarIncidenceSource P
      (caiFuCor76MixedLanguage P table))
    (source : PlaneInput (Q.extend [] [hsig]))
    (hlabels : source.val.right.map Row.label =
      input.val.1.constraints.map RawConstraint.label)
    (hbaseLength : Q.palette.right.length = P.palette.right.length)
    (hbound : ∀ item ∈ input.val.1.constraints,
      item.label < P.palette.right.length + 1)
    (family : FixedPaletteSubstitution Q [] [hsig])
    (W : OpenCSPWitness (languageOfList P.palette.right) 3)
    (occ : Fin input.val.1.constraints.length)
    (hordinary : (input.val.1.constraintAt occ).label <
      P.palette.right.length) :
    ∃ index : CanonicalBaseRightIndex Q [hsig] source,
      index.1.val = occ.val ∧
      (caiFuMixedRawCheckedCode P table
        ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
        W).val.constraints[
          (canonicalFinalRightRowEquiv Q [hsig] source family
            (.inl index)).val]? =
        some (input.val.1.constraintAt occ) := by
  obtain ⟨index, hindex, hrank⟩ :=
    caiFuMixedOrdinary_physicalRank P Q table hsig input source
      hlabels hbaseLength hbound family occ hordinary
  refine ⟨index, hindex, ?_⟩
  rw [hrank]
  have hread := caiFuMixedRaw_ordinaryAt_sourcePrefixRank P table
    ((caiFuMixedPlanarSourceCheckedProgram P table).run input)
    W occ hordinary
  simpa only [caiFuMixedPlanarSourceCheckedProgram_run_val] using hread

end SymPlGH.Bridge
