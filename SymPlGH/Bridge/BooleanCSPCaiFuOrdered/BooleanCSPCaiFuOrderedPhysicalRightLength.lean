module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedPathCappedProgram

/-!
# Recovering the number of printed chords from the final code

Each distinct-left adjacent sector appends exactly one right binary
row. Hence the difference between final and original numeric right
row counts is the scalar exponent in the endpoint identity.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- An adjacent physical step keeps the number of right rows when the two ports of the pair have
    the same left site, and adds one otherwise. -/
theorem caiFuOrderedAdjacentPhysicalStep_rightLength
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    (caiFuOrderedAdjacentPhysicalStep right original current
      transport pair.first pair.second pair.consecutive scalar
      binaryLabel htable).1.val.right.length =
      current.val.right.length +
        (if (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.first).1 =
           (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.second).1 then 0 else 1) := by
  by_cases hsame :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.second).1
  · have hpaid := caiFuOrderedPhysicalStateStep_paid right original
      scalar binaryLabel htable
      ⟨current, transport, []⟩ pair
    rcases hpaid with ⟨_, hnext⟩ | ⟨hdiff, _⟩
    · simp only [ite_eq_left hsame, Nat.add_zero]
      change
        (caiFuOrderedPhysicalStateStep right original scalar
          binaryLabel htable ⟨current, transport, []⟩ pair).1.val.right.length =
          current.val.right.length
      rw [hnext]
    · exact False.elim (hdiff hsame)
  · let first' := transport.lift pair.first
    let second' := transport.lift pair.second
    have hdifferent :
        (caiFuLeftSiteOfRight current.val
          current.property.leftOnce first').1 ≠
        (caiFuLeftSiteOfRight current.val
          current.property.leftOnce second').1 := by
      intro heq
      have hval := congrArg Fin.val heq
      rw [transport.leftRow pair.first,
        transport.leftRow pair.second] at hval
      exact hsame (Fin.ext hval)
    let sites := caiFuAdjacentPairChordSites current.val
      current.property.leftOnce first' second' hdifferent
    have hstep :
        (caiFuOrderedAdjacentPhysicalStep right original current
          transport pair.first pair.second pair.consecutive scalar
          binaryLabel htable).1.val =
        caiFuDoubleOnePairChordCode current.val sites
          binaryLabel.val := by
      simp [caiFuOrderedAdjacentPhysicalStep,
        caiFuOrderedAdjacentPhysicalStepCertified,
        hsame, sites, first', second',
        caiFuDoubleOneExistingLabelSource]
    have hchord :
        (caiFuDoubleOnePairChordCode current.val sites
          binaryLabel.val).right.length =
          current.val.right.length + 1 := by
      simp [caiFuDoubleOnePairChordCode,
        RawCode.mapRowLabels, PairChordSelectedRows.rawCode]
    rw [hstep, ite_eq_right hsame]
    exact hchord

/-- A physical state step keeps the number of right rows when the two ports of the pair have the
    same left site, and adds one otherwise. -/
theorem caiFuOrderedPhysicalStateStep_rightLength
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (state : CaiFuOrderedPhysicalState right original)
    (pair : CaiFuOriginalAdjacentRightPair original.val) :
    (caiFuOrderedPhysicalStateStep right original scalar binaryLabel
      htable state pair).1.val.right.length =
      state.1.val.right.length +
        (if (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.first).1 =
           (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.second).1 then 0 else 1) :=
  caiFuOrderedAdjacentPhysicalStep_rightLength right original state.1
    state.2.1 pair scalar binaryLabel htable

/-- The right-row increment recovers the exact number of actual
binary chords in an arbitrary physical ordered path. -/
theorem caiFuOrderedPhysicalPath_rightLength
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val)) :
    (caiFuOrderedPhysicalPath right original scalar binaryLabel
      htable pairs).1.val.right.length =
      original.val.right.length +
        caiFuOriginalAdjacentChordCount original pairs := by
  let advance := caiFuOrderedPhysicalStateStep right original scalar
    binaryLabel htable
  have hfold : ∀ (state : CaiFuOrderedPhysicalState right original)
      (rest : List (CaiFuOriginalAdjacentRightPair original.val)),
      (rest.foldl advance state).1.val.right.length =
        state.1.val.right.length +
          caiFuOriginalAdjacentChordCount original rest := by
    intro state rest
    induction rest generalizing state with
    | nil => simp [caiFuOriginalAdjacentChordCount]
    | cons pair tail ih =>
        have hstep := caiFuOrderedPhysicalStateStep_rightLength
          right original scalar binaryLabel htable state pair
        have htail := ih (advance state pair)
        simp only [List.foldl_cons]
        rw [htail]
        change (advance state pair).1.val.right.length =
          state.1.val.right.length +
            (if (caiFuLeftSiteOfRight original.val
                original.property.leftOnce pair.first).1 =
               (caiFuLeftSiteOfRight original.val
                original.property.leftOnce pair.second).1 then 0 else 1)
          at hstep
        rw [hstep]
        simp only [caiFuOriginalAdjacentChordCount]
        omega
  simpa [caiFuOrderedPhysicalPath, advance] using
    hfold ⟨original, CaiFuOriginalRightPortTransport.refl right original,
      []⟩ pairs

end SymPlGH.Bridge
