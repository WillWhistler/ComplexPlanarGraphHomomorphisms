module

public import SymPlGH.Bridge.BooleanCSPCaiFuOrdered.BooleanCSPCaiFuOrderedSourceNormalize
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPairChordRawRoundtrip

/-!
# Physical counts and retained labels along an ordered path

Every real binary chord adds two edges and one right row. It leaves
the number and labels of left rows unchanged. These exact counts are
the structural input for a source-paid prefix-size cap.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- An adjacent physical step adds two edges when the two ports have different left sites and none
    otherwise, and keeps the number and the labels of the left rows. -/
theorem caiFuOrderedAdjacentPhysicalStep_structure
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original current : CaiFuEQcRawSource right)
    (transport : CaiFuOriginalRightPortTransport right original current)
    (pair : CaiFuOriginalAdjacentRightPair original.val)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar) :
    let next := (caiFuOrderedAdjacentPhysicalStep right original
      current transport pair.first pair.second pair.consecutive scalar
      binaryLabel htable).1.val
    next.edgeCount = current.val.edgeCount +
      2 * (if (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
          (caiFuLeftSiteOfRight original.val
            original.property.leftOnce pair.second).1 then 0 else 1) ∧
    next.left.length = current.val.left.length ∧
    next.left.map Row.label = current.val.left.map Row.label := by
  by_cases hsame :
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.first).1 =
      (caiFuLeftSiteOfRight original.val
        original.property.leftOnce pair.second).1
  · have hpaid := caiFuOrderedPhysicalStateStep_paid right original
      scalar binaryLabel htable ⟨current, transport, []⟩ pair
    rcases hpaid with ⟨_, hnext⟩ | ⟨hdiff, _⟩
    · simp only [ite_eq_left hsame, mul_zero, Nat.add_zero]
      change (caiFuOrderedPhysicalStateStep right original scalar
        binaryLabel htable ⟨current, transport, []⟩ pair).1.val.edgeCount =
          current.val.edgeCount ∧
        (caiFuOrderedPhysicalStateStep right original scalar
          binaryLabel htable ⟨current, transport, []⟩ pair).1.val.left.length =
          current.val.left.length ∧
        (caiFuOrderedPhysicalStateStep right original scalar
          binaryLabel htable ⟨current, transport, []⟩ pair).1.val.left.map
            Row.label = current.val.left.map Row.label
      rw [hnext]
      exact ⟨rfl, rfl, rfl⟩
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
    rw [hstep, ite_eq_right hsame]
    refine ⟨?_, ?_, ?_⟩
    · rfl
    · rw [caiFuDoubleOnePairChordCode_left]
      exact sites.rawCode_left_length
    · rw [caiFuDoubleOnePairChordCode_left]
      exact sites.leftLabels_eq_base

/-- All physical prefixes preserve the left roster and have exactly
two extra edges per emitted chord. -/
theorem caiFuOrderedPhysicalPath_structure
    {F : Type} [Field F]
    (right : List (Statement.Signature F 2))
    (original : CaiFuEQcRawSource right)
    (scalar : F) (binaryLabel : Fin right.length)
    (htable : right.get binaryLabel =
      caiFuScaledDoubleOneSignature scalar)
    (pairs : List (CaiFuOriginalAdjacentRightPair original.val)) :
    let final := (caiFuOrderedPhysicalPath right original scalar
      binaryLabel htable pairs).1.val
    final.edgeCount = original.val.edgeCount +
      2 * caiFuOriginalAdjacentChordCount original pairs ∧
    final.left.length = original.val.left.length ∧
    final.left.map Row.label = original.val.left.map Row.label := by
  let advance := caiFuOrderedPhysicalStateStep right original scalar
    binaryLabel htable
  have hfold : ∀ (state : CaiFuOrderedPhysicalState right original)
      (rest : List (CaiFuOriginalAdjacentRightPair original.val)),
      (rest.foldl advance state).1.val.edgeCount =
        state.1.val.edgeCount +
          2 * caiFuOriginalAdjacentChordCount original rest ∧
      (rest.foldl advance state).1.val.left.length =
        state.1.val.left.length ∧
      (rest.foldl advance state).1.val.left.map Row.label =
        state.1.val.left.map Row.label := by
    intro state rest
    induction rest generalizing state with
    | nil => simp [caiFuOriginalAdjacentChordCount]
    | cons pair tail ih =>
        have hstep := caiFuOrderedAdjacentPhysicalStep_structure
          right original state.1 state.2.1 pair scalar
          binaryLabel htable
        have htail := ih (advance state pair)
        change
          (advance state pair).1.val.edgeCount =
              state.1.val.edgeCount +
                2 * (if (caiFuLeftSiteOfRight original.val
                  original.property.leftOnce pair.first).1 =
                    (caiFuLeftSiteOfRight original.val
                      original.property.leftOnce pair.second).1
                    then 0 else 1) ∧
          (advance state pair).1.val.left.length =
            state.1.val.left.length ∧
          (advance state pair).1.val.left.map Row.label =
            state.1.val.left.map Row.label at hstep
        simp only [List.foldl_cons,
          caiFuOriginalAdjacentChordCount] at ⊢
        constructor
        · rw [htail.1, hstep.1]
          ring
        constructor
        · exact htail.2.1.trans hstep.2.1
        · exact htail.2.2.trans hstep.2.2
  simpa [caiFuOrderedPhysicalPath, advance] using
    hfold ⟨original, CaiFuOriginalRightPortTransport.refl right original,
      []⟩ pairs

end SymPlGH.Bridge
