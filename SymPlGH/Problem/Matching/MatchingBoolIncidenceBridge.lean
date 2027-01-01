module

public import SymPlGH.Problem.Matching.MatchingRawCodeDenseFaceTargets
public import SymPlGH.Algorithm.Pfaffian.NumericIncidenceParitySemantics
public import SymPlGH.Algorithm.Pfaffian.OrientationParityCharacter

/-!
# Boolean incidence equations and matching odd-face parity

The generic numeric incidence solver works with ordered Boolean toggle
lists. The matching orientation theorem uses `ZMod 2` functions on right
rows and numeric face subtypes. This file identifies their equations on
the exact dense RawCode input produced by the certified face machines.
-/

@[expose] public section

namespace SymPlGH.Problem.Matching

open SymPlGH.Statement
open SymPlGH.Algorithm.Pfaffian
open SymPlGH.Source
open scoped BigOperators
open scoped Classical

/-- The parity value of a Boolean conjunction is the product of the parity values. -/
theorem boolParityValue_and (first second : Bool) :
    boolParityValue (first && second) =
      boolParityValue first * boolParityValue second := by
  cases first <;> cases second <;> decide

/-- A Boolean dot product on equally long finite vectors is the same
`ZMod 2` finite sum after converting every bit. -/
theorem boolParityValue_boolDot_ofFn
    (count : ℕ) (coeff values : Fin count → Bool) :
    boolParityValue
        (boolDot (List.ofFn coeff) (List.ofFn values)) =
      ∑ index : Fin count,
        boolParityValue (coeff index) *
          boolParityValue (values index) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [List.ofFn_succ, List.ofFn_succ,
        boolDot_cons, boolParityValue_xor,
        boolParityValue_and, Fin.sum_univ_succ]
      congr 1
      exact ih (fun index => coeff index.succ)
        (fun index => values index.succ)

/-- Numeric equality of canonical face IDs is equality of the finite
face subtype. -/
theorem numericFace_number_eq_iff
    {map : MapCode} (first second : NumericFace map) :
    first.val.val = second.val.val ↔ first = second := by
  constructor
  · intro h
    apply Subtype.ext
    apply Fin.ext
    exact h
  · intro h
    rw [h]

/-- At a canonical face, the Boolean coefficient printed from numeric
endpoint IDs is the `ZMod 2` incidence matrix coefficient. -/
theorem boolParityValue_numericFaceIncidence
    {count : ℕ} {map : MapCode}
    (source target : Fin count → NumericFace map)
    (face : NumericFace map) (row : Fin count) :
    boolParityValue
        (numericIncidenceBit face.val.val
          ((source row).val.val, (target row).val.val)) =
      endpointIncidence source target face row := by
  have hs := numericFace_number_eq_iff (source row) face
  have ht := numericFace_number_eq_iff (target row) face
  by_cases hsource : source row = face <;>
    by_cases htarget : target row = face <;>
    simp [numericIncidenceBit, endpointIncidence,
      boolParityValue,
      show (1 : ZMod 2) + 1 = 0 by decide,
      hs, ht, hsource, htarget]

/-- Interpret an ordered Boolean toggle list as one `ZMod 2` flip per
right matching row. A missing bit defaults to zero, making this total. -/
def matchingFlipOfBits (code : RawCode)
    (toggles : List Bool) (row : Fin code.right.length) :
    ZMod 2 :=
  boolParityValue (toggles[row.val]?.getD false)

/-- Every Boolean incidence dot product on an aligned toggle row agrees
with the corresponding `ZMod 2` face-incidence equation. -/
theorem matchingBoolDot_eq_edgeParity
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (toggles : List Bool)
    (hlength : toggles.length = code.right.length)
    (face : NumericFace
      (graphMap degrees weights code hcode)) :
    boolParityValue
        (boolDot
          ((rawCodeMatchingFaceEndpointPairsProgram.run code).map
            (numericIncidenceBit face.val.val)) toggles) =
      edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        (matchingFlipOfBits code toggles) face := by
  let edges := rawCodeMatchingFaceEndpointPairsProgram.run code
  let source := matchingNumericFaceSource
    degrees weights code hcode
  let target := matchingNumericFaceTarget
    degrees weights code hcode
  have htoggleList : toggles =
      List.ofFn (fun row : Fin code.right.length =>
        toggles[row.val]?.getD false) := by
    apply List.ext_getElem
    · simp [hlength]
    · intro index hleft hright
      simp [List.getElem_ofFn,
        List.getElem?_eq_getElem hleft]
  have hendpointList : edges =
      List.ofFn (fun row : Fin code.right.length =>
        ((source row).val.val, (target row).val.val)) :=
    rawCodeMatchingFaceEndpointPairs_graphMap
      degrees weights code hcode
  have hcoeffList :
      edges.map (numericIncidenceBit face.val.val) =
      List.ofFn (fun row : Fin code.right.length =>
        numericIncidenceBit face.val.val
          ((source row).val.val, (target row).val.val)) := by
    rw [hendpointList, List.map_ofFn]
    rfl
  calc
    boolParityValue
        (boolDot (edges.map
          (numericIncidenceBit face.val.val)) toggles) =
      boolParityValue
        (boolDot
          (List.ofFn (fun row : Fin code.right.length =>
            numericIncidenceBit face.val.val
              ((source row).val.val,
                (target row).val.val)))
          (List.ofFn (fun row : Fin code.right.length =>
            toggles[row.val]?.getD false))) := by
            simpa only [hcoeffList] using
              congrArg (fun values : List Bool =>
                boolParityValue (boolDot
                  (edges.map
                    (numericIncidenceBit face.val.val))
                  values)) htoggleList
    _ = ∑ row : Fin code.right.length,
        boolParityValue
          (numericIncidenceBit face.val.val
            ((source row).val.val,
              (target row).val.val)) *
          boolParityValue
            (toggles[row.val]?.getD false) :=
        boolParityValue_boolDot_ofFn _ _ _
    _ = edgeParityMap source target
        (matchingFlipOfBits code toggles) face := by
      change (∑ row : Fin code.right.length,
        boolParityValue
            (numericIncidenceBit face.val.val
              ((source row).val.val,
                (target row).val.val)) *
          boolParityValue
            (toggles[row.val]?.getD false)) =
        ∑ row : Fin code.right.length,
          endpointIncidence source target face row *
            matchingFlipOfBits code toggles row
      apply Finset.sum_congr rfl
      intro row _
      rw [boolParityValue_numericFaceIncidence]
      rfl

/-- A Boolean solution of the printed dense incidence system satisfies
the exact odd-face equations of the matching graph. -/
theorem matchingNumericIncidenceSolution_sound
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (toggles : List Bool)
    (hsolution : NumericIncidenceSolution
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code)
      toggles) :
    edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        (matchingFlipOfBits code toggles) =
      numericOddFaceTarget degrees weights code hcode := by
  let targets := rawCodeMatchingDenseOddFaceTargetsProgram.run code
  let edges := rawCodeMatchingFaceEndpointPairsProgram.run code
  let source := matchingNumericFaceSource
    degrees weights code hcode
  let target := matchingNumericFaceTarget
    degrees weights code hcode
  have htoggleLength : toggles.length = code.right.length :=
    hsolution.1.trans
      (rawCodeMatchingFaceEndpointPairs_length
        degrees weights code hcode)
  funext face
  have hfaceBound : face.val.val < targets.length := by
    rw [rawCodeMatchingDenseOddFaceTargets_length
      degrees weights code hcode]
    exact face.val.isLt
  let vertex : Fin targets.length :=
    ⟨face.val.val, hfaceBound⟩
  have hrow := hsolution.2 vertex
  have htarget :
      boolParityValue targets[face.val.val] =
        numericOddFaceTarget degrees weights code hcode face := by
    have hbound : face.val.val <
        (rawCodeMatchingDenseOddFaceTargetsProgram.run code).length :=
      hfaceBound
    have h := rawCodeMatchingDenseOddFaceTarget_at_face
      degrees weights code hcode face
    rw [List.getElem?_eq_getElem hbound] at h
    simpa only [Option.getD_some] using h
  have hdot :
      boolParityValue
          (boolDot (edges.map
            (numericIncidenceBit face.val.val)) toggles) =
        edgeParityMap source target
          (matchingFlipOfBits code toggles) face :=
    matchingBoolDot_eq_edgeParity
      degrees weights code hcode toggles
        htoggleLength face
  calc
    edgeParityMap source target
        (matchingFlipOfBits code toggles) face =
      boolParityValue
        (boolDot (edges.map
          (numericIncidenceBit face.val.val)) toggles) :=
      hdot.symm
    _ = boolParityValue targets[face.val.val] :=
      congrArg boolParityValue hrow
    _ = numericOddFaceTarget degrees weights code hcode
        face := htarget

/-- The parity value of a Boolean is injective. -/
theorem boolParityValue_injective :
    Function.Injective boolParityValue := by
  intro first second h
  cases first <;> cases second <;>
    simp_all [boolParityValue]

/-- The Boolean dot product of the all-false vector with any list is `false`. -/
theorem boolDot_ofFn_false (count : ℕ)
    (values : List Bool) :
    boolDot (List.ofFn fun _ : Fin count => false)
      values = false := by
  induction count generalizing values with
  | zero => simp
  | succ count ih =>
      rw [List.ofFn_succ]
      cases values with
      | nil => rfl
      | cons value rest =>
          change boolDot
            (false :: List.ofFn
              (fun _ : Fin count => false))
            (value :: rest) = false
          simpa only [boolDot_cons,
            Bool.false_and, Bool.false_xor] using
            ih rest

/-- Every `ZMod 2` solution of the matching face equations has a
right-row ordered Boolean toggle list satisfying all dense equations,
including the zero equations at nonrepresentative dart numbers. -/
theorem matchingNumericIncidenceSolution_of_flip
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (flip : Fin code.right.length → ZMod 2)
    (hflip : edgeParityMap
      (matchingNumericFaceSource degrees weights code hcode)
      (matchingNumericFaceTarget degrees weights code hcode)
      flip = numericOddFaceTarget degrees weights code hcode) :
    NumericIncidenceSolution
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code)
      (List.ofFn (fun row : Fin code.right.length =>
        zmod2FlipBool (flip row))) := by
  let targets := rawCodeMatchingDenseOddFaceTargetsProgram.run code
  let edges := rawCodeMatchingFaceEndpointPairsProgram.run code
  let toggles := List.ofFn (fun row : Fin code.right.length =>
    zmod2FlipBool (flip row))
  have hlength : toggles.length = code.right.length := by
    simp [toggles]
  have hflipBits : matchingFlipOfBits code toggles = flip := by
    funext row
    have hbit :
        boolParityValue (zmod2FlipBool (flip row)) =
          flip row :=
      boolFlipBit_zmod2FlipBool (flip row)
    simpa only [matchingFlipOfBits, toggles,
      List.getElem?_ofFn, dite_eq_left row.isLt,
      Option.getD_some] using hbit
  refine ⟨?_, ?_⟩
  · rw [rawCodeMatchingFaceEndpointPairs_length
      degrees weights code hcode]
    exact hlength
  · intro vertex
    let dart : Fin (code.right.length * 2) :=
      ⟨vertex.val, by
        rw [← rawCodeMatchingDenseOddFaceTargets_length
          degrees weights code hcode]
        exact vertex.isLt⟩
    by_cases hfixed : mapFaceId
        (graphMap degrees weights code hcode) dart = dart
    · let face : NumericFace
          (graphMap degrees weights code hcode) :=
        ⟨dart, hfixed⟩
      have hdot := matchingBoolDot_eq_edgeParity
        degrees weights code hcode toggles hlength face
      rw [hflipBits, hflip] at hdot
      have htarget := rawCodeMatchingDenseOddFaceTarget_at_face
        degrees weights code hcode face
      have hbound : vertex.val < targets.length := vertex.isLt
      have htarget' :
          boolParityValue targets[vertex.val] =
            numericOddFaceTarget degrees weights code hcode face := by
        rw [List.getElem?_eq_getElem hbound] at htarget
        simpa only [Option.getD_some] using htarget
      apply boolParityValue_injective
      exact hdot.trans htarget'.symm
    · have hnotFace
          (face : NumericFace
            (graphMap degrees weights code hcode)) :
          face.val.val ≠ dart.val := by
        intro hval
        have heq : face.val = dart := Fin.ext hval
        exact hfixed (heq ▸ face.property)
      have hcoeff :
          edges.map (numericIncidenceBit dart.val) =
            List.ofFn (fun _ : Fin code.right.length =>
              false) := by
        change (rawCodeMatchingFaceEndpointPairsProgram.run code).map
          (numericIncidenceBit dart.val) = _
        rw [rawCodeMatchingFaceEndpointPairs_graphMap
          degrees weights code hcode,
          List.map_ofFn]
        apply congrArg List.ofFn
        funext row
        simp [numericIncidenceBit,
          hnotFace (matchingNumericFaceSource
            degrees weights code hcode row),
          hnotFace (matchingNumericFaceTarget
            degrees weights code hcode row)]
      have hzero :=
        rawCodeMatchingDenseOddFaceTargets_nonface
          degrees weights code hcode dart hfixed
      have hbound : vertex.val < targets.length := vertex.isLt
      rw [List.getElem?_eq_getElem hbound] at hzero
      change targets[vertex.val] = false at hzero
      change boolDot
          (edges.map (numericIncidenceBit dart.val))
          toggles = targets[vertex.val]
      rw [hcoeff, boolDot_ofFn_false]
      exact hzero.symm

/-- Solvability of the printed dense Boolean system is equivalent to
solvability of the original numeric odd-face orientation equations. -/
theorem matchingNumericIncidenceSolution_exists_iff
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights)) :
    (∃ toggles : List Bool,
      NumericIncidenceSolution
        (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
        (rawCodeMatchingFaceEndpointPairsProgram.run code)
        toggles) ↔
      ∃ flip : Fin code.right.length → ZMod 2,
        edgeParityMap
          (matchingNumericFaceSource degrees weights code hcode)
          (matchingNumericFaceTarget degrees weights code hcode)
          flip =
        numericOddFaceTarget degrees weights code hcode := by
  constructor
  · rintro ⟨toggles, hsolution⟩
    exact ⟨matchingFlipOfBits code toggles,
      matchingNumericIncidenceSolution_sound
        degrees weights code hcode toggles hsolution⟩
  · rintro ⟨flip, hflip⟩
    exact ⟨List.ofFn (fun row : Fin code.right.length =>
        zmod2FlipBool (flip row)),
      matchingNumericIncidenceSolution_of_flip
        degrees weights code hcode flip hflip⟩

/-- A failed finite Boolean solve proves that the matching graph has no
odd-face orientation, including disconnected maps and loops. -/
theorem solveMatchingNumericIncidence_none_no_orientation
    {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weights : List K)
    (code : RawCode)
    (hcode : code.WellFormed (palette degrees weights))
    (hresult : solveNumericIncidenceParity
      (rawCodeMatchingDenseOddFaceTargetsProgram.run code)
      (rawCodeMatchingFaceEndpointPairsProgram.run code) = none) :
    ¬∃ flip : Fin code.right.length → ZMod 2,
      edgeParityMap
        (matchingNumericFaceSource degrees weights code hcode)
        (matchingNumericFaceTarget degrees weights code hcode)
        flip =
      numericOddFaceTarget degrees weights code hcode := by
  intro hflip
  have hbool :=
    (matchingNumericIncidenceSolution_exists_iff
      degrees weights code hcode).mpr hflip
  exact (solveNumericIncidenceParity_none_no_solution
    _ _ hresult) hbool

end SymPlGH.Problem.Matching
