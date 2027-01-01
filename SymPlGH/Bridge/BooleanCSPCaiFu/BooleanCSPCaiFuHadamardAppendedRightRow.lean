module

public import SymPlGH.Bridge.BooleanCSPCaiFuMixed.BooleanCSPCaiFuMixedImaginaryLemma38
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuRightFourthRootOriginalQuery

/-!
# Actual corollas for appended Hadamard right rows

The canonical bounded parity roster commutes with right extension.
Its last right label is the literal transform of the adjoined row.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Problem
open SymPlGH.GHStatement (IsCFGWBinaryAffine)

/-- Extending the bounded Hadamard presentation by transformed rows gives the bounded presentation
    of the extended right signatures. -/
theorem caiFuBoundedHadamardEQc_extendRight_palette_eq
    (P : Presentation 2) (bound : ℕ) (rows : List (SymPlGH.Statement.Signature P.K 2)) :
    ((caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).extend []
      (rows.map (Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))))).palette =
    (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound).palette := by
  let transform := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
  let left := (caiFuBoundedEQcPalette (P.palette.right.map transform) bound).left
  exact congrArg₂ (fun leftRows rightRows : List (SymPlGH.Statement.Signature P.K 2) =>
    (⟨leftRows, rightRows⟩ : Palette P.K 2)) (List.append_nil left)
    (by rw [List.map_append] : P.palette.right.map transform ++ rows.map transform =
      (P.palette.right ++ rows).map transform)

/-- Extending the bounded Hadamard equality presentation on the right by the Hadamard transforms of
    `rows` gives the bounded Hadamard equality presentation of `P` extended by `rows`. -/
theorem caiFuBoundedHadamardEQc_extendRight_eq
    (P : Presentation 2) (bound : ℕ) (rows : List (SymPlGH.Statement.Signature P.K 2)) :
    (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).extend []
      (rows.map (Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)))) =
    caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound := by
  let transform := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
  let first := (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).extend []
    (rows.map transform)
  let second := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound
  have same : first.palette = second.palette := caiFuBoundedHadamardEQc_extendRight_palette_eq P bound rows
  calc
    _ = P.withPalette first.palette := rfl
    _ = P.withPalette second.palette := congrArg P.withPalette same
    _ = _ := rfl

/-- Every right boundary of the bounded Hadamard equality presentation has a boundary with the same
    values in the presentation extended by new right rows. -/
theorem caiFuBoundedHadamardEQc_extend_actual_rightTable
    (P : Presentation 2) (bound : ℕ) (rows : List (SymPlGH.Statement.Signature P.K 2)) {arity : ℕ}
    (source : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin arity => false)) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound
    ∃ extended : PaletteFormalBoundary B.palette (fun _ : Fin arity => false),
      extended.sourceValue = source.sourceValue := by
  let transform := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
  let start := (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).extend []
    (rows.map transform)
  let finish := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound
  let liftedTable (p : Palette P.K 2) : Prop :=
    ∃ actual : PaletteFormalBoundary p (fun _ : Fin arity => false), actual.sourceValue = source.sourceValue
  have initial : liftedTable start.palette := ⟨source.extend [] (rows.map transform), rfl⟩
  change liftedTable finish.palette
  exact Eq.mp (congrArg liftedTable (caiFuBoundedHadamardEQc_extendRight_palette_eq P bound rows)) initial

/-- The extended bounded Hadamard equality presentation keeps a nonaffine right signature. -/
theorem caiFuBoundedHadamardEQc_extend_nonaffineRight
    (P : Presentation 2) (bound : ℕ) (rows : List (SymPlGH.Statement.Signature P.K 2)) {arity : ℕ}
    (source : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin arity => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound) source)) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound
    ∃ extended : PaletteFormalBoundary B.palette (fun _ : Fin arity => false),
      ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature B extended) := by
  let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] rows)) bound
  obtain ⟨extended, table⟩ := caiFuBoundedHadamardEQc_extend_actual_rightTable P bound rows source
  refine ⟨extended, fun inside => outside ?_⟩
  change IsCFGWBinaryAffine Complex.I
    (⟨arity, fun word => presentationComplexEmbedding P (source.sourceValue word)⟩ :
      SymPlGH.Statement.Signature ℂ 2)
  change IsCFGWBinaryAffine Complex.I
    (⟨arity, fun word => presentationComplexEmbedding P (extended.sourceValue word)⟩ :
      SymPlGH.Statement.Signature ℂ 2) at inside
  rw [table] at inside
  exact inside

theorem signature_table_of_eq {K : Type} {n : ℕ}
    (first second : SymPlGH.Statement.Signature K 2) (same : first = second)
    (firstWidth : first.arity = n) (secondWidth : second.arity = n) (bits : Fin n → Fin 2) :
    first.table (bits ∘ Fin.cast firstWidth) = second.table (bits ∘ Fin.cast secondWidth) := by
  cases same
  rfl

/-- The corolla resource of an appended Hadamard right row. -/
noncomputable def caiFuHadamardAppendedRightResource
    (P : Presentation 2) (bound : ℕ) (row : SymPlGH.Statement.Signature P.K 2) :
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] [row])) bound
    CaiFuNamedRightTableResource B.palette row.arity
      (Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) row).table := by
  let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] [row])) bound
  let transform := Holographic.rightSignature (caiFuHadamardMatrix (F := P.K))
  let label : Fin B.palette.right.length := ⟨P.palette.right.length, by
    change P.palette.right.length < ((P.palette.right ++ [row]).map transform).length
    simp⟩
  have read : B.palette.right.get label = transform row := by
    change ((P.palette.right ++ [row]).map transform)[P.palette.right.length] = transform row
    simp [List.getElem_append_right]
  have width : (B.palette.right.get label).arity = row.arity := by
    have arity := congrArg SymPlGH.Statement.Signature.arity read
    exact arity
  refine ⟨label, width, ?_⟩
  intro bits
  exact signature_table_of_eq (B.palette.right.get label) (transform row) read width rfl bits

/-- The appended resource for the projective unary of `-1` is the pin at `1`: its value is one at
    bit `1` and zero at bit `0`. -/
theorem caiFuHadamardAppendNegativeOne_rightOne
    (P : Presentation 2) (bound : ℕ) :
    let row := caiFuProjectiveUnarySignature (-1 : P.K)
    let actual := (caiFuHadamardAppendedRightResource P bound row).boundary
    ∀ bit : Fin 2, actual.sourceValue ![bit] = if bit = 1 then (1 : P.K) else 0 := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  intro row actual bit
  exact ((caiFuHadamardAppendedRightResource P bound row).boundary_table _).trans
    (caiFuHadamardProjectiveRight_pin_one P bit)

/-- For `weight ^ 2 = -1`, the appended row is projectively the expected unary. -/
theorem caiFuHadamardAppendImaginary_rightProjective
    (P : Presentation 2) (bound : ℕ) (weight : P.K) (square : weight ^ 2 = -1) :
    let row := caiFuProjectiveUnarySignature weight
    let actual := (caiFuHadamardAppendedRightResource P bound row).boundary
    let scalar := (2 : P.K)⁻¹ * (1 + weight)
    scalar ≠ 0 ∧ (-weight) ^ 2 = -1 ∧
      ∀ bit : Fin 2, actual.sourceValue ![bit] = scalar * (if bit = 0 then 1 else -weight) := by
  let _ : CharZero P.K := algebraRat.charZero P.K
  intro row actual scalar
  have plus : 1 + weight ≠ 0 := by
    intro zero
    have minusOne : weight = -1 := by linear_combination zero
    rw [minusOne] at square
    norm_num at square
  refine ⟨mul_ne_zero (inv_ne_zero two_ne_zero) plus, ?_, ?_⟩
  · calc
      _ = weight ^ 2 := by ring
      _ = _ := square
  · intro bit
    rw [show actual.sourceValue ![bit] =
      (Holographic.rightSignature (caiFuHadamardMatrix (F := P.K)) row).table ![bit] from
      (caiFuHadamardAppendedRightResource P bound row).boundary_table _,
      caiFuProjectiveRightUnary_hadamard_table weight bit]
    change (2 : P.K)⁻¹ * (if bit = 0 then 1 + weight else 1 - weight) =
      (2 : P.K)⁻¹ * (1 + weight) * (if bit = 0 then 1 else -weight)
    have split : bit = 0 ∨ bit = 1 := by omega
    rcases split with zero | one
    · simp [zero]
    · have notZero : bit ≠ 0 := by rw [one]; decide
      rw [ite_eq_right notZero, ite_eq_right notZero]
      have factor : (1 + weight) * (-weight) = 1 - weight := by
        linear_combination -square
      rw [mul_assoc, factor]

/-- After adjoining a nontrivial fourth-root projective unary in the
copy basis, its literal Hadamard row supplies Lemma 3.8's missing
left resources. An old fourth-root probe is used in the one-pin case. -/
theorem caiFuHadamardAppendFourthRoot_exists_nonFourthRightUnary
    (P : Presentation 2) (bound : ℕ) (wide : 3 ≤ bound)
    (weight : P.K) (fourth : weight ^ 4 = 1) (nontrivial : weight ≠ 1)
    {arity : ℕ}
    (source : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin arity => false))
    (outside : ¬ IsCFGWBinaryAffine Complex.I (caiFuComplexBoundarySignature
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound) source))
    (probe : PaletteFormalBoundary
      (caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation P) bound).palette
      (fun _ : Fin 1 => false))
    (probeScale probeWeight : P.K) (probeNe : probeScale ≠ 0) (probeRoot : probeWeight ^ 4 = 1)
    (probeTable : ∀ bit : Fin 2, probe.sourceValue ![bit] =
      probeScale * (if bit = 0 then 1 else probeWeight)) :
    let row := caiFuProjectiveUnarySignature weight
    let B := caiFuBoundedEQcPresentation (caiFuHadamardRightOnlyPresentation (P.extend [] [row])) bound
    ∃ (actual : PaletteFormalBoundary B.palette (fun _ : Fin 1 => false)) (s w : P.K),
      s ≠ 0 ∧ w ≠ 0 ∧ w ^ 4 ≠ 1 ∧
        ∀ bit : Fin 2, actual.sourceValue ![bit] = s * (if bit = 0 then 1 else w) := by
  have fourFactors : (weight ^ 2 - 1) * (weight ^ 2 + 1) = 0 := by
    calc
      _ = weight ^ 4 - 1 := by ring
      _ = _ := sub_eq_zero.mpr fourth
  rcases mul_eq_zero.mp fourFactors with squareOne | squareNeg
  · have one : weight ^ 2 = (1 : P.K) ^ 2 := by simpa using sub_eq_zero.mp squareOne
    have negative : weight = -1 := (sq_eq_sq_iff_eq_or_eq_neg.mp one).resolve_left nontrivial
    subst weight
    let row := caiFuProjectiveUnarySignature (-1 : P.K)
    let Q := caiFuHadamardRightOnlyPresentation (P.extend [] [row])
    let actualOne := (caiFuHadamardAppendedRightResource P bound row).boundary
    obtain ⟨newSource, newOutside⟩ := caiFuBoundedHadamardEQc_extend_nonaffineRight P bound [row] source outside
    obtain ⟨oldProbe, sameProbe⟩ := caiFuBoundedHadamardEQc_extend_actual_rightTable P bound [row] probe
    let leftProbe := caiFuBoundedEQcPositiveProbe Q bound (by omega) oldProbe
    let resources := caiFuBoundedEQcRightOnePinResources Q bound (by omega) actualOne 1 one_ne_zero
      (caiFuHadamardAppendNegativeOne_rightOne P bound)
    have probeRead (bit : Fin 2) :
        leftProbe.sourceValue ![bit] = probeScale * (if bit = 0 then 1 else probeWeight) :=
      (caiFuBoundedEQcPositiveProbe_table Q bound (by omega) oldProbe bit).trans
        ((congrFun sameProbe ![bit]).trans (probeTable bit))
    exact resources.exists_nonFourthRightUnary leftProbe probeWeight probeScale probeRoot probeNe
      probeRead newSource newOutside
  · have square : weight ^ 2 = -1 := eq_neg_of_add_eq_zero_left squareNeg
    let row := caiFuProjectiveUnarySignature weight
    let Q := caiFuHadamardRightOnlyPresentation (P.extend [] [row])
    let imaginary := (caiFuHadamardAppendedRightResource P bound row).boundary
    let scalar := (2 : P.K)⁻¹ * (1 + weight)
    obtain ⟨scalarNe, imagSquare, readImaginary⟩ := caiFuHadamardAppendImaginary_rightProjective P bound weight square
    obtain ⟨newSource, newOutside⟩ := caiFuBoundedHadamardEQc_extend_nonaffineRight P bound [row] source outside
    let resources := caiFuBoundedEQcImaginaryPinResources Q bound wide imaginary scalar (-weight)
      scalarNe imagSquare readImaginary
    let leftProbe := caiFuBoundedEQcPositiveProbe Q bound (by omega) imaginary
    have probeRead (bit : Fin 2) : leftProbe.sourceValue ![bit] =
        scalar * (if bit = 0 then 1 else -weight) :=
      (caiFuBoundedEQcPositiveProbe_table Q bound (by omega) imaginary bit).trans (readImaginary bit)
    have root : (-weight) ^ 4 = 1 := calc
      _ = weight ^ 4 := by ring
      _ = _ := fourth
    exact resources.exists_nonFourthRightUnary leftProbe (-weight) scalar root scalarNe probeRead newSource newOutside

end SymPlGH.Bridge
