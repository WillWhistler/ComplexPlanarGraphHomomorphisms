module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionTrace
public import SymPlGH.Bridge.Challenge.ChallengePaletteRawRecoveryRows
public import SymPlGH.Bridge.Gadget.GadgetCanonicalHostMachine

/-!
# Cumulative provenance under foreign-label elimination

Every base-palette vertex survives a foreign-label replacement with
its physical label and ordered ports. Inserted gadget vertices also
enter that persistent class. This module transports these vertices
through the actual recursive elimination result, with no assumption
that different source occurrences carry different labels.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))

/-- A vertex that already belongs to the source palette, before or
after some physical substitutions. Its numeric index is retained as
part of the subtype. -/
def PhysicalBaseVertex
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :=
  {vertex : Fin host.code.shape.vertexCount //
    ¬ IsForeignLabel P.palette
      (host.code.signatureCode vertex)}

/-- The actual official starting host places every left row first,
then every right constraint row in its original numeric order. -/
theorem canonicalExtendedHost_paletteLabels
    (input : PlaneInput (P.extend newLeft newRight)) :
    paletteLabels
        (canonicalExtendedHost P newLeft newRight input).code =
      input.val.left.map (fun row => (false, row.label)) ++
        input.val.right.map (fun row => (true, row.label)) := by
  change List.ofFn (closedVertexLabel input.val) = _
  change List.ofFn
      (Fin.addCases
        (fun vertex : Fin input.val.left.length =>
          (false, (input.val.left.get vertex).label))
        (fun vertex : Fin input.val.right.length =>
          (true, (input.val.right.get vertex).label))) = _
  rw [← List.ofFn_getElem_eq_map input.val.left
    (fun row => (false, row.label)),
    ← List.ofFn_getElem_eq_map input.val.right
      (fun row => (true, row.label))]
  simpa [Fin.append] using
    (List.ofFn_fin_append
      (fun vertex : Fin input.val.left.length =>
        (false, (input.val.left.get vertex).label))
      (fun vertex : Fin input.val.right.length =>
        (true, (input.val.right.get vertex).label)))

/-- With no adjoined left signatures, every left row of a checked
extended-palette query already belongs to the source palette. -/
theorem canonicalExtendedHost_left_base
    (input : PlaneInput (P.extend [] newRight))
    (row : Row input.val.edgeCount)
    (hrow : row ∈ input.val.left) :
    ¬ IsForeignLabel P.palette (false, row.label) := by
  obtain ⟨hlabel, _⟩ := input.property.1.1 row hrow
  change ¬ P.palette.left.length ≤ row.label
  apply Nat.not_le.mpr
  simpa [Presentation.extend, Palette.extend] using hlabel

/-- Original right-row positions whose labels are outside the base
palette, in their physical order. Indices retain the identity of
repeated rows with equal labels. -/
def canonicalForeignRightIndices
    (input : PlaneInput (P.extend [] newRight)) :
    List (Fin input.val.right.length) :=
  (List.finRange input.val.right.length).filter fun index =>
    decide (IsForeignLabel P.palette
      (true, (input.val.right.get index).label))

private theorem filter_map_precomp
    {α β : Type} (values : List α) (f : α → β)
    (predicate : β → Bool) :
    (values.map f).filter predicate =
      (values.filter (fun value => predicate (f value))).map f := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.map_cons, List.filter_cons]
      split <;> simp_all

/-- The foreign roster scanned by the actual physical driver is
exactly the original indexed right-row subsequence. -/
theorem canonicalExtendedHost_foreignRightIndices
    (input : PlaneInput (P.extend [] newRight)) :
    (paletteLabels
      (canonicalExtendedHost P [] newRight input).code).filter
        (fun label => decide (IsForeignLabel P.palette label)) =
      (canonicalForeignRightIndices P newRight input).map
        (fun index => (true, (input.val.right.get index).label)) := by
  rw [canonicalExtendedHost_paletteLabels P [] newRight input,
    List.filter_append]
  have hleft :
      (input.val.left.map (fun row => (false, row.label))).filter
        (fun label => decide (IsForeignLabel P.palette label)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro label hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    simp [canonicalExtendedHost_left_base P newRight input row hrow]
  rw [hleft, List.nil_append]
  rw [← List.ofFn_getElem_eq_map input.val.right
    (fun row => (true, row.label)), List.ofFn_eq_map]
  exact filter_map_precomp (List.finRange input.val.right.length)
    (fun index => (true, (input.val.right.get index).label))
    (fun label => decide (IsForeignLabel P.palette label))

/-- The elimination clock is the number of original exceptional right
occurrences, rather than the number of distinct exceptional labels. -/
theorem canonicalExtendedHost_foreignCount_eq_indices_length
    (input : PlaneInput (P.extend [] newRight)) :
    foreignVertexCount P.palette
      (canonicalExtendedHost P [] newRight input).code =
      (canonicalForeignRightIndices P newRight input).length := by
  rw [foreignVertexCount_eq_paletteLabels_countP,
    List.countP_eq_length_filter,
    canonicalExtendedHost_foreignRightIndices,
    List.length_map]

namespace ClosedPalettePlaneCode

variable (family : FixedPaletteSubstitution P newLeft newRight)
  (host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight))
  (removed : Fin host.code.shape.vertexCount)
  (hforeign : IsForeignLabel P.palette
    (host.code.signatureCode removed))

/-- An existing base-palette vertex is never the removed foreign
vertex, so the checked per-step ledger sends it to the next code. -/
noncomputable def replaceForeignBaseVertex
    (old : PhysicalBaseVertex P newLeft newRight host) :
    PhysicalBaseVertex P newLeft newRight
      (host.replaceForeign P newLeft newRight family
        removed hforeign) := by
  let ledger := host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign
  have hne : old.1 ≠ removed := by
    intro heq
    exact old.2 (heq ▸ hforeign)
  let survivor := host.code.shape.survivingVertexEquiv removed
    ⟨old.1, hne⟩
  refine ⟨ledger.vertices.survivor survivor, ?_⟩
  rw [ledger.survivorLabel]
  simpa [survivor] using old.2

/-- The label of a surviving base vertex is literally unchanged. -/
theorem replaceForeignBaseVertex_label
    (old : PhysicalBaseVertex P newLeft newRight host) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.signatureCode
        (host.replaceForeignBaseVertex P newLeft newRight family
          removed hforeign old).1 =
      host.code.signatureCode old.1 := by
  have hne : old.1 ≠ removed := by
    intro heq
    exact old.2 (heq ▸ hforeign)
  have h := (host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign).survivorLabel
      (host.code.shape.survivingVertexEquiv removed ⟨old.1, hne⟩)
  simpa [replaceForeignBaseVertex] using h

/-- The ordered number of ports at a surviving base vertex is
unchanged, including zero-arity vertices. -/
theorem replaceForeignBaseVertex_arity
    (old : PhysicalBaseVertex P newLeft newRight host) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.arity
        (host.replaceForeignBaseVertex P newLeft newRight family
          removed hforeign old).1 =
      host.code.shape.arity old.1 := by
  have hne : old.1 ≠ removed := by
    intro heq
    exact old.2 (heq ▸ hforeign)
  have h := (host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign).vertices.survivorArity
      (host.code.shape.survivingVertexEquiv removed ⟨old.1, hne⟩)
  simpa [replaceForeignBaseVertex,
    OrientedReplacementVertexLedger.survivor] using h

/-- An inserted source-palette gadget vertex is immediately a base
vertex in the next physical code. -/
noncomputable def replaceForeignInsertedBaseVertex
    (new : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    PhysicalBaseVertex P newLeft newRight
      (host.replaceForeign P newLeft newRight family
        removed hforeign) := by
  let ledger := host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign
  refine ⟨ledger.vertices.inserted new, ?_⟩
  rw [ledger.gadgetLabel]
  obtain ⟨index, hindex, _⟩ :=
    (host.replacement P newLeft newRight family
      removed hforeign).plane.colorConsistent.1 new
  change ¬ (paletteSide P.palette _).length ≤ _
  omega

/-- The literal source label of an inserted gadget vertex. -/
theorem replaceForeignInsertedBaseVertex_label
    (new : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.signatureCode
        (host.replaceForeignInsertedBaseVertex P newLeft newRight
          family removed hforeign new).1 =
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.signatureCode new := by
  exact (host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign).gadgetLabel new

/-- The ordered port count of an inserted gadget vertex. -/
theorem replaceForeignInsertedBaseVertex_arity
    (new : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    (host.replaceForeign P newLeft newRight family
      removed hforeign).code.shape.arity
        (host.replaceForeignInsertedBaseVertex P newLeft newRight
          family removed hforeign new).1 =
      (host.replacement P newLeft newRight family
        removed hforeign).gadget.shape.arity new := by
  exact (host.replaceForeignLabelLedger P newLeft newRight
    family removed hforeign).vertices.gadgetArity new

/-- Distinct preexisting base vertices remain distinct after the
selected foreign vertex is removed. -/
theorem replaceForeignBaseVertex_injective :
    Function.Injective
      (host.replaceForeignBaseVertex P newLeft newRight
        family removed hforeign) := by
  intro first second heq
  have hfirst : first.1 ≠ removed := by
    intro h
    exact first.2 (h ▸ hforeign)
  have hsecond : second.1 ≠ removed := by
    intro h
    exact second.2 (h ▸ hforeign)
  have hval := congrArg Subtype.val heq
  have hsum :
      (Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨first.1, hfirst⟩) :
          Fin (host.code.shape.vertexCount - 1) ⊕
            Fin (host.replacement P newLeft newRight family
              removed hforeign).gadget.shape.vertexCount) =
      Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨second.1, hsecond⟩) := by
    apply (host.replaceForeignVertexEquiv P newLeft newRight
      family removed hforeign).injective
    simpa [replaceForeignBaseVertex,
      ClosedPalettePlaneCode.replaceForeignLabelLedger,
      ClosedPalettePlaneCode.replaceForeignVertexLedger,
      OrientedReplacementVertexLedger.survivor] using hval
  have hsurvivor := Sum.inl.inj hsum
  have hold :=
    (host.code.shape.survivingVertexEquiv removed).injective hsurvivor
  have hverts : first.1 = second.1 := congrArg
    (fun vertex : {vertex : Fin host.code.shape.vertexCount //
      vertex ≠ removed} => vertex.1) hold
  exact Subtype.ext hverts

/-- Distinct gadget vertices remain distinct in the next physical
query, regardless of equal palette labels. -/
theorem replaceForeignInsertedBaseVertex_injective :
    Function.Injective
      (host.replaceForeignInsertedBaseVertex P newLeft newRight
        family removed hforeign) := by
  intro first second heq
  have hval := congrArg Subtype.val heq
  have hsum :
      (Sum.inr first :
        Fin (host.code.shape.vertexCount - 1) ⊕
          Fin (host.replacement P newLeft newRight family
            removed hforeign).gadget.shape.vertexCount) =
      Sum.inr second := by
    apply (host.replaceForeignVertexEquiv P newLeft newRight
      family removed hforeign).injective
    simpa [replaceForeignInsertedBaseVertex,
      ClosedPalettePlaneCode.replaceForeignLabelLedger,
      ClosedPalettePlaneCode.replaceForeignVertexLedger,
      OrientedReplacementVertexLedger.inserted] using hval
  exact Sum.inr.inj hsum

/-- An inserted gadget vertex cannot be mistaken for a surviving
preexisting base vertex, even when both carry the same palette label. -/
theorem replaceForeignBaseVertex_ne_inserted
    (old : PhysicalBaseVertex P newLeft newRight host)
    (new : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    host.replaceForeignBaseVertex P newLeft newRight
        family removed hforeign old ≠
      host.replaceForeignInsertedBaseVertex P newLeft newRight
        family removed hforeign new := by
  intro heq
  have hval := congrArg Subtype.val heq
  have hne : old.1 ≠ removed := by
    intro h
    exact old.2 (h ▸ hforeign)
  have hsum :
      (Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨old.1, hne⟩) :
          Fin (host.code.shape.vertexCount - 1) ⊕
            Fin (host.replacement P newLeft newRight family
              removed hforeign).gadget.shape.vertexCount) =
      Sum.inr new := by
    apply (host.replaceForeignVertexEquiv P newLeft newRight
      family removed hforeign).injective
    simpa [replaceForeignBaseVertex,
      replaceForeignInsertedBaseVertex,
      ClosedPalettePlaneCode.replaceForeignLabelLedger,
      ClosedPalettePlaneCode.replaceForeignVertexLedger,
      OrientedReplacementVertexLedger.survivor,
      OrientedReplacementVertexLedger.inserted] using hval
  exact Sum.inl_ne_inr hsum

end ClosedPalettePlaneCode

/-- At termination, the palette coercion changes no physical vertex,
port, pairing, or circle data. -/
theorem eliminateForeignLabels_finalCode_zero
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hzero : foreignVertexCount P.palette host.code = 0) :
    (eliminateForeignLabels P newLeft newRight family host).final.code =
      host.code := by
  rw [eliminateForeignLabels.eq_1]
  simp [hzero, ClosedPalettePlaneCode.baseOfZeroForeign]

/-- On a positive step, the official recursion's final physical code
is exactly the final code of the chosen next host. -/
theorem eliminateForeignLabels_finalCode_step
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    (eliminateForeignLabels P newLeft newRight family host).final.code =
      (eliminateForeignLabels P newLeft newRight family
        (host.replaceForeign P newLeft newRight family
          (firstForeignVertex P.palette host.code hpositive)
          (firstForeignVertex_foreign P.palette host.code hpositive))).final.code := by
  have hnot : foreignVertexCount P.palette host.code ≠ 0 :=
    Nat.ne_of_gt hpositive
  rw [eliminateForeignLabels.eq_1]
  simp [hnot]

private theorem label_cast_of_code_eq
    {first second : LabelledCode (fun _ => Bool × ℕ)}
    (heq : first = second)
    (vertex : Fin second.shape.vertexCount) :
    first.signatureCode
        (Fin.cast (congrArg
          (fun code : LabelledCode (fun _ => Bool × ℕ) =>
            code.shape.vertexCount) heq).symm vertex) =
      second.signatureCode vertex := by
  cases heq
  rfl

private theorem arity_cast_of_code_eq
    {first second : LabelledCode (fun _ => Bool × ℕ)}
    (heq : first = second)
    (vertex : Fin second.shape.vertexCount) :
    first.shape.arity
        (Fin.cast (congrArg
          (fun code : LabelledCode (fun _ => Bool × ℕ) =>
            code.shape.vertexCount) heq).symm vertex) =
      second.shape.arity vertex := by
  cases heq
  rfl

/-- The literal final physical vertex occupied by any original
base-palette vertex. The recursive map follows the actual chosen
foreign vertex at every step, so it works with repeated source labels
and with intervening inserted gadget blocks. -/
noncomputable def eliminateForeignLabelsBaseVertex
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (old : PhysicalBaseVertex P newLeft newRight host) :
    Fin (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.vertexCount := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · have hcode := eliminateForeignLabels_finalCode_zero
      P newLeft newRight family host hzero
    exact Fin.cast (congrArg
      (fun code : LabelledCode (fun _ => Bool × ℕ) =>
        code.shape.vertexCount) hcode).symm old.1
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    let oldNext := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign old
    let finalVertex := eliminateForeignLabelsBaseVertex
      family next oldNext
    have hcode := eliminateForeignLabels_finalCode_step
      P newLeft newRight family host hpositive
    exact Fin.cast (congrArg
      (fun code : LabelledCode (fun _ => Bool × ℕ) =>
        code.shape.vertexCount) hcode).symm finalVertex
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

/-- Every preexisting base vertex retains its exact palette label
through all later physical insertions. -/
theorem eliminateForeignLabelsBaseVertex_label
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (old : PhysicalBaseVertex P newLeft newRight host) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.signatureCode
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host old) =
      host.code.signatureCode old.1 := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_left hzero]
    exact label_cast_of_code_eq
      (eliminateForeignLabels_finalCode_zero P newLeft newRight
        family host hzero) old.1
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    let oldNext := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign old
    have ih := eliminateForeignLabelsBaseVertex_label
      family next oldNext
    have hstep := host.replaceForeignBaseVertex_label
      P newLeft newRight family removed hforeign old
    rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_right hzero]
    exact (label_cast_of_code_eq
      (eliminateForeignLabels_finalCode_step P newLeft newRight
        family host hpositive)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next oldNext)).trans (ih.trans hstep)
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

/-- The cumulative map also retains the ordered port count of every
preexisting base vertex, including isolated and nullary rows. -/
theorem eliminateForeignLabelsBaseVertex_arity
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (old : PhysicalBaseVertex P newLeft newRight host) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.arity
        (eliminateForeignLabelsBaseVertex P newLeft newRight
          family host old) =
      host.code.shape.arity old.1 := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_left hzero]
    exact arity_cast_of_code_eq
      (eliminateForeignLabels_finalCode_zero P newLeft newRight
        family host hzero) old.1
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    let oldNext := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign old
    have ih := eliminateForeignLabelsBaseVertex_arity
      family next oldNext
    have hstep := host.replaceForeignBaseVertex_arity
      P newLeft newRight family removed hforeign old
    rw [eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_right hzero]
    exact (arity_cast_of_code_eq
      (eliminateForeignLabels_finalCode_step P newLeft newRight
        family host hpositive)
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next oldNext)).trans (ih.trans hstep)
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

/-- The cumulative physical row map is injective. Equal palette
labels never identify distinct vertices or source occurrences. -/
theorem eliminateForeignLabelsBaseVertex_injective
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)) :
    Function.Injective
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family host) := by
  classical
  intro first second heq
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · rw [eliminateForeignLabelsBaseVertex.eq_1,
      eliminateForeignLabelsBaseVertex.eq_1] at heq
    simp only [dite_eq_left hzero] at heq
    exact Subtype.ext (Fin.cast_injective _ heq)
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let removed := firstForeignVertex P.palette host.code hpositive
    have hforeign : IsForeignLabel P.palette
        (host.code.signatureCode removed) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      removed hforeign
    let nextFirst := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign first
    let nextSecond := host.replaceForeignBaseVertex P newLeft
      newRight family removed hforeign second
    rw [eliminateForeignLabelsBaseVertex.eq_1,
      eliminateForeignLabelsBaseVertex.eq_1] at heq
    simp only [dite_eq_right hzero] at heq
    have hnext :
        eliminateForeignLabelsBaseVertex P newLeft newRight
          family next nextFirst =
        eliminateForeignLabelsBaseVertex P newLeft newRight
          family next nextSecond :=
      Fin.cast_injective _ heq
    exact host.replaceForeignBaseVertex_injective P newLeft
      newRight family removed hforeign
      (eliminateForeignLabelsBaseVertex_injective
        family next hnext)
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family removed hforeign

/-- The final physical row of a vertex inserted by the *next actual*
foreign replacement. Apply this at any recursive host to follow the
gadget for that source occurrence all the way to the final query. -/
noncomputable def eliminateForeignLabelsInsertedVertex
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (new : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount) :
    Fin (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.vertexCount := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  let nextVertex := host.replaceForeignInsertedBaseVertex P newLeft
    newRight family removed hforeign new
  have hcode := eliminateForeignLabels_finalCode_step
    P newLeft newRight family host hpositive
  exact Fin.cast (congrArg
    (fun code : LabelledCode (fun _ => Bool × ℕ) =>
      code.shape.vertexCount) hcode).symm
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next nextVertex)

/-- Each inserted gadget vertex retains its literal label in the
final source-palette physical query. -/
theorem eliminateForeignLabelsInsertedVertex_label
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (new : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.signatureCode
        (eliminateForeignLabelsInsertedVertex P newLeft newRight
          family host hpositive new) =
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.signatureCode new := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  let nextVertex := host.replaceForeignInsertedBaseVertex P newLeft
    newRight family removed hforeign new
  exact (label_cast_of_code_eq
    (eliminateForeignLabels_finalCode_step P newLeft newRight
      family host hpositive)
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next nextVertex)).trans
    ((eliminateForeignLabelsBaseVertex_label P newLeft newRight
      family next nextVertex).trans
      (host.replaceForeignInsertedBaseVertex_label P newLeft
        newRight family removed hforeign new))

/-- The final physical row still has the inserted vertex's ordered
port count, including nullary right rows. -/
theorem eliminateForeignLabelsInsertedVertex_arity
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (new : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.arity
        (eliminateForeignLabelsInsertedVertex P newLeft newRight
          family host hpositive new) =
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.arity new := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  let nextVertex := host.replaceForeignInsertedBaseVertex P newLeft
    newRight family removed hforeign new
  exact (arity_cast_of_code_eq
    (eliminateForeignLabels_finalCode_step P newLeft newRight
      family host hpositive)
    (eliminateForeignLabelsBaseVertex P newLeft newRight
      family next nextVertex)).trans
    ((eliminateForeignLabelsBaseVertex_arity P newLeft newRight
      family next nextVertex).trans
      (host.replaceForeignInsertedBaseVertex_arity P newLeft
        newRight family removed hforeign new))

/-- The first selected gadget's vertices remain distinct in the
final query, even after every later insertion. -/
theorem eliminateForeignLabelsInsertedVertex_injective
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    Function.Injective
      (eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive) := by
  intro first second heq
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  have hnext :
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family next
          (host.replaceForeignInsertedBaseVertex P newLeft
            newRight family removed hforeign first) =
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family next
          (host.replaceForeignInsertedBaseVertex P newLeft
            newRight family removed hforeign second) := by
    unfold eliminateForeignLabelsInsertedVertex at heq
    exact Fin.cast_injective _ heq
  exact host.replaceForeignInsertedBaseVertex_injective P newLeft
    newRight family removed hforeign
    (eliminateForeignLabelsBaseVertex_injective
      P newLeft newRight family next hnext)

/-- A vertex inserted at the next occurrence is disjoint in the final
query from every vertex that already belonged to the base palette. -/
theorem eliminateForeignLabelsInsertedVertex_ne_base
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (new : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount)
    (old : PhysicalBaseVertex P newLeft newRight host) :
    eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive new ≠
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family host old := by
  intro heq
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := host.replaceForeign P newLeft newRight family
    removed hforeign
  rw [eliminateForeignLabelsBaseVertex.eq_1] at heq
  have hnot : foreignVertexCount P.palette host.code ≠ 0 :=
    Nat.ne_of_gt hpositive
  simp only [dite_eq_right hnot] at heq
  unfold eliminateForeignLabelsInsertedVertex at heq
  have hnext :
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family next
          (host.replaceForeignInsertedBaseVertex P newLeft
            newRight family removed hforeign new) =
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family next
          (host.replaceForeignBaseVertex P newLeft newRight
            family removed hforeign old) :=
    Fin.cast_injective _ heq
  exact host.replaceForeignBaseVertex_ne_inserted P newLeft
    newRight family removed hforeign old new
    ((eliminateForeignLabelsBaseVertex_injective
      P newLeft newRight family next hnext).symm)

/-- The actual next host selected by the official foreign scan. -/
noncomputable def nextForeignHost
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) :=
  host.replaceForeign P newLeft newRight family
    (firstForeignVertex P.palette host.code hpositive)
    (firstForeignVertex_foreign P.palette host.code hpositive)

/-- The official next host removes exactly one foreign occurrence;
its inserted source-palette gadget adds none. -/
theorem nextForeignHost_count_add_one
    (family : FixedPaletteSubstitution P newLeft newRight)
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code) :
    foreignVertexCount P.palette
        (nextForeignHost P newLeft newRight family
          host hpositive).code + 1 =
      foreignVertexCount P.palette host.code := by
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  have hcount := foreignVertexCount_insert_add_one P.palette
    (host.replacementInput P newLeft newRight family
      removed hforeign) hforeign
    (host.replacement P newLeft newRight family
      removed hforeign).plane.colorConsistent.1
  change foreignVertexCount P.palette
      (LabelledCode.insertOrientedDependent
        (host.replacementInput P newLeft newRight family
          removed hforeign)) + 1 =
    foreignVertexCount P.palette host.code
  exact hcount

/-- A source occurrence and one vertex of its fixed gadget, named by
its exact path through the ordered foreign-label recursion. `now`
denotes the next selected occurrence; `later` skips one actual
replacement and continues. Equal source labels stay distinct because
their paths are distinct. -/
inductive PhysicalInsertedOrigin
    (family : FixedPaletteSubstitution P newLeft newRight) :
    ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight) → Type where
  | now {host} (hpositive :
      0 < foreignVertexCount P.palette host.code)
      (vertex : Fin (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.vertexCount) :
      PhysicalInsertedOrigin family host
  | later {host} (hpositive :
      0 < foreignVertexCount P.palette host.code)
      (rest : PhysicalInsertedOrigin family
        (nextForeignHost P newLeft newRight family
          host hpositive)) :
      PhysicalInsertedOrigin family host

namespace PhysicalInsertedOrigin

variable {family : FixedPaletteSubstitution P newLeft newRight}
  {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}

/-- Zero-based ordinal of the selected foreign occurrence in the
physical scanner's actual recursive order. -/
noncomputable def depth {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)} :
    PhysicalInsertedOrigin P newLeft newRight family host → ℕ
  | .now _ _ => 0
  | .later _ rest => rest.depth + 1

/-- Every named insertion has a valid zero-based occurrence ordinal,
bounded by the initial number of foreign vertices. -/
theorem depth_lt_foreignCount {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host) :
    origin.depth < foreignVertexCount P.palette host.code := by
  induction origin with
  | now hpositive _ =>
      simpa [depth] using hpositive
  | later hpositive rest ih =>
      have hcount := nextForeignHost_count_add_one
        P newLeft newRight family _ hpositive
      simp only [depth]
      omega

/-- The actual recursion order, ready to compare with a source
occurrence index once the host's initial foreign-label roster is
identified. -/
noncomputable def ordinal {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host) :
    Fin (foreignVertexCount P.palette host.code) :=
  ⟨origin.depth, origin.depth_lt_foreignCount⟩

/-- The original right-row index represented by an actual insertion
path from the canonical extended host. The index is into the source
row list, so equal right labels do not identify occurrences. -/
noncomputable def canonicalSourceRightIndex
    (input : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    (origin : PhysicalInsertedOrigin P [] newRight family
      (canonicalExtendedHost P [] newRight input)) :
    Fin input.val.right.length :=
  (canonicalForeignRightIndices P newRight input).get
    ⟨origin.depth, by
      rw [← canonicalExtendedHost_foreignCount_eq_indices_length
        P newRight input]
      exact origin.depth_lt_foreignCount⟩

/-- The identified original right occurrence really is foreign;
this supplies the source-label case needed to select its gadget. -/
theorem canonicalSourceRightIndex_foreign
    (input : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    (origin : PhysicalInsertedOrigin P [] newRight family
      (canonicalExtendedHost P [] newRight input)) :
    IsForeignLabel P.palette
      (true, (input.val.right.get
        (canonicalSourceRightIndex P newRight input family origin)).label) := by
  have hmem : canonicalSourceRightIndex P newRight input family origin ∈
      canonicalForeignRightIndices P newRight input :=
    List.get_mem _ _
  exact of_decide_eq_true
    (List.mem_filter.mp hmem).2

/-- Every occurrence/gadget-vertex origin has one literal final
physical vertex, obtained by composing the checked one-step ledgers. -/
noncomputable def finalVertex
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} :
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host) →
      Fin (eliminateForeignLabels P newLeft newRight family
        host).final.code.shape.vertexCount
  | .now hpositive vertex =>
      eliminateForeignLabelsInsertedVertex P newLeft newRight
        family host hpositive vertex
  | .later hpositive rest =>
      Fin.cast (congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount)
        (eliminateForeignLabels_finalCode_step P newLeft newRight
          family host hpositive)).symm rest.finalVertex

/-- The original label of the named inserted gadget vertex. -/
noncomputable def sourceLabel
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} :
    PhysicalInsertedOrigin P newLeft newRight family host →
      Bool × ℕ
  | .now hpositive vertex =>
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.signatureCode vertex
  | .later _ rest => rest.sourceLabel

/-- Its original number of ordered ports. -/
noncomputable def sourceArity
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} :
    PhysicalInsertedOrigin P newLeft newRight family host → ℕ
  | .now hpositive vertex =>
      (host.replacement P newLeft newRight family
        (firstForeignVertex P.palette host.code hpositive)
        (firstForeignVertex_foreign P.palette host.code hpositive)
        ).gadget.shape.arity vertex
  | .later _ rest => rest.sourceArity

/-- Every named occurrence/gadget vertex keeps its exact label in
the final physical query. -/
theorem finalVertex_label {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.signatureCode origin.finalVertex =
      origin.sourceLabel := by
  induction origin with
  | now hpositive vertex =>
      exact eliminateForeignLabelsInsertedVertex_label
        P newLeft newRight family _ hpositive vertex
  | later hpositive rest ih =>
      exact (label_cast_of_code_eq
        (eliminateForeignLabels_finalCode_step P newLeft newRight
          family _ hpositive) rest.finalVertex).trans ih

/-- Every named occurrence/gadget vertex also keeps all of its
ordered port positions in the final physical query. -/
theorem finalVertex_arity {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host) :
    (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.arity origin.finalVertex =
      origin.sourceArity := by
  induction origin with
  | now hpositive vertex =>
      exact eliminateForeignLabelsInsertedVertex_arity
        P newLeft newRight family _ hpositive vertex
  | later hpositive rest ih =>
      exact (arity_cast_of_code_eq
        (eliminateForeignLabels_finalCode_step P newLeft newRight
          family _ hpositive) rest.finalVertex).trans ih

/-- The exact final port at a named inserted gadget vertex. Its
numeric port index is unchanged by every later replacement. -/
noncomputable def finalPort {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (port : Fin origin.sourceArity) :
    Fin ((eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.arity origin.finalVertex) :=
  Fin.cast origin.finalVertex_arity.symm port

/-- The final port keeps the underlying port. -/
@[simp] theorem finalPort_val {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (port : Fin origin.sourceArity) :
    (finalPort P newLeft newRight origin port).val = port.val := rfl

/-- The physical final flag of a named gadget port. The remaining
numeric edge-ID bridge must identify this flag with the flattened
scope-entry edge in the recovered RawCode. -/
noncomputable def finalFlag {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (port : Fin origin.sourceArity) :
    Fin (eliminateForeignLabels P newLeft newRight family
      host).final.code.shape.flag_count :=
  (eliminateForeignLabels P newLeft newRight family
    host).final.code.shape.portFlag origin.finalVertex
      (finalPort P newLeft newRight origin port)

/-- Any gadget vertex introduced during elimination is disjoint from
all base-palette vertices of the original host in the final code. -/
theorem finalVertex_ne_base {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (old : PhysicalBaseVertex P newLeft newRight host) :
    origin.finalVertex ≠
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family host old := by
  induction origin with
  | now hpositive vertex =>
      exact eliminateForeignLabelsInsertedVertex_ne_base
        P newLeft newRight family _ hpositive vertex old
  | later hpositive rest ih =>
      rename_i currentHost
      intro heq
      have hnot : foreignVertexCount P.palette currentHost.code ≠ 0 :=
        Nat.ne_of_gt hpositive
      rw [eliminateForeignLabelsBaseVertex.eq_1] at heq
      simp only [PhysicalInsertedOrigin.finalVertex,
        dite_eq_right hnot] at heq
      have hnext :
          rest.finalVertex =
            eliminateForeignLabelsBaseVertex P newLeft newRight
              family (nextForeignHost P newLeft newRight
                family currentHost hpositive)
                (currentHost.replaceForeignBaseVertex P newLeft newRight
                  family
                  (firstForeignVertex P.palette currentHost.code hpositive)
                  (firstForeignVertex_foreign P.palette currentHost.code
                    hpositive) old) :=
        Fin.cast_injective _ heq
      exact ih _ hnext

/-- The gadget inserted now and every gadget inserted at a later
foreign occurrence occupy distinct final physical vertices. -/
theorem finalVertex_now_ne_later {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)}
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (vertex : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount)
    (rest : PhysicalInsertedOrigin P newLeft newRight family
      (nextForeignHost P newLeft newRight family
        host hpositive)) :
    (PhysicalInsertedOrigin.now hpositive vertex :
      PhysicalInsertedOrigin P newLeft newRight
        family host).finalVertex ≠
      (PhysicalInsertedOrigin.later hpositive rest).finalVertex := by
  intro heq
  let removed := firstForeignVertex P.palette host.code hpositive
  have hforeign : IsForeignLabel P.palette
      (host.code.signatureCode removed) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := nextForeignHost P newLeft newRight
    family host hpositive
  have hnext :
      eliminateForeignLabelsBaseVertex P newLeft newRight
        family next
          (host.replaceForeignInsertedBaseVertex P newLeft
            newRight family removed hforeign vertex) =
        rest.finalVertex := by
    unfold PhysicalInsertedOrigin.finalVertex at heq
    unfold eliminateForeignLabelsInsertedVertex at heq
    exact Fin.cast_injective _ heq
  exact (finalVertex_ne_base P newLeft newRight rest
    (host.replaceForeignInsertedBaseVertex P newLeft newRight
      family removed hforeign vertex)) hnext.symm

/-- The complete occurrence/gadget-vertex path is injectively
represented by its final physical row. This distinguishes repeated
source labels and equal-labelled vertices in different gadget copies. -/
theorem finalVertex_injective {host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight)} :
    Function.Injective
      (finalVertex (P := P) (newLeft := newLeft)
        (newRight := newRight) (family := family)
        (host := host)) := by
  intro first
  induction first with
  | now hpositive vertex =>
      rename_i currentHost
      intro second heq
      cases second with
      | now hpositive' other =>
          have hproof : hpositive = hpositive' :=
            Subsingleton.elim _ _
          cases hproof
          have hvertex :=
            eliminateForeignLabelsInsertedVertex_injective
              P newLeft newRight family currentHost
                hpositive heq
          cases hvertex
          rfl
      | later hpositive' rest =>
          have hproof : hpositive = hpositive' :=
            Subsingleton.elim _ _
          cases hproof
          exact False.elim
            ((finalVertex_now_ne_later P newLeft newRight
              hpositive vertex rest) heq)
  | later hpositive rest ih =>
      rename_i currentHost
      intro second heq
      cases second with
      | now hpositive' vertex =>
          have hproof : hpositive = hpositive' :=
            Subsingleton.elim _ _
          cases hproof
          exact False.elim
            ((finalVertex_now_ne_later P newLeft newRight
              hpositive vertex rest) heq.symm)
      | later hpositive' rest' =>
          have hproof : hpositive = hpositive' :=
            Subsingleton.elim _ _
          cases hproof
          have hrest : rest.finalVertex = rest'.finalVertex :=
            Fin.cast_injective _ heq
          have horigin : rest = rest' := ih hrest
          cases horigin
          rfl

end PhysicalInsertedOrigin

end SymPlGH.Bridge
