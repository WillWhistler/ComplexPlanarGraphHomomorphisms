module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionFinalRows
public import SymPlGH.Diagram.CodeOrientedSubstitutionArity
public import SymPlGH.Encoding.FinRemovalIndexOrder
/-!
# Physical row order through repeated foreign-label substitution

One physical replacement removes a vertex, keeps every survivor in
its old relative order, then appends the gadget vertices in their
original order. These theorems make that numeric order available to
the repeated elimination trace.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Encoding.FinRemoval

/-- The checked one-index deletion equivalence is increasing on the
vertices that survive. -/
theorem removeOneEquivOfIndex_lt
    {size : ℕ} (removed : Fin size)
    (first second : {vertex : Fin size // vertex ≠ removed})
    (horder : first.val < second.val) :
    (removeOneEquivOfIndex removed first).val <
      (removeOneEquivOfIndex removed second).val := by
  rcases lt_or_gt_of_ne first.property with hfirst | hfirst
  · rcases lt_or_gt_of_ne second.property with hsecond | hsecond
    · have hfirstVal :
          (removeOneEquivOfIndex removed first).val = first.val.val := by
        simpa using removeOneEquivOfIndex_below removed first.val hfirst
      have hsecondVal :
          (removeOneEquivOfIndex removed second).val = second.val.val := by
        simpa using removeOneEquivOfIndex_below removed second.val hsecond
      exact hfirstVal ▸ hsecondVal ▸ horder
    · have hfirstVal :
          (removeOneEquivOfIndex removed first).val = first.val.val := by
        simpa using removeOneEquivOfIndex_below removed first.val hfirst
      have hsecondVal :
          (removeOneEquivOfIndex removed second).val + 1 =
            second.val.val := by
        simpa using removeOneEquivOfIndex_above removed second.val hsecond
      omega
  · rcases lt_or_gt_of_ne second.property with hsecond | hsecond
    · have : second.val < first.val := lt_trans hsecond hfirst
      exact False.elim ((not_lt_of_ge horder.le) this)
    · have hfirstVal :
          (removeOneEquivOfIndex removed first).val + 1 =
            first.val.val := by
        simpa using removeOneEquivOfIndex_above removed first.val hfirst
      have hsecondVal :
          (removeOneEquivOfIndex removed second).val + 1 =
            second.val.val := by
        simpa using removeOneEquivOfIndex_above removed second.val hsecond
      omega

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)
  (host : ClosedPalettePlaneCode
    (P.palette.extend newLeft newRight))
  (removed : Fin host.code.shape.vertexCount)
  (hforeign : IsForeignLabel P.palette
    (host.code.signatureCode removed))

/-- Surviving host vertices retain their physical relative order in
the actual source-level replacement. -/
theorem ClosedPalettePlaneCode.replaceForeignBaseVertex_lt
    (first second : PhysicalBaseVertex P newLeft newRight host)
    (horder : first.1 < second.1) :
    (host.replaceForeignBaseVertex P newLeft newRight family
      removed hforeign first).1 <
    (host.replaceForeignBaseVertex P newLeft newRight family
      removed hforeign second).1 := by
  have hfirst : first.1 ≠ removed := by
    intro heq
    exact first.2 (heq ▸ hforeign)
  have hsecond : second.1 ≠ removed := by
    intro heq
    exact second.2 (heq ▸ hforeign)
  have hcompressed := removeOneEquivOfIndex_lt removed
    ⟨first.1, hfirst⟩ ⟨second.1, hsecond⟩ horder
  change
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign
      (Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨first.1, hfirst⟩))) <
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign
      (Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨second.1, hsecond⟩)))
  simp only [ClosedPalettePlaneCode.replaceForeignVertexEquiv_survivor]
  exact hcompressed

/-- At one actual replacement, every surviving base vertex precedes
every newly inserted gadget vertex in the numeric physical row order. -/
theorem ClosedPalettePlaneCode.replaceForeignBase_lt_inserted
    (old : PhysicalBaseVertex P newLeft newRight host)
    (new : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount) :
    (host.replaceForeignBaseVertex P newLeft newRight family
      removed hforeign old).1 <
    (host.replaceForeignInsertedBaseVertex P newLeft newRight family
      removed hforeign new).1 := by
  have hne : old.1 ≠ removed := by
    intro heq
    exact old.2 (heq ▸ hforeign)
  change
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign
      (Sum.inl (host.code.shape.survivingVertexEquiv removed
        ⟨old.1, hne⟩))) <
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign (Sum.inr new))
  rw [host.replaceForeignVertexEquiv_survivor,
    host.replaceForeignVertexEquiv_gadget]
  change (host.code.shape.survivingVertexEquiv removed
      ⟨old.1, hne⟩).val <
    host.code.shape.vertexCount - 1 + new.val
  omega

/-- The gadget's own vertex order is retained when its rows are
appended by one physical replacement. -/
theorem ClosedPalettePlaneCode.replaceForeignInsertedBaseVertex_lt
    (first second : Fin (host.replacement P newLeft newRight family
      removed hforeign).gadget.shape.vertexCount)
    (horder : first < second) :
    (host.replaceForeignInsertedBaseVertex P newLeft newRight family
      removed hforeign first).1 <
    (host.replaceForeignInsertedBaseVertex P newLeft newRight family
      removed hforeign second).1 := by
  change
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign (Sum.inr first)) <
    (host.replaceForeignVertexEquiv P newLeft newRight family
      removed hforeign (Sum.inr second))
  rw [host.replaceForeignVertexEquiv_gadget,
    host.replaceForeignVertexEquiv_gadget]
  change host.code.shape.vertexCount - 1 + first.val <
    host.code.shape.vertexCount - 1 + second.val
  omega

/-- The complete elimination preserves the numeric order of any two
original base vertices. Each recursive step deletes a foreign row,
keeps surviving rows in order, and appends its gadget after them. -/
theorem eliminateForeignLabelsBaseVertex_lt
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (first second : PhysicalBaseVertex P newLeft newRight host)
    (horder : first.1 < second.1) :
    eliminateForeignLabelsBaseVertex P newLeft newRight family
        host first <
      eliminateForeignLabelsBaseVertex P newLeft newRight family
        host second := by
  classical
  by_cases hzero : foreignVertexCount P.palette host.code = 0
  · rw [eliminateForeignLabelsBaseVertex.eq_1,
      eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_left hzero]
    exact horder
  · have hpositive : 0 < foreignVertexCount P.palette host.code :=
      Nat.pos_of_ne_zero hzero
    let chosen := firstForeignVertex P.palette host.code hpositive
    have hchosen : IsForeignLabel P.palette
        (host.code.signatureCode chosen) :=
      firstForeignVertex_foreign P.palette host.code hpositive
    let next := host.replaceForeign P newLeft newRight family
      chosen hchosen
    let firstNext := host.replaceForeignBaseVertex P newLeft
      newRight family chosen hchosen first
    let secondNext := host.replaceForeignBaseVertex P newLeft
      newRight family chosen hchosen second
    have hstep := host.replaceForeignBaseVertex_lt P newLeft
      newRight family chosen hchosen first second horder
    have ih := eliminateForeignLabelsBaseVertex_lt
      next firstNext secondNext hstep
    rw [eliminateForeignLabelsBaseVertex.eq_1,
      eliminateForeignLabelsBaseVertex.eq_1]
    simp only [dite_eq_right hzero]
    exact ih
termination_by foreignVertexCount P.palette host.code
decreasing_by
  exact host.replaceForeign_count_lt P newLeft newRight
    family chosen hchosen

/-- Every original base vertex stays before every gadget vertex
inserted at any later foreign occurrence. This also applies when a
surviving base vertex has zero ports. -/
theorem PhysicalInsertedOrigin.baseFinal_lt_origin
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (origin : PhysicalInsertedOrigin P newLeft newRight family host)
    (old : PhysicalBaseVertex P newLeft newRight host) :
    eliminateForeignLabelsBaseVertex P newLeft newRight family
        host old < origin.finalVertex := by
  induction origin with
  | now hpositive vertex =>
      rename_i currentHost
      let chosen := firstForeignVertex P.palette currentHost.code hpositive
      have hchosen : IsForeignLabel P.palette
          (currentHost.code.signatureCode chosen) :=
        firstForeignVertex_foreign P.palette currentHost.code hpositive
      let next := currentHost.replaceForeign P newLeft newRight
        family chosen hchosen
      let oldNext := currentHost.replaceForeignBaseVertex P newLeft
        newRight family chosen hchosen old
      let newNext := currentHost.replaceForeignInsertedBaseVertex P
        newLeft newRight family chosen hchosen vertex
      have hstep := currentHost.replaceForeignBase_lt_inserted
        P newLeft newRight family chosen hchosen old vertex
      have hfinal := eliminateForeignLabelsBaseVertex_lt
        P newLeft newRight family next oldNext newNext hstep
      have hnonzero : foreignVertexCount P.palette currentHost.code ≠ 0 :=
        Nat.ne_of_gt hpositive
      have hcount := congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount)
        (eliminateForeignLabels_finalCode_step P newLeft newRight
          family currentHost hpositive)
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_right hnonzero]
      change Fin.cast hcount.symm (eliminateForeignLabelsBaseVertex
        P newLeft newRight family next oldNext) <
        Fin.cast hcount.symm (eliminateForeignLabelsBaseVertex
          P newLeft newRight family next newNext)
      exact hfinal
  | later hpositive rest ih =>
      rename_i currentHost
      let chosen := firstForeignVertex P.palette currentHost.code hpositive
      have hchosen : IsForeignLabel P.palette
          (currentHost.code.signatureCode chosen) :=
        firstForeignVertex_foreign P.palette currentHost.code hpositive
      let next := currentHost.replaceForeign P newLeft newRight
        family chosen hchosen
      let oldNext := currentHost.replaceForeignBaseVertex P newLeft
        newRight family chosen hchosen old
      have hfinal := ih oldNext
      have hnonzero : foreignVertexCount P.palette currentHost.code ≠ 0 :=
        Nat.ne_of_gt hpositive
      have hcount := congrArg
        (fun code : LabelledCode (fun _ => Bool × ℕ) =>
          code.shape.vertexCount)
        (eliminateForeignLabels_finalCode_step P newLeft newRight
          family currentHost hpositive)
      rw [eliminateForeignLabelsBaseVertex.eq_1]
      simp only [dite_eq_right hnonzero]
      change Fin.cast hcount.symm (eliminateForeignLabelsBaseVertex
        P newLeft newRight family next oldNext) <
        Fin.cast hcount.symm rest.finalVertex
      exact hfinal

/-- A gadget vertex inserted at the next selected occurrence stays
before every gadget vertex inserted at a later occurrence, in the
final physical numeric order. -/
theorem PhysicalInsertedOrigin.now_lt_later
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (vertex : Fin (host.replacement P newLeft newRight family
      (firstForeignVertex P.palette host.code hpositive)
      (firstForeignVertex_foreign P.palette host.code hpositive)
      ).gadget.shape.vertexCount)
    (rest : PhysicalInsertedOrigin P newLeft newRight family
      (nextForeignHost P newLeft newRight family host hpositive)) :
    (PhysicalInsertedOrigin.now hpositive vertex :
      PhysicalInsertedOrigin P newLeft newRight family host).finalVertex <
      (PhysicalInsertedOrigin.later hpositive rest).finalVertex := by
  let chosen := firstForeignVertex P.palette host.code hpositive
  have hchosen : IsForeignLabel P.palette
      (host.code.signatureCode chosen) :=
    firstForeignVertex_foreign P.palette host.code hpositive
  let next := nextForeignHost P newLeft newRight
    family host hpositive
  let inserted := host.replaceForeignInsertedBaseVertex P
    newLeft newRight family chosen hchosen vertex
  have horder := PhysicalInsertedOrigin.baseFinal_lt_origin
    P newLeft newRight family rest inserted
  have hcount := congrArg
    (fun code : LabelledCode (fun _ => Bool × ℕ) =>
      code.shape.vertexCount)
    (eliminateForeignLabels_finalCode_step P newLeft newRight
      family host hpositive)
  change Fin.cast hcount.symm
      (eliminateForeignLabelsBaseVertex P newLeft newRight
        family next inserted) <
    Fin.cast hcount.symm rest.finalVertex
  exact horder

/-- Original numeric vertex index within the gadget copy selected at
this origin's foreign occurrence. -/
noncomputable def PhysicalInsertedOrigin.localVertexIndex
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)} :
    PhysicalInsertedOrigin P newLeft newRight family host → ℕ
  | .now _ vertex => vertex.val
  | .later _ rest => rest.localVertexIndex

/-- Within one source occurrence, the final physical network retains
the gadget's original vertex order. -/
theorem PhysicalInsertedOrigin.finalVertex_lt_of_same_depth_local_lt
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (first second : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (hdepth : first.depth = second.depth)
    (hlocal : first.localVertexIndex < second.localVertexIndex) :
    first.finalVertex < second.finalVertex := by
  induction first with
  | now hpositive first_vertex =>
      rename_i currentHost
      cases second with
      | now hpositive' second_vertex =>
          have hproof : hpositive = hpositive' := Subsingleton.elim _ _
          cases hproof
          let chosen := firstForeignVertex P.palette
            currentHost.code hpositive
          have hchosen : IsForeignLabel P.palette
              (currentHost.code.signatureCode chosen) :=
            firstForeignVertex_foreign P.palette currentHost.code hpositive
          let next := nextForeignHost P newLeft newRight
            family currentHost hpositive
          let firstNext :=
            currentHost.replaceForeignInsertedBaseVertex P newLeft
              newRight family chosen hchosen first_vertex
          let secondNext :=
            currentHost.replaceForeignInsertedBaseVertex P newLeft
              newRight family chosen hchosen second_vertex
          have hstep :=
            currentHost.replaceForeignInsertedBaseVertex_lt
              P newLeft newRight family chosen hchosen
              first_vertex second_vertex (by
                simpa [PhysicalInsertedOrigin.localVertexIndex] using hlocal)
          have hfinal := eliminateForeignLabelsBaseVertex_lt
            P newLeft newRight family next firstNext secondNext hstep
          have hcount := congrArg
            (fun code : LabelledCode (fun _ => Bool × ℕ) =>
              code.shape.vertexCount)
            (eliminateForeignLabels_finalCode_step P newLeft newRight
              family currentHost hpositive)
          change Fin.cast hcount.symm
              (eliminateForeignLabelsBaseVertex P newLeft newRight
                family next firstNext) <
            Fin.cast hcount.symm
              (eliminateForeignLabelsBaseVertex P newLeft newRight
                family next secondNext)
          exact hfinal
      | later _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
  | later hpositive rest ih =>
      rename_i currentHost
      cases second with
      | now _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
      | later _ other =>
          have hdepth' : rest.depth = other.depth := by
            simpa [PhysicalInsertedOrigin.depth] using hdepth
          have hlocal' : rest.localVertexIndex < other.localVertexIndex := by
            simpa [PhysicalInsertedOrigin.localVertexIndex] using hlocal
          have horder := ih other hdepth' hlocal'
          have hcount := congrArg
            (fun code : LabelledCode (fun _ => Bool × ℕ) =>
              code.shape.vertexCount)
            (eliminateForeignLabels_finalCode_step P newLeft newRight
              family currentHost hpositive)
          change Fin.cast hcount.symm rest.finalVertex <
            Fin.cast hcount.symm other.finalVertex
          exact horder

/-- The final physical vertex order respects the actual foreign
occurrence ordinal, independently of gadget labels and port counts. -/
theorem PhysicalInsertedOrigin.finalVertex_lt_of_depth_lt
    {host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight)}
    (first second : PhysicalInsertedOrigin P newLeft newRight
      family host)
    (hdepth : first.depth < second.depth) :
    first.finalVertex < second.finalVertex := by
  induction first with
  | now hpositive vertex =>
      cases second with
      | now _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
      | later _ rest =>
          exact PhysicalInsertedOrigin.now_lt_later
            P newLeft newRight family hpositive vertex rest
  | later hpositive rest ih =>
      rename_i currentHost
      cases second with
      | now _ _ =>
          simp [PhysicalInsertedOrigin.depth] at hdepth
      | later _ other =>
          have hrest : rest.depth < other.depth := by
            simpa [PhysicalInsertedOrigin.depth] using hdepth
          have horder := ih other hrest
          have hcount := congrArg
            (fun code : LabelledCode (fun _ => Bool × ℕ) =>
              code.shape.vertexCount)
            (eliminateForeignLabels_finalCode_step P newLeft newRight
              family currentHost hpositive)
          change Fin.cast hcount.symm rest.finalVertex <
            Fin.cast hcount.symm other.finalVertex
          exact horder

end SymPlGH.Bridge
