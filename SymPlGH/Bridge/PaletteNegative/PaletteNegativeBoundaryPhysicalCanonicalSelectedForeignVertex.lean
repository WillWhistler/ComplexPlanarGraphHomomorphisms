module

public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSelectedForeignConnection
public import SymPlGH.Bridge.PaletteNegative.PaletteNegativeBoundaryPhysicalSubstitutionOrder

/-!
# Physical index of the selected canonical foreign occurrence

The substitution scanner removes the first foreign vertex and appends
base-palette gadget vertices. This module tracks the *indices* of the
remaining foreign vertices, so equal signature labels stay distinct.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Diagram
open SymPlGH.Encoding.FinRemoval

private theorem findIdxNth_eraseIdx_first
    {α : Type*} (p : α → Bool) (values : List α) (n : ℕ)
    (hpositive : 0 < values.countP p) :
    (values.eraseIdx (values.findIdx p)).findIdxNth p n + 1 =
      values.findIdxNth p (n + 1) := by
  induction values with
  | nil => simp at hpositive
  | cons head tail ih =>
      by_cases hhead : p head = true
      · simp [List.findIdx_cons, hhead]
      · have htail : 0 < tail.countP p := by
          simpa [hhead] using hpositive
        simpa [List.findIdx_cons, List.eraseIdx, hhead,
          List.findIdxNth_cons_of_neg] using ih htail

private theorem findIdxNth_append_of_lt_countP
    {α : Type*} (p : α → Bool) (first second : List α)
    (n : ℕ) (hn : n < first.countP p) :
    (first ++ second).findIdxNth p n = first.findIdxNth p n := by
  have hfirst : n < (first.findIdxs p).length := by
    simpa using hn
  have hboth : n < ((first ++ second).findIdxs p).length := by
    simp only [List.findIdxs_append, List.length_append]
    omega
  have hget : ((first ++ second).findIdxs p)[n] =
      (first.findIdxs p)[n] := by
    simpa [List.findIdxs_append] using
      (List.getElem_append_left hfirst)
  rw [List.getElem_findIdxs_eq_findIdxNth,
    List.getElem_findIdxs_eq_findIdxNth] at hget
  simpa [Nat.add_comm] using hget

private theorem idxOf_true_map_eq_findIdx
    {α : Type*} (p : α → Bool) (values : List α) :
    (values.map p).idxOf true = values.findIdx p := by
  induction values with
  | nil => rfl
  | cons head tail ih =>
      by_cases hhead : p head = true
      · simp [List.findIdx_cons, hhead]
      · simpa [List.findIdx_cons, hhead] using ih

private theorem findIdxNth_append_of_countP_zero
    {α : Type*} (p : α → Bool) (first second : List α)
    (n : ℕ) (hzero : first.countP p = 0)
    (hn : n < second.countP p) :
    (first ++ second).findIdxNth p n =
      first.length + second.findIdxNth p n := by
  have hfirst : first.findIdxs p = [] := by
    apply List.eq_nil_of_length_eq_zero
    simpa using hzero
  have hsecond : n < (second.findIdxs p first.length).length := by
    simpa using hn
  have hboth : n < ((first ++ second).findIdxs p).length := by
    simpa [List.findIdxs_append, hfirst] using hsecond
  have hget : ((first ++ second).findIdxs p)[n] =
      (second.findIdxs p first.length)[n] := by
    simp [List.findIdxs_append, hfirst]
  rw [List.getElem_findIdxs_eq_findIdxNth,
    List.getElem_findIdxs_eq_findIdxNth_add] at hget
  simpa [Nat.add_comm] using hget

private theorem filteredFinIndices_get_val_eq_findIdxNth
    {α : Type*} (items : List α) (p : α → Bool)
    (ordinal : Fin ((List.finRange items.length).filter
      (fun index => p (items.get index))).length) :
    (((List.finRange items.length).filter
      (fun index => p (items.get index))).get ordinal).val =
    items.findIdxNth p ordinal.val := by
  let indices := List.finRange items.length
  let pred := fun index : Fin items.length => p (items.get index)
  have hmap : indices.map items.get = items := by
    simp [indices]
  have hfind : indices.findIdxs pred = items.findIdxs p := by
    simpa [List.findIdxs_map, pred, Function.comp_def] using
      congrArg (fun rows : List α => rows.findIdxs p) hmap
  have hselect := List.getElem_filter_eq_getElem_getElem_findIdxs
    (xs := indices) (p := pred) (i := ordinal.val) ordinal.isLt
  have hindices : ordinal.val < (indices.findIdxs pred).length := by
    simp [List.length_findIdxs, List.countP_eq_length_filter,
      indices, pred]
  have hvalue :
      (((List.finRange items.length).filter
        (fun index => p (items.get index))).get ordinal).val =
      (indices.findIdxs pred)[ordinal.val]'hindices := by
    simpa [indices, pred, List.get_eq_getElem] using
      congrArg Fin.val hselect
  have hitems : ordinal.val < (items.findIdxs p).length := by
    rwa [← hfind]
  have hget := congrArg (fun list : List ℕ => list[ordinal.val]?) hfind
  rw [List.getElem?_eq_getElem hindices,
    List.getElem?_eq_getElem hitems] at hget
  have hget' := Option.some.inj hget
  rw [List.getElem_findIdxs_eq_findIdxNth,
    List.getElem_findIdxs_eq_findIdxNth] at hget'
  rw [List.getElem_findIdxs_eq_findIdxNth] at hvalue
  exact hvalue.trans hget'

private theorem findIdxNth_map_of_lt_countP
    {α β : Type*} (items : List α) (f : α → β)
    (p : β → Bool) (n : ℕ)
    (hn : n < items.countP (p ∘ f)) :
    (items.map f).findIdxNth p n =
      items.findIdxNth (p ∘ f) n := by
  have hleft : n < ((items.map f).findIdxs p).length := by
    simpa [List.findIdxs_map] using hn
  have hright : n < (items.findIdxs (p ∘ f)).length := by
    simpa using hn
  have hget := congrArg (fun list : List ℕ => list[n]?)
    (List.findIdxs_map (xs := items) (f := f) (p := p) (s := 0))
  rw [List.getElem?_eq_getElem hleft,
    List.getElem?_eq_getElem hright] at hget
  have hget' := Option.some.inj hget
  simpa only [List.getElem_findIdxs_eq_findIdxNth] using hget'

variable {d : ℕ} (P : Presentation d)
  (newLeft newRight : List (Statement.Signature P.K d))
  (family : FixedPaletteSubstitution P newLeft newRight)

/-- The actual replacement shifts every later marked physical vertex
down by one. Appended gadget vertices carry only base labels, so they
do not enter the marked-index word. -/
theorem nextForeignHost_findIdxNth_add_one
    (host : ClosedPalettePlaneCode
      (P.palette.extend newLeft newRight))
    (hpositive : 0 < foreignVertexCount P.palette host.code)
    (n : ℕ)
    (hn : n < foreignVertexCount P.palette
      (nextForeignHost P newLeft newRight family host hpositive).code) :
    ((paletteLabels
      (nextForeignHost P newLeft newRight family host hpositive).code
      ).findIdxNth (IsForeignLabel P.palette) n) + 1 =
    (paletteLabels host.code).findIdxNth
      (IsForeignLabel P.palette) (n + 1) := by
  let removed := firstForeignVertex P.palette host.code hpositive
  let hforeign := firstForeignVertex_foreign
    P.palette host.code hpositive
  let gadget := (host.replacement P newLeft newRight family
    removed hforeign).gadget
  have hgadget :
      (paletteLabels gadget).countP (IsForeignLabel P.palette) = 0 := by
    rw [List.countP_eq_length_filter]
    have hfilter :
        (paletteLabels gadget).filter
          (fun label => decide (IsForeignLabel P.palette label)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro label hmem
      change label ∈ List.ofFn gadget.signatureCode at hmem
      obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hmem
      obtain ⟨index, hindex, _⟩ :=
        (host.replacement P newLeft newRight family
          removed hforeign).plane.colorConsistent.1 vertex
      have hnot : ¬ IsForeignLabel P.palette
          ((host.replacement P newLeft newRight family
            removed hforeign).gadget.signatureCode vertex) := by
        change ¬ (paletteSide P.palette
          ((host.replacement P newLeft newRight family
            removed hforeign).gadget.signatureCode vertex).1).length ≤
            ((host.replacement P newLeft newRight family
              removed hforeign).gadget.signatureCode vertex).2
        omega
      simp [gadget, hnot]
    simp [hfilter]
  have hlabels :
      paletteLabels
        (nextForeignHost P newLeft newRight family host hpositive).code =
      (paletteLabels host.code).eraseIdx removed.val ++
        paletteLabels gadget := by
    change paletteLabels
      (host.replaceForeign P newLeft newRight family
        removed hforeign).code = _
    exact host.replaceForeign_paletteLabels
      P newLeft newRight family removed hforeign
  have heraseCount :
      ((paletteLabels host.code).eraseIdx removed.val).countP
        (IsForeignLabel P.palette) =
      foreignVertexCount P.palette
        (nextForeignHost P newLeft newRight family host hpositive).code := by
    rw [foreignVertexCount_eq_paletteLabels_countP, hlabels,
      List.countP_append, hgadget]
    omega
  have hnErase : n <
      ((paletteLabels host.code).eraseIdx removed.val).countP
        (IsForeignLabel P.palette) := by
    rw [heraseCount]
    exact hn
  have hremoved : removed.val =
      (paletteLabels host.code).findIdx (IsForeignLabel P.palette) := by
    change (firstForeignVertexProgram P.palette).run host.code = _
    rw [firstForeignVertexProgram_run]
    exact idxOf_true_map_eq_findIdx
      (IsForeignLabel P.palette) (paletteLabels host.code)
  rw [hlabels, findIdxNth_append_of_lt_countP _ _ _ _ hnErase,
    hremoved]
  exact findIdxNth_eraseIdx_first
    (IsForeignLabel P.palette) (paletteLabels host.code) n
    (by simpa [← foreignVertexCount_eq_paletteLabels_countP]
      using hpositive)

namespace PhysicalInsertionStage

/-- A connected physical foreign port is still a foreign vertex at
the original host, even after earlier replacements. -/
theorem selectedGadgetConnection_foreign
    {host : ClosedPalettePlaneCode (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host ordinal)
    (foreign : Fin host.code.shape.vertexCount)
    (foreignPort : Fin (host.code.shape.arity foreign))
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family stage new).sourceArity)
    (hconnection : SelectedGadgetConnection P newLeft newRight family
      stage foreign foreignPort new newPort) :
    IsForeignLabel P.palette (host.code.signatureCode foreign) := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      obtain ⟨interfacePort, hflag, _⟩ := hconnection
      have hports :
          (⟨foreign, foreignPort⟩ :
            Σ vertex : Fin currentHost.code.shape.vertexCount,
              Fin (currentHost.code.shape.arity vertex)) =
          ⟨firstForeignVertex P.palette currentHost.code hpositive,
            interfacePort⟩ :=
        currentHost.code.shape.portFlag_sigma_injective
          currentHost.plane.wellFormed hflag
      have hvertex : foreign =
          firstForeignVertex P.palette currentHost.code hpositive :=
        congrArg Sigma.fst hports
      rw [hvertex]
      exact firstForeignVertex_foreign P.palette currentHost.code hpositive
  | later hpositive rest ih =>
      rename_i currentHost ordinal
      obtain ⟨hne, hrest⟩ := hconnection
      have hnext := ih
        (currentHost.replaceForeignSurvivorVertex
          P newLeft newRight family
          (firstForeignVertex P.palette currentHost.code hpositive)
          (firstForeignVertex_foreign P.palette currentHost.code hpositive)
          ⟨foreign, hne⟩)
        (Fin.cast (currentHost.replaceForeignSurvivorVertex_arity
          P newLeft newRight family
          (firstForeignVertex P.palette currentHost.code hpositive)
          (firstForeignVertex_foreign P.palette currentHost.code hpositive)
          ⟨foreign, hne⟩).symm foreignPort)
        new newPort hrest
      change IsForeignLabel P.palette
        ((currentHost.replaceForeign P newLeft newRight family
          (firstForeignVertex P.palette currentHost.code hpositive)
          (firstForeignVertex_foreign P.palette currentHost.code hpositive)
          ).code.signatureCode _) at hnext
      rw [currentHost.replaceForeignSurvivorVertex_label
        P newLeft newRight family
        (firstForeignVertex P.palette currentHost.code hpositive)
        (firstForeignVertex_foreign P.palette currentHost.code hpositive)
        ⟨foreign, hne⟩] at hnext
      exact hnext

/-- The selected original foreign vertex is the occurrence at the
stage's zero-based ordinal in the ordered physical index roster. -/
theorem selectedGadgetConnection_index
    {host : ClosedPalettePlaneCode (P.palette.extend newLeft newRight)}
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P newLeft newRight family host ordinal)
    (foreign : Fin host.code.shape.vertexCount)
    (foreignPort : Fin (host.code.shape.arity foreign))
    (new : GadgetVertex P newLeft newRight family stage)
    (newPort : Fin (toOrigin P newLeft newRight family stage new).sourceArity)
    (hconnection : SelectedGadgetConnection P newLeft newRight family
      stage foreign foreignPort new newPort) :
    foreign.val = (paletteLabels host.code).findIdxNth
      (IsForeignLabel P.palette) ordinal := by
  induction stage with
  | now hpositive =>
      rename_i currentHost
      obtain ⟨interfacePort, hflag, _⟩ := hconnection
      have hports :
          (⟨foreign, foreignPort⟩ :
            Σ vertex : Fin currentHost.code.shape.vertexCount,
              Fin (currentHost.code.shape.arity vertex)) =
          ⟨firstForeignVertex P.palette currentHost.code hpositive,
            interfacePort⟩ :=
        currentHost.code.shape.portFlag_sigma_injective
          currentHost.plane.wellFormed hflag
      have hvertex : foreign =
          firstForeignVertex P.palette currentHost.code hpositive :=
        congrArg Sigma.fst hports
      rw [hvertex]
      change (firstForeignVertexProgram P.palette).run currentHost.code = _
      rw [firstForeignVertexProgram_run]
      unfold firstForeignLabelIndex
      rw [
        idxOf_true_map_eq_findIdx, List.findIdxNth_zero]
  | later hpositive rest ih =>
      rename_i currentHost nextOrdinal
      let removed := firstForeignVertex P.palette
        currentHost.code hpositive
      let hremovedForeign := firstForeignVertex_foreign
        P.palette currentHost.code hpositive
      obtain ⟨hne, hrest⟩ := hconnection
      let survivor := currentHost.replaceForeignSurvivorVertex
        P newLeft newRight family removed hremovedForeign
        ⟨foreign, hne⟩
      let survivorPort := Fin.cast
        (currentHost.replaceForeignSurvivorVertex_arity
          P newLeft newRight family removed hremovedForeign
          ⟨foreign, hne⟩).symm foreignPort
      have hnextIndex := ih survivor survivorPort new newPort hrest
      have hnextBound : nextOrdinal < foreignVertexCount P.palette
          (nextForeignHost P newLeft newRight family
            currentHost hpositive).code := by
        have hdepth := (toOrigin P newLeft newRight family
          rest new).depth_lt_foreignCount
        rwa [toOrigin_depth P newLeft newRight family rest new] at hdepth
      have hstep := nextForeignHost_findIdxNth_add_one
        P newLeft newRight family currentHost hpositive
        nextOrdinal hnextBound
      have hforeign := selectedGadgetConnection_foreign
        P newLeft newRight family (.later hpositive rest)
        foreign foreignPort new newPort ⟨hne, hrest⟩
      have hlabelAt : decide (IsForeignLabel P.palette
          (paletteLabels currentHost.code)[foreign.val]) = true := by
        simpa [paletteLabels] using hforeign
      have hfirstLe :
          (paletteLabels currentHost.code).findIdx
            (IsForeignLabel P.palette) ≤ foreign.val := by
        have hrepr := List.findIdxNth_countPBefore_of_lt_length_of_pos
          (p := fun label => decide (IsForeignLabel P.palette label))
          (xs := paletteLabels currentHost.code)
          (i := foreign.val) hlabelAt
        rw [← List.findIdxNth_zero, ← hrepr]
        exact List.findIdxNth_mono (Nat.zero_le _)
      have hremovedIndex : removed.val =
          (paletteLabels currentHost.code).findIdx
            (IsForeignLabel P.palette) := by
        change (firstForeignVertexProgram P.palette).run
          currentHost.code = _
        rw [firstForeignVertexProgram_run]
        exact idxOf_true_map_eq_findIdx
          (IsForeignLabel P.palette) (paletteLabels currentHost.code)
      have hneVal : foreign.val ≠ removed.val := by
        intro heq
        exact hne (Fin.ext heq)
      have habove : removed < foreign := by
        apply Fin.lt_def.mpr
        omega
      have hsurvivor : survivor.val + 1 = foreign.val := by
        have h := removeOneEquivOfIndex_above removed foreign habove
        simpa [survivor,
          ClosedPalettePlaneCode.replaceForeignSurvivorVertex,
          ClosedPalettePlaneCode.replaceForeignVertexEquiv_survivor,
          ShapeCode.survivingVertexEquiv] using h
      simp only [hnextIndex] at hsurvivor
      omega

end PhysicalInsertionStage

namespace PhysicalInsertionStage

/-- A selected connection in the canonical source host starts at the
exact original physical right row. The equation is between vertex
indices, so repeated source labels cannot collapse occurrences. -/
theorem selectedGadgetConnection_canonicalForeignVertex
    (input : PlaneInput (P.extend [] newRight))
    (family : FixedPaletteSubstitution P [] newRight)
    {ordinal : ℕ}
    (stage : PhysicalInsertionStage P [] newRight family
      (canonicalExtendedHost P [] newRight input) ordinal)
    (foreign : Fin
      (canonicalExtendedHost P [] newRight input).code.shape.vertexCount)
    (foreignPort : Fin
      ((canonicalExtendedHost P [] newRight input).code.shape.arity foreign))
    (new : GadgetVertex P [] newRight family stage)
    (newPort : Fin
      (toOrigin P [] newRight family stage new).sourceArity)
    (hconnection : SelectedGadgetConnection P [] newRight family
      stage foreign foreignPort new newPort) :
    foreign = Fin.natAdd input.val.left.length
      ((toOrigin P [] newRight family stage new).canonicalSourceRightIndex
        P newRight input family) := by
  let host := canonicalExtendedHost P [] newRight input
  let origin := toOrigin P [] newRight family stage new
  let leftLabels := input.val.left.map (fun row => (false, row.label))
  let rightLabels := input.val.right.map (fun row => (true, row.label))
  let predicate := fun label => decide (IsForeignLabel P.palette label)
  have hdepth := toOrigin_depth P [] newRight family stage new
  have hordinal : ordinal < foreignVertexCount P.palette host.code := by
    have h := origin.depth_lt_foreignCount
    simpa only [origin, hdepth] using h
  have hindex := selectedGadgetConnection_index
    P [] newRight family stage foreign foreignPort new newPort hconnection
  have hleftFilter : leftLabels.filter predicate = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro label hmem
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hmem
    simp [predicate,
      canonicalExtendedHost_left_base P newRight input row hrow]
  have hleftCount : leftLabels.countP predicate = 0 := by
    rw [List.countP_eq_length_filter, hleftFilter]
    rfl
  have hrightCount : rightLabels.countP predicate =
      foreignVertexCount P.palette host.code := by
    rw [foreignVertexCount_eq_paletteLabels_countP,
      canonicalExtendedHost_paletteLabels P [] newRight input,
      List.countP_append, hleftCount]
    simp [rightLabels, predicate]
  have hrightBound : ordinal < rightLabels.countP predicate := by
    rw [hrightCount]
    exact hordinal
  have hroster : (paletteLabels host.code).findIdxNth predicate ordinal =
      input.val.left.length +
        rightLabels.findIdxNth predicate ordinal := by
    rw [canonicalExtendedHost_paletteLabels P [] newRight input]
    simpa only [leftLabels, List.length_map] using
      findIdxNth_append_of_countP_zero predicate
        leftLabels rightLabels ordinal hleftCount hrightBound
  have hmap : rightLabels.findIdxNth predicate ordinal =
      input.val.right.findIdxNth
        (fun row => decide (IsForeignLabel P.palette
          (true, row.label))) ordinal := by
    simpa only [rightLabels, predicate, Function.comp_def] using
      findIdxNth_map_of_lt_countP input.val.right
        (fun row => (true, row.label)) predicate ordinal
        (by simpa only [rightLabels, List.countP_map,
            Function.comp_def] using hrightBound)
  have hordinalIndices : ordinal <
      (canonicalForeignRightIndices P newRight input).length := by
    rw [← canonicalExtendedHost_foreignCount_eq_indices_length
      P newRight input]
    exact hordinal
  have hfiltered :
      ((canonicalForeignRightIndices P newRight input).get
        ⟨ordinal, hordinalIndices⟩).val =
      input.val.right.findIdxNth
        (fun row => decide (IsForeignLabel P.palette
          (true, row.label))) ordinal := by
    exact filteredFinIndices_get_val_eq_findIdxNth
      input.val.right
      (fun row => decide (IsForeignLabel P.palette
        (true, row.label)))
      ⟨ordinal, hordinalIndices⟩
  have hsourceIndex :
      (origin.canonicalSourceRightIndex P newRight input family).val =
      input.val.right.findIdxNth
        (fun row => decide (IsForeignLabel P.palette
          (true, row.label))) ordinal := by
    simpa [origin, PhysicalInsertedOrigin.canonicalSourceRightIndex,
      hdepth] using hfiltered
  apply Fin.ext
  change foreign.val = input.val.left.length +
    (origin.canonicalSourceRightIndex P newRight input family).val
  rw [hindex, hroster, hmap]
  exact congrArg (input.val.left.length + ·) hsourceIndex.symm

end PhysicalInsertionStage

end SymPlGH.Bridge
