module

public import SymPlGH.Problem.Native.NativeColumnBlockWriter
public import SymPlGH.Problem.TwoSorted.TwoSortedFieldedMixedValue

/-!
# Read a substituted marked body in the official two-shore numbering

The single binary label is the cross interaction. Each vertex has
one reserved shore tag, including isolated vertices. Its old marks
are read in their original relative order from the occurrence list.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarCounting.Statement (PlaneGraphInput)
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.PrescribedDomains
open PlanarHom.TypedBipartiteContext (crossPolicy)
open scoped Classical Matrix

variable {l r : ℕ} (P : Presentation l r)

abbrev MarkedBodyReadback.fields := P.leftFields.length + P.rightFields.length
open MarkedBodyReadback

/-- Ordinary marks use the field list of their declared shore. -/
def MarkedBodyPolicy (label : Fin (fields P)) (tag : Fin 2) : Prop :=
  if label.val < P.leftFields.length then tag = 0 else tag = 1

/-- Mixed codes encoding marked bodies. -/
abbrev MarkedBodyCode := {g : MixedCode // EncodedGraph (fun _ : Fin 1 => crossPolicy) (MarkedBodyPolicy P) g}

/-- The bit encoding of `MarkedBodyCode P`. -/
def markedBodyBits : SymPlGH.BitEncoding (MarkedBodyCode P) :=
  SymPlGH.BitEncoding.restrict encoding.toFinEncoding _

namespace MarkedBodyCode

/-- Test the reserved tag, independently of ordinary marks or degree. -/
def rightTagged (markCount : ℕ) (g : MixedCode) : List ℕ :=
  (g.unaries.filter (fun row => row.2 == markCount + 1)).map Prod.fst

/-- The shore of a numeric vertex. -/
def numericSide (markCount : ℕ) (g : MixedCode) (v : ℕ) : Bool :=
  decide (v ∈ rightTagged markCount g)

/-- For a valid code, the numeric side of `v` after adding domains `δ` is `true` exactly when `δ v
    = 1`. -/
theorem numericSide_withDomains {b u : ℕ} (base : MixedCode) (valid : base.Valid b u)
    (δ : Fin base.vertices → Fin 2) (v : Fin base.vertices) :
    numericSide u (withDomains (unaryTypes := u) base δ) v.val = decide (δ v = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [numericSide, decide_eq_true_eq, rightTagged, List.mem_map, List.mem_filter,
    beq_iff_eq, withDomains]
  constructor
  · rintro ⟨⟨a,t⟩, ⟨mem, tag⟩, atVertex⟩
    rcases List.mem_append.mp mem with old | reserved
    · have below := (valid.2 _ old).2
      change t = u+1 at tag
      change t < u at below
      omega
    · obtain ⟨w, packed⟩ := List.mem_ofFn.mp reserved
      have same : w = v := Fin.ext ((congrArg Prod.fst packed).trans atVertex)
      subst w
      apply Fin.ext
      have num := congrArg Prod.snd packed
      change u + (δ v).val = t at num
      change t = u + 1 at tag
      change (δ v).val = 1
      omega
  · intro right
    refine ⟨(v.val, u+1), ⟨List.mem_append_right _ ?_, rfl⟩, rfl⟩
    apply List.mem_ofFn.mpr
    exact ⟨v, by simp [right]⟩

/-- The numeric list of the old labels at one vertex excludes the
reserved tags. No ordinary label is reordered or repeated. -/
def labelsAt (markCount : ℕ) (g : MixedCode) (v : ℕ) : List ℕ :=
  (g.unaries.filter (fun row => row.1 == v && decide (row.2 < markCount))).map Prod.snd

/-- For a valid code, the labels at `v` after adding domains are the labels of the unary rows of
    the base code at `v`. -/
theorem labelsAt_withDomains {b u : ℕ} (base : MixedCode) (valid : base.Valid b u)
    (δ : Fin base.vertices → Fin 2) (v : ℕ) :
    labelsAt u (withDomains (unaryTypes := u) base δ) v =
      (base.unaries.filter (fun row => row.1 == v)).map Prod.snd := by
  unfold labelsAt withDomains
  simp only [List.filter_append]
  have reserved : (domainOccurrences (unaryTypes := u) base δ).filter
      (fun row => row.1 == v && decide (row.2 < u)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro row found
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp found
    have outside : ¬ u + (δ x).val < u := by omega
    simp [outside]
  rw [reserved, List.append_nil]
  congr 1
  apply List.filter_congr
  intro row mem
  simp [(valid.2 row mem).2]

variable {P}

/-- The ordinary plane input of a marked body. -/
def ordinaryInput (input : MarkedBodyCode P) : PlaneGraphInput :=
  PlaneGraphInput.ofPlanarHomPlanarValid input.val.underlying (input.property.planarValid _ _).2

private theorem cross_read (input : MarkedBodyCode P) (e : ℕ × (ℕ × ℕ)) (mem : e ∈ input.val.edges) :
    numericSide (fields P) input.val e.1 ≠ numericSide (fields P) input.val e.2.1 := by
  obtain ⟨base,valid,δ,typed,_,raw⟩ := input.property
  rw [encoding.decode_encode] at raw
  have code : input.val = withDomains (unaryTypes := fields P) base δ := Option.some.inj raw
  rw [code] at mem
  change e ∈ base.edges at mem
  have ev := valid.1 e mem
  have cross : δ ⟨e.1,ev.1⟩ ≠ δ ⟨e.2.1,ev.2.1⟩ := typed.1 e mem
  rw [code]
  have distinguish : ∀ a b : Fin 2, a ≠ b → decide (a = 1) ≠ decide (b = 1) := by decide
  simpa only [← numericSide_withDomains base valid δ] using distinguish _ _ cross

/-- The ordinary input of a marked body code is properly sided. -/
theorem ordinaryInput_proper (input : MarkedBodyCode P) :
    IsProperSide input.ordinaryInput (fun v => numericSide (fields P) input.val v.val) := by
  intro edge
  let g := input.val
  let e : Fin g.edges.length := ⟨edge.val, by
    simpa [ordinaryInput, PlaneGraphInput.ofPlanarHomPlanarValid,
      MixedCode.underlying, PlanarCounting.Statement.GraphCode.ofPlanarHomCode] using edge.isLt⟩
  have read := input.cross_read (g.edges.get e) (List.get_mem _ _)
  have endpoints : input.ordinaryInput.val.edges.get edge = ((g.edges.get e).1,(g.edges.get e).2.1) := by
    change (g.edges.map (fun a => (a.1,a.2.1)))[edge.val]'_ = _
    rw [List.getElem_map]
    rfl
  change numericSide (fields P) g (input.ordinaryInput.val.edges.get edge).1 ≠
    numericSide (fields P) g (input.ordinaryInput.val.edges.get edge).2
  rw [endpoints]
  exact read

/-- The numbered plane input of a marked body. -/
def numbered (input : MarkedBodyCode P) : PlaneInput :=
  numberedPlaneInput input.ordinaryInput (fun v => numericSide (fields P) input.val v.val)
    input.ordinaryInput_proper

/-- Every mark at a vertex of a marked body code is a left field index on a left vertex, and lies
    between the number of left fields and the total number of fields on a right vertex. -/
theorem mark_bound (input : MarkedBodyCode P) (v : ℕ) (bound : v < input.val.vertices) (n : ℕ)
    (mem : n ∈ labelsAt (fields P) input.val v) :
    if numericSide (fields P) input.val v then
      P.leftFields.length ≤ n ∧ n < fields P
    else n < P.leftFields.length := by
  obtain ⟨base,valid,δ,typed,_,raw⟩ := input.property
  rw [encoding.decode_encode] at raw
  have code : input.val = withDomains (unaryTypes := fields P) base δ := Option.some.inj raw
  have bounds : v < base.vertices := by simpa only [code, withDomains] using bound
  let x : Fin base.vertices := ⟨v,bounds⟩
  rw [code, labelsAt_withDomains base valid δ] at mem
  obtain ⟨row, hit, rfl⟩ := List.mem_map.mp mem
  obtain ⟨found, atVertex⟩ := List.mem_filter.mp hit
  have hv := valid.2 row found
  have same : (⟨row.1,hv.1⟩ : Fin base.vertices) = x := Fin.ext (by simpa [x] using atVertex)
  have permit := typed.2 row found
  rw [same] at permit
  rw [code, show v = x.val from rfl, numericSide_withDomains base valid δ x]
  by_cases right : δ x = 1
  · simp only [right, decide_true, ite_true]
    rw [MarkedBodyPolicy, right] at permit
    have nonleft : ¬ row.2 < P.leftFields.length := by
      intro left
      simp [left] at permit
    exact ⟨Nat.le_of_not_gt nonleft, hv.2⟩
  · simp only [decide_eq_false_iff_not.mpr right, Bool.false_eq_true, ite_false]
    by_contra notLeft
    change ¬ row.2 < P.leftFields.length at notLeft
    have bad : δ x = 1 := by
      unfold MarkedBodyPolicy at permit
      simpa [notLeft] using permit
    exact right bad

/-- The old vertex of a numbered vertex. -/
def oldVertex (input : MarkedBodyCode P) :
    (Fin input.numbered.val.leftVertices ⊕ Fin input.numbered.val.rightVertices) ≃ Fin input.val.vertices :=
  shoreNumbering input.ordinaryInput (fun v => numericSide (fields P) input.val v.val)

/-- The fielded input of a marked body. -/
def fieldedInput (input : MarkedBodyCode P) : FieldedInput P where
  graph := input.numbered
  leftMarks i :=
    ((labelsAt (fields P) input.val (input.oldVertex (.inl i)).val).attach).map fun n =>
      ⟨n.val, by
        have bound := input.mark_bound _ (input.oldVertex (.inl i)).isLt n.val n.property
        rw [show numericSide (fields P) input.val (input.oldVertex (.inl i)).val = false from
          shoreNumbering_left input.ordinaryInput _ i] at bound
        exact bound⟩
  rightMarks j :=
    ((labelsAt (fields P) input.val (input.oldVertex (.inr j)).val).attach).map fun n =>
      ⟨n.val - P.leftFields.length, by
        have bound := input.mark_bound _ (input.oldVertex (.inr j)).isLt n.val n.property
        rw [show numericSide (fields P) input.val (input.oldVertex (.inr j)).val = true from
          shoreNumbering_right input.ordinaryInput _ j] at bound
        change P.leftFields.length ≤ n.val ∧ n.val < P.leftFields.length + P.rightFields.length at bound
        omega⟩

/-- The fielded input reads the left marks of the body. -/
theorem fieldedInput_leftMarks_read (input : MarkedBodyCode P) (i : Fin input.numbered.val.leftVertices) :
    ((input.fieldedInput.leftMarks i).map Fin.val) =
      labelsAt (fields P) input.val (input.oldVertex (.inl i)).val := by
  simp [fieldedInput, List.map_map]

/-- The fielded input reads the right marks of the body. -/
theorem fieldedInput_rightMarks_read (input : MarkedBodyCode P) (j : Fin input.numbered.val.rightVertices) :
    ((input.fieldedInput.rightMarks j).map Fin.val) =
      (labelsAt (fields P) input.val (input.oldVertex (.inr j)).val).map (· - P.leftFields.length) := by
  simp [fieldedInput, List.map_map]

end MarkedBodyCode

end SymPlGH.TwoSorted
