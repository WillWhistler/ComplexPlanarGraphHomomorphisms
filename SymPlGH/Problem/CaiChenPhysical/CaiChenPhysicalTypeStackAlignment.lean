module

public import SymPlGH.Problem.CaiChenPhysical.CaiChenPhysicalTypeStackPopReturn

/-!
# Alignment invariant for physical Cai–Chen type-search frames

The physical stack stores returned child type rows and remaining next
values, while the currently running child is the frame immediately
above its parent. This invariant relates those three parts to the
deterministic next-value row of the supplied pinned-frame scanner.
It makes the value-to-row association explicit without adding a
redundant copy of each domain value to the physical frame.
-/

@[expose] public section

namespace SymPlGH.Problem.CaiChen

open SymPlGH

/-- The active child is absent, or its prefix extends this parent's
prefix by exactly one domain value. The corresponding value row has
length zero or one. -/
def IsActivePhysicalChild
    {d : ℕ} (pre : List (Fin d))
    (active : Option (List (Fin d)))
    (values : List (Fin d)) : Prop :=
  (active = none ∧ values = []) ∨
    ∃ value : Fin d,
      active = some (pre ++ [value]) ∧
        values = [value]

/-- A returned physical row represents the exact child type for its
associated domain value. -/
def PhysicalChildRowsAligned
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d))) : Prop :=
  List.Forall₂
    (fun value row =>
      row.toFinset =
        prefixType support label
          (pre ++ [value]))
    values rows

/-- An unentered frame has no child work. An entered frame splits the
scanner's next-value row into returned values, an optional in-flight
child, and pending values, with exact type rows for the returned part. -/
def IsAlignedPhysicalTypeFrame
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (active : Option (List (Fin d)))
    (frame : PhysicalTypeStackFrame d) : Prop :=
  if frame.1 then
    ∃ processed activeValues : List (Fin d),
      processed.length = frame.2.2.2.length ∧
      IsActivePhysicalChild frame.2.1
        active activeValues ∧
      nextValues frame.2.1 =
        processed ++ activeValues ++
          frame.2.2.1 ∧
      PhysicalChildRowsAligned support label
        frame.2.1 processed
          frame.2.2.2
  else
    active = none ∧
      frame.2.2.1 = [] ∧
      frame.2.2.2 = []

/-- Each frame is aligned with the next frame above it. The first
argument is the active child prefix supplied by that upper frame. -/
def IsAlignedPhysicalTypeStackFrom
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d)) :
    Option (List (Fin d)) →
      List (PhysicalTypeStackFrame d) → Prop
  | _, [] => True
  | active, frame :: rest =>
      IsAlignedPhysicalTypeFrame
        support label nextValues active frame ∧
      IsAlignedPhysicalTypeStackFrom
        support label nextValues
          (some frame.2.1) rest

/-- A top-first physical stack starts without an active child above
its current top frame. -/
def IsAlignedPhysicalTypeStack
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (stack : List (PhysicalTypeStackFrame d)) : Prop :=
  IsAlignedPhysicalTypeStackFrom
    support label nextValues none stack

/-- No active child forces its value segment to be empty. -/
theorem activePhysicalChild_none_values
    {d : ℕ} (pre values : List (Fin d))
    (hactive : IsActivePhysicalChild
      pre none values) :
    values = [] := by
  rcases hactive with ⟨_, hvalues⟩ |
    ⟨value, hfalse, _⟩
  · exact hvalues
  · cases hfalse

/-- A present active child supplies exactly its last prefix value. -/
theorem activePhysicalChild_some_value
    {d : ℕ}
    (pre childPre values : List (Fin d))
    (hactive : IsActivePhysicalChild
      pre (some childPre) values) :
    ∃ value : Fin d,
      childPre = pre ++ [value] ∧
        values = [value] := by
  rcases hactive with ⟨hfalse, _⟩ |
    ⟨value, hchild, hvalues⟩
  · cases hfalse
  · exact ⟨value,
      Option.some.inj hchild, hvalues⟩

/-- An entered top frame with no pending values has returned one
exact child type row for every scanner next value. -/
theorem alignedPhysicalTypeFrame_final_children
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (haligned : IsAlignedPhysicalTypeFrame
      support label nextValues none frame) :
    PhysicalChildRowsAligned support label
      frame.2.1
        (nextValues frame.2.1)
          frame.2.2.2 := by
  simp only [IsAlignedPhysicalTypeFrame,
    hentered, ↓reduceIte]
      at haligned
  obtain ⟨processed, activeValues, _,
    hactive, hnext, hrows⟩ := haligned
  have hempty :=
    activePhysicalChild_none_values
      frame.2.1 activeValues hactive
  have hnext' :
      nextValues frame.2.1 = processed := by
    simpa [hempty, hpending] using
      hnext
  rw [hnext']
  exact hrows

/-- The aligned returned rows include a witness for every listed
processed next value. -/
theorem physicalChildRowsAligned_mem
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (pre : List (Fin d))
    (values : List (Fin d))
    (rows : List (List (Fin d)))
    (haligned : PhysicalChildRowsAligned
      support label pre values rows)
    (value : Fin d)
    (hvalue : value ∈ values) :
    ∃ row ∈ rows,
      row.toFinset =
        prefixType support label
          (pre ++ [value]) := by
  induction haligned with
  | nil => cases hvalue
  | @cons firstValue firstRow
      laterValues laterRows hfirst _ ih =>
      rcases List.mem_cons.mp hvalue with
        heq | htail
      · subst value
        exact ⟨firstRow,
          by simp, hfirst⟩
      · obtain ⟨row, hrow,
          hrowExact⟩ := ih htail
        exact ⟨row, by simp [hrow],
          hrowExact⟩

/-- At finalization, if every returned child row is already present
in the cache and the scanner lists every nonempty child prefix, then
all immediate child types of this parent are cached. This is exactly
the `hchildren` premise of the checked cache-closure insertion theorem. -/
theorem alignedPhysicalTypeFrame_final_children_cached
    {d n : ℕ}
    (support : (Fin n → Fin d) → Prop)
    (label : (Fin n → Fin d) → Fin d)
    (nextValues : List (Fin d) → List (Fin d))
    (frame : PhysicalTypeStackFrame d)
    (hentered : frame.1 = true)
    (hpending : frame.2.2.1 = [])
    (haligned : IsAlignedPhysicalTypeFrame
      support label nextValues none frame)
    (known : Finset (Finset (Fin d)))
    (hcached : ∀ row ∈ frame.2.2.2,
      row.toFinset ∈ known)
    (hscanner : ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      value ∈ nextValues frame.2.1) :
    ∀ value : Fin d,
      (prefixType support label
        (frame.2.1 ++ [value])).Nonempty →
      prefixType support label
        (frame.2.1 ++ [value]) ∈ known := by
  intro value hnonempty
  have hrows :=
    alignedPhysicalTypeFrame_final_children
      support label nextValues frame
        hentered hpending haligned
  obtain ⟨row, hrow,
      hrowExact⟩ :=
    physicalChildRowsAligned_mem
      support label frame.2.1
      (nextValues frame.2.1)
      frame.2.2.2 hrows value
        (hscanner value hnonempty)
  rw [← hrowExact]
  exact hcached row hrow

end SymPlGH.Problem.CaiChen
