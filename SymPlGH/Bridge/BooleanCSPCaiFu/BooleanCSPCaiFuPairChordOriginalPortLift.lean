module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairFlipLeftProduct
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuAdjacentPairChordSites
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuDoubleOneExistingLabel
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualEvenDoubleOneSource
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
/-!
# Typed original right-port lift through one pair chord

The costed numeric row readout preserves each old right row's
ordered port list. Here that byte-level fact supplies the dependent
`Fin` witnesses needed to address the same original f-row ports in
later pair-chord steps.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

/-- An original right-row index is still valid after appending the
one binary pair row. -/
def caiFuPairChordLiftRightRow
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (row : Fin base.right.length) :
    Fin (caiFuDoubleOnePairChordCode base sites binaryLabel).right.length :=
  ⟨row.val, by
    have hlength := caiFuPairChord_rightLength base sites binaryLabel
    omega⟩

/-- The row at the lifted index has exactly the original numeric
table label and port list. -/
theorem caiFuPairChordLiftRightRow_numeric
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (row : Fin base.right.length) :
    ((caiFuDoubleOnePairChordCode base sites binaryLabel).right.get
      (caiFuPairChordLiftRightRow base sites binaryLabel row)).toNumeric =
      (base.right.get row).toNumeric := by
  have h := caiFuPairChord_originalRightNumericRow
    base sites binaryLabel row
  obtain ⟨hbound, hvalue⟩ := List.getElem?_eq_some_iff.mp h
  simpa [caiFuPairChordLiftRightRow,
    List.getElem_map, List.get_eq_getElem] using hvalue

/-- The old row's arity is retained, including zero arity. -/
theorem caiFuPairChordLiftRightRow_ports_length
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (row : Fin base.right.length) :
    ((caiFuDoubleOnePairChordCode base sites binaryLabel).right.get
      (caiFuPairChordLiftRightRow base sites binaryLabel row)).ports.length =
      (base.right.get row).ports.length := by
  have h := congrArg (fun numeric : NumericRow => numeric.2.length)
    (caiFuPairChordLiftRightRow_numeric base sites binaryLabel row)
  simpa [Row.toNumeric] using h

/-- Every original ordered right port has a same-index successor in
the typed enlarged code. -/
def caiFuPairChordLiftRightPort
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    RowPort (caiFuDoubleOnePairChordCode base sites binaryLabel).right :=
  ⟨caiFuPairChordLiftRightRow base sites binaryLabel position.1,
    ⟨position.2.val, by
      rw [caiFuPairChordLiftRightRow_ports_length]
      exact position.2.isLt⟩⟩

/-- Lifting a right port to the pair chord code keeps its row. -/
theorem caiFuPairChordLiftRightPort_row_val
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    (caiFuPairChordLiftRightPort base sites binaryLabel position).1.val =
      position.1.val := rfl

/-- Lifting a right port to the pair chord code keeps its port index. -/
theorem caiFuPairChordLiftRightPort_port_val
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    (caiFuPairChordLiftRightPort base sites binaryLabel position).2.val =
      position.2.val := rfl

/-- The old right-row cyclic successor is retained at the exact
numeric row and port position after one fixed-label pair chord. -/
theorem caiFuPairChordLiftRightPort_rotate_port_val
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    (caiFuPairChordLiftRightPort base sites binaryLabel
      (rotateRowPorts base.right position)).2.val =
    (rotateRowPorts
      (caiFuDoubleOnePairChordCode base sites binaryLabel).right
      (caiFuPairChordLiftRightPort base sites binaryLabel position)).2.val := by
  rcases position with ⟨row, port⟩
  change (finRotate (base.right.get row).ports.length port).val =
    (finRotate
      ((caiFuDoubleOnePairChordCode base sites binaryLabel).right.get
        (caiFuPairChordLiftRightRow base sites binaryLabel row)).ports.length
      ⟨port.val, by
        rw [caiFuPairChordLiftRightRow_ports_length]
        exact port.isLt⟩).val
  simp only [finRotate_apply, Fin.add_def, Fin.val_mk, Fin.val_one']
  exact congrArg (fun n => (port.val + 1 % n) % n)
    (caiFuPairChordLiftRightRow_ports_length base sites binaryLabel row).symm

/-- The old right occurrence names the same physical edge after
insertion, included into the two-edge extension. -/
theorem caiFuPairChordLiftRightPort_edge
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    edgeAt (caiFuDoubleOnePairChordCode base sites binaryLabel).right
      (caiFuPairChordLiftRightPort base sites binaryLabel position) =
      pairChordOldEdge base (edgeAt base.right position) := by
  rcases position with ⟨row, port⟩
  apply Fin.ext
  have hports := congrArg (fun numeric : NumericRow => numeric.2)
    (caiFuPairChordLiftRightRow_numeric base sites binaryLabel row)
  have hindex := congrArg (fun ports : List ℕ => ports[port.val]?) hports
  have hcurrent : port.val <
      ((caiFuDoubleOnePairChordCode base sites binaryLabel).right.get
        (caiFuPairChordLiftRightRow base sites binaryLabel row)).ports.length := by
    rw [caiFuPairChordLiftRightRow_ports_length]
    exact port.isLt
  simp only [Row.toNumeric, List.getElem?_map,
    List.getElem?_eq_getElem hcurrent,
    List.getElem?_eq_getElem port.isLt] at hindex
  simpa [edgeAt, caiFuPairChordLiftRightPort,
    pairChordOldEdge] using hindex

/-- The typed cyclic successor of an old right port commutes with
its lift into the labelled pair-chord code. -/
theorem caiFuPairChordLiftRightPort_rotate
    (base : RawCode) (sites : PairChordSelectedRows base)
    (binaryLabel : ℕ) (position : RowPort base.right) :
    caiFuPairChordLiftRightPort base sites binaryLabel
      (rotateRowPorts base.right position) =
    rotateRowPorts
      (caiFuDoubleOnePairChordCode base sites binaryLabel).right
      (caiFuPairChordLiftRightPort base sites binaryLabel position) := by
  apply Sigma.ext
  · rfl
  · apply (Fin.heq_ext_iff (by rfl)).2
    exact caiFuPairChordLiftRightPort_rotate_port_val
      base sites binaryLabel position

end SymPlGH.Bridge
