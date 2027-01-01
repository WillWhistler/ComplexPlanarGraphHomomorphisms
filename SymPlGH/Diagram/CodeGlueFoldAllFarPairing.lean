module

public import SymPlGH.Diagram.CodeGlueFoldBoundaryFlagEmbedding

/-!
# Far-end pairing at every interface port

The pair glue removes interface positions from the end. A selected
pair's far ends become one edge, and the remaining boundary flags
retain their origins. Induction propagates this pairing statement to
any named interface port. The final flags are required to have the
stated exact initial origins; a physical vertex-port origin theorem
provides these in actual gadget insertion.
-/

@[expose] public section

namespace SymPlGH.Diagram.ShapeCode.InterfaceCode

open SymPlGH.Diagram.ShapeCode

/-- The boundary flag of the left interface position of a port. -/
def leftInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer n)
    (port : Fin n) : Fin input.code.flag_count :=
  input.code.boundaryFlag
    (Fin.cast input.boundaryCount_eq.symm
      (leftInterfaceIndex (outerBoundaryCount := outer) port))

/-- The boundary flag of the right interface position of a port. -/
def rightInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer n)
    (port : Fin n) : Fin input.code.flag_count :=
  input.code.boundaryFlag
    (Fin.cast input.boundaryCount_eq.symm
      (rightInterfaceIndex (outerBoundaryCount := outer) port))

/-- The last left interface flag is the boundary flag at the last left index. -/
@[simp] theorem leftInterfaceFlag_last
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1)) :
    input.leftInterfaceFlag (Fin.last n) =
      input.code.boundaryFlag input.leftLastIndex := rfl

/-- The last right interface flag is the boundary flag at the last right index. -/
@[simp] theorem rightInterfaceFlag_last
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1)) :
    input.rightInterfaceFlag (Fin.last n) =
      input.code.boundaryFlag input.rightLastIndex := rfl

/-- The step flag embedding sends a left interface flag of the step to the left interface flag at
    the same port. -/
theorem stepFlagEmbedding_leftInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding (input.step.leftInterfaceFlag port) =
      input.leftInterfaceFlag port.castSucc := by
  exact input.stepFlagEmbedding_leftBoundaryFlag port

/-- The step flag embedding sends a right interface flag of the step to the right interface flag at
    the same port. -/
theorem stepFlagEmbedding_rightInterfaceFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding (input.step.rightInterfaceFlag port) =
      input.rightInterfaceFlag port.castSucc := by
  exact input.stepFlagEmbedding_rightBoundaryFlag port

/-- At every interface position, the final flags originating at the
two old boundary far ends form one paired output edge. The origin
premises are fulfilled by surviving physical vertex ports; they rule
out a free boundary strand or a deleted far endpoint. -/
theorem close_pairing_interfaceFar
    {outer : ℕ}
    (arity : ℕ)
    (input : InterfaceCode outer arity)
    (port : Fin arity)
    (firstFinal secondFinal : Fin
      (input.close arity).code.flag_count)
    (hfirstOrigin :
      input.closeFlagEmbedding arity firstFinal =
        input.code.pairing (input.leftInterfaceFlag port))
    (hsecondOrigin :
      input.closeFlagEmbedding arity secondFinal =
        input.code.pairing (input.rightInterfaceFlag port)) :
    (input.close arity).code.pairing firstFinal = secondFinal := by
  induction arity with
  | zero => exact port.elim0
  | succ n ih =>
      by_cases hlast : port = Fin.last n
      · subst port
        exact close_pairing_boundaryFar_lastStep input
          firstFinal secondFinal hfirstOrigin hsecondOrigin
      · have hlt : port.val < n := by
          have hne : port.val ≠ n := by
            intro heq
            apply hlast
            apply Fin.ext
            exact heq
          omega
        let oldPort : Fin n := ⟨port.val, hlt⟩
        have hport : oldPort.castSucc = port := Fin.ext rfl
        rw [← hport] at hfirstOrigin hsecondOrigin
        apply ih input.step oldPort firstFinal secondFinal
        · have hpair :
              input.step.code.pairing
                  (input.step.leftInterfaceFlag oldPort) =
                input.step.closeFlagEmbedding n firstFinal := by
            apply step_pairing_of_survivingMate input
            rw [stepFlagEmbedding_leftInterfaceFlag]
            exact hfirstOrigin.symm
          exact hpair.symm
        · have hpair :
              input.step.code.pairing
                  (input.step.rightInterfaceFlag oldPort) =
                input.step.closeFlagEmbedding n secondFinal := by
            apply step_pairing_of_survivingMate input
            rw [stepFlagEmbedding_rightInterfaceFlag]
            exact hsecondOrigin.symm
          exact hpair.symm

end SymPlGH.Diagram.ShapeCode.InterfaceCode
