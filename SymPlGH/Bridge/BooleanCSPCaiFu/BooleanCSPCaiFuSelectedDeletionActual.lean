module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuSelectedDeletionOrder
public import SymPlGH.Bridge.Palette.PaletteUnaryTail
public import SymPlGH.Bridge.PaletteActual.PaletteActualCorollaAtArity

/-!
# Actual planar selected-port deletion for the incompatible branch

One opposite-shore unary probe closes a chosen tail port of the
original right signature. The resulting actual planar boundary has
the exact reduced curried table in its surviving cyclic order, with
the unary's projective scalar retained.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Classical BigOperators

/-- A scaled actual unary closes any selected physical tail port
and realizes the exact curried Cai–Fu deletion table on the
remaining cyclically ordered boundary. -/
theorem caiFuSelectedDeletion_scaledActual
    (P : Presentation 2)
    (n : ℕ)
    (original : Fin 2 → (Fin n → Fin 2) → P.K)
    (removed : Fin n) (weight scalar : P.K)
    (probe : Fin 2 → P.K)
    (hsource :
      (fun bits : Fin (n + 1) → Fin 2 =>
        original (bits 0) (fun tail => bits tail.succ)) ∈
      actualBoundaryValues P.palette (n + 1)
        (fun _ => false))
    (hprobe : unaryBoundaryValue probe ∈
      actualBoundaryValues P.palette 1 ![true])
    (htable : ∀ state : Fin 2,
      probe state =
        scalar * (if state = 0 then 1 else weight)) :
    (fun boundary : Fin n → Fin 2 =>
      scalar * caiFuDeletePortUnary
        (original
          (boundary
            ((caiFuSelectedReducedOrder n removed).symm none)))
        removed weight
        (fun port =>
          boundary ((caiFuSelectedReducedOrder n removed).symm
            (some port)))) ∈
      actualBoundaryValues P.palette n
        (fun _ => false) := by
  let source : (Fin (n + 1) → Fin 2) → P.K :=
    fun bits => original (bits 0)
      (fun tail => bits tail.succ)
  have hprobe' : unaryBoundaryValue probe ∈
      actualBoundaryValues P.palette 1
        ![!(fun _ : Fin (n + 1) => false)
          removed.succ] := by
    simpa using hprobe
  have hactual := actualBoundaryValues_selectedUnaryContraction
    P.palette n (fun _ => false) removed.succ
    source probe hsource hprobe'
  have hvalue : selectedUnaryContraction n removed.succ
      source probe =
      (fun boundary : Fin n → Fin 2 =>
        scalar * caiFuDeletePortUnary
          (original
            (boundary
              ((caiFuSelectedReducedOrder n removed).symm none)))
          removed weight
          (fun port =>
            boundary ((caiFuSelectedReducedOrder n removed).symm
              (some port)))) := by
    funext boundary
    have hscale : selectedUnaryContraction n removed.succ
        source probe boundary =
        scalar * selectedUnaryContraction n removed.succ
          source (fun state =>
            if state = 0 then 1 else weight) boundary := by
      unfold selectedUnaryContraction
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro state _
      rw [htable]
      ring
    calc
      _ = scalar * selectedUnaryContraction n removed.succ
            source (fun state =>
              if state = 0 then 1 else weight)
            boundary := hscale
      _ = _ := by
        rw [caiFuSelectedDeletionContraction_value]
  have hword : selectedUnaryWord n removed.succ
      (fun _ => false) = (fun _ : Fin n => false) := by
    funext port
    rfl
  rw [hvalue, hword] at hactual
  exact hactual

end SymPlGH.Bridge
