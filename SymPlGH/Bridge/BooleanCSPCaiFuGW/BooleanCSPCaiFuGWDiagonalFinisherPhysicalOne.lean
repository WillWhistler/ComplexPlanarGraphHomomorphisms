module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherAlgebra
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBinaryCoreSubstitution
public import SymPlGH.Bridge.PaletteActual.PaletteActualAdjacentTwoPortBoxFirst

/-!
# The first diagonal finisher as an actual planar two-port boundary

The source right binary is joined to a literal left diagonal binary,
then to another copy of the source binary. The two adjacent joins
preserve outer-plane realizability and give exactly `M D M` in the
original ordered port convention. This module requires the diagonal
recognizer as a literal palette resource; its interpolation from a
fixed equality palette is a separate source theorem.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement

variable {F : Type} [Field F]

/-- The series composition of a right and a left two-port boundary. -/
def guoWilliamsFirstPhysicalSeries
    (palette : Palette F 2)
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (left : PaletteFormalBoundary palette (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary palette (fun _ : Fin 2 => false) :=
  let first := right.attachTwoPortAtFirst left (by decide)
  let second := first.attachTwoPortAtFirst right (by decide)
  second.relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The literal two-join diagram has the ordered matrix product `M D M`. -/
theorem guoWilliamsFirstPhysicalSeries_value
    (palette : Palette F 2)
    (right : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (left : PaletteFormalBoundary palette (fun _ : Fin 2 => true))
    (M D : Matrix (Fin 2) (Fin 2) F)
    (hM : ∀ p : Fin 2 → Fin 2,
      right.sourceValue p = M (p 0) (p 1))
    (hD : ∀ p : Fin 2 → Fin 2,
      left.sourceValue p = D (p 0) (p 1))
    (hMsym : ∀ i j, M i j = M j i)
    (hDsym : ∀ i j, D i j = D j i)
    (p : Fin 2 → Fin 2) :
    (guoWilliamsFirstPhysicalSeries palette right left).sourceValue p =
      (M * D * M) (p 0) (p 1) := by
  unfold guoWilliamsFirstPhysicalSeries
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [hM, hD, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
  have ht : Fin.tail p 0 = p 1 := by rfl
  rw [ht]
  rw [hMsym 0 (p 0), hMsym 1 (p 0)]
  rw [hDsym 1 0]
  ring

/-- The first diagonal finisher is an actual planar right binary when
its generator and diagonal recognizer are literal named palette rows. -/
theorem guoWilliamsFinisherOne_actualBoundary
    (P : Presentation 2) (a b x y : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (hdiagonal : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsDiagonal x y (p 0) (p 1)) ∈ P.palette.left) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsFinisherOne a b x y (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  let generator := caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsGenerator a b (p 0) (p 1))
  let diagonal := caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsDiagonal x y (p 0) (p 1))
  obtain ⟨right, hright⟩ :=
    PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette true generator hgenerator rfl
  obtain ⟨left, hleft⟩ :=
    PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette false diagonal hdiagonal rfl
  let series := guoWilliamsFirstPhysicalSeries P.palette right left
  have hvalue : series.sourceValue =
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsFinisherOne a b x y (p 0) (p 1)) := by
    funext p
    have hM : ∀ q : Fin 2 → Fin 2,
        right.sourceValue q =
          guoWilliamsGenerator a b (q 0) (q 1) := by
      intro q
      simpa [generator, caiFuBinaryCoreSignature] using hright q
    have hD : ∀ q : Fin 2 → Fin 2,
        left.sourceValue q =
          guoWilliamsDiagonal x y (q 0) (q 1) := by
      intro q
      simpa [diagonal, caiFuBinaryCoreSignature] using hleft q
    have hMsym : ∀ i j : Fin 2,
        guoWilliamsGenerator a b i j =
          guoWilliamsGenerator a b j i := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [guoWilliamsGenerator]
    have hDsym : ∀ i j : Fin 2,
        guoWilliamsDiagonal x y i j =
          guoWilliamsDiagonal x y j i := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [guoWilliamsDiagonal]
    simpa only [series, guoWilliamsFinisherOne] using
      guoWilliamsFirstPhysicalSeries_value
        P.palette right left
        (guoWilliamsGenerator a b)
        (guoWilliamsDiagonal x y)
        hM hD hMsym hDsym p
  rw [← hvalue]
  exact series.sourceValue_mem

end SymPlGH.Bridge
