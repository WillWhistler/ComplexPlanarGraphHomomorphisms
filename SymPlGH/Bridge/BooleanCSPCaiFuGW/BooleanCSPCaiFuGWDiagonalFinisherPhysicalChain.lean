module

public import SymPlGH.Bridge.BooleanCSPCaiFuGW.BooleanCSPCaiFuGWDiagonalFinisherPhysicalOne

/-!
# Actual planar diagonal-finisher chains

Figure 4.2 of Kowalczyk's thesis is a path alternating one fixed
right binary generator with finitely many named left diagonal
recognizers. First-port attachment gives an ordered planar path.
The matrix law below records its precise port convention: adding a
new diagonal on the left of the path prepends `G * D`.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open scoped Matrix

variable (P : Presentation 2)

/-- A left diagonal recognizer that is a literal named resource of
the fixed palette. -/
structure GuoWilliamsNamedDiagonal (P : Presentation 2) where
  x : P.K
  y : P.K
  member : caiFuBinaryCoreSignature
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsDiagonal x y (p 0) (p 1)) ∈ P.palette.left

/-- A chosen actual planar two-port boundary realizing a named diagonal. -/
noncomputable def GuoWilliamsNamedDiagonal.actual
    (diagonal : GuoWilliamsNamedDiagonal P) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => true) :=
  Classical.choose
    (PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette false
      (caiFuBinaryCoreSignature
        (fun p : Fin 2 → Fin 2 =>
          guoWilliamsDiagonal diagonal.x diagonal.y (p 0) (p 1)))
      diagonal.member rfl)

/-- The actual boundary of a named diagonal has the diagonal values. -/
theorem GuoWilliamsNamedDiagonal.actual_value
    (diagonal : GuoWilliamsNamedDiagonal P)
    (p : Fin 2 → Fin 2) :
    (diagonal.actual P).sourceValue p =
      guoWilliamsDiagonal diagonal.x diagonal.y (p 0) (p 1) := by
  have h := Classical.choose_spec
    (PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette false
      (caiFuBinaryCoreSignature
        (fun q : Fin 2 → Fin 2 =>
          guoWilliamsDiagonal diagonal.x diagonal.y (q 0) (q 1)))
      diagonal.member rfl) p
  simpa [GuoWilliamsNamedDiagonal.actual, caiFuBinaryCoreSignature] using h

/-- A genuine outer-plane two-port path, with an arbitrary existing
right boundary followed by one named left diagonal and a second copy
of the fixed right generator. -/
def guoWilliamsPhysicalPrepend
    (current generator : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (diagonal : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => true)) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => false) :=
  let first := current.attachTwoPortAtFirst diagonal (by decide)
  let second := first.attachTwoPortAtFirst generator (by decide)
  second.relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- The physical prepend has ordered value `G * D * C`, with no
symmetry assumption on the old boundary `C`. -/
theorem guoWilliamsPhysicalPrepend_value
    (current generator : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (diagonal : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => true))
    (C G D : Matrix (Fin 2) (Fin 2) P.K)
    (hC : ∀ p : Fin 2 → Fin 2,
      current.sourceValue p = C (p 0) (p 1))
    (hG : ∀ p : Fin 2 → Fin 2,
      generator.sourceValue p = G (p 0) (p 1))
    (hD : ∀ p : Fin 2 → Fin 2,
      diagonal.sourceValue p = D (p 0) (p 1))
    (hGsym : ∀ i j, G i j = G j i)
    (hDsym : ∀ i j, D i j = D j i)
    (p : Fin 2 → Fin 2) :
    (guoWilliamsPhysicalPrepend P current generator diagonal).sourceValue p =
      (G * D * C) (p 0) (p 1) := by
  unfold guoWilliamsPhysicalPrepend
  rw [PaletteFormalBoundary.sourceValue_relabelColour]
  rw [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [PaletteFormalBoundary.sourceValue_attachTwoPortAtFirst]
  simp only [hC, hG, hD, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.cons_zero, Fin.cons_one, Fin.tail_cons]
  have ht : Fin.tail p 0 = p 1 := by rfl
  rw [ht]
  rw [hGsym 0 (p 0), hGsym 1 (p 0)]
  rw [hDsym 1 0]
  ring

private theorem guoWilliamsDiagonal_symmetric
    (x y : P.K) (i j : Fin 2) :
    guoWilliamsDiagonal x y i j =
      guoWilliamsDiagonal x y j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsDiagonal]

/-- Iterated physical path. The list order is attachment order; a
new diagonal is prepended at each step. -/
noncomputable def guoWilliamsPhysicalChain
    (generator : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (diagonals : List (GuoWilliamsNamedDiagonal P)) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => false) :=
  diagonals.foldl
    (fun current diagonal =>
      guoWilliamsPhysicalPrepend P current generator (diagonal.actual P))
    generator

/-- The exact ordered matrix product of the physical chain. -/
def guoWilliamsMatrixChain
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (diagonals : List (GuoWilliamsNamedDiagonal P)) :
    Matrix (Fin 2) (Fin 2) P.K :=
  diagonals.foldl
    (fun C diagonal =>
      G * guoWilliamsDiagonal diagonal.x diagonal.y * C) G

private theorem guoWilliamsPhysicalChain_foldl_value
    (generator current : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (G C : Matrix (Fin 2) (Fin 2) P.K)
    (hG : ∀ p : Fin 2 → Fin 2,
      generator.sourceValue p = G (p 0) (p 1))
    (hGsym : ∀ i j, G i j = G j i)
    (hC : ∀ p : Fin 2 → Fin 2,
      current.sourceValue p = C (p 0) (p 1))
    (diagonals : List (GuoWilliamsNamedDiagonal P))
    (p : Fin 2 → Fin 2) :
    (diagonals.foldl
      (fun acc diagonal =>
        guoWilliamsPhysicalPrepend P acc generator (diagonal.actual P))
      current).sourceValue p =
    (diagonals.foldl
      (fun acc diagonal =>
        G * guoWilliamsDiagonal diagonal.x diagonal.y * acc)
      C) (p 0) (p 1) := by
  induction diagonals generalizing current C with
  | nil => exact hC p
  | cons diagonal tail ih =>
      simp only [List.foldl_cons]
      apply ih
      intro q
      exact guoWilliamsPhysicalPrepend_value P current generator
        (diagonal.actual P) C G
        (guoWilliamsDiagonal diagonal.x diagonal.y)
        hC hG (diagonal.actual_value P)
        hGsym (guoWilliamsDiagonal_symmetric P diagonal.x diagonal.y) q

/-- The physical chain of a generator and diagonals has the values of the matrix chain. -/
theorem guoWilliamsPhysicalChain_value
    (generator : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (hG : ∀ p : Fin 2 → Fin 2,
      generator.sourceValue p = G (p 0) (p 1))
    (hGsym : ∀ i j, G i j = G j i)
    (diagonals : List (GuoWilliamsNamedDiagonal P))
    (p : Fin 2 → Fin 2) :
    (guoWilliamsPhysicalChain P generator diagonals).sourceValue p =
      (guoWilliamsMatrixChain P G diagonals) (p 0) (p 1) := by
  exact guoWilliamsPhysicalChain_foldl_value P generator generator
    G G hG hGsym hG diagonals p

/-- The generator as an actual planar boundary, when its signature is in the palette. -/
noncomputable def guoWilliamsGeneratorActual
    (a b : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right) :
    PaletteFormalBoundary P.palette (fun _ : Fin 2 => false) :=
  Classical.choose
    (PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette true
      (caiFuBinaryCoreSignature
        (fun p : Fin 2 → Fin 2 =>
          guoWilliamsGenerator a b (p 0) (p 1)))
      hgenerator rfl)

/-- The actual generator boundary has the values of the generator matrix. -/
theorem guoWilliamsGeneratorActual_value
    (a b : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (p : Fin 2 → Fin 2) :
    (guoWilliamsGeneratorActual P a b hgenerator).sourceValue p =
      guoWilliamsGenerator a b (p 0) (p 1) := by
  have h := Classical.choose_spec
    (PaletteFormalBoundary.exists_twoPortPaletteCorolla_of_mem
      P.palette true
      (caiFuBinaryCoreSignature
        (fun q : Fin 2 → Fin 2 =>
          guoWilliamsGenerator a b (q 0) (q 1)))
      hgenerator rfl) p
  simpa [guoWilliamsGeneratorActual, caiFuBinaryCoreSignature] using h

/-- The generator matrix is symmetric. -/
theorem guoWilliamsGenerator_symmetric
    (a b : P.K) (i j : Fin 2) :
    guoWilliamsGenerator a b i j =
      guoWilliamsGenerator a b j i := by
  fin_cases i <;> fin_cases j <;> simp [guoWilliamsGenerator]

/-- The same finite path can start from any already actual right
binary, including one produced by an earlier finisher. -/
theorem guoWilliamsMatrixChain_actualBoundary_of_actual
    (generator : PaletteFormalBoundary P.palette
      (fun _ : Fin 2 => false))
    (G : Matrix (Fin 2) (Fin 2) P.K)
    (hG : ∀ p : Fin 2 → Fin 2,
      generator.sourceValue p = G (p 0) (p 1))
    (hGsym : ∀ i j, G i j = G j i)
    (diagonals : List (GuoWilliamsNamedDiagonal P)) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsMatrixChain P G diagonals (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  let series := guoWilliamsPhysicalChain P generator diagonals
  have hvalue : series.sourceValue =
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsMatrixChain P G diagonals (p 0) (p 1)) := by
    funext p
    exact guoWilliamsPhysicalChain_value P generator G hG hGsym
      diagonals p
  rw [← hvalue]
  exact series.sourceValue_mem

/-- A literal generator and a finite list of literal diagonal
recognizers give the full chain as one actual planar right boundary. -/
theorem guoWilliamsMatrixChain_actualBoundary
    (a b : P.K)
    (hgenerator : caiFuBinaryCoreSignature
      (fun p : Fin 2 → Fin 2 =>
        guoWilliamsGenerator a b (p 0) (p 1)) ∈ P.palette.right)
    (diagonals : List (GuoWilliamsNamedDiagonal P)) :
    (fun p : Fin 2 → Fin 2 =>
      guoWilliamsMatrixChain P (guoWilliamsGenerator a b) diagonals
        (p 0) (p 1)) ∈
      actualBoundaryValues P.palette 2 (fun _ => false) := by
  let generator := guoWilliamsGeneratorActual P a b hgenerator
  exact guoWilliamsMatrixChain_actualBoundary_of_actual P generator
    (guoWilliamsGenerator a b)
    (guoWilliamsGeneratorActual_value P a b hgenerator)
    (guoWilliamsGenerator_symmetric P a b) diagonals

end SymPlGH.Bridge
