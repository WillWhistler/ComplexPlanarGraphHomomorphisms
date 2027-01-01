module

public import SymPlGH.Bridge.BooleanCSPCaiFuTheorem55.BooleanCSPCaiFuTheorem55PairedPower

/-!
# Rotate the diagonal four-port form into Lemma 2.38's paired form

The paper rotates the second normal form by one boundary port. This
turns its four diagonal matrix entries into an active paired-bit
two-state transfer block, with exact cyclic order and no reflection.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu

noncomputable section

variable {K : Type} [Field K] {palette : Palette K 2}

/-- The clockwise one-port numeric rotation. -/
def caiFuFourRotateOneTable
    (table : (Fin 4 → Fin 2) → K)
    (bits : Fin 4 → Fin 2) : K :=
  table ![bits 1,bits 2,bits 3,bits 0]

/-- The same one-port rotation as a literal all-right planar
boundary, retaining the external port order. -/
def caiFuFourRotateOne
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false)) :
    PaletteFormalBoundary palette (fun _ : Fin 4 => false) :=
  (source.rotateN 1).relabelColour (by
    funext i
    fin_cases i <;> rfl)

/-- Rotating a four-port boundary by one click permutes its arguments cyclically by one. -/
@[simp] theorem caiFuFourRotateOne_value
    (source : PaletteFormalBoundary palette (fun _ : Fin 4 => false))
    (bits : Fin 4 → Fin 2) :
    (caiFuFourRotateOne source).sourceValue bits =
      caiFuFourRotateOneTable source.sourceValue bits := by
  rw [caiFuFourRotateOne,
    PaletteFormalBoundary.sourceValue_relabelColour,
    PaletteFormalBoundary.sourceValue_rotateN]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A diagonal inner and outer block with even parity becomes the
exact paired-only support of Lemma 2.38 after one clockwise turn. -/
theorem caiFuFourRotateOne_pairedOnly
    (table : (Fin 4 → Fin 2) → K)
    (heven : ∀ bits, booleanHammingWeight bits % 2 = 1 →
      table bits = 0)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hInner : CaiFuFourInnerDiagonal table) :
    CaiFuFourPairedOnly (caiFuFourRotateOneTable table) := by
  have h0001 := heven ![0,0,0,1] (by decide)
  have h0010 := heven ![0,0,1,0] (by decide)
  have h0100 := heven ![0,1,0,0] (by decide)
  have h1000 := heven ![1,0,0,0] (by decide)
  have h0111 := heven ![0,1,1,1] (by decide)
  have h1011 := heven ![1,0,1,1] (by decide)
  have h1101 := heven ![1,1,0,1] (by decide)
  have h1110 := heven ![1,1,1,0] (by decide)
  rcases hInner with ⟨hβ, hγ⟩
  have hfour (a b c d : Fin 2) (hbad : a ≠ b ∨ c ≠ d) :
      table ![b,c,d,a] = 0 := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp_all
  intro bits hbad
  exact hfour (bits 0) (bits 1) (bits 2) (bits 3) hbad

omit [Field K] in
/-- After the clockwise turn, the paper's active two-state transfer
matrix is formed from the original vacuum, two diagonal inner
entries, and top coefficient, in this exact order. -/
theorem caiFuFourRotateOne_outerBlock
    (table : (Fin 4 → Fin 2) → K) :
    caiFuFourOuterBlock (caiFuFourRotateOneTable table) =
      !![table ![0,0,0,0], table ![0,1,1,0];
        table ![1,0,0,1], table ![1,1,1,1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    rfl

/-- The exact Lemma 2.38 transfer is nonsingular in the
opposite-determinant diagonal/diagonal branch. -/
theorem caiFuFourRotateOne_outerDet_nonzero
    [CharZero K]
    (table : (Fin 4 → Fin 2) → K)
    (hVac : table ![0,0,0,0] = 1)
    (hB : table ![0,0,1,1] = 0)
    (hC : table ![1,1,0,0] = 0)
    (hTop : table ![1,1,1,1] ≠ 0)
    (hOpposite : caiFuFourOuterDet table =
      -caiFuFourInnerDet table)
    (hInner : CaiFuFourInnerDiagonal table) :
    (caiFuFourOuterBlock (caiFuFourRotateOneTable table)).det ≠ 0 := by
  rw [caiFuFourRotateOne_outerBlock, hVac]
  exact caiFuTheorem55_diagonalInterpolationMinor_nonzero
    table hVac hB hC hTop hOpposite hInner

end

end SymPlGH.Bridge
