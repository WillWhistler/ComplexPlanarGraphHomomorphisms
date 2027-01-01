module

public import SymPlGH.Problem.Native.NativeAtomCodeProjector

/-!
# The native host cup and normalized code unit

Bending the neutral identity retains its original graph and places
its two sites in output-input order. The complete physical numbering
extends its table by zero to all assignments of the ambient cut.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH Matrix
open SymPlGH.ChannelProjection (entries)
open scoped Matrix Classical

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}

local notation "Colour" => Fin l ⊕ Fin r

/-- A complete output numbering determines the full nullary column. -/
theorem table_map_nullaryNumberedSupport {n : ℕ} {v : Fin n → Bool} {q : Fin n → R.PortCurrent}
    {u : Fin 0 → Bool} {p : Fin 0 → R.PortCurrent}
    (G : MarkedRectangularOperator R u v p q) {J : Type} [Fintype J]
    (output : J ↪ (Fin n → Colour)) (complete : ∀ y, (∀ j, shoreSide (y j) = v j) → y ∈ Set.range output)
    (embed : P.field.K →+* ℂ) (s : P.field.K) (f : J → ℂ)
    (read : ∀ j, embed (G.table (output j) Fin.elim0) = embed s * f j)
    (y : Fin n → Colour) (x : Fin 0 → Colour) :
    embed (G.table y x) = embed s * (physicalPinChart output *ᵥ f) y := by
  let empty : Unit ↪ (Fin 0 → Colour) := ⟨fun _ => Fin.elim0, fun _ _ _ => Subsingleton.elim _ _⟩
  let col : Matrix J Unit ℂ := fun j _ => f j
  have completeIn (z : Fin 0 → Colour) (_ : ∀ j, shoreSide (z j) = u j) : z ∈ Set.range empty :=
    ⟨(), funext fun j => j.elim0⟩
  have numbered : (G.table.submatrix output empty).map embed = embed s • col := by
    ext j a
    exact read j
  have full := G.table_map_numberedSupport empty output completeIn complete embed col s numbered
  have atEntry := congrArg (fun M : Matrix (Fin n → Colour) (Fin 0 → Colour) ℂ => M y x) full
  have unit : (physicalPinChart empty)ᴴ () x = 1 := by
    have same : x = empty () := funext fun j => j.elim0
    simp [Matrix.conjTranspose_apply, physicalPinChart, same]
  change embed (G.table y x) = embed s * (physicalPinChart output * col * (physicalPinChart empty)ᴴ) y x
    at atEntry
  rw [Matrix.mul_apply, Fintype.sum_unique, unit, mul_one] at atEntry
  exact atEntry

variable {side : Bool}

/-- The original one-site identity bent into the host cup. -/
def nativeMatrixHostCup (G : UniformNeutralMarkedOperator R side 1 1) :
    UniformNeutralMarkedOperator R side 0 2 :=
  G.bendInput.castWordsAndCurrents (Subsingleton.elim _ _) (by funext i; fin_cases i <;> rfl)
    (Subsingleton.elim _ _) (by
      funext i
      refine Fin.addCases (m := 1) (n := 1) (fun j => ?_) (fun j => ?_) i
      · exact Fin.append_left _ _ j
      · exact (Fin.append_right (fun _ : Fin 1 => (0 : R.PortCurrent)) (fun _ : Fin 1 => -0) j).trans neg_zero)

/-- The host cup of a one-in one-out operator has table at the output pair `(a, b)` equal to the
    operator's table from `b` to `a`. -/
theorem nativeMatrixHostCup_table (G : UniformNeutralMarkedOperator R side 1 1) (a b : Colour) :
    G.nativeMatrixHostCup.table ![a, b] Fin.elim0 = G.table (fun _ => a) (fun _ => b) := by
  rw [nativeMatrixHostCup, table_castWordsAndCurrents]
  have output : Fin.append (fun _ : Fin 1 => a) ((fun _ : Fin 1 => b) ∘ Fin.rev) =
      ![a, b] := by funext i; fin_cases i <;> rfl
  rw [← output, G.table_bendInput]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The cup of a placed equality wire reads the identity in the full
physical pair chart, with the same field scalar as the wire. -/
theorem nativeMatrixHostCup_read (G : UniformNeutralMarkedOperator R side 1 1)
    (colour : I ↪ Colour) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (embed : P.field.K →+* ℂ) (s : P.field.K)
    (identity : ∀ i j : I, G.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0)
    (y : Fin 2 → Colour) (x : Fin 0 → Colour) :
    embed (G.nativeMatrixHostCup.table y x) = embed s *
      (physicalPinChart (physicalChannelNumbering colour) *ᵥ entries (1 : Matrix I I ℂ)) y := by
  let pins := physicalChannelNumbering colour
  have cover (a : Fin 2 → Colour) (typed : ∀ i, shoreSide (a i) = side) : a ∈ Set.range pins := by
    apply physicalChannelNumbering_complete colour complete
    intro i
    fin_cases i <;> exact typed _
  apply table_map_nullaryNumberedSupport G.nativeMatrixHostCup pins cover embed s _ _ y x
  rintro ⟨i, j⟩
  change embed (G.nativeMatrixHostCup.table ![colour i, colour j] Fin.elim0) =
    embed s * (1 : Matrix I I ℂ) i j
  rw [G.nativeMatrixHostCup_table, identity]
  by_cases same : i = j <;> simp [Matrix.one_apply, same]

end SymPlGH.TwoSorted.MarkedRectangularOperator

namespace SymPlGH.TwoSorted.NativeUniformCodeModel

open SymPlGH SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {I : Type}
  [Fintype I] [DecidableEq I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ}

/-- The native neutral equality wire supplies the code seed's unit
in the original pair chart. -/
def codePairUnitOfNeutralWire (C : NativeUniformCodeModel R side colour embed)
    (anchor : Fin C.split.blockCount) (S : CodeDiagramSeed (Fin C.split.blockCount))
    (unitRead : CodeDiagramWord.UnitRead S) (complete : ∀ x, shoreSide x = side → x ∈ Set.range colour)
    (G : UniformNeutralMarkedOperator R side 1 1) (s : P.field.K) (live : s ≠ 0)
    (identity : ∀ i j : I, G.table (fun _ => colour i) (fun _ => colour j) = if i = j then s else 0) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 0)
      (codePairInclusion (C.physicalCodeAtomProbeChart anchor) 1) S.unit :=
  C.codePairUnitOfHostCup anchor S unitRead G.nativeMatrixHostCup (embed s)
    ((map_ne_zero embed).mpr live) (G.nativeMatrixHostCup_read colour complete embed s identity)

end SymPlGH.TwoSorted.NativeUniformCodeModel
