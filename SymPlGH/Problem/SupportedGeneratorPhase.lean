module

public import SymPlGH.Problem.CrossGeneratorPhase
public import SymPlGH.Core.SupportedProductHom

/-!
# Torsion phase on the support of a symmetric GH table

The phase character acts on nonzero source entries. Zero entries stay
zero. This makes the finite-value decomposition usable by the
zero-safe parallel-edge interpolation theorem.
-/

@[expose] public section

noncomputable section
namespace SymPlGH.GHStatement
open Classical
open SymPlGH
open SymPlGH.Problem

variable {q : ℕ}

/-- A total group-valued entry map; zero source entries receive the
group identity and are never used in nonzero-product interpolation. -/
def ghBinaryEntryOrOne (Q : Presentation q)
    (p : Fin q × Fin q) : ghBinaryValueGroup Q :=
  if h : Q.interaction.table p.1 p.2 = 0 then 1
  else ghBinaryEntryAt Q p.1 p.2 h

/-- At a nonzero entry, the entry-or-one unit has the entry as value. -/
theorem ghBinaryEntryOrOne_val_of_ne (Q : Presentation q)
    (p : Fin q × Fin q)
    (hne : Q.interaction.table p.1 p.2 ≠ 0) :
    ((ghBinaryEntryOrOne Q p).val :
      (purificationPresentation Q).K) =
      Q.interaction.table p.1 p.2 := by
  simp only [ghBinaryEntryOrOne, dite_eq_right hne]
  exact ghBinaryEntryAt_val Q p.1 p.2 hne

/-- The original zero pattern, with the torsion character on its
nonzero entries. -/
def ghSupportedGeneratorPhase
    (Q : Presentation q)
    {J : Type} [Fintype J]
    (data : GeneratorDecomposition (J := J)
      (purificationPresentation Q)
      (fun _ : Unit => 1)
      (binaryFamily Q.interaction))
    (i j : Fin q) : Q.field.K :=
  if Q.interaction.table i j = 0 then 0
  else ((data.phase (ghBinaryEntryOrOne Q (i,j))).val :
    (purificationPresentation Q).K)

/-- The supported generator phase vanishes where the interaction vanishes. -/
theorem ghSupportedGeneratorPhase_zero
    (Q : Presentation q)
    {J : Type} [Fintype J]
    (data : GeneratorDecomposition (J := J)
      (purificationPresentation Q)
      (fun _ : Unit => 1)
      (binaryFamily Q.interaction))
    (i j : Fin q) (hzero : Q.interaction.table i j = 0) :
    ghSupportedGeneratorPhase Q data i j = 0 := by
  simp [ghSupportedGeneratorPhase, hzero]

/-- Where the interaction is nonzero, the supported generator phase is the decomposition phase of
    the entry. -/
theorem ghSupportedGeneratorPhase_of_ne
    (Q : Presentation q)
    {J : Type} [Fintype J]
    (data : GeneratorDecomposition (J := J)
      (purificationPresentation Q)
      (fun _ : Unit => 1)
      (binaryFamily Q.interaction))
    (i j : Fin q) (hne : Q.interaction.table i j ≠ 0) :
    ghSupportedGeneratorPhase Q data i j =
      ((data.phase (ghBinaryEntryOrOne Q (i,j))).val :
        (purificationPresentation Q).K) := by
  unfold ghSupportedGeneratorPhase
  split_ifs with h
  · exact (hne h).elim
  · simp [h]
    dsimp [purificationPresentation]

/-- Symmetry of the original GH matrix makes the total group-valued
entry map symmetric, including its zero positions. -/
theorem ghBinaryEntryOrOne_symmetric
    (Q : Presentation q) (i j : Fin q) :
    ghBinaryEntryOrOne Q (i,j) =
      ghBinaryEntryOrOne Q (j,i) := by
  by_cases hzero : Q.interaction.table i j = 0
  · have hzero' : Q.interaction.table j i = 0 := by
      rw [← Q.interaction.symmetric i j]
      exact hzero
    simp [ghBinaryEntryOrOne, hzero, hzero']
  · have hne' : Q.interaction.table j i ≠ 0 := by
      rw [← Q.interaction.symmetric i j]
      exact hzero
    apply Subtype.ext
    apply Units.val_injective
    rw [ghBinaryEntryOrOne_val_of_ne Q (i,j) hzero,
      ghBinaryEntryOrOne_val_of_ne Q (j,i) hne']
    exact Q.interaction.symmetric i j

end SymPlGH.GHStatement
