module

public import SymPlGH.Core.GaussianBorderedChart

/-!
# Forced auxiliary modes in the augmented regular quadratic matrix

The bordered coefficient can be read as a principal Pfaffian of the
ordinary augmented quadratic matrix: select the occupied physical
modes, then select every auxiliary mode. The index map below makes
that order explicit. This is the local algebraic step needed before
an augmented-mode global Pfaffian assembly; it makes no assertion
about cups, right variance, or a costed compiler.
-/

@[expose] public section

namespace SymPlGH.Core.Gaussian

open SymPlGH.Algorithm.Pfaffian

/-- The augmented matrix has `n` physical and `r` auxiliary modes.
Selected physical modes retain their increasing order, followed by
all auxiliary modes in their original order. -/
def forcedAuxModeIndex
    {n r : ℕ} (occupied : Finset (Fin n)) :
    Fin (occupied.card + r) → Fin (n + r) :=
  Fin.addCases
    (fun i : Fin occupied.card =>
      Fin.castAdd r (occupied.orderEmbOfFin rfl i))
    (fun a : Fin r => Fin.natAdd n a)

/-- The forced auxiliary mode index is strictly increasing. -/
theorem forcedAuxModeIndex_strictMono
    {n r : ℕ} (occupied : Finset (Fin n)) :
    StrictMono (forcedAuxModeIndex (r := r) occupied) := by
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
      cases j using Fin.addCases with
      | left j =>
          have hlocal : i < j := by
            simpa only [Fin.lt_def, Fin.val_castAdd] using hij
          simpa only [forcedAuxModeIndex, Fin.addCases_left]
            using (Fin.strictMono_castAdd r)
              ((occupied.orderEmbOfFin rfl).strictMono hlocal)
      | right j =>
          simp only [forcedAuxModeIndex, Fin.addCases_left,
            Fin.addCases_right]
          have hi := (occupied.orderEmbOfFin rfl i).isLt
          simp only [Fin.lt_def, Fin.val_castAdd,
            Fin.val_natAdd]
          omega
  | right i =>
      cases j using Fin.addCases with
      | left j =>
          have hi := i.isLt
          have hj := j.isLt
          simp only [Fin.lt_def, Fin.val_natAdd,
            Fin.val_castAdd] at hij
          omega
      | right j =>
          have hlocal : i < j := by
            simp only [Fin.lt_def, Fin.val_natAdd] at hij ⊢
            omega
          simpa only [forcedAuxModeIndex, Fin.addCases_right]
            using (Fin.strictMono_natAdd n) hlocal

/-- Principal matrix of the full augmented regular quadratic form
under the forced-auxiliary index map. -/
def forcedAuxPrincipalQuadratic
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (occupied : Finset (Fin n)) :
    Matrix (Fin (occupied.card + r))
      (Fin (occupied.card + r)) K :=
  fun i j => borderedQuadratic quadratic linear
    (forcedAuxModeIndex occupied i)
    (forcedAuxModeIndex occupied j)

/-- The explicit augmented principal matrix agrees entrywise with
the bordered matrix used by the local pure-spinor coefficient law. -/
theorem forcedAuxPrincipalQuadratic_eq_borderedOccupied
    {K : Type} [Field K] {n r : ℕ}
    (quadratic : Matrix (Fin n) (Fin n) K)
    (linear : Fin n → Fin r → K)
    (occupied : Finset (Fin n)) :
    forcedAuxPrincipalQuadratic quadratic linear occupied =
      borderedOccupiedQuadratic quadratic linear occupied := by
  funext i j
  cases i using Fin.addCases with
  | left i =>
      cases j using Fin.addCases with
      | left j =>
          simp only [forcedAuxPrincipalQuadratic,
            forcedAuxModeIndex, borderedOccupiedQuadratic,
            borderedQuadratic, Fin.addCases_left]
          rfl
      | right j =>
          simp only [forcedAuxPrincipalQuadratic,
            forcedAuxModeIndex, borderedOccupiedQuadratic,
            borderedQuadratic, Fin.addCases_left,
            Fin.addCases_right]
  | right i =>
      cases j using Fin.addCases with
      | left j =>
          simp only [forcedAuxPrincipalQuadratic,
            forcedAuxModeIndex, borderedOccupiedQuadratic,
            borderedQuadratic, Fin.addCases_left,
            Fin.addCases_right]
      | right j =>
          simp only [forcedAuxPrincipalQuadratic,
            forcedAuxModeIndex, borderedOccupiedQuadratic,
            borderedQuadratic, Fin.addCases_right]

end SymPlGH.Core.Gaussian
