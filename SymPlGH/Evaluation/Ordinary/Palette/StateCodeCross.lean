module

public import SymPlGH.Evaluation.Ordinary.Palette.Hosts
public import SymPlGH.Evaluation.Ordinary.WordCrossing

/-!
# The cabled passages of the pair are the crossings of the code alphabet

Lemmas 17.6, 17.7 and 17.16 (the passage of the code past `A` is one of the cabled host passages built
from `R`), Lemma 17.3. The host
map of the passage of the code past the strand `A` (`pairCrossM`, `c_(C,V)` of Lemma 17.3) is the crossing of
the pair past the strand cabled from the four-cycle (`pairCrossM_eq_crossing`), and the host map of the
passage of the code past the code (`crossPairM`) is the crossing of the pair past the pair
(`crossPairM_eq_crossing`), by the hexagon in the second variable (`crossing_tensor_right`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.Palette

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural
open scoped Matrix Kronecker

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **The passage of the pair past the strand is the cabled crossing of the pair past the strand.** -/
theorem pairCrossM_eq_crossing :
    pairCrossM D = crossing (codeAlphabet D PK) (codeCross D PK) pair strand := by
  ext ⟨y, x₁', x₂'⟩ ⟨⟨x₁, x₂⟩, y'⟩
  rfl

/-- **The passage of the pair past the pair is the cabled crossing of the pair past the pair.** -/
theorem crossPairM_eq_crossing :
    crossPairM D = crossing (codeAlphabet D PK) (codeCross D PK) pair pair := by
  ext ⟨⟨y₁, y₂⟩, x₁', x₂'⟩ ⟨⟨x₁, x₂⟩, y₁', y₂'⟩
  refine Eq.trans ?_ (crossing_tensor_right (codeAlphabet D PK) (codeCross D PK) strand strand pair y₁ y₂
    (x₁', x₂') (x₁, x₂) y₁' y₂').symm
  simp only [← pairCrossM_eq_crossing D PK]
  read_simp [crossPairM, ofEquiv_adj]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

end SymPlGH.Evaluation.Ordinary.Palette
