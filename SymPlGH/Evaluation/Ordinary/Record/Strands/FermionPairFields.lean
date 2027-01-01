module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.FermionPairCode

/-!
# Identities of components and fibres carried to the fibre over the pairs

See Lemmas 17.16 and 17.27.

On the fibre over the pairs the fibre of a generated map and the components of a map into the code letter and a word
at the opened points are those of the regular fibre, block by block in the exponent of the right label
(`pairFibre_map_liftPair`, `pair_code_comp_of`). So every identity among them that holds at all labels of the regular
fibre holds at all pairs: the components summing to the fibre of a map (`pair_codeCompOf_sum`), absorbed by it on both
sides (`pair_codeCompOf_mul_map`, `pair_map_mul_codeCompOf`), scaled idempotents (`pair_codeCompOf_sq`), idempotent
fibres (`pair_map_idem`), and commuting with families read block by block (`pair_codeCompOf_comm`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary Matrix

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  (R : RegularFermionFibre F J₀)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (P₀ : PlainPalette R.pairFibre line neutral evenSort reader)
  (Pr : PlainPalette R.toRegularFibre line neutral evenSort reader) {D : ℕ} (Cr : CodeFibre Pr.fibre D)

/-- The fibre of a generated map on the fibre over the pairs, block by block. -/
theorem pair_fibre_map {X Y : Word (Option ι)} (g : F.homSpan X Y) (a c : J₀) :
    P₀.fibre.map g a c = R.liftPair (fun a c => Pr.fibre.map g a c) a c :=
  rfl

variable {W : Word (Option ι)}

/-- **Components summing to the fibre of a map at all labels sum to it at all pairs.** -/
theorem pair_codeCompOf_sum (rd : F.homSpan W (.tensor codeLetter W)) (g : F.homSpan W W)
    (h : ∀ a c, ∑ v, codeCompOf Cr rd a c v = Pr.fibre.map g a c) (a c : J₀) :
    ∑ v, codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v = P₀.fibre.map g a c := by
  rw [show P₀.fibre.map g a c = R.liftPair (fun a c => Pr.fibre.map g a c) a c from rfl]
  simp only [pair_code_comp_of]
  rw [← R.liftPair_sum]
  exact R.liftPair_congr _ _ (fun a c => h a c) a c

/-- **Components absorbed on the right by the fibre of a map at all labels are absorbed at all pairs.** -/
theorem pair_codeCompOf_mul_map (rd : F.homSpan W (.tensor codeLetter W)) (g : F.homSpan W W) (v : Fin D)
    (h : ∀ a c, codeCompOf Cr rd a c v * Pr.fibre.map g a c = codeCompOf Cr rd a c v) (a c : J₀) :
    codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v * P₀.fibre.map g a c =
      codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v := by
  rw [pair_code_comp_of, pair_fibre_map R P₀ Pr, ← R.liftPair_mul]
  exact R.liftPair_congr _ _ (fun a c => h a c) a c

/-- **Components absorbed on the left by the fibre of a map at all labels are absorbed at all pairs.** -/
theorem pair_map_mul_codeCompOf (rd : F.homSpan W (.tensor codeLetter W)) (g : F.homSpan W W) (v : Fin D)
    (h : ∀ a c, Pr.fibre.map g a c * codeCompOf Cr rd a c v = codeCompOf Cr rd a c v) (a c : J₀) :
    P₀.fibre.map g a c * codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v =
      codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v := by
  rw [pair_code_comp_of, pair_fibre_map R P₀ Pr, ← R.liftPair_mul]
  exact R.liftPair_congr _ _ (fun a c => h a c) a c

/-- **Components that are scaled idempotents at all labels are scaled idempotents at all pairs.** -/
theorem pair_codeCompOf_sq (rd : F.homSpan W (.tensor codeLetter W)) (v : Fin D) (s : ℂ)
    (h : ∀ a c, codeCompOf Cr rd a c v * codeCompOf Cr rd a c v = s • codeCompOf Cr rd a c v) (a c : J₀) :
    codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v * codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v =
      s • codeCompOf (pairCodeFibre R P₀ Pr Cr) rd a c v := by
  rw [pair_code_comp_of, ← R.liftPair_mul, ← R.liftPair_smul]
  exact R.liftPair_congr _ _ (fun a c => h a c) a c

/-- **Fibres of a map idempotent at all labels are idempotent at all pairs.** -/
theorem pair_map_idem (g : F.homSpan W W) (h : ∀ a c, Pr.fibre.map g a c * Pr.fibre.map g a c = Pr.fibre.map g a c)
    (a c : J₀) : P₀.fibre.map g a c * P₀.fibre.map g a c = P₀.fibre.map g a c := by
  rw [pair_fibre_map R P₀ Pr, ← R.liftPair_mul]
  exact R.liftPair_congr _ _ (fun a c => h a c) a c

end SymPlGH.Evaluation.Ordinary.TypedRecord.CodeLegs

namespace SymPlGH.Evaluation.Ordinary.RegularFermionFibre

open SymPlGH.Decision.Spaces Word Matrix

variable {L : Type} {F : Alphabet L} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] (R : RegularFermionFibre F J₀)

/-- **An identity of two products of families at all labels holds for the families read block by block.** -/
theorem liftPair_mul_eq {X Y Z : Word L} {H H' : ∀ a c : J₀ × Bool, Matrix (R.Idx Z a c) (R.Idx Y a c) ℂ}
    {K K' : ∀ a c : J₀ × Bool, Matrix (R.Idx Y a c) (R.Idx X a c) ℂ} (h : ∀ a c, H a c * K a c = H' a c * K' a c)
    (a c : J₀) : R.liftPair H a c * R.liftPair K a c = R.liftPair H' a c * R.liftPair K' a c := by
  rw [← R.liftPair_mul, ← R.liftPair_mul]
  simp only [liftPair, h]

/-- **Sums of families commuting with the move commute with the move.** -/
theorem moveEquivariant_sum {W : Word L} {ι : Type} (s : Finset ι)
    (H : ι → ∀ a c : J₀ × Bool, Matrix (R.Idx W a c) (R.Idx W a c) ℂ) (h : ∀ i, R.MoveEquivariant (H i)) :
    R.MoveEquivariant (fun a c => ∑ i ∈ s, H i a c) := fun a c => by
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h i a c

end SymPlGH.Evaluation.Ordinary.RegularFermionFibre
