module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.PureCupFramesW

/-!
# Unit weights of the signed pure cups

See Lemmas 17.19 and 17.26.

The comparison with signed pure cups is the trace of the reduced operators when the weights `w` satisfy
`σ(w) * w = 1`. A sign `(-1)^n` satisfies it for every ring homomorphism `σ` (`neg_one_pow_unit`), and a weight on
strand coordinates read from a weight on the coordinates of the letter leg satisfies it when that weight does
(`tupW_unit`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Strand LabelProp CodeLegs
open Matrix SymPlGH.OrderedCoordinateMatrix
open scoped Matrix BigOperators

namespace Ribbon

/-- **A sign is a unit weight**: `σ((-1)^n) * (-1)^n = 1` for every ring homomorphism `σ`. -/
theorem neg_one_pow_unit {K : Type} [Ring K] (σ : K →+* K) (n : ℕ) : σ ((-1 : K) ^ n) * (-1 : K) ^ n = 1 := by
  rw [map_pow, map_neg, map_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

section Tuples

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {L : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables L} (ρ : CompiledRoles T N W)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (σ' : Fin T.letters → ι)
  {sd : ℕ} [NeZero sd] (s : Fin T.letters → ℕ)
  {G : Type} [_root_.Group G] [DecidableEq G] {k : ℕ} (crd : G × Fin k ↪ Fin sd)
  (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → G)
  (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (s x) → Fin k)
  {K : Type} [CommRing K] (wc : ∀ x : CompiledLetter N, Fin (pdim Φ (someL σ') (ρ.letter x)) → K)

/-- **The weight on strand coordinates read from a unit weight on the coordinates of the letter leg is a unit
weight.** -/
theorem tupW_unit (σ : K →+* K) (hw : ∀ x t, σ (wc x t) * wc x t = 1) (x : CompiledLetter N) (l m : J₀)
    (y : WordIdx (strandDim (d := sd) s) [ρ.letter (CompiledLetter.dualL x), ρ.letter x]) :
    σ (tupW ρ Φ σ' s crd gr tup wc x l m y) * tupW ρ Φ σ' s crd gr tup wc x l m y = 1 := by
  unfold tupW
  split_ifs
  · exact hw x _
  · rw [map_one, one_mul]

end Tuples

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
