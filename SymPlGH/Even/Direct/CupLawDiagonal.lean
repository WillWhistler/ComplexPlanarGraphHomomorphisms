module

public import SymPlGH.Even.Direct.Even.EvenRouteCarriers
public import SymPlGH.Even.Direct.CarrierLetterReader

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cup law of diagonal readers on a matched passage

Lemma 13.23 (an actual reader of a carrier `Y` whose mate on `Yᵛ` makes the
cups of `Y` natural), Lemma 14.32 (`P_a M_f` is the line of `W_f P_(σ⁻¹ a)`, and the mates on the duals
are carried in the same way), Lemmas 13.23 and 14.34.

On a letter whose coordinates are indexed through two equivalences `e₁, e₂ : X ≃ Y`, the forward
orientation read by the diagonal units `E_(e₁ x)` and the dual orientation by `E_(e₂ x)`, the cup law of
both orientations (`CupLawRaw`) holds once the passage of the code matches the two readings: it sends
`e_a ⊗ e_(e₁ a)` to `e_(e₁ a) ⊗ e_(π a)` with `e₂ (π a) = e₁ a` (`cupLaw_matched`). The readings at the
two legs of the cup then differ by the move `π` of the passage, and the move is undone by the passage
of the frame through the first leg.

This covers the currents and pads of a bank (`π = ψ σ⁻¹ ψ⁻¹`, Lemma 14.32) and the carrier `W` of a tag
(`π = 1`, the matched class passage).

* `passageBlock_mul_diag_of_single`: a passage sending `e_i ⊗ e_g` to `e_g ⊗ e_o` has the block
  `(o, i)` above the diagonal unit `E_g`;
* `diag_mul_diag`: two diagonal units multiply to zero unless they agree.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.CopyPartition

open Matrix
open scoped Matrix

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The embedded operators of the diagonal reader are symmetric. -/
theorem diag_transpose (e : X ≃ Y) (z : X) :
    (embeddedOperator (diagonalReaderOf e) z)ᵀ = embeddedOperator (diagonalReaderOf e) z := by
  ext u v
  simp only [Matrix.transpose_apply, embeddedOperator_diagonalReaderOf]
  exact if_congr and_comm rfl rfl

/-- Two diagonal units multiply to zero unless they are the same unit. -/
theorem diag_mul_diag (e e' : X ≃ Y) (x y : X) (h : e x ≠ e' y) :
    embeddedOperator (diagonalReaderOf e) x * embeddedOperator (diagonalReaderOf e') y = 0 := by
  ext u v
  simp only [Matrix.mul_apply, embeddedOperator_diagonalReaderOf, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  by_cases h1 : u = e x ∧ w = e x
  · obtain ⟨rfl, rfl⟩ := h1
    simp [h]
  · simp [h1]

/-- **A passage sending `e_i ⊗ e_g` to `e_g ⊗ e_o` has its block `(o, i)` above `E_g`.** -/
theorem passageBlock_mul_diag_of_single (pass : Matrix (Y × X) (X × Y) ℂ) (e : X ≃ Y) (z : X) (o i : X)
    (h : pass *ᵥ (Pi.single (i, e z) 1 : X × Y → ℂ) = Pi.single (e z, o) 1) :
    passageBlock pass o i * embeddedOperator (diagonalReaderOf e) z = embeddedOperator (diagonalReaderOf e) z := by
  ext u v
  have hu := congrFun h (u, o)
  rw [Matrix.mulVec_single_one] at hu
  simp only [Matrix.mul_apply, embeddedOperator_diagonalReaderOf, passageBlock]
  rw [Finset.sum_eq_single (e z) (fun w _ hw => by simp [hw]) (by simp)]
  change pass (u, o) (i, e z) * _ = _
  rw [Matrix.col_apply] at hu
  rw [hu]
  by_cases hu' : u = e z <;> by_cases hv : v = e z <;> simp [hu', hv]

/-- **The cup law of matched diagonal readers** (Lemmas 13.23, 14.34 and 14.32): if the passage sends
`e_a ⊗ e_(e₁ a)` to `e_(e₁ a) ⊗ e_(π a)` with `π a = e₂⁻¹ (e₁ a)`, the diagonal readers `E_(e₁ ·)` of the
forward orientation and `E_(e₂ ·)` of the dual orientation (carried by the turned passage) satisfy the cup
law at the cups of both orientations. -/
theorem cupLaw_matched (pass : Matrix (Y × X) (X × Y) ℂ) (blocks : CheckerboardBlockProjections pass)
    (e₁ e₂ : X ≃ Y)
    (matched : ∀ a, pass *ᵥ (Pi.single (a, e₁ a) 1 : X × Y → ℂ) = Pi.single (e₁ a, e₂.symm (e₁ a)) 1) :
    CupLawRaw (embeddedOperator (diagonalReaderOf e₁)) (passageBlock pass) (embeddedOperator (diagonalReaderOf e₂)) ∧
      CupLawRaw (embeddedOperator (diagonalReaderOf e₂)) (passageBlock (oppositeProbePassage pass))
        (embeddedOperator (diagonalReaderOf e₁)) := by
  constructor
  · refine cupLawRaw_of_under (fun y a b => blocks.rowProduct y a b) (fun y => e₁.symm (e₂ y)) ?_ ?_
    · intro y
      rw [diag_transpose]
      have m := matched (e₁.symm (e₂ y))
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at m
      exact passageBlock_mul_diag_of_single pass e₂ y y (e₁.symm (e₂ y)) m
    · intro x y hx
      rw [diag_transpose]
      refine diag_mul_diag e₁ e₂ x y fun h => hx ?_
      rw [← h, Equiv.symm_apply_apply]
  · refine cupLawRaw_of_under
      (fun y a b => (SymPlGH.Record.Direct.CheckerboardBlockProjections.opposite blocks).rowProduct y a b)
      (fun y => e₂.symm (e₁ y)) ?_ ?_
    · intro y
      rw [diag_transpose, SymPlGH.Record.Direct.passageBlock_oppositeProbePassage]
      have m := passageBlock_mul_diag_of_single pass e₁ y (e₂.symm (e₁ y)) y (matched y)
      have mh := congrArg Matrix.conjTranspose m
      rw [Matrix.conjTranspose_mul, (diagonalReaderOf_hermitian e₁ y).eq,
        (blocks.hermitian (e₂.symm (e₁ y)) y).eq] at mh
      have mt := congrArg Matrix.transpose mh
      rwa [Matrix.transpose_mul, diag_transpose] at mt
    · intro x y hx
      rw [diag_transpose]
      refine diag_mul_diag e₂ e₁ x y fun h => hx ?_
      rw [← h, Equiv.symm_apply_apply]

/-- **The cup laws of a point reader and the constant reader at the point**
(Lemmas 13.19, 13.23, 14.23 and 14.37): for a magic passage `c`, the reader `ρ_x = c_(p x)` of one
orientation and the constant
reader `[x = p] I` of the other satisfy the cup law at the cups of both orientations (the second carried
by the turned passage). At the cup of the first orientation the reading of the dual leg is the output
point `p` of the passage, so it meets the reading `x` of the first leg only at the input point `x`; at
the cup of the other orientation the roles exchange. Both are the row and column orthogonality of the
blocks. -/
theorem cupLaw_pointConst (pass : Matrix (Y × X) (X × Y) ℂ) (blocks : CheckerboardBlockProjections pass) (p : X) :
    CupLawRaw (fun x => passageBlock pass p x) (passageBlock pass) (fun x => if x = p then 1 else 0) ∧
      CupLawRaw (fun x => if x = p then 1 else 0) (passageBlock (oppositeProbePassage pass))
        (fun x => passageBlock pass p x) := by
  constructor
  · intro x y y' h
    change passageBlock pass p x * passageBlock pass y y' * (if y = p then 1 else 0)ᵀ = 0
    by_cases hy : y = p
    · subst hy
      rw [blocks.rowProduct]
      simp [h]
    · simp [hy]
  · intro x y y' h
    change (if x = p then 1 else 0) * passageBlock (oppositeProbePassage pass) y y' *
      (passageBlock pass p y)ᵀ = 0
    by_cases hx : x = p
    · subst hx
      rw [SymPlGH.Record.Direct.passageBlock_oppositeProbePassage]
      simp only [↓reduceIte, Matrix.one_mul]
      rw [← Matrix.transpose_mul, blocks.columnProduct y x y']
      simp [h]
    · simp [hx]

end SymPlGH.CopyPartition

namespace SymPlGH.Evaluation.Frames.CodeFamily

open Matrix SymPlGH.CopyPartition
open scoped Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The cup laws of a point reader and the constant reader of the mate**
(Lemmas 13.19, 13.23, 14.23 and 14.37): a carrier read at a point `p` passed literally by every code
(`ρ_x = c_(p x)`), and its mate
read by the constant reader at `p` (`cupLaw_pointConst`). -/
theorem Carrier.pointConst_cupLaws (P : F.Carrier Y) (s : σ) (p : F.X s) (flips : F.PointFlips s p) :
    CupLawRaw (P.pointReader s p flips).proj (passageBlock (P.pass s))
        ((SymPlGH.Record.Direct.CodeFamily.Carrier.mate P).constReader s p flips).proj ∧
      CupLawRaw ((SymPlGH.Record.Direct.CodeFamily.Carrier.mate P).constReader s p flips).proj
        (passageBlock ((SymPlGH.Record.Direct.CodeFamily.Carrier.mate P).pass s)) (P.pointReader s p flips).proj :=
  cupLaw_pointConst (P.pass s) (P.magic s) p

end SymPlGH.Evaluation.Frames.CodeFamily
