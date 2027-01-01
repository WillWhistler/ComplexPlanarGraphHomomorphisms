module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXItem3
public import SymPlGH.Evaluation.Symmetric.NeutralPin

/-!
# The total grade readers of the odd strands commute with both actions of the neutral states

Theorem 17.23; Lemma 17.27 (the components of the controlled
projectors commute with the matrix units).

For a neutral state `x` (`x ≫ cg • π_e = x`) passing the crossing of the strand past an odd strand literally, the total
grade reader of `X` commutes with the right action of `x` through the split, and that of `X̄` with the left action of
`x` (`pinned_readX_comm_splitActX_pass`, `pinned_readX_comm_leftActX_false_pass`: item 3 on the vacuum, with the literal
passage of `x` alone). With item 1 on the adjacent actions, the total grade reader of each odd strand commutes with the
left and the right action of every such state (`pinned_readX_comm_acts`), in particular with those of every combination
of points of the neutral sector passing the crossings literally (`pinned_readX_comm_coordPt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)
open scoped Matrix Kronecker

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {Lab : Type} [Fintype Lab] [DecidableEq Lab] {Pl : PointedLabels d Lab}
  {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {cg : ℂ} {shift : Fin D → Lab → Lab}
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t))
  (HG : GradeTagsA P words R Pl (fun t => cg • statePinA P words R O t) shift) {add : Fin D → Fin D → Fin D}
  (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) add) (hcomm : ∀ g h, add g h = add h g)
  (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
  (hcancel : ∀ g h k, add g k = add h k → g = h)
  (hpass : PassLiteral P words R O (Word.letter (some CompiledLetter.even : PLetter L.period))
    (stateCodePassage P words (Word.letter (some CompiledLetter.even : PLetter L.period)))) {c : ℂ} (hc : c ≠ 0)
  (hadd : AddPassLiteral P words R O c add)
  (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac)
  (hQ₀ : R.G Q₀ = cg • statePinA P words R O e)

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The commutation of `E_k` with the right action of `N` on `X`, for one neutral state** (Lemma 17.8): the
total grade reader of `X` commutes with the right action through the split of a neutral state passing the
crossing of the strand past `X` literally. -/
theorem pinned_readX_comm_splitActX_pass_ofF
    (x : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (hx : x ≫ (cg • statePinA P words R O e) = x)
    (hxp : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd true))))) (k : Fin D) :
    R.pinned O (stateReadX P words true) k ≫ splitActX P words R true x =
      splitActX P words R true x ≫ R.pinned O (stateReadX P words true) k := by
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  have hU := pinned_readX_comm_edgeReadX_ofF P words R O true HF hgm hcomm hassoc he hcancel hpass hc hadd
  have hxQ : x ≫ R.G Q₀ = x := by rw [hQ₀]; exact hx
  have hΨr := congrArg R.G (psiRightH_vacuum P Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp] at hΨr
  have hyQ : (x ≫ R.G (psiRightH P words)) ≫ R.G Q₀ = x ≫ R.G (psiRightH P words) := by
    calc (x ≫ R.G (psiRightH P words)) ≫ R.G Q₀ = (x ≫ R.G Q₀) ≫ R.G (psiRightH P words) ≫ R.G Q₀ := by
          rw [hxQ, Category.assoc]
      _ = (x ≫ R.G Q₀) ≫ R.G (psiRightH P words) := by rw [Category.assoc, Category.assoc, hΨr]
      _ = x ≫ R.G (psiRightH P words) := by rw [hxQ]
  have hy : (x ≫ R.G (psiRightH P words)) ≫ (cg • statePinA P words R O e) = x ≫ R.G (psiRightH P words) := by
    rw [← hQ₀]; exact hyQ
  have hL := pinned_readX_comm_leftActX P words R O hpass hc hadd (x ≫ R.G (psiRightH P words))
    (fun g => (neutral_comm_pinned_ofF P words R O HF hgm he hr _ hy g).1) k
  exact comm_of_conj _ _ _ _ _ (edgeReadX_comp_adjoint P words R true) (proj_comp_splitActX P words R true x)
    (splitActX_comp_proj P words R true x) (source_splitActX P words R Q₀ (hblock_vacuum_atom P Q₀ hQ) x hxQ hxp)
    (hU k).1 (hU k).2 hL

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The commutation of `E_k` with the left action of `N` on `X̄`, for one neutral state** (Lemma 17.8): the
total grade reader of the dual commutes with the left action of a neutral state passing the crossing of the
strand past the dual literally. -/
theorem pinned_readX_comm_leftActX_false_pass_ofF
    (x : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (hx : x ≫ (cg • statePinA P words R O e) = x)
    (hxp : R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd false))))) (k : Fin D) :
    R.pinned O (stateReadX P words false) k ≫ leftActX P words R false x =
      leftActX P words R false x ≫ R.pinned O (stateReadX P words false) k := by
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  have hU := pinned_readX_comm_edgeReadX_ofF P words R O false HF hgm hcomm hassoc he hcancel hpass hc hadd
  have hxQ : x ≫ R.G Q₀ = x := by rw [hQ₀]; exact hx
  have hΦr := congrArg R.G (phiLeftH_vacuum P Q₀ hQ)
  rw [R.G_comp, R.G_comp, R.G_comp] at hΦr
  have hyQ : (x ≫ R.G (phiLeftH P words)) ≫ R.G Q₀ = x ≫ R.G (phiLeftH P words) := by
    calc (x ≫ R.G (phiLeftH P words)) ≫ R.G Q₀ = (x ≫ R.G Q₀) ≫ R.G (phiLeftH P words) ≫ R.G Q₀ := by
          rw [hxQ, Category.assoc]
      _ = (x ≫ R.G Q₀) ≫ R.G (phiLeftH P words) := by rw [Category.assoc, Category.assoc, hΦr]
      _ = x ≫ R.G (phiLeftH P words) := by rw [hxQ]
  have hy : (x ≫ R.G (phiLeftH P words)) ≫ (cg • statePinA P words R O e) = x ≫ R.G (phiLeftH P words) := by
    rw [← hQ₀]; exact hyQ
  have hR := pinned_readX_comm_splitActX P words R O hpass hc hadd (x ≫ R.G (phiLeftH P words))
    (fun g => (neutral_comm_pinned_ofF P words R O HF hgm he hr _ hy g).2) k
  have hS := source_leftActX_false P words R Q₀ (hblock_vacuum_false_atom P Q₀ hQ) x hxQ hxp
  refine comm_of_conj (d := d) _ _ _ (d.adjoint (edgeReadX P words R false)) _ ?_
    (proj_comp_leftActX P words R false x)
    (leftActX_comp_proj P words R false x) ?_ (hU k).2 ?_ hR
  · rw [d.adjoint_adjoint]
    exact adjoint_comp_edgeReadX P words R false
  · rw [d.adjoint_adjoint]
    exact hS
  · rw [d.adjoint_adjoint]
    exact (hU k).1

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The total grade reader of each odd strand commutes with the left and the right action of a neutral state**
passing the crossings of the strand past the odd strands literally (Theorem 17.23). -/
theorem pinned_readX_comm_acts_ofF
    (x : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))
    (hx : x ≫ (cg • statePinA P words R O e) = x)
    (hxp : ∀ o : Bool, R.PointPasses x
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) (o : Bool)
    (k : Fin D) :
    (R.pinned O (stateReadX P words o) k ≫ leftActX P words R o x =
      leftActX P words R o x ≫ R.pinned O (stateReadX P words o) k) ∧
    (R.pinned O (stateReadX P words o) k ≫ splitActX P words R o x =
      splitActX P words R o x ≫ R.pinned O (stateReadX P words o) k) := by
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  cases o with
  | true =>
    exact ⟨pinned_readX_comm_leftActX P words R O hpass hc hadd x
        (fun g => (neutral_comm_pinned_ofF P words R O HF hgm he hr x hx g).1) k,
      pinned_readX_comm_splitActX_pass_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ hQ₀ x hx
        (hxp true) k⟩
  | false =>
    exact ⟨pinned_readX_comm_leftActX_false_pass_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ hQ₀
        x hx (hxp false) k,
      pinned_readX_comm_splitActX P words R O hpass hc hadd x
        (fun g => (neutral_comm_pinned_ofF P words R O HF hgm he hr x hx g).2) k⟩

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The total grade readers commute with both actions of the combinations of the points of the neutral sector**
Theorem 17.23 and Lemma 17.27 when the points pass the crossings of the strand literally and lie in the range of the
neutral factor: the hypotheses `hEL`, `hER` of the commutation of the components with the matrix units. -/
theorem pinned_readX_comm_coordPt_ofF {k : ℕ}
    {u : Fin k → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
    (hpu : PointsPass R u) (hP0 : NeutralPin d u (cg • statePinA P words R O e) (mulReadA P words R)) {Blk : Type}
    {B : ℕ}
    (f : Blk → Fin B → Fin B → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))))
    (y : Blk → Fin B → Fin B → Fin k → ℂ) (hf : ∀ i p q, f i p q = coordPt u (y i p q)) (o : Bool) :
    (∀ t i p q, R.pinned O (stateReadX P words o) t ≫ leftActX P words R o (f i p q) =
      leftActX P words R o (f i p q) ≫ R.pinned O (stateReadX P words o) t) ∧
    (∀ t i p q, R.pinned O (stateReadX P words o) t ≫ splitActX P words R o (f i p q) =
      splitActX P words R o (f i p q) ≫ R.pinned O (stateReadX P words o) t) := by
  have hx : ∀ i p q, f i p q ≫ (cg • statePinA P words R O e) = f i p q := fun i p q => by
    rw [hf]
    exact hP0.coordPt (y i p q)
  have hxp : ∀ i p q (o' : Bool), R.PointPasses (f i p q)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o')))) :=
    fun i p q o' => by
      rw [hf]
      exact coordPt_passes hpu (y i p q) _
  exact ⟨fun t i p q => (pinned_readX_comm_acts_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ hQ₀
      (f i p q) (hx i p q) (hxp i p q) o t).1,
    fun t i p q => (pinned_readX_comm_acts_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ hQ₀
      (f i p q) (hx i p q) (hxp i p q) o t).2⟩

end SymPlGH.Evaluation.Ordinary.Palette
