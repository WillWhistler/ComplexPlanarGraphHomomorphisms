module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXComponents
public import SymPlGH.Evaluation.Symmetric.PairLabelSupport

/-!
# The pair support of the total grade readers of the odd strands

See Lemmas 17.27 and 17.16. Over the labels of the pairs of a fermion, when the pinned grade readers
of the strand have the pair
supports of their grades and the grades compose along the group law, the pinned total grade reader of an odd strand
has the pair support of its grade (`pinned_readX_pairSupport`), and so do its components at the block points
(`compX_pairSupport`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter CompiledRole LineLetter)

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)} (P : PaletteData L)
  {W : Type} (words : W → List (LineLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {m : ℕ}
  (z : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))) {D : ℕ}
  [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)] (O : OpenedPoints d (R.w (Word.letter (none : PLetter L.period))) D)
  {J₀ : Type} (Pl : PointedLabels d (J₀ × Bool))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

/-- **The total grade reader pinned at a tag has the pair support of its grade**, when the pinned grade readers of
the strand have the pair supports of their grades and the grades compose along the group law. -/
theorem pinned_readX_pairSupport (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {G : Type} [Group G]
    [MulAction G J₀] {gtr : Fin D → G} (hσ : ∀ g h, gtr (add g h) = gtr h * gtr g)
    (hA : ∀ t, Pl.PairLabelSupport (R.pinned O (stateReadA P words) t) fun a => gtr t • a) (o : Bool) (k : Fin D) :
    Pl.PairLabelSupport (R.pinned O (stateReadX P words o) k) fun a => gtr k • a := by
  rw [stateReadX_pinned_routed P words R O o hpass hc hadd k]
  refine PointedLabels.PairLabelSupport.smul (PointedLabels.PairLabelSupport.conj
    (PointedLabels.PairLabelSupport.sum _ fun gh hgh => ?_) _ _) c
  have hk : add gh.1 gh.2 = k := (Finset.mem_filter.mp hgh).2
  have he : (fun a : J₀ => gtr k • a) = (fun a : J₀ => gtr gh.2 • a) ∘ fun a : J₀ => gtr gh.1 • a := by
    funext a
    rw [← hk, hσ, Function.comp_apply, mul_smul]
  rw [he]
  exact PointedLabels.PairLabelSupport.tensor (hA gh.1) (hA gh.2)

/-- **The components have the pair support of their grade.** -/
theorem compX_pairSupport (hpass : PassLiteral P words R O αA (stateCodePassage P words αA)) {c : ℂ}
    (hc : c ≠ 0) {add : Fin D → Fin D → Fin D} (hadd : AddPassLiteral P words R O c add) {G : Type} [Group G]
    [MulAction G J₀] {gtr : Fin D → G} (hσ : ∀ g h, gtr (add g h) = gtr h * gtr g)
    (hA : ∀ t, Pl.PairLabelSupport (R.pinned O (stateReadA P words) t) fun a => gtr t • a)
    (a : ℂ) (o : Bool) (k : Fin D) (i j : Fin m) :
    Pl.PairLabelSupport (compX P words R z O c a o k i j) fun x => gtr k • x := by
  have h := (pinned_readX_pairSupport P words R O Pl hpass hc hadd hσ hA o k).conj
    (𝟙 _) (d.adjoint (leftActX P words R o (z i)) ≫ d.adjoint (splitActX P words R o (z j)))
  rw [Category.id_comp] at h
  exact h.smul _

end SymPlGH.Evaluation.Ordinary.Palette
