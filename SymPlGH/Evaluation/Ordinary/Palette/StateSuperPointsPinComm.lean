module

public import SymPlGH.Evaluation.Ordinary.Palette.StateXOddItem3
public import SymPlGH.Evaluation.Symmetric.FermionSuperPoints
public import SymPlGH.Evaluation.Symmetric.FermionNeutralCutLift

/-!
# The total grade readers of the odd strands commute with both actions of super points

Theorem 17.23 (the commutation of `E_k` with the left and the right action of `N`); Lemma 17.16;
Lemma 17.27.

Let even points `U` and odd points `V : f → A` of the read strand resolve the reading of `Q₀`, the neutral pin
(`SuperPoints`), where `f` has no points. Then every point lies in the range of the neutral pin. When the even points
pass the crossings of the strand past the odd strands literally and the odd points pass them with a half-braiding of
`f`, the total grade reader of each odd strand commutes with the left and the right action of every point, for grade
factors of the scaled pins: the adjacent actions by item 1 (`pinned_readX_comm_acts_ofF`,
`pinned_readX_comm_adjacentW_ofF`) and the non-adjacent actions by item 3 (`pinned_readX_comm_acts_ofF`,
`pinned_readX_comm_splitActXW_pass_ofF`, `pinned_readX_comm_leftActXW_false_pass_ofF`)
(`SuperPoints.pinned_readX_comm_points`).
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
  {Wd : Type} (words : Wd → List (LineLetter L.period))

local notation "αA" => (Word.letter (some CompiledLetter.even : PLetter L.period))

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) [∀ X Y : Q, FiniteDimensional ℂ (X ⟶ Y)]
  {D : ℕ} (O : OpenedPoints d (R.w (.letter none)) D) {cg : ℂ}
  (HF : GradeFactorsA P words R (fun t => cg • statePinA P words R O t)) {add : Fin D → Fin D → Fin D}
  (hgm : GradedMulR P words R (fun t => cg • statePinA P words R O t) add) (hcomm : ∀ g h, add g h = add h g)
  (hassoc : ∀ g h k, add (add g h) k = add g (add h k)) {e : Fin D} (he : ∀ k, add e k = k)
  (hcancel : ∀ g h k, add g k = add h k → g = h)
  (hpass : PassLiteral P words R O (Word.letter (some CompiledLetter.even : PLetter L.period))
    (stateCodePassage P words (Word.letter (some CompiledLetter.even : PLetter L.period)))) {c : ℂ} (hc : c ≠ 0)
  (hadd : AddPassLiteral P words R O c add)
  (Q₀ : (statePalette P words).homSpan (Word.letter (some CompiledLetter.even : PLetter L.period))
    (Word.letter (some CompiledLetter.even : PLetter L.period))) (hQ : hostA P words Q₀ = P.atoms.P P.atoms.vac)
  (hQ₀ : R.G Q₀ = cg • statePinA P words R O e) {W : Q}

include HF hgm hcomm hassoc he hcancel hpass hc hadd hQ hQ₀ in
/-- **The total grade readers of the odd strands commute with both actions of super points resolving the neutral pin**
(Lemma 17.16 and Theorem 17.23): for every odd strand, the left and the right action of every
even point and of every odd point, when the even points pass the crossings of the strand past the odd strands
literally and the odd points pass them with the half-braiding `β` of their source. -/
theorem SuperPoints.pinned_readX_comm_points {fo : Q} {ε : fo ⊗ fo ≅ 𝟙_ Q} {m m' : ℕ}
    {U : Fin m → (𝟙_ Q ⟶ R.w αA)} {V : Fin m' → (fo ⟶ R.w αA)}
    {μ : R.w αA ⊗ R.w αA ⟶ R.w αA} {η : 𝟙_ Q ⟶ R.w αA}
    {Mc : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {ec : Fin m ⊕ Fin m' → ℂ}
    (hP : SuperPoints d ε (R.G Q₀) U V μ η Mc ec) (h₁f : ∀ g : 𝟙_ Q ⟶ fo, g = 0) (β : HalfBraiding fo)
    (hxp : ∀ i (o : Bool), R.PointPasses (U i)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o)))))
    (hxq : ∀ j (o : Bool), R.OddPointPasses β (V j)
      (R.G (stateLetterCross P words (some CompiledLetter.even) (some (CompiledLetter.odd o))))) :
    (∀ o k i, R.pinned O (stateReadX P words o) k ≫ leftActX P words R o (U i) =
      leftActX P words R o (U i) ≫ R.pinned O (stateReadX P words o) k) ∧
    (∀ o k i, R.pinned O (stateReadX P words o) k ≫ splitActX P words R o (U i) =
      splitActX P words R o (U i) ≫ R.pinned O (stateReadX P words o) k) ∧
    (∀ o k j, (fo ◁ R.pinned O (stateReadX P words o) k) ≫ leftActXW P words R o (V j) =
      leftActXW P words R o (V j) ≫ R.pinned O (stateReadX P words o) k) ∧
    (∀ o k j, (R.pinned O (stateReadX P words o) k ▷ fo) ≫ splitActXW P words R o (V j) =
      splitActXW P words R o (V j) ≫ R.pinned O (stateReadX P words o) k) := by
  have hU : ∀ i, U i ≫ (cg • statePinA P words R O e) = U i := fun i => by
    rw [← hQ₀]; exact hP.U_comp_proj h₁f i
  have hV : ∀ j, V j ≫ (cg • statePinA P words R O e) = V j := fun j => by
    rw [← hQ₀]; exact hP.V_comp_proj (eq_zero_of_adjoint_pointFree d h₁f) j
  have hr : ∀ k, add k e = k := fun k => (hcomm k e).trans (he k)
  have hE := fun i o k => pinned_readX_comm_acts_ofF (P := P) (words := words) (R := R) (O := O) (HF := HF)
    (hgm := hgm) (hcomm := hcomm) (hassoc := hassoc) (he := he) (hcancel := hcancel) (hpass := hpass) (hc := hc)
    (hadd := hadd) (Q₀ := Q₀) (hQ := hQ) (hQ₀ := hQ₀) (U i) (hU i) (hxp i) o k
  have hA := fun j k => pinned_readX_comm_adjacentW_ofF P words R O HF hgm he hr hpass hc hadd (V j) (hV j) k
  refine ⟨fun o k i => (hE i o k).1, fun o k i => (hE i o k).2, fun o k j => ?_, fun o k j => ?_⟩
  · cases o
    · exact pinned_readX_comm_leftActXW_false_pass_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ
        hQ₀ β (V j) (hV j) (hxq j false) k
    · exact (hA j k).1
  · cases o
    · exact (hA j k).2
    · exact pinned_readX_comm_splitActXW_pass_ofF P words R O HF hgm hcomm hassoc he hcancel hpass hc hadd Q₀ hQ
        hQ₀ β (V j) (hV j) (hxq j true) k

end SymPlGH.Evaluation.Ordinary.Palette
