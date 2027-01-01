module

public import SymPlGH.Evaluation.Ordinary.ProbeFixedCode
public import SymPlGH.Evaluation.Ordinary.Palette.LineVecData
public import SymPlGH.Evaluation.Ordinary.ProbePinchNatural
public import SymPlGH.Evaluation.Ordinary.ProbeOddLift
public import SymPlGH.Evaluation.Ordinary.ClassChargeCommute

@[expose] public section

attribute [local simp] Function.swap

/-!
# An extra passed by the aggregate probe has a bent letter shift

See Section 17. For an extra `g : X → Y` of a
realized first opening of an ordinary sheet whose matrix `m` is passed by the aggregate probe, the
vector `vec m = (m ⊗ 1) Ω_X` is passed as well (the cup is generated), so the blocks of the passage of
the strand past it lie in the code (`stateBlocks_of_pinchPasses`, any multiple: `stateBlocks_of_pinchPasses'`).
Then the passage reads through the code and the extra is its vector followed by the nested cap, which
is the bent letter shift of the grade shift (`pinchBentShift`). If every extra is passed by the aggregate
probe, the total-grade-one block of every strand word passes every extra (`zeroGradePasses_of_pinch`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Symmetric SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Symmetric.CodeOpeningData SymPlGH.Evaluation.Ordinary.ZeroGrade
open CategoryTheory OrderedCoordinateMatrix Matrix
open scoped BigOperators Matrix Kronecker

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

section Blocks

variable {n : ℕ} {D : TriangleData n} {C : CodeAtoms (Fin n)}

/-- **The blocks of any state passed by the aggregate probe lie in the code.** -/
theorem stateBlocks_of_pinchPasses' (transpose : ∀ a, (C.P a)ᵀ ∈ C.code) {Z : Word Unit}
    {t : cI D (codePK C) Z → ℂ}
    (hp : ProjPasses D (codePK C) (pinchChannel C) (X := .empty) (Y := Z) (Matrix.of fun z (_ : Unit) => t z))
    (y : cI D (codePK C) Z) : cableBlock (wordCable D (codePK C) Z) t y ∈ C.code := by
  by_cases hs : ∃ x, t x ≠ 0
  · obtain ⟨x, hx⟩ := hs
    set k := Palette.normScalar t
    have hk : k ≠ 0 := Palette.normScalar_ne_zero t hx
    have hp' : ProjPasses D (codePK C) (pinchChannel C) (X := .empty) (Y := Z)
        (Matrix.of fun z (_ : Unit) => k * t z) := by
      have e : (Matrix.of fun z (_ : Unit) => k * t z) = k • (Matrix.of fun z (_ : Unit) => t z) := by
        ext z u; rfl
      rw [e]
      exact hp.smul' k
    have hb := stateBlocks_of_pinchPasses transpose (Palette.normScalar_norm t hx) hp' y
    have e2 : cableBlock (wordCable D (codePK C) Z) (fun x => k * t x) y =
        k • cableBlock (wordCable D (codePK C) Z) t y := cableBlock_smul _ _ _
    rw [e2] at hb
    have e : cableBlock (wordCable D (codePK C) Z) t y =
        k⁻¹ • (k • cableBlock (wordCable D (codePK C) Z) t y) := by
      rw [smul_smul, inv_mul_cancel₀ hk, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ hb
  · push Not at hs
    have e : cableBlock (wordCable D (codePK C) Z) t y = 0 := by
      ext i j
      simp [cableBlock, cableW, hs]
    rw [e]
    exact Submodule.zero_mem _

end Blocks

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  (L : OrdinaryLift fun x y => ι (M x y))

section Shift

variable (hdiag : ∀ a, L.core a a = 1) (scale : L.scale = 1) (frt : OrdinaryFRT M) {n : ℕ} {x₀ : Fin n}
  (R : CodeRealization (liftTypedFamily L hdiag scale frt) (liftCodeOpeningInput L hdiag scale frt)
    n x₀)
  (χ : R.toData.ComponentDatum) (G : R.toData.OpenedGrades χ)

local notation "Wc" => wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))

/-- **An extra with a bent state whose passage blocks lie in the code has a letter shift**
(for Lemma 17.16). -/
def codeBentShift {X Y : Word Unit} (g : χ.ext.E X Y) {Z : Word Unit}
    (s : Index (fun _ : Unit => L.order) Z → ℂ)
    (hs : (Matrix.of fun z (_ : Unit) => s z) ∈
      (extendAlphabet (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))) χ.ext.E χ.ext.t).homSpan .empty Z)
    (κ : Word.Mat (fun _ : Unit => L.order) (.tensor Z X) Y)
    (hκ : κ ∈ (codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))).homSpan (.tensor Z X) Y)
    (bend : χ.ext.t g = κ * (((Matrix.of fun z (_ : Unit) => s z) ⊗ₖ
      (1 : Matrix (Index (fun _ : Unit => L.order) X) (Index (fun _ : Unit => L.order) X) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Index (fun _ : Unit => L.order) X) Unit))ᴴ))
    (hW : ∀ z, cableBlock (Wc Z) s z ∈ (codeAtomsOf (liftCodeModel L frt)).code) : BentShift χ G g :=
  bentShiftOfReading₁ χ G (lift_readerActionKin L hdiag scale frt R G) g
    (Matrix.of fun z (_ : Unit) => s z) hs κ hκ bend
    (bentPassage (triangleDataOfLift L hdiag) (codeAtomsOf (liftCodeModel L frt)) Z s)
    (bentPassage_mem _ _ Z s hs ((liftTypedFamily L hdiag scale frt).passage.mem (.letter ()) Z))
    (by
      rw [lift_cross_eq, lift_reader_eq]
      exact passage_reads _ _ Z s hW)

/-- **An extra passed by the aggregate probe has a bent letter shift** (for Lemma 17.16). -/
def pinchBentShift {X Y : Word Unit} (g : χ.ext.E X Y)
    (hp : ProjPasses (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (pinchChannel (codeAtomsOf (liftCodeModel L frt))) (X := X) (Y := Y) (χ.ext.t g)) :
    BentShift χ G g := by
  let D := (liftTypedFamily L hdiag scale frt).duals
  let F₁ := codeAlphabet (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
  let F := extendAlphabet F₁ χ.ext.E χ.ext.t
  let v := vecStateM (χ.ext.t g) (D.equiv X)
  have hv : v ∈ F.homSpan .empty (.tensor Y (D.word X)) := by
    have hc := homSpan_le_extend (E := χ.ext.E) (t := χ.ext.t) _ _ (D.coev_mem' X)
    exact F.comp_mem hc (F.tensor_mem (extra_mem g) (F.one_mem _))
  have hκ : vecUnbendM (IY := Index (fun _ : Unit => L.order) Y) (D.equiv X) ∈
      F₁.homSpan (.tensor (.tensor Y (D.word X)) X) Y :=
    F₁.comp_mem (F₁.comp_mem (F₁.assoc_mem _ _ _) (F₁.tensor_mem (F₁.one_mem Y) (D.ev_mem' X)))
      (F₁.unitR_mem Y)
  have hc : ProjPasses (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (pinchChannel (codeAtomsOf (liftCodeModel L frt)))
      (X := .empty) (Y := .tensor X (D.word X)) (coevM (D.equiv X)) :=
    projPasses_of_natural _ (lift_natR L hdiag scale frt (D.coev_mem' X))
  have hpv0 := hc.comp (hp.tensor_right (D.word X))
  have ev : (Matrix.of fun z (_ : Unit) => v z ()) = v := by ext z u; rfl
  have hpv : ProjPasses (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (pinchChannel (codeAtomsOf (liftCodeModel L frt)))
      (X := .empty) (Y := .tensor Y (D.word X)) (Matrix.of fun z (_ : Unit) => v z ()) := by
    rw [ev]; exact hpv0
  have hW : ∀ z, cableBlock (wordCable (triangleDataOfLift L hdiag) (codePK (codeAtomsOf (liftCodeModel L frt)))
      (.tensor Y (D.word X))) (fun z => v z ()) z ∈ (codeAtomsOf (liftCodeModel L frt)).code :=
    fun z => stateBlocks_of_pinchPasses' (liftAtoms_transpose L frt) hpv z
  refine codeBentShift L hdiag scale frt R χ G g (Z := .tensor Y (D.word X)) (fun z => v z ())
    ?_ (vecUnbendM (D.equiv X)) hκ ?_ hW
  · exact (congrArg (· ∈ F.homSpan .empty (.tensor Y (D.word X))) ev).mpr hv
  · exact (vec_bend _ _).trans (congrArg (fun S => vecUnbendM (D.equiv X) *
      ((S ⊗ₖ (1 : Matrix (Index (fun _ : Unit => L.order) X) (Index (fun _ : Unit => L.order) X) ℂ)) *
        (ofEquiv (Equiv.uniqueProd (Index (fun _ : Unit => L.order) X) Unit))ᴴ)) ev.symm)

/-- **hZ from the aggregate probe** (Lemmas 17.7, 17.9 and 17.16): if
the aggregate probe passes every extra, the total-grade-one block of every strand word passes every
extra. -/
theorem zeroGradePasses_of_pinch
    (hp : ∀ {X Y : Word Unit} (g : χ.ext.E X Y), ProjPasses (triangleDataOfLift L hdiag)
      (codePK (codeAtomsOf (liftCodeModel L frt))) (pinchChannel (codeAtomsOf (liftCodeModel L frt)))
      (X := X) (Y := Y) (χ.ext.t g)) :
    ZeroGradePasses χ G :=
  zeroGradePasses_of_bent χ G (crossQ₂_tensor χ) (crossQ₂_empty χ) (crossQ₂_right χ)
    (fun g => pinchBentShift L hdiag scale frt R χ G g (hp g))

end Shift

end SymPlGH.Evaluation.Ordinary
