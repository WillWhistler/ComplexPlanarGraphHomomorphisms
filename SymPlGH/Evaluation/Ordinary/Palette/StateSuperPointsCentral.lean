module

public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCorners
public import SymPlGH.Evaluation.Ordinary.Palette.StateXOddPoints
public import SymPlGH.Evaluation.Symmetric.SuperPointsCoordAlgebra
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# Central states commute with super points of the read strand

Lemma 17.27 (the block states are central), Lemma 17.16,
Lemma 17.19 and Theorem 17.23.

For super points of the read strand carrying the read product in coordinates, the product of a point and the even
point of an even central coordinate vector is the point of the product in the coordinate superalgebra on either side
(`superEvenPt_comp_lmulA`, `superOddPt_comp_rmulA`), so even central states commute with the even points
(`SuperPoints.prodStates_superEvenPt_comm`) and with the odd points (`SuperPoints.prodWS_superEvenPt_comm`). Points in
the range of a scaled grade pin are fixed by it (`SuperPoints.point_comp_pin`, `SuperPoints.oddPoint_comp_pin`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Symmetric
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar SymPlGH.CopyPartition
open SymPlGH.Algebra.Super (sgn)
open scoped Matrix

universe u v

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear ℂ Q] [MonoidalCategory Q]
  [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  {R : GeneratedReading d (statePalette P words)} {fo : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {V : Fin m' → (fo ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : fo ⊗ fo ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  {η : 𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}
  (hP : SuperPoints d ε Pr U V (mulReadA P words R) η M e) {n : ℕ} (eqv : Fin m ⊕ Fin m' ≃ Fin n) (s : ℂ)
  (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
  (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n)

set_option hygiene false in
local notation "Ac" => SuperPoints.coordAlgebra hP eqv s laws hn

open scoped TypedRecord.Ribbon.Notation.Ec

include hP in
/-- **An even central state commutes with the even points** (Lemma 17.19): `b u = u b` for `b` the even point of an
even central coordinate vector. -/
theorem SuperPoints.prodStates_superEvenPt_comm (hs : s ≠ 0) {x : Fin (Ac).N → ℂ} (hx : (Ac).γ *ᵥ x = x)
    (hc : (Ac).Central x) (i : Fin m) :
    prodStates P words R (superEvenPt U (Ec) s x) (U i) =
      prodStates P words R (U i) (superEvenPt U (Ec) s x) := by
  have hγ := hP.coordAlgebra_γ eqv s laws hn
  have hmulA := hP.coordAlgebra_mul eqv s laws hn
  have hy := γ_evenExt (eqv := Ec) (s := s) hγ (Pi.single i 1)
  have hU : superEvenPt U (Ec) s
      (fun k => Sum.elim (fun i' => s⁻¹ * (Pi.single i (1 : ℂ) : Fin m → ℂ) i') (fun _ => 0) ((Ec).symm k)) = U i := by
    rw [superEvenPt_evenExt (eqv := Ec) (s := s) hs]
    simp [Pi.single_apply]
  have e1 : prodStates P words R (superEvenPt U (Ec) s x) (U i) =
      U i ≫ lmulA P words R (superEvenPt U (Ec) s x) :=
    (point_comp_lmulA _ (U i)).symm
  have e2 : prodStates P words R (U i) (superEvenPt U (Ec) s x) =
      U i ≫ rmulA P words R (superEvenPt U (Ec) s x) := by
    rw [point_comp_rmulA, ← unitors_inv_equal]
    rfl
  rw [e1, e2, ← hU,
    superEvenPt_comp_lmulA (hee := hP.ee) (eqv := Ec) (s := s) (hmulA := hmulA) (hγ := hγ)
    hy hx,
    superEvenPt_comp_rmulA (hee := hP.ee) (eqv := Ec) (s := s) (hmulA := hmulA) (hγ := hγ) hy hx, hc]

include hP in
/-- **An even central state commutes with the odd points** (Lemma 17.19): `w b = b w` for `b` the even point of an
even central coordinate vector. -/
theorem SuperPoints.prodWS_superEvenPt_comm (hs : s ≠ 0) {x : Fin (Ac).N → ℂ} (hx : (Ac).γ *ᵥ x = x)
    (hc : (Ac).Central x) (j : Fin m') :
    prodWS P words R (V j) (superEvenPt U (Ec) s x) =
      prodSW P words R (superEvenPt U (Ec) s x) (V j) := by
  have hγ := hP.coordAlgebra_γ eqv s laws hn
  have hmulA := hP.coordAlgebra_mul eqv s laws hn
  have hy := γ_oddExt (eqv := Ec) (s := s) hγ (Pi.single j 1)
  have hV : superOddPt V (Ec) s
      (fun k => Sum.elim (fun _ => 0) (fun j' => s⁻¹ * (Pi.single j (1 : ℂ) : Fin m' → ℂ) j')
        ((Ec).symm k)) = V j := by
    rw [superOddPt_oddExt (eqv := Ec) (s := s) hs]
    simp [Pi.single_apply]
  have e1 : prodWS P words R (V j) (superEvenPt U (Ec) s x) =
      V j ≫ rmulA P words R (superEvenPt U (Ec) s x) :=
    (point_comp_rmulA _ (V j)).symm
  have e2 : prodSW P words R (superEvenPt U (Ec) s x) (V j) =
      V j ≫ lmulA P words R (superEvenPt U (Ec) s x) :=
    (point_comp_lmulA _ (V j)).symm
  rw [e1, e2, ← hV,
    superOddPt_comp_rmulA (hoe := hP.oe) (eqv := Ec) (s := s) (hmulA := hmulA) (hγ := hγ)
    hy hx,
    superOddPt_comp_lmulA (heo := hP.eo) (eqv := Ec) (s := s) (hmulA := hmulA) (hγ := hγ) hy hx, hc]

end SymPlGH.Evaluation.Ordinary.Palette
