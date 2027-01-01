module

public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutFermionBlockData
public import SymPlGH.Evaluation.Ordinary.Palette.StateSuperCentrePoints
public import SymPlGH.Evaluation.Ordinary.Palette.StateCentreChart
public import SymPlGH.Evaluation.Symmetric.SuperCentrePoints

/-!
# The centre projection at super points of the read strand and its chart

See Lemmas 17.19, 17.16 and 17.26.

At super points of the read strand whose vacuum pin reads as a real multiple of the projection onto the points with
`pzScale c₀^20 = s s̄` and which flip under the read crossing of the strand, the centre projection is supported on the
points, kills the odd points and acts on the even points by the separability operator of the coordinate superalgebra;
so it is the projection onto the normalized graded block points (`SuperPoints.statePZ_eq_superCentre_of_read`, as
`statePZ_eq_centreSum` at the even case). It is then an idempotent self-adjoint matrix with a chart of the record code
letter with algebraic entries (`SuperPoints.exists_zChart_of_read`, as `exists_zChart_of_centre`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.Palette

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Symmetric SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Evaluation.Ordinary.TypedRecord (CompiledLetter LineLetter)
open SymPlGH.Algebra.SuperStar FinSuperStarAlgebra SymPlGH.CopyPartition
open scoped Matrix Kronecker

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M₀ : Matrix (Fin q) (Fin q) K}
  {L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M₀ x y)} {P : PaletteData L}
  {W : Type} {words : W → List (LineLetter L.period)}
  {Q : Type*} {instC : Category Q} {instP : Preadditive Q} {instL : Linear ℂ Q}
  {instM : MonoidalCategory Q} [MonoidalPreadditive Q] [MonoidalLinear ℂ Q] {d : MonoidalDagger Q}
  (R : GeneratedReading d (statePalette P words)) {f : Q} {m m' : ℕ}
  {U : Fin m → (𝟙_ Q ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {Wo : Fin m' → (f ⟶ R.w (Word.letter (some CompiledLetter.even : PLetter L.period)))}
  {ε : f ⊗ f ≅ 𝟙_ Q} {M : Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → Fin m ⊕ Fin m' → ℂ} {e : Fin m ⊕ Fin m' → ℂ}
  {Pr : R.w (Word.letter (some CompiledLetter.even : PLetter L.period)) ⟶
    R.w (Word.letter (some CompiledLetter.even : PLetter L.period))}

/-- **The centre projection at super points of the read strand is the projection onto the normalized graded block
points** (Lemmas 17.19 and 17.16): `P_Z = Σ_l z_l† z_l` for `z_l = D^(-1/2) Σ_n z_l(n) U_n`, at blocks of one
dimension `D`. -/
theorem SuperPoints.statePZ_eq_superCentre_of_read
    (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e) {n : ℕ}
    (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) {c₀ : ℂ}
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj d U Wo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips U Wo (strandCrossRead R)) (hscale : pzScale P * c₀ ^ 20 = s * star s)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) :
    R.G (statePZ P words) = pointsProj d (fun l => centrePt U (evenBlockCoord Zb eqv l) Dk) := by
  have ho : SuperPointsOrth d U Wo := superPointsOrth_of_smul hP.orthU hP.orthV
  have hM : SuperMulCoords d U Wo ε (strandMulRead R) M :=
    superMulCoords_of_closure ho hP.ee hP.eo hP.oe hP.oo
  have hCe := fun b n' => cupCoeff_unitary_even eqv laws hn hs hP.shapeM hP.shapeE b n'
  have hCo := fun b n' => cupCoeff_unitary_odd eqv laws hn hs hP.shapeM hP.shapeE b n'
  have hcan : OddCentreCancels M := fun j k =>
    oddCentre_cancels eqv hs laws hn (hP.parity_mul eqv s) (hP.parity_unit eqv s) hP.shapeM j k
  have h0 : ∀ a b k, M (.inl a) (.inr b) (.inl k) = 0 := fun a b k => by rw [hP.shapeM]; rfl
  have h0' : ∀ a b k, M (.inr a) (.inl b) (.inl k) = 0 := fun a b k => by rw [hP.shapeM]; rfl
  have hγ : ∀ i, (hP.coordAlgebra eqv s laws hn).γ *ᵥ Pi.single (eqv (.inl i)) 1 = Pi.single (eqv (.inl i)) 1 :=
    coordParity_single_even eqv
  exact eq_pointsProj_superCentre (statePZ_superSupport R hpin hc₀ ho hf0) (hP.coordAlgebra_special eqv s laws hn)
    Zb (hP.coordEquiv eqv s laws hn) (κ := 1)
    (fun i => statePZ_superPoint_one R hpin hc₀ ho hf0 hε hM hX e hP.unit hP.shapeE hCe hCo
      (A := hP.coordAlgebra eqv s laws hn) (hP.coordEquiv eqv s laws hn) hs hscale rfl h0 h0' i (hγ i))
    (statePZ_superOdd R hpin hc₀ ho hf0 hε hM hX e hP.unit hP.shapeE hCe hCo hcan) hk rfl

/-- **The centre projection at super points of the read strand has a chart of the record code letter with algebraic
entries** (Lemmas 17.19 and 17.26): it is an idempotent self-adjoint matrix, being read as the projection onto
orthonormal points. -/
theorem SuperPoints.exists_zChart_of_read
    (hP : SuperPoints d ε Pr U Wo (mulReadA P words R) (unitReadA P words R) M e) {n : ℕ}
    (eqv : Fin m ⊕ Fin m' ≃ Fin n) {s : ℂ} (hs : s ≠ 0)
    (laws : SpecialDaggerFrobeniusMatrix (coordMul eqv s M) (colOf (coordUnit eqv s e)) 1)
    (hn : star (coordUnit eqv s e) ⬝ᵥ coordUnit eqv s e = n) (hf0 : ∀ g : 𝟙_ Q ⟶ f, g = 0)
    (hε : d.adjoint ε.hom = ε.inv) {c₀ : ℂ}
    (hpin : R.diag (recordGenMapX P words 0) vacPinDiag = c₀ • superProj d U Wo) (hc₀ : star c₀ = c₀)
    (hX : SuperCrossFlips U Wo (strandCrossRead R)) (hscale : pzScale P * c₀ ^ 20 = s * star s)
    (Zb : (hP.coordAlgebra eqv s laws hn).EvenBlocks) {Dk : ℕ} (hk : ∀ l, Zb.k l = Dk) (hD : Dk ≠ 0) :
    (statePZ P words).1 * (statePZ P words).1 = (statePZ P words).1 ∧
      ∃ Z : ZChart P words, Z.proj = statePZ P words ∧ ∀ r a, IsAlgebraic ℚ (Z.iso r a) := by
  have hPZ := SuperPoints.statePZ_eq_superCentre_of_read R hP eqv hs laws hn hf0 hε hpin hc₀ hX hscale Zb hk
  obtain ⟨hsp, hodd, -, -⟩ := SuperPoints.blockData_of_read R hP eqv s laws hn Zb
  have horth := superCentrePt_orth (SuperPoints.pointsOrth_even R hP) hsp Zb eqv hodd hk hD
  have hidemR : R.G (statePZ P words) ≫ R.G (statePZ P words) = R.G (statePZ P words) := by
    rw [hPZ]
    exact pointsProj_idem (d := d) (u := fun l => centrePt U (evenBlockCoord Zb eqv l) Dk) horth
  have hidem : (statePZ P words).1 * (statePZ P words).1 = (statePZ P words).1 :=
    congrArg Subtype.val (reading_G_injective R ((R.G_comp (statePZ P words) (statePZ P words)).trans hidemR))
  have hadj : (statePZ P words).1ᴴ = (statePZ P words).1 := by
    refine congrArg Subtype.val (reading_G_injective R ((R.G_adjoint (statePZ P words)).trans ?_))
    rw [hPZ]
    exact pointsProj_adjoint d _
  exact ⟨hidem, exists_zChart_algebraic P words (statePZ P words) hidem hadj (statePZ_algebraic P words hidem)⟩

end SymPlGH.Evaluation.Ordinary.Palette
