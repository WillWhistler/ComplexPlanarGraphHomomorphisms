module

public import SymPlGH.Evaluation.Odd.Record.PaddedFrameMembers

/-!
# Regular members reading the maps of the whole frame (Lemma 15.16 and Section 15)

Lemma 15.16 at the ordinary passages, for the supported actual maps of the whole frame; Section 15 (a supported
actual map is the restriction of an actual map to the ranges of actual orthogonal projections at its two ends).

The ranges of the padding stay those of the members opened by the slots before the last two, while the maps they read
are actual over the whole bank. Such a map is read by any regular member of the bank whose compression is its
transport, and compressing that member between the ranges of `E_T`, `E_T'` gives a single scaled member:

* `Fine.exists_regularMember`: **an actual map of opened words has a member of the bank intertwining the frame
  coordinates**, `X J_u = J_v φ`;
* `exists_rangeMember`: a map of ranges whose transport to the base words is actual over the whole bank has a member
  `X` with `X J = J' g` for the frame coordinates of the two ranges;
* `rangeMember_compress`: **the compression `ι'ᴴ X ι` reads the map through the restricted frame coordinates**,
  `J_T'ᴴ (ι'ᴴ X ι) J_T = g`;
* `compress_rangeMember_scaledMem`: the compression is a scaled member between the range charts.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.TwoSorted
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

/-- **An actual map of opened words has a member of the bank intertwining the frame coordinates** (Lemma 15.17 of
the base change, for any regular member whose compression is the transport): `X J_u = J_v φ`. -/
theorem _root_.SymPlGH.Evaluation.Odd.Fine.exists_regularMember {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (Fine.frameAct R hV hp P pass B).actual) :
    ∃ X ∈ B.mem u v, X * Fine.wordFrameIncl R hV hp P pass u =
      Fine.wordFrameIncl R hV hp P pass v * BimCat.mat φ.hom := by
  obtain ⟨g, ⟨hb, X, hX, rX, hgX⟩, e⟩ := hφ
  subst hgX
  exact ⟨X, hX, Fine.mul_wordFrameIncl rX e⟩

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr} {Fd : Fine.PaletteFrameData Pal F Y}
  (hmem : ∀ {u v : Word L} {N : Matrix (F.Tup sort × Fine.wordTy Y v) (F.Tup sort × Fine.wordTy Y u) ℂ},
    N ∈ B.mem u v → N ∈ Fd.mem sort u v)
  (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

variable {Z Z' : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rZ' : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z')

/-- **A map of ranges actual over the whole bank has a member carrying the frame coordinates of the ranges**:
`X J = J' g`, for a map whose transport `j'ᴴ g j` to the base words is actual over the whole bank. -/
theorem exists_rangeMember {g : Z ⟶ Z'}
    (hg : baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ g ≫ rZ'.j) ∈ (Fine.frameAct R hV hp P pass B).actual) :
    ∃ X ∈ B.mem rZ.base rZ'.base, X * rangeFrame rZ = rangeFrame rZ' * BimCat.mat g := by
  obtain ⟨X, hX, e⟩ := Fine.exists_regularMember hg
  refine ⟨X, hX, ?_⟩
  rw [rangeFrame, ← Matrix.mul_assoc, e]
  change Fine.wordFrameIncl R hV hp P pass rZ'.base *
      BimCat.mat (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ g ≫ rZ'.j) * BimCat.mat rZ.j = _
  rw [BimCat.mat_comp, BimCat.mat_comp, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
    rangeLetter_mat_adjoint_mul rZ, Matrix.mul_one, rangeFrame, Matrix.mul_assoc]

/-- **The compression of a member carrying the frame coordinates reads the map** (Lemma 15.16, at the padded passage):
for splittings `ι`, `ι'` of the ranges of `E_T`, `E_T'`, `J_T'ᴴ (ι'ᴴ X ι) J_T = g`, `J_T = ιᴴ J`. -/
theorem rangeMember_compress {g : Z ⟶ Z'}
    {X : Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) (F.Tup sort × Fine.wordTy Y rZ.base) ℂ}
    (hX : X * rangeFrame rZ = rangeFrame rZ' * BimCat.mat g) {K K' : Type} [Fintype K] [Fintype K']
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} {ι' : Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) K' ℂ}
    (range : ι * ιᴴ = padRangeMember B rZ) (range' : ι' * ι'ᴴ = padRangeMember B rZ') :
    (ι'ᴴ * rangeFrame rZ')ᴴ * (ι'ᴴ * X * ι) * (ιᴴ * rangeFrame rZ) = BimCat.mat g := by
  have hE : (rangeFrame rZ')ᴴ * (ι' * ι'ᴴ) = (rangeFrame rZ')ᴴ := by
    have e : (ι' * ι'ᴴ)ᴴ = ι' * ι'ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
    rw [← e, ← conjTranspose_mul, range', padRangeMember_mul_rangeFrame]
  calc (ι'ᴴ * rangeFrame rZ')ᴴ * (ι'ᴴ * X * ι) * (ιᴴ * rangeFrame rZ)
      = ((rangeFrame rZ')ᴴ * (ι' * ι'ᴴ)) * X * ((ι * ιᴴ) * rangeFrame rZ) := by
        rw [conjTranspose_mul, conjTranspose_conjTranspose]
        simp only [Matrix.mul_assoc]
    _ = BimCat.mat g := by
        rw [hE, range, padRangeMember_mul_rangeFrame, Matrix.mul_assoc, hX, ← Matrix.mul_assoc,
          rangeFrame_isometry, Matrix.one_mul]

/-- **An empty range of `E_T` leaves no coordinates on the range**: the restricted frame coordinates `J_T = ιᴴ J` are an
isometry, so a range through an isometry from an empty space has no coordinates. -/
theorem isEmpty_of_restrictFrame {K : Type} [Fintype K] [IsEmpty K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} (range : ι * ιᴴ = padRangeMember B rZ) :
    IsEmpty Z.bim.ι := by
  refine ⟨fun z => ?_⟩
  have h := congrFun (congrFun (restrictFrame_isometry rZ range) z) z
  simp [Matrix.mul_apply] at h

include hmem hcard hA h_vv in
/-- **The compression `ι'ᴴ X ι` of a member of the bank is a scaled member** between the range charts. -/
theorem compress_rangeMember_scaledMem
    {X : Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) (F.Tup sort × Fine.wordTy Y rZ.base) ℂ}
    (hX : X ∈ B.mem rZ.base rZ'.base)
    {K K' : Type} [Fintype K] [DecidableEq K] [Nonempty K] [Fintype K'] [DecidableEq K'] [Nonempty K']
    {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ} {ι' : Matrix (F.Tup sort × Fine.wordTy Y rZ'.base) K' ℂ}
    (iso : ιᴴ * ι = 1) (iso' : ι'ᴴ * ι' = 1) (range : ι * ιᴴ = padRangeMember B rZ)
    (range' : ι' * ι'ᴴ = padRangeMember B rZ') :
    ι'ᴴ * X * ι ∈ Pal.ScaledMem (Fd.fullShores sort rZ.base) (Fd.fullShores sort rZ'.base)
      (Fd.fullCurrents sort rZ.base) (Fd.fullCurrents sort rZ'.base) (Fd.fullChart sort rZ.base * ι)
      (Fd.fullChart sort rZ'.base * ι') := by
  have h := hmem hX
  have pi := padRangeMember_mem hmem hcard hA h_vv rZ iso range
  rw [← range] at pi
  have pi' := padRangeMember_mem hmem hcard hA h_vv rZ' iso' range'
  rw [← range'] at pi'
  have h1 := ResiduePalette.scaledMem_rangeIn (Fd.full_iso sort rZ.base) pi h
  have h2 := ResiduePalette.scaledMem_rangeOut (Fd.full_iso sort rZ'.base) h1 pi'
  rwa [Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Record
