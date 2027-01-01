module

public import SymPlGH.Evaluation.Odd.Record.ExchangeRegularReading
public import SymPlGH.Evaluation.Odd.Fine.RangePassMember

@[expose] public section

attribute [local simp] Function.swap

/-!
# The ordinary carrier of the witnesses at the second position (Lemma 15.16)

Lemma 15.16 for two lifts of shores of one sort, and the padding in its proof (the restricted full-frame padded
passage reduces to the ordinary passage), at the second position `b`: a frame member `N` from the frame beside `D Z` to
the frame beside `Z D` reading the supported padded passage of a passage `F`, and a member `E` reading the range
projection of an isometry `jZ : Z → F(Zb)`, restricted through an isometry `ι` onto the
range of `E`. The laws of `N` and `E` enter in the forms of the identities of `ExchangePadWitness`.

* `regularReads_mul_tensor`, `exchPadRange_mul_frame`: a member reading a supported map carries the frame coordinates,
  `N J_{uv} kj = J_{vu} jk c` and `E J = J` for `J = J_Zb jZ` (the forms of `fullMember_mul_tensor` and
  `padRangeMember_mul_rangeFrame` with the witness explicit);
* `exchPadPass_restrict`: **The restriction identity at `b`**, `c^A (1 ⊗ J_T) = (J_T ⊗ 1) P' [padPass χ χ' F] Pᴴ` for
  `c^A = rangePass c_D N ι` and `J_T = ιᴴ J`, `P`, `P'` the free presentations of the cut of `D`;
  `exchPadPass_reduce`: every unitary passage of
  coordinate spaces with the matrix of the padded square reduces to `c^A` along `J_Tᴴ`;
* `exchCarrier_unitary`, `exchCarrier_blocks`: `c^A` is unitary from the Gram identities of `N` and `E² = E`, and has
  checkerboard block projections from the COPY, unit and support identities of `N` (Lemma 13.4);
* `exchCarrier_scaledMem`, `exchRange_wire`: over palette frame data, `c^A` is a scaled member at the range chart `J ι`
  and the identity of the range of `E` is a member there.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Carrier

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

/-- **A member reading a supported passage carries the frame coordinates** (Lemma 15.16, the padded passage at the
full frame): for `c : D ⊗ Z → Z ⊗ D` and an isometry `kj` of `D ⊗ Z`, a member `N` reading `kjᴴ c jk` satisfies
`N J_{uv} kj = J_{vu} jk c`. -/
theorem regularReads_mul_tensor {u v : Word L} {D Z : BimCat (Fine.cornerRefFrobenius hV)}
    (kj : D ⊗ Z ⟶ Words.real (Fine.letterRead R hV hp P pass) (.tensor u v))
    (jk : Z ⊗ D ⟶ Words.real (Fine.letterRead R hV hp P pass) (.tensor v u)) (c : D ⊗ Z ⟶ Z ⊗ D)
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor v u)) (F.Tup sort × Fine.wordTy Y (.tensor u v)) ℂ}
    (hN : Fine.RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint kj ≫ c ≫ jk) N)
    (hkj : kj ≫ BimCat.bimMonoidalDagger.adjoint kj = 𝟙 _) :
    N * (Fine.wordFrameIncl R hV hp P pass (.tensor u v) * BimCat.mat kj) =
      Fine.wordFrameIncl R hV hp P pass (.tensor v u) * BimCat.mat jk * BimCat.mat c := by
  obtain ⟨-, rN, hb, e⟩ := hN
  have hkj1 : BimCat.mat (BimCat.bimMonoidalDagger.adjoint kj) * BimCat.mat kj = 1 := by
    rw [← BimCat.mat_comp, hkj, BimCat.mat_id]
  rw [← Matrix.mul_assoc, Fine.mul_wordFrameIncl rN e]
  show Fine.wordFrameIncl R hV hp P pass (.tensor v u) *
    BimCat.mat (BimCat.bimMonoidalDagger.adjoint kj ≫ c ≫ jk) * BimCat.mat kj = _
  rw [BimCat.mat_comp, BimCat.mat_comp]
  simp only [Matrix.mul_assoc]
  rw [hkj1, Matrix.mul_one]

/-- **A member reading the range projection of an isometry fixes its frame coordinates**: `E J = J` for
`J = J_w jZ`. -/
theorem exchPadRange_mul_frame {w : Word L} {Z : BimCat (Fine.cornerRefFrobenius hV)}
    (jZ : Z ⟶ Words.real (Fine.letterRead R hV hp P pass) w)
    {E : Matrix (F.Tup sort × Fine.wordTy Y w) (F.Tup sort × Fine.wordTy Y w) ℂ}
    (hE : Fine.RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint jZ ≫ jZ) E)
    (hjZ : jZ ≫ BimCat.bimMonoidalDagger.adjoint jZ = 𝟙 Z) :
    E * (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ) =
      Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ := by
  obtain ⟨-, rE, hb, e⟩ := hE
  have h1 : BimCat.mat (BimCat.bimMonoidalDagger.adjoint jZ) * BimCat.mat jZ = 1 := by
    rw [← BimCat.mat_comp, hjZ, BimCat.mat_id]
  rw [← Matrix.mul_assoc, Fine.mul_wordFrameIncl rE e, BimCat.mat_comp, Matrix.mul_assoc, Matrix.mul_assoc, h1,
    Matrix.mul_one]

/-- **The padded passage at the second position** (Lemma 15.16, the padding): on the range of `E` through an isometry
`ι`, the restricted full-frame passage `c^A` of a member `N` reading the supported passage `(kD ⊗ jZ)ᴴ c (jZ ⊗ kD)`
satisfies `c^A (1 ⊗ J_T) = (J_T ⊗ 1) (P' c Pᴴ)`, `J_T = ιᴴ J_w jZ`, when `E` reads the range projection of `jZ` and the
left free presentation `P` of the cut is a coisometry (`Fine.wordFrameIncl_tensor_left`, `regularReads_mul_tensor`,
`Fine.wordFrameIncl_tensor_right`, `Fine.rangePass_present`). -/
theorem exchPadPass_restrict {u w : Word L} {Dd Z : BimCat (Fine.cornerRefFrobenius hV)}
    (kD : Dd ⟶ Words.real (Fine.letterRead R hV hp P pass) u)
    (jZ : Z ⟶ Words.real (Fine.letterRead R hV hp P pass) w) (c : Dd ⊗ Z ⟶ Z ⊗ Dd)
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor w u)) (F.Tup sort × Fine.wordTy Y (.tensor u w)) ℂ}
    {E : Matrix (F.Tup sort × Fine.wordTy Y w) (F.Tup sort × Fine.wordTy Y w) ℂ}
    (hN : Fine.RegularReads R hV hp P pass B (u := .tensor u w) (v := .tensor w u)
      (BimCat.bimMonoidalDagger.adjoint (kD ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ kD)) N)
    (hE : Fine.RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint jZ ≫ jZ) E)
    (hkD : kD ≫ BimCat.bimMonoidalDagger.adjoint kD = 𝟙 Dd) (hjZ : jZ ≫ BimCat.bimMonoidalDagger.adjoint jZ = 𝟙 Z)
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y w) K ℂ} (range : ι * ιᴴ = E)
    (hPl : Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) (kD ≫ (Fine.wordIso R hV hp P pass u).hom) *
      (Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) (kD ≫ (Fine.wordIso R hV hp P pass u).hom))ᴴ = 1) :
    Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι *
        ((1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ) ⊗ₖ
          (ιᴴ * (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ))) =
      ((ιᴴ * (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ)) ⊗ₖ
          (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) *
        (Fine.presentCutRight R hV hp (Fine.wordCar P u) Z (pass u) (kD ≫ (Fine.wordIso R hV hp P pass u).hom) *
          Fine.balMat c *
          (Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) (kD ≫ (Fine.wordIso R hV hp P pass u).hom))ᴴ) :=
  Fine.rangePass_present
    ((congrArg (fun X => N * X) (Fine.wordFrameIncl_tensor_left kD jZ (kD ⊗ₘ jZ) rfl).symm).trans
      ((regularReads_mul_tensor (u := u) (v := w) (kD ⊗ₘ jZ) (jZ ⊗ₘ kD) c hN
          (tensor_isometry BimCat.bimMonoidalDagger hkD hjZ)).trans
        (congrArg (fun X => X * BimCat.mat c) (Fine.wordFrameIncl_tensor_right kD jZ (jZ ⊗ₘ kD) rfl))))
    hPl (exchPadRange_mul_frame jZ hE hjZ) range

/-- **The restricted full-frame passage is unitary** when the Gram identities of `N` hold and `E` is idempotent
(`Fine.rangePass_unitary`). -/
theorem exchCarrier_unitary {u w : Word L}
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor w u)) (F.Tup sort × Fine.wordTy Y (.tensor u w)) ℂ}
    {E : Matrix (F.Tup sort × Fine.wordTy Y w) (F.Tup sort × Fine.wordTy Y w) ℂ} (hE : E * E = E)
    (gram : Nᴴ * N = Fine.ltensorMat (F.framePassage (Fine.wordCar P u) sort) E)
    (cogram : N * Nᴴ = Fine.rtensorMat E (Fine.wordTy Y u))
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y w) K ℂ} (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = E) :
    (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι)ᴴ *
        Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι = 1 ∧
      Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι *
        (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι)ᴴ = 1 :=
  Fine.rangePass_unitary (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P u).magic (sort i)).1 hE gram cogram
    iso range

/-- **The checkerboard block projections of the restricted full-frame passage** (Lemma 13.4): a unitary passage
natural for the COPY product and the uniform unit of the strand, from the COPY, unit and support identities of `N`. -/
theorem exchCarrier_blocks {u w : Word L}
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor w u)) (F.Tup sort × Fine.wordTy Y (.tensor u w)) ℂ}
    {E : Matrix (F.Tup sort × Fine.wordTy Y w) (F.Tup sort × Fine.wordTy Y w) ℂ} (hE : E * E = E)
    (gram : Nᴴ * N = Fine.ltensorMat (F.framePassage (Fine.wordCar P u) sort) E)
    (cogram : N * Nᴴ = Fine.rtensorMat E (Fine.wordTy Y u))
    (copy : Fine.CopyMember (F.framePassage (Fine.wordCar P u) sort) (coordinateCopy (C := Fine.wordTy Y u))ᴴ
      (F.framePassage (Fine.wordCar P w) sort) N)
    (unit : Fine.UnitMember (F.framePassage (Fine.wordCar P w) sort) N E) (supp : Fine.RangeSupported E N)
    (hM : ∀ t, Fine.CarrierMagic ((Fine.wordCar P u).pass t))
    (hrow : ∀ t, Fine.CarrierRowUnit ((Fine.wordCar P u).pass t))
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y w) K ℂ} (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = E) :
    CheckerboardBlockProjections (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι) :=
  checkerboardBlockProjections_of_copyNatural _ (exchCarrier_unitary hE gram cogram iso range).1
    (exchCarrier_unitary hE gram cogram iso range).2
    (Fine.rangePass_copyNatural (F.framePassage (Fine.wordCar P u) sort)
      (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P u).magic (sort i)).1
      (F.framePassage ((Fine.wordCar P u).tensor (Fine.wordCar P u)) sort)
      (fun A C => CodeFamily.passageBlock_framePassage_tensor _ _ A C) _
      (fun A C => Fine.framePassage_hom_block (CodeFamily.Carrier.hom_copy_of_carrierMagic _ hM).adjoint sort A C)
      (F.framePassage (Fine.wordCar P w) sort)
      (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P w).magic (sort i)).2 N copy E supp ι iso range)
    (Fine.rangePass_unit (F.framePassage (Fine.wordCar P u) sort)
      (Fine.carrierRowUnit_cablePass (fun i => (Fine.wordCar P u).pass (sort i)) fun i => hrow (sort i))
      (F.framePassage (Fine.wordCar P w) sort)
      (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P w).magic (sort i)).2 N E unit ι iso range)

/-- **The ordinary passage reduces to the restricted full-frame passage at the second position** (Lemma 15.16, the
padding, in adjoint form): every unitary passage `m` of coordinate spaces whose matrix is the padded square `P' c Pᴴ`,
read through the cut `ι'` of the base word of `D` (the comparison of `kD` with the opening), reduces to `c^A` along the
adjoint of `J_T = ιᴴ J_w jZ`. -/
theorem exchPadPass_reduce {u w : Word L} {Dd Z : BimCat (Fine.cornerRefFrobenius hV)}
    (kD : Dd ⟶ Words.real (Fine.letterRead R hV hp P pass) u)
    (jZ : Z ⟶ Words.real (Fine.letterRead R hV hp P pass) w) (c : Dd ⊗ Z ⟶ Z ⊗ Dd)
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor w u)) (F.Tup sort × Fine.wordTy Y (.tensor u w)) ℂ}
    {E : Matrix (F.Tup sort × Fine.wordTy Y w) (F.Tup sort × Fine.wordTy Y w) ℂ}
    (hN : Fine.RegularReads R hV hp P pass B (u := .tensor u w) (v := .tensor w u)
      (BimCat.bimMonoidalDagger.adjoint (kD ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ kD)) N)
    (hE : Fine.RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint jZ ≫ jZ) E)
    (hkD : kD ≫ BimCat.bimMonoidalDagger.adjoint kD = 𝟙 Dd) (hjZ : jZ ≫ BimCat.bimMonoidalDagger.adjoint jZ = 𝟙 Z)
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y w) K ℂ} (range : ι * ιᴴ = E)
    (ι' : Dd ⟶ Fine.FO R hV hp (Fine.wordCar P u) (pass u)) (hι : kD ≫ (Fine.wordIso R hV hp P pass u).hom = ι')
    (hPl : Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) ι' *
      (Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) ι')ᴴ = 1)
    (hun : (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι)ᴴ *
        Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι = 1 ∧
      Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι *
        (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι)ᴴ = 1)
    (m : SymPlGH.Evaluation.Odd.Structure.Passage SymPlGH.Evaluation.Frames.Coord.dagger
      (⟨Fine.wordTy Y u⟩ : SymPlGH.Evaluation.Frames.Coord) (⟨Z.bim.ι⟩ : SymPlGH.Evaluation.Frames.Coord))
    (hm : SymPlGH.Evaluation.Frames.Coord.mat m.map =
      Fine.presentCutRight R hV hp (Fine.wordCar P u) Z (pass u) ι' * Fine.balMat c *
        (Fine.presentCut R hV hp (Fine.wordCar P u) Z (pass u) ι')ᴴ) :
    Detectors.CarrierReduces m.map
      (Detectors.matPassage (Fine.rangePass (F.framePassage (Fine.wordCar P u) sort) N ι) hun).map
      (SymPlGH.Evaluation.Frames.Coord.dagger.adjoint
        (SymPlGH.Evaluation.Frames.Coord.ofMat (X := ⟨Z.bim.ι⟩) (Y := ⟨K⟩)
          (ιᴴ * (Fine.wordFrameIncl R hV hp P pass w * BimCat.mat jZ)))) := by
  subst hι
  have hC := congrArg SymPlGH.Evaluation.Frames.Coord.mat m.unitary_right
  rw [SymPlGH.Evaluation.Frames.Coord.mat_comp, Detectors.mat_dagger_adjoint, SymPlGH.Evaluation.Frames.Coord.mat_id,
    hm] at hC
  have e := (Fine.rangePass_reduce_adj (exchPadPass_restrict kD jZ c hN hE hkD hjZ range hPl) hun.1 hC).symm
  rw [← hm] at e
  exact SymPlGH.Evaluation.Frames.Coord.hom_ext e

end Carrier

section Palette

open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator

variable {q : ℕ} {Pr : Presentation q q} {Pal : ResiduePalette Pr}
  {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
  (D : Fine.PaletteFrameData Pal F Y) {n : ℕ} (sort : Fin (n + 2) → σ) {P : ∀ a, F.Carrier (Y a)}

/-- **The restricted full-frame passage is a scaled member** at the range chart `J ι` (Lemma 15.16, Step 1), for members
`N` and `E` of the exact bank of the palette (`PaletteFrameData.rangePass_scaledMem`). -/
theorem exchCarrier_scaledMem (adj : Pal.AdjointClosed) (hP : D.SlotPasses P) (w u : Word L)
    {N : Matrix (F.Tup sort × Fine.wordTy Y (.tensor u w)) (F.Tup sort × Fine.wordTy Y (.tensor w u)) ℂ}
    (hN : N ∈ D.bank sort (.tensor w u) (.tensor u w))
    {E : Matrix (F.Tup sort × Fine.wordTy Y u) (F.Tup sort × Fine.wordTy Y u) ℂ} (hE : E ∈ D.bank sort u u)
    {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y u) K ℂ} (range : ι * ιᴴ = E) :
    Fine.rangePass (F.framePassage (Fine.wordCar P w) sort) N ι ∈ Pal.ScaledMem
      (Fin.append (D.palShores w) (D.fullShores sort u)) (Fin.append (D.fullShores sort u) (D.palShores w))
      (Fin.append (D.palCurrents w) (D.fullCurrents sort u)) (Fin.append (D.fullCurrents sort u) (D.palCurrents w))
      (orderedProductChart (D.palChart w) (D.fullChart sort u * ι))
      (orderedProductChart (D.fullChart sort u * ι) (D.palChart w)) :=
  D.rangePass_scaledMem sort adj hP w u (D.bank_subset_mem sort hN) hE range

/-- **The identity of the range of a member projection is a member at the range chart** `J ι`. -/
theorem exchRange_wire {u : Word L} {E : Matrix (F.Tup sort × Fine.wordTy Y u) (F.Tup sort × Fine.wordTy Y u) ℂ}
    (hE : E ∈ D.bank sort u u) {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y u) K ℂ} (range : ι * ιᴴ = E) :
    (1 : Matrix K K ℂ) ∈ Pal.currentCodeMapBank (D.fullShores sort u) (D.fullShores sort u) (D.fullCurrents sort u)
      (D.fullCurrents sort u) (D.fullChart sort u * ι) (D.fullChart sort u * ι) := by
  rw [← range] at hE
  exact Pal.currentCodeMapBank_rangeWire hE

end Palette

end SymPlGH.Evaluation.Odd.Record
