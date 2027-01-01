module

public import SymPlGH.Paper.Section15CentreBridgeReaders
public import SymPlGH.Paper.Section15CentreHost
public import SymPlGH.Paper.Section15CarriedVacuum

@[expose] public section

attribute [local simp] Function.swap

/-!
# The word bridge into the centre-refined cut

At a corner `K` of the numbered centre-refined reference:

* `FineCut.CentreCorner.hU`: the corner `V'` lies under the image of the corner of the fine cut;
* `FineCut.CentreCorner.htie`: the passages of the opened strand letters are tied to the compressed
  strand passages along the chain;
* `FineCut.CentreCorner.bridge`: the word bridge of the fine strands into the opened strand letters at the
  corner, the realizations along the chain of the maps natural for both strands of the cut;
* `FineCut.CentreCorner.bridge_map`, `FineCut.CentreCorner.bridge_map_mat`: the realization of a map is the
  refined map of its reading, read through the openings of the words; its matrix is `refineMat`;
* `FineCut.CentreCorner.eT_host`, `FineCut.CentreCorner.eT_hostSq`: the openings of the host word and of the
  word of two hosts are the opened host and the opened tensor product of two opened hosts.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

section Exchange

/-- **Naturality in numbered coordinates**: a carrier naturality square read through a numbering of the
reference. -/
theorem numberedPass_carrierNat {Xr : Type} [Fintype Xr] [DecidableEq Xr] {k' : ℕ} (ι : Matrix Xr (Fin k') ℂ)
    {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {p : Matrix (Y × Xr) (Xr × Y) ℂ} {q : Matrix (Z × Xr) (Xr × Z) ℂ} {M : Matrix Z Y ℂ}
    (h : q * ((1 : Matrix Xr Xr ℂ) ⊗ₖ M) = (M ⊗ₖ (1 : Matrix Xr Xr ℂ)) * p) :
    numberedPass ι q * ((1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ M) =
      (M ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ)) * numberedPass ι p := by
  unfold numberedPass
  have e1 : (ι ⊗ₖ (1 : Matrix Z Z ℂ)) * ((1 : Matrix (Fin k') (Fin k') ℂ) ⊗ₖ M) =
      ((1 : Matrix Xr Xr ℂ) ⊗ₖ M) * (ι ⊗ₖ (1 : Matrix Y Y ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  have e2 : ((1 : Matrix Z Z ℂ) ⊗ₖ ιᴴ) * (M ⊗ₖ (1 : Matrix Xr Xr ℂ)) =
      (M ⊗ₖ (1 : Matrix (Fin k') (Fin k') ℂ)) * ((1 : Matrix Y Y ℂ) ⊗ₖ ιᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, Matrix.mul_assoc _ q, h, ← Matrix.mul_assoc, e2]
  simp only [Matrix.mul_assoc]

/-- **A cable of two natural passages is natural.** -/
theorem PassNatural.cable {U U' Y Z : Type} [Fintype U] [DecidableEq U] [Fintype U'] [DecidableEq U']
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    {p : Matrix (Y × U) (U × Y) ℂ} {q : Matrix (Z × U) (U × Z) ℂ} {p' : Matrix (Y × U') (U' × Y) ℂ}
    {q' : Matrix (Z × U') (U' × Z) ℂ} {M : Matrix Z Y ℂ} (h : PassNatural p q M) (h' : PassNatural p' q' M) :
    PassNatural (successiveCablePassage p p') (successiveCablePassage q q') M := by
  rintro ⟨a, a'⟩ ⟨b, b'⟩
  rw [passageBlock_successiveCablePassage, passageBlock_successiveCablePassage, Matrix.mul_assoc, h' a' b',
    ← Matrix.mul_assoc, h a b, Matrix.mul_assoc]

/-- **Naturality of a pair of letter passages at every stage of the tower**, from the base and the passages
through the algebra. -/
theorem stage_pairNatural {D : CentreTowerData} (a b : D.L)
    (M : Matrix ((D.ℓ₀ b).Y × (D.ℓ₀ a).Y) ((D.ℓ₀ a).Y × (D.ℓ₀ b).Y) ℂ)
    (hbase : PassNatural (successiveCarrierPassage (D.ℓ₀ a).c (D.ℓ₀ b).c)
      (successiveCarrierPassage (D.ℓ₀ b).c (D.ℓ₀ a).c) M)
    (hwire : PassNatural (successiveCarrierPassage (D.pass a).cN (D.pass b).cN)
      (successiveCarrierPassage (D.pass b).cN (D.pass a).cN) M) :
    ∀ n, PassNatural (successiveCarrierPassage ((D.stage n).c a) ((D.stage n).c b))
      (successiveCarrierPassage ((D.stage n).c b) ((D.stage n).c a)) M
  | 0 => hbase
  | n + 1 => by
      have ih := stage_pairNatural a b M hbase hwire n
      change PassNatural (successiveCarrierPassage (successiveCablePassage ((D.stage n).c a) (D.pass a).cN)
          (successiveCablePassage ((D.stage n).c b) (D.pass b).cN))
        (successiveCarrierPassage (successiveCablePassage ((D.stage n).c b) (D.pass b).cN)
          (successiveCablePassage ((D.stage n).c a) (D.pass a).cN)) M
      rw [successiveCarrierPassage_successiveCablePassage, successiveCarrierPassage_successiveCablePassage]
      exact PassNatural.cable ih hwire

end Exchange

namespace FineCut

variable (c)

/-- **The braid relation of two fine strands through the host**, on the carriers. -/
theorem cPass_braid' (p l : Bool) :
    (c.cw (.letter p) ◁ c.cPass l SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        c.cPass p (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw (.letter l)) =
      c.cPass p (.tensor (.letter l) SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        (c.cPass l SymPlGH.Evaluation.Odd.Fine.FineCut.hw ▷ c.cw (.letter p)) := by
  have hn := c.crossings.braid p l c.strands.hostObj
  change (c.crossings.Xs p).Natural ((c.crossings.Xs l).pass c.strands.hostObj) at hn
  rw [c.crossings_Xs p, c.crossings_Xs l] at hn
  have h1 := ((c.opens_pass l SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerLeft ⟨.letter p⟩).comp
    (c.opens_pass p (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw (.letter l)))
  have h2 := (c.opens_pass p (.tensor (.letter l) SymPlGH.Evaluation.Odd.Fine.FineCut.hw)).comp
    ((c.opens_pass l SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerRight ⟨.letter p⟩)
  exact Opens.eq c.r_pos h1 h2 hn

/-- The exchange of two fine strands as an arrow of coordinate spaces. -/
abbrev exchCoord' (p l : Bool) : labCoord c p ⊗ labCoord c l ⟶ labCoord c l ⊗ labCoord c p :=
  Coord.ofMat (d.exch p l)

/-- **The successive passage of the centre through two fine strands is natural for their exchange.** -/
theorem zStrand_exch' (p l : Bool) :
    PassNatural (successiveCarrierPassage (zStrand c p) (zStrand c l))
      (successiveCarrierPassage (zStrand c l) (zStrand c p)) (d.exch p l) := by
  have hb : (labCoord c p ◁ strandHost c l) ≫ cablePass' (strandHost c p) (exchCoord' c p l) =
      cablePass' (exchCoord' c p l) (strandHost c p) ≫ (strandHost c l ▷ labCoord c p) :=
    congrArg PassedCarrier.mat (cPass_braid' c p l)
  have hh := hostPass_natural_of_braid (D := Coord.dagger) (strandHost c p) (strandHost c l) (exchCoord' c p l)
    (Coord.hom_ext (d.F.exchange p l).iso) (Coord.hom_ext (d.F.exchange p l).coiso) hb
  rw [PassNatural, ← matrixCarrierNaturality_iff_block]
  have hz := compress_natural_left (D := Coord.dagger) (zIso c) _ _ (exchCoord' c p l) hh
  rw [compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c p) (hostStrand_natZ c l),
    compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c l) (hostStrand_natZ c p)] at hz
  have e := congrArg Coord.mat hz
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, coord_cablePassMat] at e
  exact e

end FineCut

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

/-- **The corner lies under the image of the corner of the fine cut.** -/
theorem hU : ExtUnder (FineCut.centreWire c).centreChain c.V K.V' := by
  set W := FineCut.centreWire c
  set b : Matrix (Fin c.k) Unit ℂ := c.V * c.Vᴴ * c.R.unitCol
  have hb : frobeniusLeftAction (d.codeFamily.compMulOf c.sort c.R.ι) b = c.V * c.Vᴴ :=
    (IntertwinesRightProduct.eq_leftAction c.R.specialDaggerFrobenius.leftUnit (Matrix.mul_one _) c.hp).symm
  have hstar : (frobeniusLeftAction W.refMul (W.centreChain.K * b))ᴴ * W.refUnit = W.centreChain.K * b := by
    rw [← W.centreChain.star b, hb, conjTranspose_mul, conjTranspose_conjTranspose]
  have hadj : (frobeniusLeftAction W.refMul (W.centreChain.K * b))ᴴ =
      frobeniusLeftAction W.refMul (W.centreChain.K * b) := by
    rw [leftAction_conjTranspose W.centreChain.laws, frobeniusPointAdjoint, hstar]
  have e1 : frobeniusLeftAction W.refMul (W.centreChain.K * b) =
      W.refNumberingᴴ * chainCorner W * W.refNumbering := by
    rw [numberedMul_leftAction finNumbering_iso finNumbering_iso']
    change W.refNumberingᴴ * frobeniusLeftAction W.centreRef.m (W.refNumbering * (W.refNumberingᴴ * W.chainAt * b)) *
      W.refNumbering = _
    have e : W.refNumbering * (W.refNumberingᴴ * W.chainAt * b) = W.chainAt * b := by
      simp only [← Matrix.mul_assoc]
      rw [finNumbering_iso', Matrix.one_mul]
    rw [e]
    rfl
  have hu := K.under
  rw [← e1] at hu
  have h2 := congrArg conjTranspose hu
  rw [conjTranspose_mul, hadj, conjTranspose_mul, conjTranspose_conjTranspose] at h2
  unfold ExtUnder
  exact h2

/-- **The passages of the opened strand letters are tied to the compressed strand passages along the chain.** -/
theorem htie (p : Bool) :
    (K.bridgeLetters p).c * ((FineCut.centreWire c).centreChain.K ⊗ₖ
        (1 : Matrix (K.bridgeLetters p).Y (K.bridgeLetters p).Y ℂ)) =
      ((1 : Matrix (K.bridgeLetters p).Y (K.bridgeLetters p).Y ℂ) ⊗ₖ (FineCut.centreWire c).centreChain.K) *
        (show Matrix ((K.bridgeLetters p).Y × Fin c.k) (Fin c.k × (K.bridgeLetters p).Y) ℂ from
          d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι) :=
  (FineCut.centreWire c).numStrandPass_tie p

/-- **The word bridge of the fine strands into the opened strand letters at the corner.** -/
def bridge : c.Bridge K.letters K.hk :=
  extensionBridge (Cn := (FineCut.centreWire c).centreChain) (hV := c.hV) (hp := c.hp) (hV' := K.hV) (hp' := K.hp)
    (Dl := K.bridgeLetters) (P := d.strandCarrier) (pass := c.pass) K.hU K.htie (FineCut.strandScalarClass c)
    c.hk K.hk

set_option hygiene false in
local notation "eT" => extWordIso c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

set_option hygiene false in
local notation "wD" => extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

/-- **The realization of a map of words of the fine strands**: the refined map of its reading, read through the
openings of the words of the opened strand letters. -/
theorem bridge_map {X Z : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} (f : X ⟶ Z)
    (h : K.bridge.Nat f) :
    BalObj.hom (K.bridge.map f h) = (eT X.word).hom ≫
      extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp (D₁ := wD X.word) (D₂ := wD Z.word)
        (openHom f) h.2 ≫ (eT Z.word).inv :=
  rfl

/-- **The matrix of the refined map**: `refineMat` of the matrix of the reading. -/
theorem bridge_map_mat {X Z : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} (f : X ⟶ Z)
    (h : K.bridge.Nat f) :
    BimCat.mat (extRefineBim (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp (D₁ := wD X.word)
        (D₂ := wD Z.word) (openHom f) h.2) =
      refineMat (FineCut.centreWire c).centreChain c.V K.V' (fmat (openHom f)) :=
  rfl

/-- **The opening of the host word is the opened host.** -/
theorem eT_host :
    (eT (.tensor (.letter true) (.letter false))).hom =
      (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom := by
  change ((Iso.refl _).hom ⊗ₘ (Iso.refl _).hom) ≫ _ = _
  rw [Iso.refl_hom, Iso.refl_hom, MonoidalCategory.id_tensorHom_id]
  exact Category.id_comp _

/-- **The opening of the word of two hosts is the opened tensor product of two opened hosts.** -/
theorem eT_hostSq :
    (eT (.tensor (.tensor (.letter true) (.letter false)) (.tensor (.letter true) (.letter false)))).hom =
      ((FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom ⊗ₘ
          (FineCentreWire.hostIso (FineCut.centreWire c) K.hV K.hp K.passing.pass).hom) ≫
        (succTensorIso (FineCentreWire.hostOpened (FineCut.centreWire c) K.hV K.hp K.passing.pass)
          (FineCentreWire.hostOpened (FineCut.centreWire c) K.hV K.hp K.passing.pass)).hom := by
  change ((eT (.tensor (.letter true) (.letter false))).hom ⊗ₘ (eT (.tensor (.letter true) (.letter false))).hom) ≫ _ = _
  rw [eT_host]
  rfl

/-! ### Realizability of the structure maps -/

/-- **A map of words opening a natural map of the carriers is realizable** when the passages of the opened words
are natural for its matrix. -/
theorem extNat_of_opens {X Z : BalObj (carrierLetters c.R c.hV c.hp d.strandCarrier c.pass)} {f : X ⟶ Z}
    {g : wordPassed c.R c.hV c.hp d.strandCarrier c.pass X.word ⟶ wordPassed c.R c.hV c.hp d.strandCarrier c.pass Z.word}
    (h : Opens f g) (hn : OpenedCarrierData.PassNatural (wD X.word) (wD Z.word) (PassedCarrier.mat g)) :
    extNat (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp K.bridgeLetters d.strandCarrier c.pass f := by
  have key := extCutNatural_carrierHom (FineCut.centreWire c).centreChain c.hV c.hp K.hV K.hp
    (passP := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass X.word).pass)
    (passQ := (wordPassed c.R c.hV c.hp d.strandCarrier c.pass Z.word).pass) K.hU (PassedCarrier.nat g) hn
  unfold extNat
  have e : openHom f = carrierHom c.R c.hV c.hp (PassedCarrier.nat g)
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass X.word).pass
      (wordPassed c.R c.hV c.hp d.strandCarrier c.pass Z.word).pass :=
    (openHom_of_opens h).trans (carrierOpening_map g)
  erw [e]
  exact key

/-- The coproduct naturality of the passage of a fine strand through the centre-refined reference, in carrier form. -/
theorem strandAt_copy (p : Bool) :
    (FineCut.centreWire c).strandAt p *
        ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
          (coordinateCopy (C := FineProbeLabel S T p))ᴴ) =
      ((coordinateCopy (C := FineProbeLabel S T p))ᴴ ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ)) *
        successiveCarrierPassage ((FineCut.centreWire c).strandAt p) ((FineCut.centreWire c).strandAt p) :=
  (matrixCarrierNaturality_iff_block _ _ _).mpr
    (passNatural_of_coproduct ((FineCut.centreWire c).centreRef.natLetter (some p)))

/-- The unit naturality of the passage of a fine strand through the centre-refined reference, in carrier form. -/
theorem strandAt_unit (p : Bool) :
    (FineCut.centreWire c).strandAt p *
        ((1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ) ⊗ₖ
          onesCol (FineProbeLabel S T p)) =
      (onesCol (FineProbeLabel S T p) ⊗ₖ
          (1 : Matrix (FineCut.centreWire c).centreRef.X (FineCut.centreWire c).centreRef.X ℂ)) *
        (unitCarrierPassage (H := (FineCut.centreWire c).centreRef.X))ᴴ := by
  set Xc := (FineCut.centreWire c).centreRef.X
  set cp := (FineCut.centreWire c).strandAt p
  set uP : Matrix (Xc × Unit) (Unit × Xc) ℂ := unitCarrierPassage (H := Xc)
  set I1 : Matrix (Xc × FineProbeLabel S T p) (Xc × Unit) ℂ :=
    (1 : Matrix Xc Xc ℂ) ⊗ₖ onesCol (FineProbeLabel S T p)
  set I2 : Matrix (FineProbeLabel S T p × Xc) (Unit × Xc) ℂ :=
    onesCol (FineProbeLabel S T p) ⊗ₖ (1 : Matrix Xc Xc ℂ)
  have h : cpᴴ * I2 = I1 * uP := (FineCut.centreWire c).centreRef.unitLetter (some p)
  have hu : cp * cpᴴ = 1 := (FineCut.centreWire c).centreRef.cu' (some p)
  have hP : uP * uPᴴ = 1 := by
    ext ⟨x, u⟩ ⟨y, u'⟩
    by_cases hxy : x = y <;>
      simp [uP, unitCarrierPassage, Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, hxy]
  have h1 : I2 = cp * (I1 * uP) := by rw [← h, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  calc cp * I1 = cp * I1 * (uP * uPᴴ) := by rw [hP, Matrix.mul_one]
    _ = I2 * uPᴴ := by rw [h1]; simp only [Matrix.mul_assoc]

/-- The numbered unit passage is the unit passage of the numbered reference. -/
theorem numberedPass_unit :
    numberedPass (FineCut.centreWire c).refNumbering
        (unitCarrierPassage (H := (FineCut.centreWire c).centreRef.X))ᴴ =
      extUnitPass (Fin (FineCut.centreWire c).refDim) := by
  have hi := finNumbering_iso (X := (FineCut.centreWire c).centreRef.X)
  ext ⟨u, a⟩ ⟨b, u'⟩
  have e := congrFun (congrFun hi a) b
  simp only [Matrix.mul_apply, Matrix.one_apply] at e
  simp only [numberedPass, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    conjTranspose_apply, unitCarrierPassage, Matrix.submatrix_apply, extUnitPass_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [conjTranspose_apply] at e
  simpa [Fintype.sum_unique, apply_ite (star : ℂ → ℂ)] using e

/-- The passage of the opened letter through the reference is natural for the coordinate product. -/
theorem mul_passNatural (p : Bool) :
    OpenedCarrierData.PassNatural (wD (.tensor (.letter p) (.letter p))) (wD (.letter p))
      (PassedCarrier.mat (c.cMul p)) := by
  unfold OpenedCarrierData.PassNatural
  change numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ
        (coordinateCopy (C := FineProbeLabel S T p))ᴴ) =
    ((coordinateCopy (C := FineProbeLabel S T p))ᴴ ⊗ₖ
        (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      successiveCarrierPassage (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p))
  rw [← numberedPass_successive _ finNumbering_iso']
  exact numberedPass_carrierNat _ (strandAt_copy p)

/-- The passage of the opened letter through the reference is natural for the column of ones. -/
theorem unit_passNatural (p : Bool) :
    OpenedCarrierData.PassNatural (wD .empty) (wD (.letter p)) (PassedCarrier.mat (c.cUnit p)) := by
  unfold OpenedCarrierData.PassNatural
  change numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ
        onesCol (FineProbeLabel S T p)) =
    (onesCol (FineProbeLabel S T p) ⊗ₖ
        (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      extUnitPass (Fin (FineCut.centreWire c).refDim)
  rw [← numberedPass_unit]
  exact numberedPass_carrierNat _ (strandAt_unit p)

/-- The successive passages of two opened letters through the reference are natural for their exchange. -/
theorem exch_passNatural (p l : Bool) :
    OpenedCarrierData.PassNatural (wD (.tensor (.letter p) (.letter l))) (wD (.tensor (.letter l) (.letter p)))
      (d.exch p l) := by
  unfold OpenedCarrierData.PassNatural
  have hbase : PassNatural
      (successiveCarrierPassage (d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι)
        (d.codeFamily.compPass (d.strandCarrier l) c.sort c.R.ι))
      (successiveCarrierPassage (d.codeFamily.compPass (d.strandCarrier l) c.sort c.R.ι)
        (d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι)) (d.exch p l) := by
    intro a b
    have h := CodeFamily.Carrier.Hom.compPass c.R (d.exch_hom p l) a b
    rwa [CodeFamily.compPass_tensor c.R, CodeFamily.compPass_tensor c.R] at h
  have htop := (matrixCarrierNaturality_iff_block _ _ _).mpr
    (stage_pairNatural (D := (FineCut.centreWire c).towerData) (some p) (some l) (d.exch p l) hbase
      (FineCut.zStrand_exch' c p l) (FineCut.centreWire c).z)
  change successiveCarrierPassage
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt l))
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p)) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ d.exch p l) =
    (d.exch p l ⊗ₖ (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      successiveCarrierPassage
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt l))
  rw [← numberedPass_successive _ finNumbering_iso', ← numberedPass_successive _ finNumbering_iso']
  exact numberedPass_carrierNat _ htop

/-- **The structure maps of the fine cut are realizable along the chain** into the centre-refined reference,
given the realizability of the slot projections. -/
theorem realizable (hR : K.ReadersRealizable) : c.Realizable K.bridge where
  mulR := ⟨fun p => c.crossings.natMul p true, extNat_of_opens K (c.opens_mul true) (K.mul_passNatural true)⟩
  unitR := ⟨fun p => c.crossings.natUnit p true, extNat_of_opens K (c.opens_unit true) (K.unit_passNatural true)⟩
  projR a := ⟨fun p => c.crossings.natProj p true a, hR.1 a⟩
  mulL := ⟨fun p => c.crossings.natMul p false, extNat_of_opens K (c.opens_mul false) (K.mul_passNatural false)⟩
  unitL := ⟨fun p => c.crossings.natUnit p false, extNat_of_opens K (c.opens_unit false) (K.unit_passNatural false)⟩
  projL a := ⟨fun p => c.crossings.natProj p false a, hR.2 a⟩
  tau := ⟨fun p => c.crossings.toCutCrossingsCore.strand_natural_τ p,
    extNat_of_opens K c.opens_tau (K.exch_passNatural false true)⟩
  pass p l := ⟨fun p' => c.crossings.braid p' p _, by
    cases p <;> cases l <;> exact extNat_of_opens K (c.opens_pass _ (.letter _)) (K.exch_passNatural _ _)⟩

section Readings

/-- **The carried host product is the realization of the host product.** -/
theorem carried_hostMul_eq (hR : K.ReadersRealizable) :
    (FineCut.carriedStrands (K.realizable hR)).hostMul =
      K.bridge.map c.strands.hostMul (nat_hostMul K.bridge (K.realizable hR).mulR (K.realizable hR).mulL
        (K.realizable hR).tau) :=
  carried_hostMul K.bridge (K.realizable hR).mulR (K.realizable hR).unitR (K.realizable hR).projR
    (K.realizable hR).mulL (K.realizable hR).unitL (K.realizable hR).projL (K.realizable hR).tau

end Readings

end FineCut.CentreCorner




end SymPlGH.Paper.Section15
