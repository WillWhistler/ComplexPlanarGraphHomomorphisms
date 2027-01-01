module

public import SymPlGH.Paper.Section15ConjExchOpened
public import SymPlGH.Paper.Section15CentreBridge
public import SymPlGH.Paper.Section15PairsOfLoopsFineCut

/-!
# Lemma 15.66: the opened conjugate exchange is realizable at the centre-refined cut

At a corner `K` of the numbered centre-refined reference, the opened conjugate exchange `ū_{p,l}` of two fine strands
is realizable along the chain (Lemma 15.17(b)): it is natural for the passages of the fine strands (Lemma 13.9, the
third strand passing the pair), and the passages of the opened words are natural for its matrix, through the centre
(Lemma 13.9, the pair passing the host, cabled over the two letters of the host).

* `FineCut.cExchC`, `FineCut.opens_exchC`: the conjugate exchange on the carriers, and the opening;
* `hostPass_natural_of_cableC`: the passage of `H` through `A ⊗ B` is natural for `T`, from the naturality of the pair;
* `FineCut.zStrand_exchConj'`: the successive passage of the centre through two fine strands is natural for `ū`;
* `FineCut.CentreCorner.exchC_passNatural`, **`FineCut.CentreCorner.nat_exchC`**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine.FineCut

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open scoped Kronecker

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} (c : FineCut d)

/-- **The conjugate exchange `ū_{p',p}` of two fine strands** on the carriers. -/
def cExchC (p' p : Bool) : c.cw (.tensor (.letter p') (.letter p)) ⟶ c.cw (.tensor (.letter p) (.letter p')) :=
  PassedCarrier.ofMat ((d.exch p' p).map (starRingEnd ℂ)) (d.exchConj_hom p' p)

/-- The opened conjugate exchange of the letters `p'` and `p` opens to the carrier map `cExchC p' p`. -/
theorem opens_exchC (p' p : Bool) :
    c.Op (A := ⟨.letter p'⟩ ⊗ ⟨.letter p⟩) (B := ⟨.letter p⟩ ⊗ ⟨.letter p'⟩)
      (d.openedExchC c.R c.hV c.hp c.pass p' p) (c.cExchC p' p) :=
  atomCore_conj _ _ rfl

end SymPlGH.Evaluation.Odd.Fine.FineCut

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

section Cable

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

variable {H A B : C} (SA : A ⊗ H ⟶ H ⊗ A) (SB : B ⊗ H ⟶ H ⊗ B) (T : A ⊗ B ⟶ B ⊗ A)

/-- **The passage of `H` through `A ⊗ B` is natural for `T`**, the cable of the inverse passages, from the
naturality for `T` of the passage of the pair `A ⊗ B` through `H`. -/
theorem hostPass_natural_of_cableC (hT : T ≫ D.adjoint T = 𝟙 _) (hT' : D.adjoint T ≫ T = 𝟙 _)
    (hp : ((α_ A B H).hom ≫ (A ◁ SB) ≫ (α_ A H B).inv ≫ (SA ▷ B) ≫ (α_ H A B).hom) ≫ (H ◁ T) =
      (T ▷ H) ≫ (α_ B A H).hom ≫ (B ◁ SA) ≫ (α_ B H A).inv ≫ (SB ▷ A) ≫ (α_ H B A).hom) :
    (H ◁ T) ≫ cablePass' (D.adjoint SB) (D.adjoint SA) =
      cablePass' (D.adjoint SA) (D.adjoint SB) ≫ (T ▷ H) := by
  have eAB : D.adjoint (cablePass' (D.adjoint SA) (D.adjoint SB)) =
      (α_ A B H).hom ≫ (A ◁ SB) ≫ (α_ A H B).inv ≫ (SA ▷ B) ≫ (α_ H A B).hom := by
    rw [cable_adjoint, D.adjoint_adjoint, D.adjoint_adjoint]
  have eBA : D.adjoint (cablePass' (D.adjoint SB) (D.adjoint SA)) =
      (α_ B A H).hom ≫ (B ◁ SA) ≫ (α_ B H A).inv ≫ (SB ▷ A) ≫ (α_ H B A).hom := by
    rw [cable_adjoint, D.adjoint_adjoint, D.adjoint_adjoint]
  rw [← eAB, ← eBA] at hp
  have ha := congrArg D.adjoint hp
  simp only [D.adjoint_comp, D.adjoint_adjoint, D.adjoint_whiskerLeft, D.adjoint_whiskerRight] at ha
  have e1 : cablePass' (D.adjoint SA) (D.adjoint SB) =
      (H ◁ T) ≫ cablePass' (D.adjoint SB) (D.adjoint SA) ≫ (D.adjoint T ▷ H) := by
    rw [← ha, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hT, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [e1]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight, hT', MonoidalCategory.id_whiskerRight, Category.comp_id]

end Cable

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}
  {d : FineCodeData X CR CL} {c : SymPlGH.Evaluation.Odd.Fine.FineCut d}

namespace FineCut

variable (c)

/-- The conjugate exchange of two fine strands as an arrow of coordinate spaces. -/
abbrev exchCoordC (p l : Bool) : labCoord c p ⊗ labCoord c l ⟶ labCoord c l ⊗ labCoord c p :=
  Coord.ofMat ((d.exch p l).map (starRingEnd ℂ))

/-- **The pair of two fine strands passes the host naturally for their conjugate exchange** (Lemma 13.9, cabled over
the two letters of the host). -/
theorem strandHost_pairC (p l : Bool) :
    ((α_ (labCoord c p) (labCoord c l) (hostCoord c)).hom ≫ (labCoord c p ◁ strandHost c l) ≫
        (α_ (labCoord c p) (hostCoord c) (labCoord c l)).inv ≫ (strandHost c p ▷ labCoord c l) ≫
        (α_ (hostCoord c) (labCoord c p) (labCoord c l)).hom) ≫ (hostCoord c ◁ exchCoordC c p l) =
      (exchCoordC c p l ▷ hostCoord c) ≫ (α_ (labCoord c l) (labCoord c p) (hostCoord c)).hom ≫
        (labCoord c l ◁ strandHost c p) ≫ (α_ (labCoord c l) (hostCoord c) (labCoord c p)).inv ≫
        (strandHost c l ▷ labCoord c p) ≫ (α_ (hostCoord c) (labCoord c l) (labCoord c p)).hom := by
  have hbr := ProbeHalfBraid.successiveCarrier (d.exchConj_braid p l true) (d.exchConj_braid p l false)
  rw [← SymPlGH.Paper.Section15Steps.mat_cPass_eq c p, ← SymPlGH.Paper.Section15Steps.mat_cPass_eq c l] at hbr
  have hnat := (probeHalfBraid_iff_cableNatural _ _ _).mp hbr
  apply Coord.hom_ext
  rw [Coord.mat_comp _ (hostCoord c ◁ exchCoordC c p l), Coord.mat_comp (exchCoordC c p l ▷ hostCoord c),
    coord_cable, coord_cable, Coord.mat_whiskerLeft, Coord.mat_whiskerRight]
  exact hnat.symm

/-- **The passage of the host through two fine strands is natural for their conjugate exchange.** -/
theorem hostStrand_exchC (p l : Bool) :
    (hostCoord c ◁ exchCoordC c p l) ≫ cablePass' (hostStrand c l) (hostStrand c p) =
      cablePass' (hostStrand c p) (hostStrand c l) ≫ (exchCoordC c p l ▷ hostCoord c) :=
  hostPass_natural_of_cableC (D := Coord.dagger) (strandHost c p) (strandHost c l) (exchCoordC c p l)
    (Coord.hom_ext (SymPlGH.Paper.Section15Steps.unitary_map_conj (d.F.exchange p l).iso))
    (Coord.hom_ext (SymPlGH.Paper.Section15Steps.counitary_map_conj (d.F.exchange p l).coiso))
    (strandHost_pairC c p l)

/-- **The successive passage of the centre through two fine strands is natural for their conjugate exchange.** -/
theorem zStrand_exchConj' (p l : Bool) :
    PassNatural (successiveCarrierPassage (zStrand c p) (zStrand c l))
      (successiveCarrierPassage (zStrand c l) (zStrand c p)) ((d.exch p l).map (starRingEnd ℂ)) := by
  rw [PassNatural, ← matrixCarrierNaturality_iff_block]
  have hz := compress_natural_left (D := Coord.dagger) (zIso c) _ _ (exchCoordC c p l) (hostStrand_exchC c p l)
  rw [compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c p) (hostStrand_natZ c l),
    compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c l) (hostStrand_natZ c p)] at hz
  have e := congrArg Coord.mat hz
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, coord_cablePassMat] at e
  exact e

end FineCut

namespace FineCut.CentreCorner

variable (K : FineCut.CentreCorner c)

set_option hygiene false in
local notation "wD" => extWordData c.R c.hV c.hp K.bridgeLetters d.strandCarrier c.pass

/-- The successive passages of two opened letters through the reference are natural for their conjugate exchange. -/
theorem exchC_passNatural (p l : Bool) :
    OpenedCarrierData.PassNatural (wD (.tensor (.letter p) (.letter l))) (wD (.tensor (.letter l) (.letter p)))
      ((d.exch p l).map (starRingEnd ℂ)) := by
  unfold OpenedCarrierData.PassNatural
  have hbase : PassNatural
      (successiveCarrierPassage (d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι)
        (d.codeFamily.compPass (d.strandCarrier l) c.sort c.R.ι))
      (successiveCarrierPassage (d.codeFamily.compPass (d.strandCarrier l) c.sort c.R.ι)
        (d.codeFamily.compPass (d.strandCarrier p) c.sort c.R.ι)) ((d.exch p l).map (starRingEnd ℂ)) := by
    intro a b
    have h := CodeFamily.Carrier.Hom.compPass c.R (d.exchConj_hom p l) a b
    rwa [CodeFamily.compPass_tensor c.R, CodeFamily.compPass_tensor c.R] at h
  have htop := (matrixCarrierNaturality_iff_block _ _ _).mpr
    (stage_pairNatural (D := (FineCut.centreWire c).towerData) (some p) (some l) ((d.exch p l).map (starRingEnd ℂ))
      hbase (FineCut.zStrand_exchConj' c p l) (FineCut.centreWire c).z)
  change successiveCarrierPassage
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt l))
      (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p)) *
      ((1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ) ⊗ₖ
        (d.exch p l).map (starRingEnd ℂ)) =
    ((d.exch p l).map (starRingEnd ℂ) ⊗ₖ
        (1 : Matrix (Fin (FineCut.centreWire c).refDim) (Fin (FineCut.centreWire c).refDim) ℂ)) *
      successiveCarrierPassage
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt p))
        (numberedPass (FineCut.centreWire c).refNumbering ((FineCut.centreWire c).strandAt l))
  rw [← numberedPass_successive _ finNumbering_iso', ← numberedPass_successive _ finNumbering_iso']
  exact numberedPass_carrierNat _ htop

/-- **The opened conjugate exchange of two fine strands is realizable along the chain** into the centre-refined
reference (Lemma 15.17(b)): it is natural for both strands of the cut, and the passages of the opened words are
natural for its matrix. -/
theorem nat_exchC (p l : Bool) : K.bridge.Nat (d.fineLetterPassC c.R c.hV c.hp c.pass p l) :=
  ⟨fun p' => by
    have h := d.fine_braid_letterC c.R c.hV c.hp c.pass p' p l
    rw [← c.crossings_Xs p'] at h
    exact h,
    extNat_of_opens K (c.opens_exchC p l) (K.exchC_passNatural p l)⟩

end FineCut.CentreCorner

end SymPlGH.Paper.Section15
