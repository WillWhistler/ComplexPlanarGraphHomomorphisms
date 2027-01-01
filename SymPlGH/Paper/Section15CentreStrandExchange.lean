module

public import SymPlGH.Paper.Section15CentreHostNatural
public import SymPlGH.Paper.Section15NativeCentre

@[expose] public section

attribute [local simp] Function.swap

/-!
# The passage of the centre through the two fine strands is natural for their exchange

In a monoidal dagger category, let two objects `A`, `B` pass an object `H` (`SA`, `SB`) and let
`T : A ⊗ B → B ⊗ A` be unitary. If `A` passes `H ⊗ B` and `B ⊗ H` naturally for the passage of `B`
(the braid relation of the three), then the passage of `H` through `A ⊗ B` (the cable of the inverse
passages) is natural for `T` (`hostPass_natural_of_braid`). The relation survives the compression of `H`
along an isometry onto a range kept by both passages (`compressPass_cable`, `compress_natural_left`).

At a component of the fine opening, the braid relation of the two fine strands through the host
(`CutCrossingsCore.braid`) opens on the carriers (`strandHost_braid`); compressed to the centre, the
successive passage of the centre through the two strands is natural for their exchange
(`zStrand_exch`), and the passage of the host through the centre carries the coproduct of the host
(`zStrand_host_natLetter`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section15

open CategoryTheory MonoidalCategory Matrix SymPlGH SymPlGH.CopyPartition SymPlGH.TwoSorted
  SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Fine
  SymPlGH.Decision.Spaces.Pair SymPlGH.Even.Record
open scoped Kronecker

section Generic

universe u v

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {D : MonoidalDagger C}

variable {H A B : C} (SA : A ⊗ H ⟶ H ⊗ A) (SB : B ⊗ H ⟶ H ⊗ B) (T : A ⊗ B ⟶ B ⊗ A)

/-- **The pair `A ⊗ B` passes `H` naturally for `T`**, from the braid relation of `A`, `B`, `H`. -/
theorem pairPass_natural_of_braid
    (h : (A ◁ SB) ≫ cablePass' SA T = cablePass' T SA ≫ (SB ▷ A)) :
    ((α_ A B H).hom ≫ (A ◁ SB) ≫ (α_ A H B).inv ≫ (SA ▷ B) ≫ (α_ H A B).hom) ≫ (H ◁ T) =
      (T ▷ H) ≫ (α_ B A H).hom ≫ (B ◁ SA) ≫ (α_ B H A).inv ≫ (SB ▷ A) ≫ (α_ H B A).hom := by
  have h' := congrArg (fun f => (α_ A B H).hom ≫ f ≫ (α_ H B A).hom) h
  simpa only [cablePass', Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_assoc] using h'

/-- **The passage of `H` through `A ⊗ B` is natural for `T`**: the cable of the inverse passages. -/
theorem hostPass_natural_of_braid (hT : T ≫ D.adjoint T = 𝟙 _) (hT' : D.adjoint T ≫ T = 𝟙 _)
    (h : (A ◁ SB) ≫ cablePass' SA T = cablePass' T SA ≫ (SB ▷ A)) :
    (H ◁ T) ≫ cablePass' (D.adjoint SB) (D.adjoint SA) =
      cablePass' (D.adjoint SA) (D.adjoint SB) ≫ (T ▷ H) := by
  have hp := pairPass_natural_of_braid SA SB T h
  have eAB : D.adjoint (cablePass' (D.adjoint SA) (D.adjoint SB)) =
      (α_ A B H).hom ≫ (A ◁ SB) ≫ (α_ A H B).inv ≫ (SA ▷ B) ≫ (α_ H A B).hom := by
    rw [cable_adjoint, D.adjoint_adjoint, D.adjoint_adjoint]
  have eBA : D.adjoint (cablePass' (D.adjoint SB) (D.adjoint SA)) =
      (α_ B A H).hom ≫ (B ◁ SA) ≫ (α_ B H A).inv ≫ (SB ▷ A) ≫ (α_ H B A).hom := by
    rw [cable_adjoint, D.adjoint_adjoint, D.adjoint_adjoint]
  rw [← eAB, ← eBA] at hp
  have ha := congrArg D.adjoint hp
  simp only [D.adjoint_comp, D.adjoint_adjoint, D.adjoint_whiskerLeft, D.adjoint_whiskerRight] at ha
  -- ha : (H ◁ T†) ≫ Q_AB = Q_BA ≫ (T† ▷ H)
  have e1 : cablePass' (D.adjoint SA) (D.adjoint SB) =
      (H ◁ T) ≫ cablePass' (D.adjoint SB) (D.adjoint SA) ≫ (D.adjoint T ▷ H) := by
    rw [← ha, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hT, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  rw [e1]
  simp only [Category.assoc]
  rw [← MonoidalCategory.comp_whiskerRight, hT', MonoidalCategory.id_whiskerRight, Category.comp_id]

variable {N : C} (ι : N ⟶ H)

/-- **The compression of a cable is the cable of the compressions.** -/
theorem compressPass_cable (iso : ι ≫ D.adjoint ι = 𝟙 N) (P : H ⊗ A ⟶ A ⊗ H) (P' : H ⊗ B ⟶ B ⊗ H)
    (nat : ((D.adjoint ι ≫ ι) ▷ A) ≫ P = P ≫ (A ◁ (D.adjoint ι ≫ ι)))
    (nat' : ((D.adjoint ι ≫ ι) ▷ B) ≫ P' = P' ≫ (B ◁ (D.adjoint ι ≫ ι))) :
    compressPass (D := D) (cablePass' P P') ι =
      cablePass' (compressPass (D := D) P ι) (compressPass (D := D) P' ι) := by
  have m := compress_move P ι iso nat
  have m' := compress_move P' ι iso nat'
  unfold compressPass cablePass'
  calc (ι ▷ (A ⊗ B)) ≫ ((α_ H A B).inv ≫ P ▷ B ≫ (α_ A H B).hom ≫ A ◁ P' ≫ (α_ A B H).inv) ≫
        ((A ⊗ B) ◁ D.adjoint ι)
      = (α_ N A B).inv ≫ (((ι ▷ A) ≫ P) ▷ B) ≫ (α_ A H B).hom ≫ A ◁ P' ≫ (α_ A B H).inv ≫
        ((A ⊗ B) ◁ D.adjoint ι) := by monoidal
    _ = (α_ N A B).inv ≫ ((compressPass (D := D) P ι ≫ (A ◁ ι)) ▷ B) ≫ (α_ A H B).hom ≫ A ◁ P' ≫
        (α_ A B H).inv ≫ ((A ⊗ B) ◁ D.adjoint ι) := by rw [m]
    _ = (α_ N A B).inv ≫ (compressPass (D := D) P ι ▷ B) ≫ (α_ A N B).hom ≫ A ◁ ((ι ▷ B) ≫ P') ≫
        (α_ A B H).inv ≫ ((A ⊗ B) ◁ D.adjoint ι) := by monoidal
    _ = (α_ N A B).inv ≫ (compressPass (D := D) P ι ▷ B) ≫ (α_ A N B).hom ≫
        A ◁ (compressPass (D := D) P' ι ≫ (B ◁ ι)) ≫ (α_ A B H).inv ≫ ((A ⊗ B) ◁ D.adjoint ι) := by rw [m']
    _ = (α_ N A B).inv ≫ (compressPass (D := D) P ι ▷ B) ≫ (α_ A N B).hom ≫
        A ◁ compressPass (D := D) P' ι ≫ (α_ A B N).inv ≫ ((A ⊗ B) ◁ (ι ≫ D.adjoint ι)) := by monoidal
    _ = _ := by rw [iso, MonoidalCategory.whiskerLeft_id, Category.comp_id]; rfl

/-- **A natural square in the passed slot survives the compression.** -/
theorem compress_natural_left {L L' : C} (Q : H ⊗ L ⟶ L ⊗ H) (Q' : H ⊗ L' ⟶ L' ⊗ H) (f : L ⟶ L')
    (h : (H ◁ f) ≫ Q' = Q ≫ (f ▷ H)) :
    (N ◁ f) ≫ compressPass (D := D) Q' ι = compressPass (D := D) Q ι ≫ (f ▷ N) := by
  unfold compressPass
  simp only [Category.assoc]
  rw [← Category.assoc (N ◁ f), MonoidalCategory.whisker_exchange, Category.assoc, ← Category.assoc (H ◁ f), h,
    Category.assoc, ← MonoidalCategory.whisker_exchange]

end Generic

variable {q : ℕ} {H : Matrix (Fin q) (Fin q) ℂ} {S T : Finset (Fin q)} {X : SupportFinePalette H S T}
  {CR : MaskedHadamardClassNumbering H S} {CL : MaskedHadamardClassNumbering Hᵀ T}

namespace FineCut

variable {d : FineCodeData X CR CL} (c : SymPlGH.Evaluation.Odd.Fine.FineCut d)

/-- **The braid relation of the two fine strands through the host**, on the carriers: the passage of
`D_L` through the host and `D_R` is natural for the passage of `D_R` through the host. -/
theorem cPass_braid :
    (c.cw (.letter false) ◁ c.cPass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        c.cPass false (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw (.letter true)) =
      c.cPass false (.tensor (.letter true) SymPlGH.Evaluation.Odd.Fine.FineCut.hw) ≫
        (c.cPass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw ▷ c.cw (.letter false)) := by
  have hn := c.crossings.braid false true c.strands.hostObj
  change (c.crossings.Xs false).Natural ((c.crossings.Xs true).pass c.strands.hostObj) at hn
  rw [c.crossings_Xs false, c.crossings_Xs true] at hn
  have h1 := ((c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerLeft ⟨.letter false⟩).comp
    (c.opens_pass false (.tensor SymPlGH.Evaluation.Odd.Fine.FineCut.hw (.letter true)))
  have h2 := (c.opens_pass false (.tensor (.letter true) SymPlGH.Evaluation.Odd.Fine.FineCut.hw)).comp
    ((c.opens_pass true SymPlGH.Evaluation.Odd.Fine.FineCut.hw).whiskerRight ⟨.letter false⟩)
  exact Opens.eq c.r_pos h1 h2 hn

/-- The exchange of the two fine strands as an arrow of coordinate spaces. -/
abbrev exchCoord : labCoord c false ⊗ labCoord c true ⟶ labCoord c true ⊗ labCoord c false :=
  Coord.ofMat (d.exch false true)

/-- **The braid relation of the two fine strands through the host**, native. -/
theorem strandHost_braid :
    (labCoord c false ◁ strandHost c true) ≫ cablePass' (strandHost c false) (exchCoord c) =
      cablePass' (exchCoord c) (strandHost c false) ≫ (strandHost c true ▷ labCoord c false) :=
  congrArg PassedCarrier.mat (cPass_braid c)

/-- **The passage of the host through the two fine strands is natural for their exchange**, native. -/
theorem hostStrand_exch :
    (hostCoord c ◁ exchCoord c) ≫ cablePass' (hostStrand c true) (hostStrand c false) =
      cablePass' (hostStrand c false) (hostStrand c true) ≫ (exchCoord c ▷ hostCoord c) :=
  hostPass_natural_of_braid (D := Coord.dagger) (strandHost c false) (strandHost c true) (exchCoord c)
    (Coord.hom_ext (d.F.exchange false true).iso) (Coord.hom_ext (d.F.exchange false true).coiso)
    (strandHost_braid c)

/-- **The successive passage of the centre through the two fine strands is natural for their
exchange.** -/
theorem zStrand_exch :
    PassNatural (successiveCarrierPassage (zStrand c false) (zStrand c true))
      (successiveCarrierPassage (zStrand c true) (zStrand c false)) (d.exch false true) := by
  rw [PassNatural, ← matrixCarrierNaturality_iff_block]
  have hz := compress_natural_left (D := Coord.dagger) (zIso c) _ _ (exchCoord c) (hostStrand_exch c)
  rw [compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c false) (hostStrand_natZ c true),
    compressPass_cable (zIso c) (zIso_iso c) _ _ (hostStrand_natZ c true) (hostStrand_natZ c false)] at hz
  have e := congrArg Coord.mat hz
  simp only [Coord.mat_comp, Coord.mat_whiskerLeft, Coord.mat_whiskerRight, coord_cablePassMat] at e
  exact e

/-- **The passage of the host through the centre carries the coproduct of the host**, given that the
passages of the centre through the two fine strands carry their coordinate coproducts. -/
theorem zStrand_host_natLetter
    (hs : ∀ p, MatrixPassNatural (zStrand c p)ᴴ (successiveCablePassage (zStrand c p)ᴴ (zStrand c p)ᴴ)
      (coordinateCopy (C := FineProbeLabel S T p))) :
    MatrixPassNatural (successiveCarrierPassage (zStrand c true) (zStrand c false))ᴴ
      (successiveCablePassage (successiveCarrierPassage (zStrand c true) (zStrand c false))ᴴ
        (successiveCarrierPassage (zStrand c true) (zStrand c false))ᴴ) d.hostProductMatᴴ :=
  host_natLetter_of_exch (zStrand c) hs (zStrand_exch c)

end FineCut

end SymPlGH.Paper.Section15
