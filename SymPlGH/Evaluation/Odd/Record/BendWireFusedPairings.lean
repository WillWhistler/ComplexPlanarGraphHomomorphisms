module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellFusedPairCups
public import SymPlGH.Evaluation.Odd.Record.BendWireFused
public import SymPlGH.Evaluation.Odd.Record.Bent.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The nested pairing of `[Wᵛ, W]` at the bent datum with the wire (Lemmas 15.17 and 15.23)

Lemmas 15.17 and 15.23.

The bent datum with the wire has the letters, the duals, the cups and the caps of the datum with the wire, and the
same maps of words. Both fused letters are read on the wire word `[Wᵛ, W]`. So at the bent datum, for every letter `c`
read on `[Wᵛ, W]` together with its dual, the cup of `c` carried by the readings `wireφ` of `c` and of its dual is the
coevaluation of the nested pairing of `[Wᵛ, W]`, the pairing of `Wᵛ` around the pairing of `W`
(`bendWireSelfPairing_coevaluation`; `bendWireFusedPairing_coevaluation` in the form of the side `false` of `W`).
The identities of maps of words (`fusedWireIso_cup`, `fusedSourceIso_cup`) are those of the datum with the wire; the
readings are taken at the bent datum.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix
open SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.TwoSorted
open SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Codes SymPlGH.Even.Record
open PlanarCounting.Statement (ExactFieldPresentation)

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.Rb_3 RNatCell.Notation.lawsb_3 Notation.RL

set_option maxHeartbeats 400000 in
/-- The composite of maps of words at the bent datum is their composite at the datum with the wire. -/
theorem bendWire_ocomp {u v w : List (Fin (X.adjoinWireDatum E false).letters)}
    (g : (X.adjoinWireDatum E false).OMap v w) (f : (X.adjoinWireDatum E false).OMap u v) :
    RecordDatum.ocomp (lawsb) g f = RecordDatum.ocomp (RL) g f :=
  rfl

set_option maxHeartbeats 400000 in
/-- The tensor product of maps of words at the bent datum is the one at the datum with the wire. -/
theorem bendWire_otensor {u v u' v' : List (Fin (X.adjoinWireDatum E false).letters)}
    (g : (X.adjoinWireDatum E false).OMap u v) (f : (X.adjoinWireDatum E false).OMap u' v') :
    RecordDatum.otensor (lawsb) g f = RecordDatum.otensor (RL) g f :=
  rfl

set_option maxHeartbeats 400000 in
/-- The identity of a word at the bent datum is the one at the datum with the wire. -/
theorem bendWire_oid (u : List (Fin (X.adjoinWireDatum E false).letters)) :
    RecordDatum.oid (lawsb) u = RecordDatum.oid (RL) u :=
  rfl

set_option maxHeartbeats 400000 in
/-- The cup of a letter at the bent datum is the one at the datum with the wire. -/
theorem bendWire_ocup (c : Fin (X.adjoinWireDatum E false).letters) :
    RecordDatum.ocup (lawsb) c = RecordDatum.ocup (RL) c :=
  rfl

/-- **The cup of the fused letter of the left shore carried to the wire word is the nested cup**, at the bent datum. -/
theorem bendWire_fusedWireIso_cup :
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (X.fusedWireIso E (RL)) (X.fusedWireIso E (RL)))
        (RecordDatum.ocup (lawsb) _) =
      RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [RecordDatum.wireDual])
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire)
          (RecordDatum.oid (lawsb) [RecordDatum.wire])))
        (RecordDatum.ocup (lawsb) RecordDatum.wireDual) := by
  have h := X.fusedWireIso_cup E (RL)
  have e1 := (X.bendWire_ocomp R E (RecordDatum.otensor (lawsb) (X.fusedWireIso E (RL)) (X.fusedWireIso E (RL)))
    (RecordDatum.ocup (lawsb) _)).trans (congrArg₂ (RecordDatum.ocomp (RL))
      (X.bendWire_otensor R E (X.fusedWireIso E (RL)) (X.fusedWireIso E (RL))) (X.bendWire_ocup R E _))
  have e2 := (X.bendWire_ocomp R E (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [RecordDatum.wireDual])
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire)
          (RecordDatum.oid (lawsb) [RecordDatum.wire]))) (RecordDatum.ocup (lawsb) RecordDatum.wireDual)).trans
    (congrArg₂ (RecordDatum.ocomp (RL)) ((X.bendWire_otensor R E _ _).trans (congrArg₂ (RecordDatum.otensor (RL))
      (X.bendWire_oid R E _) ((X.bendWire_otensor R E _ _).trans (congrArg₂ (RecordDatum.otensor (RL))
        (X.bendWire_ocup R E _) (X.bendWire_oid R E _))))) (X.bendWire_ocup R E _))
  exact e1.trans (h.trans e2.symm)

/-- **The cup of the fused letter of the right shore carried to the wire word is the nested cup**, at the bent datum,
for a unitary source. -/
theorem bendWire_fusedSourceIso_cup {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : U * Uᴴ = 1)
    {UL : Matrix (Fin qP) (Fin qP) X.L.K} (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j) :
    RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (X.fusedSourceIso R E (RL) UL)
        (X.fusedSourceIso R E (RL) UL)) (RecordDatum.ocup (lawsb) _) =
      RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [RecordDatum.wireDual])
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire)
          (RecordDatum.oid (lawsb) [RecordDatum.wire])))
        (RecordDatum.ocup (lawsb) RecordDatum.wireDual) := by
  have h := X.fusedSourceIso_cup R E (RL) hU hUL
  have e1 := (X.bendWire_ocomp R E (RecordDatum.otensor (lawsb) (X.fusedSourceIso R E (RL) UL)
      (X.fusedSourceIso R E (RL) UL)) (RecordDatum.ocup (lawsb) _)).trans (congrArg₂ (RecordDatum.ocomp (RL))
      (X.bendWire_otensor R E (X.fusedSourceIso R E (RL) UL) (X.fusedSourceIso R E (RL) UL)) (X.bendWire_ocup R E _))
  have e2 := (X.bendWire_ocomp R E (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [RecordDatum.wireDual])
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire)
          (RecordDatum.oid (lawsb) [RecordDatum.wire]))) (RecordDatum.ocup (lawsb) RecordDatum.wireDual)).trans
    (congrArg₂ (RecordDatum.ocomp (RL)) ((X.bendWire_otensor R E _ _).trans (congrArg₂ (RecordDatum.otensor (RL))
      (X.bendWire_oid R E _) ((X.bendWire_otensor R E _ _).trans (congrArg₂ (RecordDatum.otensor (RL))
        (X.bendWire_ocup R E _) (X.bendWire_oid R E _))))) (X.bendWire_ocup R E _))
  exact e1.trans (h.trans e2.symm)

/-- **A map of words carrying the cup of a letter to the nested cup carries it to the cup of the nested pairing**, at
the bent datum. -/
theorem bendWire_coevaluation_of_cup {c : Fin (Rb).letters}
    {φ : (Rb).OMap [c] [RecordDatum.wireDual, RecordDatum.wire]}
    {φ' : (Rb).OMap [(Rb).dual c] [RecordDatum.wireDual, RecordDatum.wire]}
    (hφ : (Rb).OBimod (lawsb) φ) (hφ' : (Rb).OBimod (lawsb) φ')
    (hcup : RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) φ φ') (RecordDatum.ocup (lawsb) c) =
      RecordDatum.ocomp (lawsb) (RecordDatum.otensor (lawsb) (RecordDatum.oid (lawsb) [RecordDatum.wireDual])
        (RecordDatum.otensor (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire)
          (RecordDatum.oid (lawsb) [RecordDatum.wire])))
        (RecordDatum.ocup (lawsb) RecordDatum.wireDual)) :
    RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) c) ≫
        (RecordDatum.wordRd (lawsb) φ ⊗ₘ RecordDatum.wordRd (lawsb) φ') =
      RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wireDual) ≫
        (⟨[RecordDatum.wireDual]⟩ : RecordDatum.WordCat (lawsb)) ◁
          (RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) RecordDatum.wire) ▷
            (⟨[RecordDatum.wire]⟩ : RecordDatum.WordCat (lawsb))) := by
  have e1 := RecordDatum.wordRd_ocomp (lawsb) (RecordDatum.obimod_ocup (lawsb) c) (RecordDatum.obimod_otensor hφ hφ')
  have e2 := RecordDatum.wordRd_otensor (lawsb) hφ hφ'
  have e3 := RecordDatum.wordRd_ocomp (lawsb) (RecordDatum.obimod_ocup (lawsb) RecordDatum.wireDual)
    (RecordDatum.obimod_otensor (RecordDatum.obimod_oid (lawsb) [RecordDatum.wireDual])
      (RecordDatum.obimod_otensor (RecordDatum.obimod_ocup (lawsb) RecordDatum.wire)
        (RecordDatum.obimod_oid (lawsb) [RecordDatum.wire])))
  have e4 := RecordDatum.wordRd_otensor (lawsb) (RecordDatum.obimod_oid (lawsb) [RecordDatum.wireDual])
      (RecordDatum.obimod_otensor (RecordDatum.obimod_ocup (lawsb) RecordDatum.wire)
        (RecordDatum.obimod_oid (lawsb) [RecordDatum.wire]))
  have e5 := RecordDatum.wordRd_otensor (lawsb) (RecordDatum.obimod_ocup (lawsb) RecordDatum.wire)
        (RecordDatum.obimod_oid (lawsb) [RecordDatum.wire])
  rw [RecordDatum.wordRd_oid] at e4 e5
  have key := congrArg (RecordDatum.wordRd (lawsb)) hcup
  refine (congrArg (RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) c) ≫ ·) e2.symm).trans
    (e1.symm.trans (key.trans (e3.trans ?_)))
  exact congrArg (RecordDatum.wordRd (lawsb) (RecordDatum.ocup (lawsb) _) ≫ ·) (e4.trans (congrArg (𝟙 _ ⊗ₘ ·) e5))

/-- **The nested pairing of `[Wᵛ, W]` at the bent datum is the cup of a letter read on it carried by the readings**
(Section 15), for a unitary source: the pairing of `Wᵛ` around the pairing of `W` (side `true` of `Wᵛ`). -/
theorem bendWireSelfPairing_coevaluation (snake : (Rb).Snake)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)
    (hφ : (X.adjoinWireDatum E false).OBimod (RL) (X.fusedSourceIso R E (RL) UL))
    (c c' : Fin (Rb).letters) (he : (Rb).dual c = c')
    (h : X.wireFl R E c = [RecordDatum.wireDual, RecordDatum.wire])
    (h' : X.wireFl R E c' = [RecordDatum.wireDual, RecordDatum.wire]) :
    (RecordDatum.fusedSelfPairing (laws := lawsb) RecordDatum.wireDual
        (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wireDual)
        (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wire) true).coevaluation' =
      RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl (congrArg (fun x => [c, x]) he)
          (RecordDatum.ocup (lawsb) c)) ≫
      (RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl h (X.wireφ R E (RL) UL c)) ⊗ₘ
        RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl h' (X.wireφ R E (RL) UL c'))) := by
  have hT := RecordDatum.fusedSelfPairing_coevaluation_true' (laws := lawsb) RecordDatum.wireDual
    (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wireDual)
    (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wire)
  refine hT.trans ?_
  subst he
  revert h h'
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun b => Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) b)
    i) c <;> intro h h'
  · exact absurd (congrArg List.length (show [RecordDatum.wire] = _ from h)) (by simp)
  · exact absurd (congrArg List.length (show [RecordDatum.wireDual] = _ from h)) (by simp)
  · exact (X.bendWire_coevaluation_of_cup R E (X.bendWire_obimod R E (X.obimod_fusedWireIso E (RL)))
      (X.bendWire_obimod R E (X.obimod_fusedWireIso E (RL))) (X.bendWire_fusedWireIso_cup R E)).symm
  · exact (X.bendWire_coevaluation_of_cup R E (X.bendWire_obimod R E hφ) (X.bendWire_obimod R E hφ)
      (X.bendWire_fusedSourceIso_cup R E hU hUL)).symm

end ResolvedChargedData

section Heq

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **Exact pairings of equal objects with the same coevaluation are equal**: the coevaluation of the first followed
by the identifications of the objects is the coevaluation of the second. -/
theorem heq_exactPairing_of_coevaluation {X₁ Y₁ X₂ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂) (P : ExactPairing X₁ Y₁)
    (P' : ExactPairing X₂ Y₂) (h : P.coevaluation' ≫ (eqToHom hX ⊗ₘ eqToHom hY) = P'.coevaluation') : HEq P P' := by
  subst hX hY
  simp only [eqToHom_refl, id_tensorHom_id, Category.comp_id] at h
  exact heq_of_eq (exactPairing_ext_of_coevaluation h)

end Heq

namespace ResolvedChargedData

variable {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr} {D : FramedProductData Pr Rp} {period : ℕ}
  [NeZero period] {σ : Type} [Fintype σ] [DecidableEq σ] {F : FrobCodeFamily σ} {Cd : F.Coords} {k : ℕ}
  (R : Cd.FrameResolution k) {V W : ℕ → F.Carrier (Fin qP)} {letterSort : Fin (2 * period) → σ}
  {pts : ∀ c, SortPoints R.toSlotFrame (letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin qP)}
  (X : ResolvedChargedData D period R.toSlotFrame (R.carrierLetters (frobChargedCarrier period V W)) letterSort
    (pointReaders R.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)

open scoped RNatCell.Notation.Rb_3 RNatCell.Notation.lawsb_3

omit [NeZero period] [Fintype σ] [DecidableEq σ] in
/-- The reading of a map of words cast on its target is the reading followed by the cast. -/
theorem _root_.SymPlGH.Evaluation.Odd.Record.RecordDatum.wordRd_ocast_tgt {L' : ExactFieldPresentation}
    {R₁ : RecordDatum L'} (laws₁ : R₁.Laws)
    {u v v' : List (Fin R₁.letters)} (hv : v = v') (f : R₁.OMap u v) :
    RecordDatum.wordRd laws₁ (RecordDatum.ocast R₁ rfl hv f) =
      RecordDatum.wordRd laws₁ f ≫ eqToHom (congrArg (RecordDatum.WordCat.mk (laws := laws₁)) hv) := by
  subst hv
  rw [eqToHom_refl, Category.comp_id]
  rfl

open scoped Notation.RL

/-- **The carried pairing of two letters read on `[Wᵛ, W]` is the nested pairing of `[Wᵛ, W]`** (Section 15): an
exact pairing of the words of the readings of a letter and of its dual, whose coevaluation is the cup of the letter
carried by the readings, is the pairing of `Wᵛ` around the pairing of `W`. -/
theorem bendWireCarried_heq (snake : (Rb).Snake)
    {U : Matrix (Fin qP) (Fin qP) ℂ} (hU : U * Uᴴ = 1) {UL : Matrix (Fin qP) (Fin qP) X.L.K}
    (hUL : ∀ i j, X.L.complexEmbedding (UL i j) = U i j)
    (hφ : (X.adjoinWireDatum E false).OBimod (RL) (X.fusedSourceIso R E (RL) UL))
    (c c' : Fin (Rb).letters) (he : (Rb).dual c = c')
    (h : X.wireFl R E c = [RecordDatum.wireDual, RecordDatum.wire])
    (h' : X.wireFl R E c' = [RecordDatum.wireDual, RecordDatum.wire])
    {l l' : List (Fin (Rb).letters)} (p : X.wireFl R E c = l) (p' : X.wireFl R E c' = l')
    (P : ExactPairing (⟨l⟩ : RecordDatum.WordCat (lawsb)) ⟨l'⟩)
    (hP : P.coevaluation' = RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl (congrArg (fun x => [c, x]) he)
          (RecordDatum.ocup (lawsb) c)) ≫
      (RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl p (X.wireφ R E (RL) UL c)) ⊗ₘ
        RecordDatum.wordRd (lawsb) (RecordDatum.ocast (Rb) rfl p' (X.wireφ R E (RL) UL c')))) :
    HEq P (RecordDatum.fusedSelfPairing (laws := lawsb) RecordDatum.wireDual
        (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wireDual)
        (RecordDatum.letterSnakePairing (lawsb) snake RecordDatum.wire) true) := by
  subst p p'
  have hS := X.bendWireSelfPairing_coevaluation R E snake hU hUL hφ c c' he h h'
  have eX : (⟨X.wireFl R E c⟩ : RecordDatum.WordCat (lawsb)) =
      ⟨[RecordDatum.fusedX (Rb) RecordDatum.wireDual true, RecordDatum.fusedY (Rb) RecordDatum.wireDual true]⟩ :=
    congrArg (RecordDatum.WordCat.mk (laws := lawsb)) h
  have eY : (⟨X.wireFl R E c'⟩ : RecordDatum.WordCat (lawsb)) =
      ⟨[RecordDatum.fusedX (Rb) RecordDatum.wireDual true, RecordDatum.fusedY (Rb) RecordDatum.wireDual true]⟩ :=
    congrArg (RecordDatum.WordCat.mk (laws := lawsb)) h'
  refine heq_exactPairing_of_coevaluation eX eY P _ ?_
  rw [hS, hP, Category.assoc, tensorHom_comp_tensorHom]
  congr 2
  · exact (RecordDatum.wordRd_ocast_tgt (lawsb) h _).symm
  · exact (RecordDatum.wordRd_ocast_tgt (lawsb) h' _).symm

end ResolvedChargedData

end SymPlGH.Evaluation.Odd.Record
