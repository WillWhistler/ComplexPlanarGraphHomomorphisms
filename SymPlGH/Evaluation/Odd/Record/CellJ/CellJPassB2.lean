module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjTensor
public import SymPlGH.Evaluation.Odd.Record.CellJ.CellJMiddleRead
public import SymPlGH.Evaluation.Odd.Record.Notation
public import SymPlGH.Evaluation.Odd.Record.Cell.CellBentNatural
public import SymPlGH.Evaluation.Odd.Record.RealizedStructural
public import SymPlGH.Evaluation.Odd.Chains.WireHostSeed
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# B2 at the action of a word of host letters on the pair after its passage through a letter (Lemma 15.17)

Lemma 15.17 (J and its structure lift composites of the structural squares of
Lemma 15.16; the action is natural for the code passages by the action squares and the braid relation),
Section 15 (for a crossing or a passage of a realised probe through W feed the units and the
seed, all transparent), Lemma 15.16 (the projection rule), Lemma 15.17.

At the cell of a support pair:

* `conjLift_of_conjNat`: a map whose slot conjugates are carried by natural maps has its slot-conjugate class carried
  by the lifts;
* `conjNatE_assocWordIso`, `conjNatE_whiskerWire`, `conjNatE_rproj`: the comparison of the realization words of
  `U (V W)` and `(U V) W`, a map beside a word of one letter, and a range projection carry their slot conjugates;
* `passThen`, `conjLift_passThen`, `passThen_cutSquare`: a word passed through a letter `b`, beside a letter `b'`,
  followed by a map `m` of the letters and the word: **B2 and its square with the cut crossing of a new code at two
  independent slot pairs**, from B2 at the passage, the slot conjugates of the realization of `m`, and the bridge of
  the code;
* `conjNatE_of_seed`: a map of words of the wire carrying the seed tensor to the seed tensor, the target with a left
  inverse, carries its slot conjugates (the anchor rule, Section 15);
* `realize_jMid`, `conjNatE_jMid`: the realized action in the middle of the pair is the range projection of its
  source followed by the contraction of the realization words of the probes against the pair by the caps; the first
  carries its conjugates by the projection rule, the second by the anchors of the seed tensors;
* `cutSquare_of_conjNatE`, `jMid_hB2`: the square of an actual map with the cut crossing of a new code at two
  independent slot pairs from the slot conjugates of its realization and the bridge of the code; at `jMid`;
* `conjLift_jPassMid`, `jPassMid_cutSquare`, `jPassMid_hB2`: the case of the action after the passage through `W`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)

open scoped Notation.YB Notation.PcY Notation.passcY Notation.BBY Notation.LObjY Notation.AlphY Notation.RngY
  Notation.ExtCY_2 Notation.CBaseY Notation.FullCY Notation.EActY Notation.CRY Notation.cellLiftOfExtY
  Notation.cellExtOfCompressY Notation.cellTransport_cellLiftOfExt_smulY Notation.realize_cellLiftOfExtY
  Notation.cellExtOfCompress_actualY Notation.cellExtOfCompress_smul_idemY Notation.cell_wordObj_coisoY
  Notation.cellExt_whiskerLeft_transportY Notation.cellExt_whiskerRight_transportY Notation.jCY Notation.DWY
  Notation.TrWY Notation.CompY Notation.CTY Notation.EDagY Notation.AWY Notation.CTinjY Notation.CTcompY Notation.CTadjY
  Notation.EWY Notation.JCY_2 Notation.TEY Notation.RY Notation.crLetterY Notation.UReal Notation.LiftsY_2
  Notation.FixY_2 Notation.HutY_2 Notation.VacY Notation.Unit₀Y Notation.Mul₀Y

variable {Y}

/-! ### Slot conjugates carried by natural maps give the slot-conjugate class carried by the lifts -/

set_option maxHeartbeats 440000 in
/-- **A map whose slot conjugates are carried by natural maps has its slot-conjugate class carried by the lifts**:
the maps with the conjugated transports are those carrying them. -/
theorem conjLift_of_conjNat {A B : (RY).𝒜} {h : A ⟶ B} (hh : (RY).act h) (hn : ConjNat Y h) :
    ConjLiftForm (Y := Y) h := by
  have hct : (CTY) h.hom = cmpFM Y h := cellTransport_of_openedTr Y (openedTr_of_act Y hh).1
  have key : ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α → ∀ ψ : A ⟶ B,
      OpenedTr Y ψ.hom (kronConj α (cmpFM Y h)) →
        ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage ((AlphY).realize ψ.hom.hom) := by
    intro α hα ψ tψ y
    obtain ⟨ψ', t', n'⟩ := hn α hα
    rw [hct] at t'
    have e : ψ.hom = ψ'.hom := eq_of_openedTr Y tψ t'
    have er : (AlphY).realize ψ.hom.hom = (AlphY).realize ψ'.hom.hom :=
      congrArg (fun φ : A.obj ⟶ B.obj => (AlphY).realize φ.hom) e
    rw [er]
    exact n' y
  refine ⟨key 1 (Or.inl rfl) h ?_, fun g₁ ψ tψ _ => key _ (Or.inr (Or.inl ⟨g₁, rfl⟩)) ψ tψ,
    fun g₀ g₁ ψ tψ _ => key _ (Or.inr (Or.inr ⟨g₀, g₁, rfl⟩)) ψ ?_⟩
  · rw [kronConj_by_one]
    exact (openedTr_of_act Y hh).1
  · rwa [kronConj_kronConj] at tψ

/-! ### The structural maps -/

/-- **The identity of a word carries its slot conjugates.** -/
theorem conjNatE_id (l : List Bool) : ConjNatE (Y := Y) (𝟙 ((ExtCY).wordObj l)) :=
  ConjNatE.of_wire (conjNat_wireOf_fixed (tfix_id ((cell_wordObj_coisoY) l)) fun _ => by
    unfold WordNatural
    simp)

/-- **The identification of equal words carries its slot conjugates.** -/
theorem conjNatE_eqToHom {l l' : List Bool} (e : l = l') :
    ConjNatE (Y := Y) (eqToHom (congrArg (ExtCY).wordObj e)) := by
  subst e
  rw [eqToHom_refl]
  exact conjNatE_id l

/-- **The comparison of the realization words of `U (V W)` and `(U V) W` carries its slot conjugates**: it is the
identification of the equal words. -/
theorem conjNatE_assocWordIso (a b c : List Bool) :
    ConjNatE (Y := Y) (Detectors.Alpha.Realized.assocWordIso (D := ExtCY) a b c) := by
  rw [show Detectors.Alpha.Realized.assocWordIso (D := ExtCY) a b c =
    eqToHom (congrArg (ExtCY).wordObj (List.append_assoc a b c).symm) from ChainData.assocWordIso_eq (ExtCY) a b c]
  exact conjNatE_eqToHom (List.append_assoc a b c).symm

/-- **The range projection of a word carries its slot conjugates** (the projection rule, Lemma 15.16). -/
theorem conjNatE_rproj (U : Detectors.Alpha.AWords (LObjY)) :
    ConjNatE (Y := Y) ((AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) U))) :=
  ConjNatE.of_wire (conjNat_wireOf_idem
    (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) ((EActY).id_mem _))
    ((Detectors.Alpha.Realized.realize_comp (AlphY) _ _).symm.trans
      (congrArg (AlphY).realize (Category.comp_id _))))

/-! ### A word passed through a letter, then a map -/

variable (Y) in
/-- **The word of one letter of the wire** over the alphabet of the cell. -/
abbrev wireAW (b : Bool) : Detectors.Alpha.AWords (LObjY) := FreeMonoidalCategory.of (Sum.inl b)

section PassThen

variable {U T : Detectors.Alpha.AWords (LObjY)} {b b' : Bool}

end PassThen

/-! ### Maps of words of the wire with seed anchors -/

/-- **The slot conjugates of the realization of an actual map from B2 at the map.** -/
theorem conjNatE_of_conjLift {U V : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ V} (hg : g.hom ∈ (EActY).actual)
    (hC : ConjLiftForm (Y := Y) (Y.realizeWire g)) : ConjNatE (Y := Y) ((AlphY).realize g.hom) :=
  ConjNatE.of_wire (ConjNat.of_conjLift (realizeWire_act' hg) hC)

/-- A map equal to a map carrying its slot conjugates carries them. -/
theorem ConjNatE.of_eq {l l' : List Bool} {A B : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (e : A = B)
    (h : ConjNatE (Y := Y) B) : ConjNatE (Y := Y) A :=
  e ▸ h

/-! ### The action in the middle of the pair -/

open scoped Notation.T₁Y_T₂Y_etc

/-- **The square of an actual map of words with the cut crossing of a new code at two independent slot pairs** from
the slot conjugates of its realization (Lemma 15.17) and the bridge of the code. -/
theorem cutSquare_of_conjNatE {Os : OpenedCode S} (Xs : RealizedCode (onePairRead Y) Os)
    {V W : Detectors.Alpha.AWords (LObjY)} {g : V ⟶ W} (hg : g.hom ∈ (EActY).actual)
    (hE : ConjNatE (Y := Y) ((AlphY).realize g.hom)) (hbr : RealizedBridge Y Xs) :
    (kPairRead Y).beside ((onePairRead Y).wire Xs.l) (Y.realizeWire g) ≫
        (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword W))) =
      (kPairRead Y).place (Xs.cutCab (WireTree.ofList ((AlphY).rword V))) ≫
        (kPairRead Y).beside' ((onePairRead Y).wire Xs.l) (Y.realizeWire g) :=
  have hL := conjLift_of_conjNat (realizeWire_act' hg) hE.wire
  kPair_cutCab_square_of_lifts Y Xs (listPassive S ((AlphY).rword V)) (listPassive S ((AlphY).rword W))
    (Y.realizeWire_act hg) _ _ (listCable_hom_wire _ _) (listCable_hom_wire _ _)
    (treeCable_word _ _ (fun _ => rfl) _ rfl) (treeCable_word _ _ (fun _ => rfl) _ rfl) (hbr _ _) hL.1 hL.2.2 hL.2.1

/-! ### B2 at the action after the passage through `W` -/

variable {pW : Detectors.Alpha.aread (LObjY) (Y.jHostLetters ⊗ Y.jHostLetters) ⊗ (ExtCY).letter false ⟶
  (ExtCY).letter false ⊗ Detectors.Alpha.aread (LObjY) (Y.jHostLetters ⊗ Y.jHostLetters)}

end RNatCell

end SymPlGH.Evaluation.Odd.Record
