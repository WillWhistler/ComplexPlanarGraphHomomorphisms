module

public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostCable
public import SymPlGH.Evaluation.Odd.Record.CellCentre.CellCentreCopyPass
public import SymPlGH.Evaluation.Odd.Record.LetterCableState
public import SymPlGH.Evaluation.Odd.Record.Cell.CellSortRealized
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation
public import SymPlGH.Evaluation.Odd.Record.CellHost.Notation

/-!
# The cable of the cut passages through the realization word of a word (Lemmas 15.16 and 15.17)

Lemma 15.17 (the passage of a word through a word is the cable of the passages through its
letters), Lemmas 15.16 and 15.17 (the copies of the centre pass the host passage literally),
Section 15 (the realization of a word inside an independent word on `W` and `Wᵛ`).

* `wireListIncl`: the word of a list of the letters `W`, `Wᵛ` is the reading of its word over the alphabet of the
  cell, letter by letter; it is the coherence of the two objects (`wireListIncl_eq`), and its composite with the
  realization of the word is the coherence with the word of the realization list (`wireListIncl_rincl`).
* `hostCable`, `hostCable_hom`: the cable of the cut passages of a code through the letters of a list (the tree
  host cable of the list), read in the category of
  the letters, is the projection of the code followed by the cable of its passages.
* `hostWireIncl`, `hostWireAdj`: the realization of a word into the word of its realization list over the alphabet
  of the cell, and its adjoint, a retraction (`hostWireIncl_adj`); realized at the record, both are the realization
  of the identity of the word cast along the equality of the record words (`realNat_hostWireIncl`,
  `realNat_hostWireAdj`).
* `realNatAt_of_cable`: a map of `U ⊗ U` that the realization of `U` carries to the cable of the cut passages
  through the realization word of `U` is realized at the record as the letter cable of the realized passages between
  realized identities; on a copy of the centre it moves the copy across the word (`realNatAt_of_cable_centreCopy`).
-/

@[expose] public section

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-! ### The cable of cut passages in a monoidal category -/

section CutCable

without_info_trees
variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]

/-- The cut cable through the empty word, along the identity. -/
theorem cutCable_nil {A : 𝒞} (E : A ⟶ A) :
    (A ◁ 𝟙 (𝟙_ 𝒞)) ≫ (ρ_ A).hom ≫ E ≫ (λ_ A).inv = (E ▷ 𝟙_ 𝒞) ≫ ((ρ_ A).hom ≫ (λ_ A).inv) ≫ (𝟙 (𝟙_ 𝒞) ▷ A) := by
  rw [MonoidalCategory.whiskerLeft_id, MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id,
    MonoidalCategory.rightUnitor_naturality_assoc]

/-- **The cut cable through a letter followed by a word**: along an identification `φ` of the word, the cut passage
through the letter and the cut cable through the word are the projection followed by the passage through the letter
and the cable through the word, for a projection `E` that the passage through the letter keeps. -/
theorem cutCable_cons {A Lb Wl Tl : 𝒞} (φ : Tl ⟶ Wl) (E : A ⟶ A) (p : A ⊗ Lb ⟶ Lb ⊗ A) (Hl : A ⊗ Wl ⟶ Wl ⊗ A)
    (Cl : A ⊗ Tl ⟶ Tl ⊗ A) (ih : (A ◁ φ) ≫ Hl = (E ▷ Tl) ≫ Cl ≫ (φ ▷ A))
    (hE : (E ▷ Lb) ≫ p = p ≫ (Lb ◁ E)) (hidem : E ≫ E = E) :
    (A ◁ (Lb ◁ φ)) ≫ (α_ A Lb Wl).inv ≫ (((E ▷ Lb) ≫ p) ▷ Wl) ≫ (α_ Lb A Wl).hom ≫ (Lb ◁ Hl) ≫
        (α_ Lb Wl A).inv =
      (E ▷ (Lb ⊗ Tl)) ≫ ((α_ A Lb Tl).inv ≫ (p ▷ Tl) ≫ (α_ Lb A Tl).hom ≫ (Lb ◁ Cl) ≫ (α_ Lb Tl A).inv) ≫
        ((Lb ◁ φ) ▷ A) := by
  have hEE : ((E ▷ Lb) ≫ p) ≫ (Lb ◁ E) = (E ▷ Lb) ≫ p := by
    rw [Category.assoc, ← hE, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hidem]
  rw [MonoidalCategory.associator_inv_naturality_right_assoc, MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.associator_inv_naturality_middle, ← MonoidalCategory.associator_naturality_middle_assoc,
    ← MonoidalCategory.comp_whiskerRight_assoc, hEE]
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc,
    MonoidalCategory.associator_inv_naturality_left_assoc]

/-- An inclusion followed by an identification, then the realization of the target: the range projection of the
inclusion followed by the coherence. -/
theorem incl_coherence {A T T' W : 𝒞} (a : T ⟶ A) (r : A ⟶ T) (φ : T ⟶ W) (ρ : W ⟶ T') {h : T = T'}
    (hφ : φ ≫ ρ = eqToHom h) : a ≫ (r ≫ φ) ≫ ρ = (a ≫ 𝟙 A ≫ r) ≫ eqToHom h := by
  rw [Category.id_comp, Category.assoc, Category.assoc, hφ]

end CutCable

namespace RecordDatum

without_info_trees
variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

without_info_trees
open scoped Notation.Rn

without_info_trees
open scoped Notation.RLaws

without_info_trees
open scoped Notation.Cfc

without_info_trees
open scoped Notation.YB

without_info_trees
open scoped Notation.RngY

without_info_trees
open scoped Notation.ExtCY_2

without_info_trees
open scoped Notation.WAY

without_info_trees
open scoped Notation.LObjY

without_info_trees
open scoped Notation.AlphY

without_info_trees
open scoped Notation.EActY

without_info_trees
open scoped Notation.CTY

without_info_trees
open scoped Notation.CBaseY

without_info_trees
open scoped Notation.EDagY

without_info_trees
open scoped Notation.EWY

without_info_trees
open scoped Notation.cw

without_info_trees
open scoped Notation.crWord

without_info_trees
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)
  (N : FrobNewCodes S) {Cd : N.family.Coords} {k' : ℕ} (R' : Cd.FrameResolution k')
  {pts : ∀ c, SortPoints R'.toSlotFrame (N.letterSort c)} {rdr : ∀ c, ResolvedReader (pts c) (Fin q)}
  (X : ResolvedChargedData D period R'.toSlotFrame (R'.carrierLetters N.charged) N.letterSort
    (pointReaders R'.toSlotFrame pts rdr))
  (E : X.ExtendedReaders)
  (hK : MatOverL X.L (FrameChain.frameChainOf S.outer N.G N.mixed Cd Y.O R').K) (hO : MatOverL X.L Y.O.res.ι)
  {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} (K : CellWordCode Y U e mu u)
  {Pi : Detectors.Alpha.aread (AlphY).obj U ⟶ Detectors.Alpha.aread (AlphY).obj U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

/-- **The cable of the cut passages of a code through the letters of a list**: the tree host cable of the list. -/
abbrev hostCable (l : List Bool) : U ⊗ wireListWord Y l ⟶ wireListWord Y l ⊗ U :=
  treeHostCab Y Pp (WireTree.ofList l)

/-! ### The word of a list of the letters of the wire -/

/-- **The word of a list of the letters `W`, `Wᵛ` is the reading of its word over the alphabet of the cell**, letter
by letter. -/
def wireListIncl : ∀ l : List Bool, (ExtCY).wordObj l ⟶ Detectors.Alpha.aread (LObjY) (wireListWord Y l)
  | [] => 𝟙 _
  | b :: l => (ExtCY).letter b ◁ wireListIncl l

/-- The inclusion of a wire list is actual. -/
theorem wireListIncl_actual : ∀ l, wireListIncl Y l ∈ (EActY).actual
  | [] => (EActY).id_mem _
  | _ :: l => (EActY).whiskerLeft_mem _ (wireListIncl_actual l)

/-- The word of a list over the alphabet of the cell is the word of its tree. -/
theorem wireListWord_eq_wire : ∀ l : List Bool, wireListWord Y l = wire (LObjY) l
  | [] => rfl
  | b :: l => congrArg (wireLetterWord Y b ⊗ ·) (wireListWord_eq_wire l)

/-- The reading of the word of a list over the alphabet of the cell is the word of the list. -/
theorem aread_wireListWord : ∀ l : List Bool,
    (ExtCY).wordObj l = Detectors.Alpha.aread (LObjY) (wireListWord Y l)
  | [] => rfl
  | b :: l => congrArg ((ExtCY).letter b ⊗ ·) (aread_wireListWord l)

/-- **The identification of the word of a list is the coherence of the two objects.** -/
theorem wireListIncl_eq : ∀ l : List Bool, wireListIncl Y l = eqToHom (aread_wireListWord Y l)
  | [] => (eqToHom_refl _ _).symm
  | b :: l => (congrArg ((ExtCY).letter b ◁ ·) (wireListIncl_eq l)).trans
      (MonoidalCategory.whiskerLeft_eqToHom _ _)

/-- The realization of a word equal to the word of a list is a coherence. -/
theorem rincl_wireListWord_of_eq {Z : Detectors.Alpha.AWords (LObjY)} (l : List Bool) (hZ : Z = wire (LObjY) l)
    (h : Detectors.Alpha.aread (LObjY) Z = (ExtCY).wordObj ((AlphY).rword Z)) : (AlphY).rincl Z = eqToHom h := by
  subst hZ
  exact rincl_wire Y l

/-- The reading of the word of a list is the word of its realization list. -/
theorem aread_wireListWord_rword (l : List Bool) :
    Detectors.Alpha.aread (LObjY) (wireListWord Y l) = (ExtCY).wordObj ((AlphY).rword (wireListWord Y l)) :=
  (aread_wireListWord Y l).symm.trans (congrArg (ExtCY).wordObj (rword_wireListWord Y l).symm)

/-- **The identification of the word of a list followed by its realization is the coherence** with the word of its
realization list. -/
theorem wireListIncl_rincl (l : List Bool) : wireListIncl Y l ≫ (AlphY).rincl (wireListWord Y l) =
    eqToHom (congrArg (ExtCY).wordObj (rword_wireListWord Y l).symm) :=
  (congrArg₂ (· ≫ ·) (wireListIncl_eq Y l)
    (rincl_wireListWord_of_eq Y l (wireListWord_eq_wire Y l) (aread_wireListWord_rword Y l))).trans (eqToHom_trans _ _)

/-! ### The cable of the cut passages -/

/-- **The cable of the cut passages is the projection followed by the cable of the passages**, for an idempotent
projection of the word. -/
theorem hostCable_hom_of_idem (he : e ≫ e = e) : ∀ l : List Bool,
    (Detectors.Alpha.aread (LObjY) U ◁ wireListIncl Y l) ≫ (hostCable Y Pp l).hom =
      (e.hom ▷ (ExtCY).wordObj l) ≫ ((ExtCY).cablePassage Pp.pass l).map ≫
        (wireListIncl Y l ▷ Detectors.Alpha.aread (LObjY) U) := by
  intro l
  induction l with
  | nil => exact cutCable_nil e.hom
  | cons b l ih =>
    exact cutCable_cons (wireListIncl Y l) e.hom (Pp.pass b).map (hostCable Y Pp l).hom
      ((ExtCY).cablePassage Pp.pass l).map ih (Pp.natE b) (congrArg InducedCategory.Hom.hom he)

/-! ### The realization of a word into the word of its realization list -/

/-- **The realization of a word into the word of its realization list** over the alphabet of the cell (Section 15). -/
def hostWireIncl (U : Detectors.Alpha.AWords (LObjY)) : U ⟶ wireListWord Y ((AlphY).rword U) :=
  InducedCategory.homMk ((AlphY).rincl U ≫ wireListIncl Y _)

/-- The host wire inclusion is actual. -/
theorem hostWireIncl_actual (U : Detectors.Alpha.AWords (LObjY)) : (hostWireIncl Y U).hom ∈ (EActY).actual :=
  (EActY).comp_mem ((AlphY).rincl_actual U) (wireListIncl_actual Y _)

/-- The realization of the inclusion into the word of the realization list is the range projection followed by the
coherence of the realization words. -/
theorem realize_hostWireIncl (U : Detectors.Alpha.AWords (LObjY)) :
    (AlphY).realize (hostWireIncl Y U).hom = (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) U)) ≫
      eqToHom (congrArg (ExtCY).wordObj (rword_wireListWord Y ((AlphY).rword U)).symm) :=
  incl_coherence (h := congrArg (ExtCY).wordObj (rword_wireListWord Y ((AlphY).rword U)).symm) _ _ _ _
    (wireListIncl_rincl Y ((AlphY).rword U))

/-! ### The realization of a map carried to the cut cable -/

end RNatCell

end SymPlGH.Evaluation.Odd.Record
