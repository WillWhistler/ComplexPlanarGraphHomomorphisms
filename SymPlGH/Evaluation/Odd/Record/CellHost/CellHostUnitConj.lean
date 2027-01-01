module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellConjAnchor
public import SymPlGH.Evaluation.Odd.Record.Cell.CellCapFix
public import SymPlGH.Evaluation.Odd.Detectors.Alpha.HostUnitCut
public import SymPlGH.Evaluation.Odd.Record.CellHost.CellHostPass
public import SymPlGH.Util.WithoutInfoTrees
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realized units at the cell carry their slot conjugates (Section 15)

Section 15 (every full chain passes this unit literally, by the genuine mates and the
positions of Section 15, which permit every cut b; so do the tensors of units on the words of these realisations),
Lemmas 15.16 and 13.27.

At the cell of a support pair:

* `tfix_nestedCup_one`, `tfix_unitPowCut`: the uncut nested cup of the wires and the tensor powers of the uncut
  realized units have transports fixed by the slot actions;
* `conjNat_realizeWire_state`: **a state of words whose realization is a natural state with a fixed transport followed
  by an actual idempotent carries its slot conjugates in the reading at the pair** (`ConjNat`): the fixed part is its
  own conjugate, and the conjugates of the idempotent are natural by the projection rule.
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
open scoped Kronecker

open SymPlGH.Evaluation.Odd.Detectors.Alpha

namespace RNatCell

without_info_trees
open scoped Notation.YB
without_info_trees
open scoped Notation.PcY
without_info_trees
open scoped Notation.passcY
without_info_trees
open scoped Notation.BBY
without_info_trees
open scoped Notation.LObjY
without_info_trees
open scoped Notation.AlphY
without_info_trees
open scoped Notation.RngY
without_info_trees
open scoped Notation.ExtCY_2
without_info_trees
open scoped Notation.CBaseY
without_info_trees
open scoped Notation.FullCY
without_info_trees
open scoped Notation.EActY
without_info_trees
open scoped Notation.CRY
without_info_trees
open scoped Notation.cellLiftOfExtY
without_info_trees
open scoped Notation.cellExtOfCompressY
without_info_trees
open scoped Notation.cellTransport_cellLiftOfExt_smulY
without_info_trees
open scoped Notation.realize_cellLiftOfExtY
without_info_trees
open scoped Notation.cellExtOfCompress_actualY
without_info_trees
open scoped Notation.cellExtOfCompress_smul_idemY
without_info_trees
open scoped Notation.cell_wordObj_coisoY
without_info_trees
open scoped Notation.cellExt_whiskerLeft_transportY
without_info_trees
open scoped Notation.cellExt_whiskerRight_transportY
without_info_trees
open scoped Notation.jCY
without_info_trees
open scoped Notation.DWY
without_info_trees
open scoped Notation.TrWY
without_info_trees
open scoped Notation.CompY
without_info_trees
open scoped Notation.CTY
without_info_trees
open scoped Notation.EDagY
without_info_trees
open scoped Notation.AWY
without_info_trees
open scoped Notation.CTinjY
without_info_trees
open scoped Notation.CTcompY
without_info_trees
open scoped Notation.CTadjY
without_info_trees
open scoped Notation.EWY
without_info_trees
open scoped Notation.JCY_2
without_info_trees
open scoped Notation.TEY
without_info_trees
open scoped Notation.RY
without_info_trees
open scoped Notation.crLetterY
without_info_trees
open scoped Notation.UReal
without_info_trees
open scoped Notation.LiftsY_2
without_info_trees
open scoped Notation.FixY_2
without_info_trees
open scoped Notation.HutY_2
without_info_trees
open scoped Notation.VacY
without_info_trees
open scoped Notation.Unit₀Y
variable {q : ℕ} {P : Presentation q q} {R₀ : ResiduePalette P} {D : FramedProductData P R₀} {period : ℕ}
  [NeZero period] {pair : OddSupportPair (FramedCyclicPresentation.localPalette D period)}
  {S : ChargedSupportInputs D period pair} {C : FramedCyclicPresentation D period} {finite : C.HasFiniteRawType}
  [Nonempty pair.rightSupport] [Nonempty pair.leftSupport] (Y : RNatCell S C finite)





















variable {Y}

/-! ### The fixed transports of the uncut units -/

/-- The inverse concatenation comparison has a conjugation-fixed transport. -/
theorem tfix_appendIso_inv (T T' : List Bool) : TFix Y ((TEY) ((ExtCY).appendIso T T').inv) := by
  rw [cellTransportE_appendIso_inv Y T T']
  exact TFix.opening _

/-- Scalar multiples keep conjugation-fixed transports. -/
theorem tfix_smul' {u v : EWY} {φ : u ⟶ v} (hφ : TFix Y ((TEY) φ)) (c : ℂ) :
    TFix Y ((TEY) (c • φ)) := by
  rw [cellTransportE_smul Y c φ]
  exact hφ.smul c

/-- **The uncut nested cup of the wires has a fixed transport.** -/
theorem tfix_nestedCup_one : TFix Y ((TEY) ((ExtCY).nestedCup (𝟙 _))) := by
  have hWd : (JCY) (ExtCY).Wd := (crLetterY) true
  have hW : (JCY) (ExtCY).W := (crLetterY) false
  rw [ChainData.nestedCup_one_eq]
  unfold nestCup ChainData.pairWords
  exact tfix_comp (tfix_comp tfix_cup (tfix_comp (tfix_whiskerLeft hWd (tfix_comp (tfix_leftUnitor_inv hW)
    (tfix_whiskerRight hW tfix_capAdj))) (tfix_comp (tfix_whiskerLeft hWd (tfix_associator_hom hW hWd hW))
    (tfix_associator_inv hWd hW (hWd.tensor _ hW)))))
    (tfix_comp (tfix_tensorHom (tfix_whiskerLeft hWd (tfix_rightUnitor_inv hW))
      (tfix_whiskerLeft hWd (tfix_rightUnitor_inv hW))) (tfix_appendIso_inv _ _))

set_option maxHeartbeats 260000 in
/-- **The tensor powers of the uncut realized units have fixed transports.** -/
theorem tfix_unitPowCut (b : Bool) : ∀ n, TFix Y ((TEY) (unitPowCut (UReal) b n))
  | 0 => tfix_id ((cell_wordObj_coisoY) [])
  | n + 1 => tfix_comp (tfix_leftUnitor_inv (extCoiso_empty _))
      (tfix_comp (tfix_tensorHom (tfix_smul' tfix_nestedCup_one _) (tfix_unitPowCut b n)) (tfix_appendIso_inv _ _))

/-! ### The states of words in the reading at the pair -/

section Generic

universe u' v'

variable {𝒞 : Type u'} [Category.{v'} 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}
  {D : ChainData d act} {X : 𝒞} {r : ∀ T, Passage d X (D.wordObj T)}

/-- A natural map read through the comparisons of equal words is natural. -/
theorem wordNatural_eqToHom_conj {T₀ T T' T₁ : List Bool} (h₀ : T₀ = T) (h₁ : T' = T₁)
    (a : D.wordObj T₀ = D.wordObj T) (b : D.wordObj T' = D.wordObj T₁) {φ : D.wordObj T ⟶ D.wordObj T'}
    (hφ : WordNatural r φ) : WordNatural r (eqToHom a ≫ φ ≫ eqToHom b) := by
  subst h₀
  subst h₁
  simpa using hφ

/-- The dagger of an identification of objects is the inverse identification. -/
theorem adjoint_eqToHom' {A B : 𝒞} (h : A = B) : d.adjoint (eqToHom h) = eqToHom h.symm := by
  subst h
  exact d.adjoint_id _

/-- The realization of a product of two states is the compared product of their realizations. -/
theorem realize_tensor_states {L : Type} (A : Detectors.Alpha.Realized D L) {V V' : FreeMonoidalCategory L}
    (a : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj V)
    (b : Detectors.Alpha.aread A.obj FreeMonoidalCategory.unit ⟶ Detectors.Alpha.aread A.obj V') :
    A.realize (U := FreeMonoidalCategory.unit) (V := V.tensor V') ((λ_ (𝟙_ 𝒞)).inv ≫ (a ⊗ₘ b)) =
      (λ_ (𝟙_ 𝒞)).inv ≫ (A.realize a ⊗ₘ A.realize b) ≫ (D.appendIso _ _).inv := by
  unfold Detectors.Alpha.Realized.realize
  change d.adjoint (𝟙 _) ≫ ((λ_ _).inv ≫ (a ⊗ₘ b)) ≫ ((A.rincl V ⊗ₘ A.rincl V') ≫ (D.appendIso _ _).inv) =
    (λ_ _).inv ≫ ((d.adjoint (𝟙 _) ≫ a ≫ A.rincl V) ⊗ₘ (d.adjoint (𝟙 _) ≫ b ≫ A.rincl V')) ≫ _
  simp only [d.adjoint_id, Category.id_comp, Category.assoc, tensorHom_comp_tensorHom_assoc]

/-- **The product of the unit with itself is the unit** for a unit fixed by the projection and absorbed by it. -/
theorem unit_mul_anchor {A : 𝒞} {e : A ⟶ A} {mu : A ⊗ A ⟶ A} {u : 𝟙_ 𝒞 ⟶ A} (hue : u ≫ e = u)
    (hl : (λ_ A).inv ≫ (u ⊗ₘ e) ≫ mu = e) : ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ u)) ≫ mu = u := by
  have h1 : (u ⊗ₘ u) = (𝟙 _ ⊗ₘ u) ≫ (u ⊗ₘ e) := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, hue]
  calc ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ u)) ≫ mu = ((λ_ (𝟙_ 𝒞)).inv ≫ (𝟙 _ ⊗ₘ u)) ≫ (u ⊗ₘ e) ≫ mu := by
        rw [h1]; simp only [Category.assoc]
    _ = (u ≫ (λ_ A).inv) ≫ (u ⊗ₘ e) ≫ mu := by
        rw [id_tensorHom, ← leftUnitor_inv_naturality]
    _ = u := by rw [Category.assoc, hl, hue]

/-- **A passage flipping the unit carries the unit beside a state to the state beside the unit.** -/
theorem pass_anchor {A L : 𝒞} {e : A ⟶ A} {u : 𝟙_ 𝒞 ⟶ A} (hue : u ≫ e = u) {p : A ⊗ L ⟶ L ⊗ A}
    (hp : (u ▷ L) ≫ p = (λ_ L).hom ≫ (ρ_ L).inv ≫ (L ◁ u)) (σ : 𝟙_ 𝒞 ⟶ L) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (u ⊗ₘ σ)) ≫ ((e ▷ L) ≫ p) = (λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u) := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, ← Category.assoc (u ▷ L),
    ← comp_whiskerRight, hue, hp, MonoidalCategory.tensorHom_def]
  monoidal

/-- A product of two states followed by the product of maps back, of composites `1` and `c • 1`. -/
theorem tensor_states_back {L A : 𝒞} {σ : 𝟙_ 𝒞 ⟶ L} {r : L ⟶ 𝟙_ 𝒞} {u : 𝟙_ 𝒞 ⟶ A} {v : A ⟶ 𝟙_ 𝒞} {c : ℂ}
    (hσ : σ ≫ r = 𝟙 _) (hu : u ≫ v = c • 𝟙 _) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u)) ≫ ((r ⊗ₘ v) ≫ (λ_ (𝟙_ 𝒞)).hom) = c • 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (σ ⊗ₘ u), tensorHom_comp_tensorHom, hσ, hu, id_tensorHom,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id]

end Generic

variable (Y) in
/-- The realization list of the word of a list in the reading at the pair is the list. -/
theorem rword_pairWire (l : List Bool) : (AlphY).rword ((RY).wire l).obj = l :=
  (congrArg (AlphY).rword (wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) l)).trans (RNatCell.rword_wire Y l)

variable (Y) in
/-- The realization of a word equal to the word of a list is a comparison of equal words. -/
theorem rincl_of_eq_wire' (Z : Detectors.Alpha.AWords (LObjY)) (l : List Bool) (hZ : Z = wire (LObjY) l) :
    ∃ e, (AlphY).rincl Z = eqToHom e := by
  subst hZ
  exact ⟨_, RNatCell.rincl_wire Y l⟩

variable (Y) in
/-- The realization of the word of a list in the reading at the pair is a comparison of equal words. -/
theorem rincl_pairWire_eqToHom (l : List Bool) : ∃ e, (AlphY).rincl ((RY).wire l).obj = eqToHom e :=
  rincl_of_eq_wire' Y _ l (wire_obj (LObjY) (cellWireWords Y) (fun _ => rfl) l)

/-- **A map of the words of two lists in the wire as a map of the reading at the pair.** -/
def wireOf {l l' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') : (RY).wire l ⟶ (RY).wire l' :=
  ObjectProperty.homMk (InducedCategory.homMk (eqToHom (Y.wire_aread l) ≫ A ≫ eqToHom (Y.wire_aread l').symm))

/-- The realization at the pair of a map of words is the map of its realization. -/
theorem realizeWire_eq_wireOf {U W : Detectors.Alpha.AWords (LObjY)} (g : U ⟶ W) :
    Y.realizeWire g = wireOf ((AlphY).realize g.hom) :=
  rfl

/-- The maps of the reading at the pair compose. -/
theorem wireOf_comp {l l' l'' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l')
    (B : (ExtCY).wordObj l' ⟶ (ExtCY).wordObj l'') : wireOf (Y := Y) (A ≫ B) = wireOf A ≫ wireOf B :=
  ObjectProperty.hom_ext _ (InducedCategory.hom_ext
    (comp_conj_eqToHom (Y.wire_aread l) (Y.wire_aread l') (Y.wire_aread l'') A B))

set_option maxHeartbeats 4340000 in
/-- **The realization of a map of the reading at the pair is the map**, between comparisons of equal words. -/
theorem realize_wireOf {l l' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') :
    (AlphY).realize (wireOf (Y := Y) A).hom.hom =
      eqToHom (congrArg (ExtCY).wordObj (rword_pairWire Y l)) ≫ A ≫
        eqToHom (congrArg (ExtCY).wordObj (rword_pairWire Y l').symm) := by
  obtain ⟨e₀, h₀⟩ := rincl_pairWire_eqToHom Y l
  obtain ⟨e₁, h₁⟩ := rincl_pairWire_eqToHom Y l'
  unfold Detectors.Alpha.Realized.realize
  rw [h₀, h₁, adjoint_eqToHom']
  change eqToHom _ ≫ (eqToHom _ ≫ A ≫ eqToHom _) ≫ eqToHom _ = _
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

set_option maxHeartbeats 460000 in
/-- **A map of words natural for the lifts with a fixed transport carries its slot conjugates in the reading at the
pair.** -/
theorem conjNat_wireOf_fixed {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    (hfix : TFix Y ((TEY) A)) (hnat : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage A) :
    ConjNat Y (wireOf (Y := Y) A) := by
  refine ConjNat.of_fixed _ ?_ ?_
  · change TFix Y ((TEY) ((AlphY).realize (wireOf (Y := Y) A).hom.hom))
    rw [realize_wireOf]
    exact tfix_comp (tfix_eqToHom _ ((cell_wordObj_coisoY) _))
      (tfix_comp hfix (tfix_eqToHom _ ((cell_wordObj_coisoY) _)))
  · intro y
    rw [realize_wireOf]
    exact wordNatural_eqToHom_conj (rword_pairWire Y l) (rword_pairWire Y l').symm _ _ (hnat y)

/-- **An actual idempotent of words carries its slot conjugates in the reading at the pair** (the projection
rule). -/
theorem conjNat_wireOf_idem {l : List Bool} {E : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l}
    (hE : E ∈ (EActY).actual) (hidem : E ≫ E = E) : ConjNat Y (wireOf (Y := Y) E) :=
  ConjNat.of_idem ((EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
      ((EActY).comp_mem hE (ReadWords.eqToHom_mem (EActY) _)))
    ((wireOf_comp E E).symm.trans (congrArg wireOf hidem))

/-- **A state of words whose realization is a natural state with a fixed transport followed by an actual idempotent
carries its slot conjugates in the reading at the pair** (Section 15). -/
theorem conjNat_realizeWire_state {U : Detectors.Alpha.AWords (LObjY)} (g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U)
    {φ : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj ((AlphY).rword U)}
    {E : (ExtCY).wordObj ((AlphY).rword U) ⟶ (ExtCY).wordObj ((AlphY).rword U)}
    (hg : (AlphY).realize g.hom = φ ≫ E) (hfix : TFix Y ((TEY) φ))
    (hnat : ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage φ) (hE : E ∈ (EActY).actual)
    (hidem : E ≫ E = E) : ConjNat Y (Y.realizeWire g) := by
  have e : Y.realizeWire g = wireOf (Y := Y) φ ≫ wireOf (Y := Y) E :=
    (realizeWire_eq_wireOf g).trans ((congrArg wireOf hg).trans (wireOf_comp φ E))
  exact e ▸ (conjNat_wireOf_fixed hfix hnat).comp (conjNat_wireOf_idem hE hidem)

/-! ### The unscaled unit of the host -/

variable (Y) in
/-- **The realized position of each probe at the cell is an actual idempotent.** -/
theorem cellUnitReal_pos : ∀ b, ((UReal) b).pos ∈ (EActY).actual ∧
    ((UReal) b).pos ≫ ((UReal) b).pos = ((UReal) b).pos
  | false => ⟨ReadWords.extAct_inl _ _ _ _ _ _ (cellChainAct_rightPos Y.M Y.xfer Y.O (corner_one Y.O.res)
        (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
        (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
        (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
        Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw cellIdx₀), by
      exact (ReadWords.inlHom_comp _ _).symm.trans
        (congrArg (fun t => ReadWords.inlHom t)
          (InducedCategory.hom_ext (Y.M.toPair.rightPosS_idem Y.O (corner_one Y.O.res) Y.lastSlotR)))⟩
  | true => ⟨ReadWords.extAct_inl _ _ _ _ _ _ (cellChainAct_leftPos Y.M Y.xfer Y.O (corner_one Y.O.res)
        (one_mem_refAlg' Y.O.res) (cpass_whole Y.O.res Y.M.DL) (cpass_whole Y.O.res Y.M.AR)
        (cpass_whole Y.O.res Y.M.L1) (cpass_whole Y.O.res Y.M.Lv) (cpass_whole Y.O.res Y.M.AL)
        (cpass_whole Y.O.res Y.M.R1) (cpass_whole Y.O.res Y.M.Rv) (cpass_whole Y.O.res Y.M.DR) Y.positive Y.conj Y.keep
        Y.roots Y.lastSlotL Y.lastSlotL_spec Y.lastSlotR Y.lastSlotR_spec Y.hw cellIdx₀), by
      exact (ReadWords.inlHom_comp _ _).symm.trans
        (congrArg (fun t => ReadWords.inlHom t)
          (InducedCategory.hom_ext (Y.M.toPair.leftPosS_idem Y.O (corner_one Y.O.res) Y.lastSlotL)))⟩

/-! ### The unit of the uncut host code carries its slot class -/

variable (Y) in
/-- The realization of the empty word is the identity. -/
theorem rproj_unit : (AlphY).rproj (FreeMonoidalCategory.unit : Detectors.Alpha.AWords (LObjY)) = 𝟙 _ :=
  rproj_wire Y ((RY).wire []).property

variable (Y) in
/-- The identity of the empty word in the reading at the pair carries its slot conjugates. -/
theorem conjNat_id_nil : ConjNat Y (𝟙 ((RY).wire [])) :=
  ConjNat.of_fixed _ ((cellTransport_id_nil Y).symm ▸ TFix.one) (fun _ => by
    change WordNatural _ ((AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) ((RY).wire []).obj)))
    rw [show (AlphY).realize (𝟙 (Detectors.Alpha.aread (LObjY) ((RY).wire []).obj)) = 𝟙 _ from
      (Detectors.Alpha.Realized.realize_id (AlphY) _).trans (rproj_wire Y ((RY).wire []).property)]
    exact wordNatural_id _)

/-- **The realization of an actual map at the pair is actual.** -/
theorem realizeWire_act' {U W : Detectors.Alpha.AWords (LObjY)} {g : U ⟶ W} (hg : g.hom ∈ (EActY).actual) :
    (RY).act (Y.realizeWire g) :=
  (EActY).comp_mem (ReadWords.eqToHom_mem (EActY) _)
    ((EActY).comp_mem (Detectors.Alpha.DetectorFamily.realize_actual (A := AlphY) hg)
      (ReadWords.eqToHom_mem (EActY) _))

end RNatCell

end SymPlGH.Evaluation.Odd.Record
