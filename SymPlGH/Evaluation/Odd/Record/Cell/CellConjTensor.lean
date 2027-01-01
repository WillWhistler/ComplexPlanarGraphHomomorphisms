module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellCodeB2
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# Maps of words whose slot conjugates are carried by natural maps: composites, multiples, adjoints, products of
states; B2 at a code from its unit (Section 15)

See Section 15.

At the cell of a support pair:

* `ConjNatE`: a map of words of the extension whose slot conjugates of its transport are transports of maps natural
  for the lifts; closed under composites, multiples, adjoints and products of states (`ConjNatE.comp`,
  `ConjNatE.smul`, `ConjNatE.adjoint`, `ConjNatE.tensor_states`); the same as `ConjNat` in the reading at the pair
  (`ConjNatE.wire`, `ConjNatE.of_wire`);
* `ConjNat.of_conjLift`: an actual map whose conjugated transports are natural when actual carries its conjugates;
* `conjLift_unitOf`, `conjLift_mulOf`, `conjLift_passOf`: **B2 at the unit, the product and the passages of a code**
  whose unit carries its conjugates and has an actual map back of composite `c • 1`.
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

section Generic

variable {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞] [Preadditive 𝒞] [Linear ℂ 𝒞]
  [MonoidalPreadditive 𝒞] [MonoidalLinear ℂ 𝒞] {d : MonoidalDagger 𝒞} {act : ActualClass d}
  {D : ChainData d act} {X : 𝒞} {r : ∀ T, Passage d X (D.wordObj T)}

/-- Word-natural maps are closed under scalar multiplication. -/
theorem wordNatural_smul' {T T' : List Bool} {f : D.wordObj T ⟶ D.wordObj T'} (hf : WordNatural r f) (c : ℂ) :
    WordNatural r (c • f) := by
  unfold WordNatural at *
  rw [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, hf]

/-- A product of two states followed back by a product of maps of composites `a • 1` and `c • 1`. -/
theorem tensor_states_back₂ {L A : 𝒞} {σ : 𝟙_ 𝒞 ⟶ L} {r : L ⟶ 𝟙_ 𝒞} {u : 𝟙_ 𝒞 ⟶ A} {v : A ⟶ 𝟙_ 𝒞} {a c : ℂ}
    (hσ : σ ≫ r = a • 𝟙 _) (hu : u ≫ v = c • 𝟙 _) :
    ((λ_ (𝟙_ 𝒞)).inv ≫ (σ ⊗ₘ u)) ≫ ((r ⊗ₘ v) ≫ (λ_ (𝟙_ 𝒞)).hom) = (a * c) • 𝟙 _ := by
  rw [Category.assoc, ← Category.assoc (σ ⊗ₘ u), tensorHom_comp_tensorHom, hσ, hu, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id, smul_smul]
  rw [mul_comm]

/-- A multiple of the product of two multiples of states. -/
theorem smul_unitor_tensor_smul {A A' : 𝒞} (s a b : ℂ) (x : 𝟙_ 𝒞 ⟶ A) (x' : 𝟙_ 𝒞 ⟶ A') :
    s • ((𝟙 _ ≫ (λ_ (𝟙_ 𝒞)).inv) ≫ ((a • x) ⊗ₘ (b • x'))) = (s * a * b) • ((λ_ (𝟙_ 𝒞)).inv ≫ (x ⊗ₘ x')) := by
  simp only [Category.id_comp, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [show s * (b * a) = s * a * b by ring]

end Generic

section KronSmul

variable {X : Type} [Fintype X] [DecidableEq X] {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
  [DecidableEq Yb]

/-- The Kronecker conjugation is homogeneous. -/
theorem kronConj_smul' (α : Matrix X X ℂ) (c : ℂ) (G : Matrix (X × Yb) (X × Ya) ℂ) :
    kronConj α (c • G) = c • kronConj α G := by
  unfold kronConj
  rw [Matrix.mul_smul, Matrix.smul_mul]

end KronSmul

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

/-! ### Maps of words carrying their slot conjugates -/

/-- **A map of words of the extension carrying its slot conjugates**: for every conjugation `α` of the frame readings
there is a map of the same words with the conjugated transport, natural for the word passages of the lifts. -/
def ConjNatE {l l' : List Bool} (A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l') : Prop :=
  ∀ α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ, SlotConjClass Y α → ∃ B : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l',
    (TEY) B = kronConj α ((TEY) A) ∧ ∀ y : Bool ⊕ Bool, WordNatural (Y.codeLifts y).wordPassage B

/-- The transport of an identification of words conjugated by a slot class. -/
theorem te_conj_eqToHom {m l m' l' : List Bool} (h₀ : m = l) (h₁ : m' = l')
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} {A B : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    (h : (TEY) B = kronConj α ((TEY) A)) :
    (TEY) (eqToHom (congrArg (ExtCY).wordObj h₀) ≫ B ≫ eqToHom (congrArg (ExtCY).wordObj h₁.symm)) =
      kronConj α ((TEY) (eqToHom (congrArg (ExtCY).wordObj h₀) ≫ A ≫
        eqToHom (congrArg (ExtCY).wordObj h₁.symm))) := by
  subst h₀ h₁
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- The transport of an inverse identification of words conjugated by a slot class. -/
theorem te_conj_eqToHom_inv {m l m' l' : List Bool} (h₀ : m = l) (h₁ : m' = l')
    {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {R : (ExtCY).wordObj m ⟶ (ExtCY).wordObj m'}
    (h : (TEY) R = kronConj α ((TEY) (eqToHom (congrArg (ExtCY).wordObj h₀) ≫ A ≫
      eqToHom (congrArg (ExtCY).wordObj h₁.symm)))) :
    (TEY) (eqToHom (congrArg (ExtCY).wordObj h₀.symm) ≫ R ≫ eqToHom (congrArg (ExtCY).wordObj h₁)) =
      kronConj α ((TEY) A) := by
  subst h₀ h₁
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

set_option maxHeartbeats 1530000 in
/-- **A map of words carrying its slot conjugates carries them in the reading at the pair.** -/
theorem ConjNatE.wire {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (hA : ConjNatE A) :
    ConjNat Y (wireOf (Y := Y) A) := by
  intro α hα
  obtain ⟨B, tB, nB⟩ := hA α hα
  refine ⟨wireOf (Y := Y) B, openedTr_of_eq Y (openedTr_self Y _) ?_, fun y => ?_⟩
  · change (TEY) ((AlphY).realize (wireOf (Y := Y) B).hom.hom) =
      kronConj α ((TEY) ((AlphY).realize (wireOf (Y := Y) A).hom.hom))
    rw [realize_wireOf, realize_wireOf]
    exact te_conj_eqToHom (rword_pairWire Y l) (rword_pairWire Y l') tB
  · rw [realize_wireOf]
    exact wordNatural_eqToHom_conj (rword_pairWire Y l) (rword_pairWire Y l').symm _ _ (nB y)

set_option maxHeartbeats 730000 in
/-- **A map of the reading at the pair carrying its slot conjugates carries them as a map of words.** -/
theorem ConjNatE.of_wire {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    (h : ConjNat Y (wireOf (Y := Y) A)) : ConjNatE A := by
  intro α hα
  obtain ⟨ψ, tψ, nψ⟩ := h α hα
  have e := cellTransport_of_openedTr Y tψ
  change (TEY) ((AlphY).realize ψ.hom.hom) =
    kronConj α ((TEY) ((AlphY).realize (wireOf (Y := Y) A).hom.hom)) at e
  rw [realize_wireOf] at e
  exact ⟨_, te_conj_eqToHom_inv (rword_pairWire Y l) (rword_pairWire Y l') e, fun y =>
    wordNatural_eqToHom_conj (rword_pairWire Y l).symm (rword_pairWire Y l') _ _ (nψ y)⟩

set_option maxHeartbeats 1550000 in
/-- Maps whose slot conjugates are carried by natural maps are closed under composition. -/
theorem ConjNatE.comp {l l' l'' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'}
    {A' : (ExtCY).wordObj l' ⟶ (ExtCY).wordObj l''} (h : ConjNatE A) (h' : ConjNatE A') : ConjNatE (A ≫ A') := by
  intro α hα
  obtain ⟨B, tB, nB⟩ := h α hα
  obtain ⟨B', tB', nB'⟩ := h' α hα
  refine ⟨B ≫ B', ?_, fun y => (nB y).comp (nB' y)⟩
  rw [cellTransportE_comp, cellTransportE_comp, tB, tB', kronConj_mul hα.unitary]

set_option maxHeartbeats 2070000 in
/-- Maps whose slot conjugates are carried by natural maps are closed under scalar multiplication. -/
theorem ConjNatE.smul {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (h : ConjNatE A) (c : ℂ) :
    ConjNatE (c • A) := by
  intro α hα
  obtain ⟨B, tB, nB⟩ := h α hα
  refine ⟨c • B, ?_, fun y => wordNatural_smul' (nB y) c⟩
  rw [cellTransportE_smul, cellTransportE_smul, tB, kronConj_smul']

set_option maxHeartbeats 1600000 in
/-- Maps whose slot conjugates are carried by natural maps are closed under adjoints. -/
theorem ConjNatE.adjoint {l l' : List Bool} {A : (ExtCY).wordObj l ⟶ (ExtCY).wordObj l'} (h : ConjNatE A) :
    ConjNatE ((EDagY).adjoint A) := by
  intro α hα
  obtain ⟨B, tB, nB⟩ := h α hα
  refine ⟨(EDagY).adjoint B, ?_, fun y => (nB y).adjoint⟩
  rw [cellTransportE_adjoint', cellTransportE_adjoint', tB, kronConj_adjoint]

/-- Slot conjugate classes are compatible with left tensoring. -/
theorem conjClass_ltensor {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    kronConj α (Fine.ltensor Y.O.res (PcY) w X) = Fine.ltensor Y.O.res (PcY) w (kronConj α X) := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · rw [kronConj_by_one, kronConj_by_one]
  · exact Fine.kronConj_ltensor_slot (R := Y.O.res) (P := PcY) g w X
  · rw [← kronConj_kronConj, ← kronConj_kronConj, Fine.kronConj_ltensor_slot (R := Y.O.res) (P := PcY) g₁ w X,
      Fine.kronConj_ltensor_slot (R := Y.O.res) (P := PcY) g₀ w]

/-- Slot conjugate classes are compatible with right tensoring. -/
theorem conjClass_rtensor {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    {u v : Word (ShoreCharged ⊕ Bool)} (w : Word (ShoreCharged ⊕ Bool))
    (X : Matrix (Fin Y.O.k × Fine.wordTy (YB) v) (Fin Y.O.k × Fine.wordTy (YB) u) ℂ) :
    kronConj α (Fine.rtensor w X) = Fine.rtensor w (kronConj α X) := by
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · rw [kronConj_by_one, kronConj_by_one]
  · exact Fine.kronConj_rtensor_slot (R := Y.O.res) g w X
  · rw [← kronConj_kronConj, ← kronConj_kronConj, Fine.kronConj_rtensor_slot (R := Y.O.res) g₁ w X,
      Fine.kronConj_rtensor_slot (R := Y.O.res) g₀ w]

/-- The conjugate of a product of a tensor of two transports between fixed transports. -/
theorem conjClass_tensor_mid {α : Matrix (Fin Y.O.k) (Fin Y.O.k) ℂ} (hα : SlotConjClass Y α)
    {u₁ v₁ u₂ v₂ : Word (ShoreCharged ⊕ Bool)} {Ya Yb : Type} [Fintype Ya] [DecidableEq Ya] [Fintype Yb]
    [DecidableEq Yb] {P : Matrix (Fin Y.O.k × Yb) (Fin Y.O.k × Fine.wordTy (YB) (.tensor v₁ v₂)) ℂ}
    {Q : Matrix (Fin Y.O.k × Fine.wordTy (YB) (.tensor u₁ u₂)) (Fin Y.O.k × Ya) ℂ} (hP : TFix Y P) (hQ : TFix Y Q)
    {X Z : Matrix (Fin Y.O.k × Fine.wordTy (YB) v₁) (Fin Y.O.k × Fine.wordTy (YB) u₁) ℂ}
    {X' Z' : Matrix (Fin Y.O.k × Fine.wordTy (YB) v₂) (Fin Y.O.k × Fine.wordTy (YB) u₂) ℂ}
    (hZ : Z = kronConj α X) (hZ' : Z' = kronConj α X') :
    P * (Fine.ltensor Y.O.res (PcY) v₁ Z' * Fine.rtensor u₂ Z) * Q =
      kronConj α (P * (Fine.ltensor Y.O.res (PcY) v₁ X' * Fine.rtensor u₂ X) * Q) := by
  subst hZ hZ'
  rw [kronConj_mul hα.unitary, kronConj_mul hα.unitary, kronConj_mul hα.unitary, conjClass_ltensor hα,
    conjClass_rtensor hα, hP.conj_class hα, hQ.conj_class hα]

/-- The concatenation comparison has a conjugation-fixed transport. -/
theorem tfix_appendIso_hom (T T' : List Bool) : TFix Y ((TEY) ((ExtCY).appendIso T T').hom) := by
  rw [cellTransportE_appendIso_hom Y T T']
  exact TFix.opening _

set_option maxHeartbeats 890000 in
/-- **The product of two maps of words carrying their slot conjugates carries them**, through the comparisons of
the concatenated words. -/
theorem ConjNatE.tensorW {l₁ l₂ l₁' l₂' : List Bool} {A : (ExtCY).wordObj l₁ ⟶ (ExtCY).wordObj l₁'}
    {A' : (ExtCY).wordObj l₂ ⟶ (ExtCY).wordObj l₂'} (h : ConjNatE A) (h' : ConjNatE A') :
    ConjNatE (((ExtCY).appendIso l₁ l₂).hom ≫ (A ⊗ₘ A') ≫ ((ExtCY).appendIso l₁' l₂').inv) := by
  intro α hα
  obtain ⟨B, tB, nB⟩ := h α hα
  obtain ⟨B', tB', nB'⟩ := h' α hα
  refine ⟨((ExtCY).appendIso l₁ l₂).hom ≫ (B ⊗ₘ B') ≫ ((ExtCY).appendIso l₁' l₂').inv, ?_, fun y => ?_⟩
  · simp only [cellTransportE_comp, cellTransportE_tensorHom]
    exact conjClass_tensor_mid hα (tfix_appendIso_inv l₁' l₂') (tfix_appendIso_hom l₁ l₂) tB tB'
  · exact ((ExtCY).relates_append (Y.codeLifts y).letterPassage l₁ l₂).comp
      ((Passage.relates_cable (nB y) (nB' y)).comp
        (Passage.Relates.inv ((ExtCY).relates_append (Y.codeLifts y).letterPassage l₁' l₂')))

set_option maxHeartbeats 310000 in
/-- **The product state of two states carrying their slot conjugates carries them.** -/
theorem ConjNatE.tensor_states {l l' : List Bool} {A : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj l}
    {A' : (ExtCY).wordObj [] ⟶ (ExtCY).wordObj l'} (h : ConjNatE A) (h' : ConjNatE A') :
    ConjNatE (l := []) (l' := l ++ l') ((λ_ (𝟙_ _)).inv ≫ (A ⊗ₘ A') ≫ ((ExtCY).appendIso l l').inv) :=
  h.tensorW h'

/-- A state that factors carries its slot conjugates as a map of words. -/
theorem CutState.conj_nat_e {U : Detectors.Alpha.AWords (LObjY)} {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
    (hg : CutState g) : ConjNatE ((AlphY).realize g.hom) :=
  ConjNatE.of_wire hg.conj_nat

/-- **The product state of two states carrying their slot conjugates carries them** in the reading at the pair. -/
theorem conjNat_tensorStates {U U' : Detectors.Alpha.AWords (LObjY)}
    {g : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U} {g' : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U'}
    (h : ConjNat Y (Y.realizeWire g)) (h' : ConjNat Y (Y.realizeWire g')) :
    ConjNat Y (Y.realizeWire ((λ_ _).inv ≫ (g ⊗ₘ g'))) := by
  have e : (AlphY).realize ((λ_ (𝟙_ (Detectors.Alpha.AWords (LObjY)))).inv ≫ (g ⊗ₘ g')).hom =
      (λ_ (𝟙_ _)).inv ≫ ((AlphY).realize g.hom ⊗ₘ (AlphY).realize g'.hom) ≫ ((ExtCY).appendIso _ _).inv :=
    realize_tensor_states (AlphY) g.hom g'.hom
  change ConjNat Y (wireOf (Y := Y) ((AlphY).realize ((λ_ _).inv ≫ (g ⊗ₘ g')).hom))
  rw [e]
  exact ((ConjNatE.of_wire h).tensor_states (ConjNatE.of_wire h')).wire

set_option maxHeartbeats 470000 in
/-- **An actual map whose conjugated transports are natural when actual carries its conjugates**: the conjugated
compressions are members of the compressed bank (`cmpFM_conj_mem`), hence transports of actual maps. -/
theorem ConjNat.of_conjLift {A B : (RY).𝒜} {h : A ⟶ B} (hh : (RY).act h) (hL : ConjLiftForm (Y := Y) h) :
    ConjNat Y h := by
  intro α hα
  have hct : (CTY) h.hom = cmpFM Y h := cellTransport_of_openedTr Y (openedTr_of_act Y hh).1
  rcases hα with rfl | ⟨g, rfl⟩ | ⟨g₀, g₁, rfl⟩
  · exact ⟨h, openedTr_of_eq Y (openedTr_self Y h.hom) (kronConj_by_one _).symm, hL.1⟩
  · obtain ⟨ψ, tψ, fψ⟩ := exists_openedTr_of_mem₂ Y (cmpFM_conj_mem Y hh g)
    exact ⟨ψ, openedTr_of_eq Y tψ (congrArg _ hct.symm), hL.2.1 g ψ tψ fψ⟩
  · obtain ⟨ψ, tψ, fψ⟩ := exists_openedTr_of_mem₂ Y (cmpFM_conj₂_mem Y hh g₀ g₁)
    exact ⟨ψ, openedTr_of_eq Y tψ ((kronConj_kronConj _ _ _).trans (congrArg _ hct.symm)),
      hL.2.2 g₀ g₁ ψ tψ fψ⟩

/-! ### B2 at a code from its unit -/

section CodeOf

variable {U : Detectors.Alpha.AWords (LObjY)} {e : U ⟶ U} {mu : U ⊗ U ⟶ U}
  {u : 𝟙_ (Detectors.Alpha.AWords (LObjY)) ⟶ U}
  (K : CellWordCode Y U e mu u) (hu : ConjNat Y (Y.realizeWire u)) {r : U ⟶ 𝟙_ (Detectors.Alpha.AWords (LObjY))}
  (hr : r.hom ∈ (EActY).actual) {c : ℂ} (hc : c ≠ 0) (hback : u.hom ≫ r.hom = c • 𝟙 _)

include K hu hr hc hback

variable {Pi : Detectors.Alpha.aread (LObjY) U ⟶ Detectors.Alpha.aread (LObjY) U}
  (Pp : LetterPasses (AlphY) U e.hom Pi mu.hom u.hom)

end CodeOf

end RNatCell

end SymPlGH.Evaluation.Odd.Record
