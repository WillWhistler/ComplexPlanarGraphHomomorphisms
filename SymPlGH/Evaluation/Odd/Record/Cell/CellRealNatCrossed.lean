module

public import SymPlGH.Evaluation.Odd.Record.Cell.CellWordRead
public import SymPlGH.Evaluation.Odd.Record.Turned.TurnedWholeInputs
public import SymPlGH.Evaluation.Odd.Record.Cell.Notation

/-!
# The realization of a crossed product of words over the alphabet of the cell (Lemmas 15.16 and 15.17)

Lemma 15.17 (the crossed product), Lemma 15.17 (the realization at the
record), Lemma 15.16.

* `Chains.crossedMul_absorb`: in a monoidal category, idempotents `p₁`, `p₂` absorbed by the products and the passage
  may replace the identities beside the passage in the crossed product;
* `RNatCell.heq_realNat_comp_assocHom`: the realization of a map followed by the associator is the realization of the
  map, along the record words;
* `RNatCell.realNat_crossedMul`: **the realization of the crossed product `crossedMul σ M₁ M₂` of two words is the
  crossed product of opened maps of the realizations**, when the realizations of the identities of the two words are
  bimodule maps absorbed by the realizations of `σ`, `M₁` and `M₂`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

namespace SymPlGH.Evaluation.Odd.Chains

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {X₁ X₂ : C}

/-- **Idempotents absorbed by the products and by the passage may stand beside the passage in the crossed
product.** -/
theorem crossedMul_absorb (p₁ : X₁ ⟶ X₁) (p₂ : X₂ ⟶ X₂) (s : X₂ ⊗ X₁ ⟶ X₁ ⊗ X₂) (m₁ : X₁ ⊗ X₁ ⟶ X₁)
    (m₂ : X₂ ⊗ X₂ ⟶ X₂) (hm₁ : (p₁ ⊗ₘ p₁) ≫ m₁ = m₁) (hm₂ : (p₂ ⊗ₘ p₂) ≫ m₂ = m₂)
    (hs : s ≫ (p₁ ⊗ₘ p₂) = s) :
    (α_ X₁ X₂ (X₁ ⊗ X₂)).hom ≫ (X₁ ◁ (α_ X₂ X₁ X₂).inv) ≫ (p₁ ⊗ₘ (s ⊗ₘ p₂)) ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫
      (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ (m₁ ⊗ₘ m₂) = crossedMul s m₁ m₂ := by
  have key : ∀ f : X₁ ⊗ ((X₂ ⊗ X₁) ⊗ X₂) ⟶ X₁ ⊗ ((X₁ ⊗ X₂) ⊗ X₂),
      f ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫ (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ (m₁ ⊗ₘ m₂) =
        (f ≫ (p₁ ⊗ₘ ((p₁ ⊗ₘ p₂) ⊗ₘ p₂))) ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫ (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫
          (m₁ ⊗ₘ m₂) := by
    intro f
    have e1 : (p₁ ⊗ₘ ((p₁ ⊗ₘ p₂) ⊗ₘ p₂)) ≫ (X₁ ◁ (α_ X₁ X₂ X₂).hom) =
        (X₁ ◁ (α_ X₁ X₂ X₂).hom) ≫ (p₁ ⊗ₘ (p₁ ⊗ₘ (p₂ ⊗ₘ p₂))) := by
      rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom,
        MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.associator_naturality, Category.comp_id,
        Category.id_comp]
    have e2 : (p₁ ⊗ₘ (p₁ ⊗ₘ (p₂ ⊗ₘ p₂))) ≫ (α_ X₁ X₁ (X₂ ⊗ X₂)).inv =
        (α_ X₁ X₁ (X₂ ⊗ X₂)).inv ≫ ((p₁ ⊗ₘ p₁) ⊗ₘ (p₂ ⊗ₘ p₂)) :=
      MonoidalCategory.associator_inv_naturality _ _ _
    have e3 : ((p₁ ⊗ₘ p₁) ⊗ₘ (p₂ ⊗ₘ p₂)) ≫ (m₁ ⊗ₘ m₂) = m₁ ⊗ₘ m₂ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, hm₁, hm₂]
    simp only [Category.assoc]
    rw [reassoc_of% e1, reassoc_of% e2, e3]
  have h2 : (X₁ ◁ (s ▷ X₂)) ≫ (p₁ ⊗ₘ ((p₁ ⊗ₘ p₂) ⊗ₘ p₂)) = p₁ ⊗ₘ (s ⊗ₘ p₂) := by
    rw [← MonoidalCategory.id_tensorHom, ← MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_comp_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.id_comp, hs]
  unfold crossedMul
  rw [key (X₁ ◁ (s ▷ X₂)), h2]

end SymPlGH.Evaluation.Odd.Chains

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Frames.CodeFamily SymPlGH.Evaluation.Odd.Fine SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces SymPlGH.Evaluation.Odd.Typed SymPlGH.Decision.Spaces.Pair
  SymPlGH.Evaluation.Odd.Detectors SymPlGH.Evaluation.Odd.Codes SymPlGH.OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- Composites of maps equal up to identifications of words are equal up to those identifications. -/
theorem heq_ocomp_congr {u v w u' v' w' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (hw : w = w')
    {g : R.OMap v w} {g' : R.OMap v' w'} {f : R.OMap u v} {f' : R.OMap u' v'} (hg : HEq g g') (hf : HEq f f') :
    HEq (ocomp laws g f) (ocomp laws g' f') := by
  subst hu hv hw
  cases hg
  cases hf
  rfl

/-- Tensor products of maps equal up to identifications of words are equal up to those identifications. -/
theorem heq_otensor_congr {u v u₂ v₂ u' v' u₂' v₂' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    (hu₂ : u₂ = u₂') (hv₂ : v₂ = v₂') {f : R.OMap u v} {f' : R.OMap u' v'} {g : R.OMap u₂ v₂}
    {g' : R.OMap u₂' v₂'} (hf : HEq f f') (hg : HEq g g') : HEq (otensor laws f g) (otensor laws f' g') := by
  subst hu hv hu₂ hv₂
  cases hf
  cases hg
  rfl

/-- Crossed products of maps equal up to identifications of the words are equal up to those identifications. -/
theorem heq_ocrossedMul_congr {a b a' b' : List (Fin R.letters)} (ha : a = a') (hb : b = b')
    {κ : R.OMap (b ++ a) (a ++ b)} {κ' : R.OMap (b' ++ a') (a' ++ b')} {m₁ : R.OMap (a ++ a) a}
    {m₁' : R.OMap (a' ++ a') a'} {m₂ : R.OMap (b ++ b) b} {m₂' : R.OMap (b' ++ b') b'} (hκ : HEq κ κ')
    (h₁ : HEq m₁ m₁') (h₂ : HEq m₂ m₂') : HEq (ocrossedMul laws κ m₁ m₂) (ocrossedMul laws κ' m₁' m₂') := by
  subst ha hb
  cases hκ
  cases h₁
  cases h₂
  rfl

/-- The crossed product is bilinear in the two products. -/
theorem ocrossedMul_smul {a b : List (Fin R.letters)} (κ : R.OMap (b ++ a) (a ++ b)) (c₁ c₂ : L.K)
    (m₁ : R.OMap (a ++ a) a) (m₂ : R.OMap (b ++ b) b) :
    ocrossedMul laws κ (c₁ • m₁) (c₂ • m₂) = (c₁ * c₂) • ocrossedMul laws κ m₁ m₂ := by
  unfold ocrossedMul
  rw [otensor_smul_left, otensor_smul_right, smul_smul, ocomp_smul_left]

variable {laws} in
/-- **Idempotent opened maps absorbed by the products and the passage may stand beside the passage in the crossed
product of opened maps.** -/
theorem ocrossedMul_of_absorb {a b : List (Fin R.letters)} {p₁ : R.OMap a a} {p₂ : R.OMap b b}
    {s : R.OMap (b ++ a) (a ++ b)} {m₁ : R.OMap (a ++ a) a} {m₂ : R.OMap (b ++ b) b} (hp₁ : R.OBimod laws p₁)
    (hp₂ : R.OBimod laws p₂) (hs : R.OBimod laws s) (h₁ : R.OBimod laws m₁) (h₂ : R.OBimod laws m₂)
    (hm₁ : ocomp laws m₁ (otensor laws p₁ p₁) = m₁) (hm₂ : ocomp laws m₂ (otensor laws p₂ p₂) = m₂)
    (hsa : ocomp laws (otensor laws p₁ p₂) s = s) :
    ocomp laws (otensor laws m₁ m₂) (ocast R (u' := (a ++ b) ++ (a ++ b)) (v' := (a ++ a) ++ (b ++ b))
      (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
      (otensor laws p₁ (otensor laws s p₂))) = ocrossedMul laws s m₁ m₂ := by
  have r1 : (wordRd laws p₁ ⊗ₘ wordRd laws p₁) ≫ wordRd laws m₁ = wordRd laws m₁ := by
    rw [← wordRd_otensor laws hp₁ hp₁, ← wordRd_ocomp laws (obimod_otensor hp₁ hp₁) h₁, hm₁]
  have r2 : (wordRd laws p₂ ⊗ₘ wordRd laws p₂) ≫ wordRd laws m₂ = wordRd laws m₂ := by
    rw [← wordRd_otensor laws hp₂ hp₂, ← wordRd_ocomp laws (obimod_otensor hp₂ hp₂) h₂, hm₂]
  have r3 : wordRd laws s ≫ (wordRd laws p₁ ⊗ₘ wordRd laws p₂) = wordRd laws s := by
    rw [← wordRd_otensor laws hp₁ hp₂, ← wordRd_ocomp laws hs (obimod_otensor hp₁ hp₂), hsa]
  have hX := obimod_otensor hp₁ (obimod_otensor hs hp₂)
  refine wordRd_injective laws (obimod_ocomp (obimod_otensor h₁ h₂) (obimod_ocast _ _ hX))
    (obimod_ocrossedMul hs h₁ h₂) ?_
  rw [wordRd_ocrossedMul hs h₁ h₂, ← Chains.crossedMul_absorb (wordRd laws p₁) (wordRd laws p₂) (wordRd laws s)
      (wordRd laws m₁) (wordRd laws m₂) r1 r2 r3,
    wordRd_ocomp laws (obimod_ocast _ _ hX) (obimod_otensor h₁ h₂), wordRd_ocast,
    wordRd_otensor laws hp₁ (obimod_otensor hs hp₂), wordRd_otensor laws hs hp₂, wordRd_otensor laws h₁ h₂]
  have a1 : (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ (⟨a⟩ ⊗ ⟨b⟩)).hom =
      eqToHom (WordCat.ext (List.append_assoc a b (a ++ b))) := rfl
  have a2 : (α_ (⟨b⟩ : WordCat laws) ⟨a⟩ ⟨b⟩).inv = eqToHom (WordCat.ext (List.append_assoc b a b).symm) := rfl
  have a3 : (α_ (⟨a⟩ : WordCat laws) ⟨b⟩ ⟨b⟩).hom = eqToHom (WordCat.ext (List.append_assoc a b b)) := rfl
  have a4 : (α_ (⟨a⟩ : WordCat laws) ⟨a⟩ (⟨b⟩ ⊗ ⟨b⟩)).inv =
      eqToHom (WordCat.ext (List.append_assoc a a (b ++ b)).symm) := rfl
  rw [a1, a2, a3, a4, MonoidalCategory.whiskerLeft_eqToHom, MonoidalCategory.whiskerLeft_eqToHom]
  simp only [Category.assoc, eqToHom_trans_assoc]

end RecordDatum

namespace RNatCell

open SymPlGH.Even.Record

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

open scoped Notation.Rn Notation.RLaws Notation.Cfc Notation.YB Notation.RngY Notation.ExtCY_2 Notation.WAY
  Notation.LObjY Notation.AlphY Notation.EActY Notation.CTY Notation.CBaseY Notation.EDagY


open scoped Notation.cw

/-- The realization depends only on the map. -/
theorem realNat_congr_hom {U W : Detectors.Alpha.AWords (LObjY)} {g g' : U ⟶ W} (e : g = g')
    (hg : g.hom ∈ (EActY).actual) (hg' : g'.hom ∈ (EActY).actual) :
    realNat Y N R' X E hK hO g hg = realNat Y N R' X E hK hO g' hg' := by
  subst e
  rfl

/-- The realization of the identity of a tensor product is the tensor product of the realizations of the
identities. -/
theorem heq_realNat_id_tensor (A B : Detectors.Alpha.AWords (LObjY)) :
    HEq (realNat Y N R' X E hK hO (𝟙 (A ⊗ B)) ((EActY).id_mem _))
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
        (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))) := by
  have e := realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) ((EActY).id_mem _) (g := 𝟙 A) (h := 𝟙 B)
  have e' := realNat_congr_hom Y N R' X E hK hO (MonoidalCategory.id_tensorHom_id A B)
    (actual_tensorHom_cell Y ((EActY).id_mem _) ((EActY).id_mem _)) ((EActY).id_mem _)
  exact (heq_of_eq (e'.symm.trans e)).trans (RecordDatum.heq_ocast _ _ _)

/-- The realization of the identity of a triple tensor product, in its two bracketings. -/
theorem heq_realNat_id_assoc (U V W : Detectors.Alpha.AWords (LObjY)) :
    HEq (realNat Y N R' X E hK hO (𝟙 (U ⊗ (V ⊗ W))) ((EActY).id_mem _))
      (realNat Y N R' X E hK hO (𝟙 ((U ⊗ V) ⊗ W)) ((EActY).id_mem _)) := by
  have a := (heq_realNat_id_tensor Y N R' X E hK hO U (V ⊗ W)).trans
    (RecordDatum.heq_otensor_congr (RLaws) rfl rfl (cellWord_tensor Y N R' X E V W).symm
      (cellWord_tensor Y N R' X E V W).symm HEq.rfl (heq_realNat_id_tensor Y N R' X E hK hO V W))
  have b := (heq_realNat_id_tensor Y N R' X E hK hO (U ⊗ V) W).trans
    (RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E U V).symm
      (cellWord_tensor Y N R' X E U V).symm rfl rfl (heq_realNat_id_tensor Y N R' X E hK hO U V) HEq.rfl)
  exact a.trans ((RecordDatum.heq_otensor_assoc _ _ _).symm.trans b.symm)

/-- **The realization of a map after the inverse associator** is the realization of the map, along the record
words. -/
theorem heq_realNat_assocInv {U V W Z : Detectors.Alpha.AWords (LObjY)} {G : (U ⊗ V) ⊗ W ⟶ Z}
    (hG : G.hom ∈ (EActY).actual) (hαG : ((α_ U V W).inv ≫ G).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO ((α_ U V W).inv ≫ G) hαG) (realNat Y N R' X E hK hO G hG) := by
  have hG' : ((α_ U V W).hom ≫ (α_ U V W).inv ≫ G).hom ∈ (EActY).actual :=
    (EActY).comp_mem ((EActY).associator_mem _ _ _) hαG
  have e := realNat_assoc_comp Y N R' X E hK hO hαG hG'
  have e' := realNat_congr_hom Y N R' X E hK hO (Iso.hom_inv_id_assoc (α_ U V W) G) hG' hG
  exact ((RecordDatum.heq_ocast _ _ _).symm.trans (heq_of_eq e.symm)).trans (heq_of_eq e')

/-- **The realization of a map followed by the associator** is the realization of the map, along the record words. -/
theorem heq_realNat_comp_assocHom {Z U V W : Detectors.Alpha.AWords (LObjY)} {G : Z ⟶ (U ⊗ V) ⊗ W}
    (hG : G.hom ∈ (EActY).actual) (hGa : (G ≫ (α_ U V W).hom).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO (G ≫ (α_ U V W).hom) hGa) (realNat Y N R' X E hK hO G hG) := by
  have hα : (α_ U V W).hom.hom ∈ (EActY).actual := (EActY).associator_mem _ _ _
  have s1 := (ocomp_realNat Y N R' X E hK hO hG hα).symm
  have s2 := (ocomp_realNat Y N R' X E hK hO hG ((EActY).id_mem _)).trans
    (realNat_congr_hom Y N R' X E hK hO (Category.comp_id G) _ hG)
  have h1 := realNat_assoc_comp Y N R' X E hK hO ((EActY).id_mem _)
    ((EActY).comp_mem hα ((EActY).id_mem _)) (G := 𝟙 (U ⊗ (V ⊗ W)))
  have h2 := realNat_congr_hom Y N R' X E hK hO (Category.comp_id (α_ U V W).hom)
    ((EActY).comp_mem hα ((EActY).id_mem _)) hα
  have hαid : HEq (realNat Y N R' X E hK hO (α_ U V W).hom hα)
      (realNat Y N R' X E hK hO (𝟙 ((U ⊗ V) ⊗ W)) ((EActY).id_mem _)) :=
    (heq_of_eq (h2.symm.trans h1)).trans ((RecordDatum.heq_ocast _ _ _).trans
      (heq_realNat_id_assoc Y N R' X E hK hO U V W))
  refine (heq_of_eq s1).trans ((RecordDatum.heq_ocomp_congr (RLaws) rfl rfl
    (cellWord_assoc Y N R' X E U V W).symm hαid HEq.rfl).trans (heq_of_eq s2))

/-- **The realization of a crossed product of two words** (Lemma 15.17): the realization of
`crossedMul σ M₁ M₂` is, along the record words, the products of the realizations of `M₁` and `M₂` after the
realization of the passage `σ` between the realizations of the identities of the two words. -/
theorem heq_realNat_crossedMul {U₁ U₂ : Detectors.Alpha.AWords (LObjY)} (σ : U₂ ⊗ U₁ ⟶ U₁ ⊗ U₂)
    (M₁ : U₁ ⊗ U₁ ⟶ U₁) (M₂ : U₂ ⊗ U₂ ⟶ U₂) (hσ : σ.hom ∈ (EActY).actual) (h₁ : M₁.hom ∈ (EActY).actual)
    (h₂ : M₂.hom ∈ (EActY).actual) (hc : (crossedMul σ M₁ M₂).hom ∈ (EActY).actual) :
    HEq (realNat Y N R' X E hK hO (crossedMul σ M₁ M₂) hc)
      (RecordDatum.ocomp (RLaws) (RecordDatum.otensor (RLaws)
          (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₁ U₁).symm rfl (realNat Y N R' X E hK hO M₁ h₁))
          (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₂ U₂).symm rfl (realNat Y N R' X E hK hO M₂ h₂)))
        (RecordDatum.ocast (Rn)
          (u' := (cellWord Y N R' X E U₁ ++ cellWord Y N R' X E U₂) ++
            (cellWord Y N R' X E U₁ ++ cellWord Y N R' X E U₂))
          (v' := (cellWord Y N R' X E U₁ ++ cellWord Y N R' X E U₁) ++
            (cellWord Y N R' X E U₂ ++ cellWord Y N R' X E U₂))
          (by simp only [List.append_assoc]) (by simp only [List.append_assoc])
          (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 U₁) ((EActY).id_mem _))
            (RecordDatum.otensor (RLaws)
              (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₂ U₁).symm
                (cellWord_tensor Y N R' X E U₁ U₂).symm (realNat Y N R' X E hK hO σ hσ))
              (realNat Y N R' X E hK hO (𝟙 U₂) ((EActY).id_mem _)))))) := by
  have aI : (α_ U₂ U₁ U₂).inv.hom ∈ (EActY).actual := ActualClass.associator_inv_mem (act := EActY) _ _ _
  have aI' : (α_ U₁ U₁ (U₂ ⊗ U₂)).inv.hom ∈ (EActY).actual :=
    ActualClass.associator_inv_mem (act := EActY) _ _ _
  have aS : (σ ⊗ₘ 𝟙 U₂).hom ∈ (EActY).actual := actual_tensorHom_cell Y hσ ((EActY).id_mem _)
  have aA : (α_ U₁ U₂ U₂).hom.hom ∈ (EActY).actual := (EActY).associator_mem _ _ _
  have aSA : ((σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom).hom ∈ (EActY).actual := (EActY).comp_mem aS aA
  have aT : ((α_ U₂ U₁ U₂).inv ≫ (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom).hom ∈ (EActY).actual :=
    (EActY).comp_mem aI aSA
  have aW : (𝟙 U₁ ⊗ₘ ((α_ U₂ U₁ U₂).inv ≫ (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom)).hom ∈ (EActY).actual :=
    actual_tensorHom_cell Y ((EActY).id_mem _) aT
  have aM : (M₁ ⊗ₘ M₂).hom ∈ (EActY).actual := actual_tensorHom_cell Y h₁ h₂
  have aIM : ((α_ U₁ U₁ (U₂ ⊗ U₂)).inv ≫ (M₁ ⊗ₘ M₂)).hom ∈ (EActY).actual := (EActY).comp_mem aI' aM
  have aG : ((𝟙 U₁ ⊗ₘ ((α_ U₂ U₁ U₂).inv ≫ (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom)) ≫
      ((α_ U₁ U₁ (U₂ ⊗ U₂)).inv ≫ (M₁ ⊗ₘ M₂))).hom ∈ (EActY).actual := (EActY).comp_mem aW aIM
  have aα : (α_ U₁ U₂ (U₁ ⊗ U₂)).hom.hom ∈ (EActY).actual := (EActY).associator_mem _ _ _
  have hcm : crossedMul σ M₁ M₂ = (α_ U₁ U₂ (U₁ ⊗ U₂)).hom ≫ ((𝟙 U₁ ⊗ₘ ((α_ U₂ U₁ U₂).inv ≫
      (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom)) ≫ ((α_ U₁ U₁ (U₂ ⊗ U₂)).inv ≫ (M₁ ⊗ₘ M₂))) := by
    simp only [crossedMul, MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have s0 := realNat_congr_hom Y N R' X E hK hO hcm hc ((EActY).comp_mem aα aG)
  have s1 := realNat_assoc_comp Y N R' X E hK hO aG ((EActY).comp_mem aα aG)
  have s2 := (ocomp_realNat Y N R' X E hK hO aW aIM).symm
  have sM : HEq (realNat Y N R' X E hK hO ((α_ U₁ U₁ (U₂ ⊗ U₂)).inv ≫ (M₁ ⊗ₘ M₂)) aIM)
      (RecordDatum.otensor (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₁ U₁).symm rfl (realNat Y N R' X E hK hO M₁ h₁))
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₂ U₂).symm rfl (realNat Y N R' X E hK hO M₂ h₂))) :=
    (heq_realNat_assocInv Y N R' X E hK hO aM aIM).trans
      ((heq_of_eq (realNat_tensorHom Y N R' X E hK hO h₁ h₂)).trans ((RecordDatum.heq_ocast _ _ _).trans
        (RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E U₁ U₁).symm rfl
          (cellWord_tensor Y N R' X E U₂ U₂).symm rfl (RecordDatum.heq_ocast _ _ _).symm
          (RecordDatum.heq_ocast _ _ _).symm)))
  have sT : HEq (realNat Y N R' X E hK hO ((α_ U₂ U₁ U₂).inv ≫ (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom) aT)
      (RecordDatum.otensor (RLaws)
        (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₂ U₁).symm (cellWord_tensor Y N R' X E U₁ U₂).symm
          (realNat Y N R' X E hK hO σ hσ))
        (realNat Y N R' X E hK hO (𝟙 U₂) ((EActY).id_mem _))) :=
    (heq_realNat_assocInv Y N R' X E hK hO aSA aT).trans
      ((heq_realNat_comp_assocHom Y N R' X E hK hO aS aSA).trans
        ((heq_of_eq (realNat_tensorHom Y N R' X E hK hO hσ ((EActY).id_mem _))).trans
          ((RecordDatum.heq_ocast _ _ _).trans
            (RecordDatum.heq_otensor_congr (RLaws) (cellWord_tensor Y N R' X E U₂ U₁).symm
              (cellWord_tensor Y N R' X E U₁ U₂).symm rfl rfl (RecordDatum.heq_ocast _ _ _).symm HEq.rfl))))
  have sW : HEq (realNat Y N R' X E hK hO
        (𝟙 U₁ ⊗ₘ ((α_ U₂ U₁ U₂).inv ≫ (σ ⊗ₘ 𝟙 U₂) ≫ (α_ U₁ U₂ U₂).hom)) aW)
      (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 U₁) ((EActY).id_mem _))
        (RecordDatum.otensor (RLaws)
          (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E U₂ U₁).symm (cellWord_tensor Y N R' X E U₁ U₂).symm
            (realNat Y N R' X E hK hO σ hσ))
          (realNat Y N R' X E hK hO (𝟙 U₂) ((EActY).id_mem _)))) :=
    (heq_of_eq (realNat_tensorHom Y N R' X E hK hO ((EActY).id_mem _) aT)).trans
      ((RecordDatum.heq_ocast _ _ _).trans (RecordDatum.heq_otensor_congr (RLaws) rfl rfl
        (by simp only [← cellWord_tensor Y N R' X E, List.append_assoc])
        (by simp only [← cellWord_tensor Y N R' X E, List.append_assoc])
        HEq.rfl sT))
  exact (heq_of_eq (s0.trans s1)).trans ((RecordDatum.heq_ocast _ _ _).trans ((heq_of_eq s2).trans
    (RecordDatum.heq_ocomp_congr (RLaws) (by simp only [← cellWord_tensor Y N R' X E, List.append_assoc])
      (by simp only [← cellWord_tensor Y N R' X E, List.append_assoc]) (cellWord_tensor Y N R' X E U₁ U₂).symm
      sM (sW.trans (RecordDatum.heq_ocast _ _ _).symm))))

/-- **The realization of a map from a tensor product absorbs the realizations of the identities of the factors.** -/
theorem heq_ocomp_realNat_idTensor {A B W : Detectors.Alpha.AWords (LObjY)} (G : A ⊗ B ⟶ W)
    (hG : G.hom ∈ (EActY).actual) :
    HEq (RecordDatum.ocomp (RLaws) (RecordDatum.ocast (Rn) (cellWord_tensor Y N R' X E A B).symm rfl
        (realNat Y N R' X E hK hO G hG))
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
          (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _))))
      (realNat Y N R' X E hK hO G hG) := by
  have e := (ocomp_realNat Y N R' X E hK hO ((EActY).id_mem _) hG).trans
    (realNat_congr_hom Y N R' X E hK hO (Category.id_comp G) _ hG)
  exact (RecordDatum.heq_ocomp_congr (RLaws) (cellWord_tensor Y N R' X E A B)
    (cellWord_tensor Y N R' X E A B) rfl (RecordDatum.heq_ocast _ _ _)
    (heq_realNat_id_tensor Y N R' X E hK hO A B).symm).trans (heq_of_eq e)

/-- **The realization of a map into a tensor product is absorbed by the realizations of the identities of the
factors.** -/
theorem heq_ocomp_idTensor_realNat {Z A B : Detectors.Alpha.AWords (LObjY)} (G : Z ⟶ A ⊗ B)
    (hG : G.hom ∈ (EActY).actual) {z : List (Fin (Rn).letters)} (hz : cellWord Y N R' X E Z = z) :
    HEq (RecordDatum.ocomp (RLaws)
        (RecordDatum.otensor (RLaws) (realNat Y N R' X E hK hO (𝟙 A) ((EActY).id_mem _))
          (realNat Y N R' X E hK hO (𝟙 B) ((EActY).id_mem _)))
        (RecordDatum.ocast (Rn) hz (cellWord_tensor Y N R' X E A B).symm (realNat Y N R' X E hK hO G hG)))
      (realNat Y N R' X E hK hO G hG) := by
  have e := (ocomp_realNat Y N R' X E hK hO hG ((EActY).id_mem _)).trans
    (realNat_congr_hom Y N R' X E hK hO (Category.comp_id G) _ hG)
  exact (RecordDatum.heq_ocomp_congr (RLaws) hz.symm (cellWord_tensor Y N R' X E A B)
    (cellWord_tensor Y N R' X E A B) (heq_realNat_id_tensor Y N R' X E hK hO A B).symm
    (RecordDatum.heq_ocast _ _ _)).trans (heq_of_eq e)

end RNatCell

end SymPlGH.Evaluation.Odd.Record
