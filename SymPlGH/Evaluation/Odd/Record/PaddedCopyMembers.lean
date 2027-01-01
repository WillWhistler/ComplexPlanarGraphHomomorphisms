module

public import SymPlGH.Evaluation.Odd.Record.PaddedPassageCopy
public import SymPlGH.Evaluation.Odd.Record.PaddedPassageRestrict
public import SymPlGH.Evaluation.Odd.Fine.FrontPassage
public import SymPlGH.Core.Checkerboard.CheckerboardReturnCovariance

/-!
# The COPY law and the unit law of the full-frame padded passage (Lemma 15.16)

Lemma 15.16 (the padding: the padded relative crossing conjugated by the two presentations is the ordinary
passage, natural for the COPY of `D_L`, the two consecutive contractions on two inputs being the free presentation of
`pF(D_L ⊗ D_L)` and the old passage being product-natural, with genuine unitary mates and the unit flip);
Theorem 15.11 (a unitary passage natural for the COPY product and the uniform unit has checkerboard block
projections).

Over the members of a frame bank opened by the slots before the last two:

* `fullMember_associator`, `fullMember_associator_inv`, `fullMember_leftUnitor`, `fullMember_rightUnitor_inv`: the
  full members of the coherence maps of the words are the reassociations and unitors beside the frame;
  `fullMember_wordHom`: the full member of the opening of a natural map `g` of word carriers is `1 ⊗ g`, read without
  asking the opening to be a member of the bank (`fullMember_eq_of_reads`).
* `padWords rZ rD c`: the transport `j_(D Z)ᴴ c j_(Z D)` of a map `c : D ⊗ Z → Z ⊗ D` of ranges to the base words;
  `padPass_wordsCopy`, `padPass_wordsUnit`, `padPass_wordsSupport`: its COPY square, its unit square and its support
  in the range of `Z`, from the squares of `c` (`MoritaDict.Rel.transport`, `MoritaDict.transport_unit`).
* `padPassMember_copy`, `padPassMember_unit`, `padPassMember_support`: the same for the full member
  `N_T = padPassMember`, by the functoriality of the full members (`Fine.CopyMember`, `Fine.UnitMember`,
  `Fine.RangeSupported`).
* `padPass_rangeCopy`, `padPass_rangeUnit`, `padPass_rangeBlocks`: on the range of `E_T`, the restricted full-frame
  padded passage `c^A` is natural for the product of the coordinates of the base word of `D`, passes the uniform unit,
  and has checkerboard block projections (Theorem 15.11).
* `Shores.chainPadding_rangeBlocks`: the checkerboard block projections of `c^A` for the padded passage
  `padPass χ χ' F` of a shore, the product and the unit of the cut probe passing by `padPass_mul` and `padPass_unit`
  with the genuine unitary mate `χ' = evMate χ`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section Members

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

section Laws

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)

include hcard hA h_vv

/-- **The full member of the associator** is the reassociation beside the frame. -/
theorem fullMember_associator (u v w : Word L) :
    Fine.fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.associator (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ _ u v w).hom =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (CodeFamily.Carrier.assocMat (Fine.wordTy Y u) (Fine.wordTy Y v) (Fine.wordTy Y w))ᴴ := by
  rw [Fine.fullMember, Fine.pairRead_associator hcard hA h_vv]
  exact (Fine.pairOpened_one_kron _ sort).eq_lastPairOpen.symm

/-- The full member of the inverse associator. -/
theorem fullMember_associator_inv (u v w : Word L) :
    Fine.fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.associator (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ _ u v w).inv =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        CodeFamily.Carrier.assocMat (Fine.wordTy Y u) (Fine.wordTy Y v) (Fine.wordTy Y w) := by
  have h := Fine.fullMember_adjoint hcard hA h_vv
    ((Fine.pairOpenedAct R hV hp P pass B).associator_mem u v w)
  rw [(ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_associator] at h
  rw [h, fullMember_associator hcard hA h_vv]
  exact (by rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose] :
    ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
      (CodeFamily.Carrier.assocMat (Fine.wordTy Y u) (Fine.wordTy Y v) (Fine.wordTy Y w))ᴴ)ᴴ =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        CodeFamily.Carrier.assocMat (Fine.wordTy Y u) (Fine.wordTy Y v) (Fine.wordTy Y w))

/-- The full member of the left unitor. -/
theorem fullMember_leftUnitor (u : Word L) :
    Fine.fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.leftUnitor (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ _ u).hom =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (CodeFamily.Carrier.leftUnitorMat (Fine.wordTy Y u) : Matrix (Fine.wordTy Y u) (Unit × Fine.wordTy Y u) ℂ) := by
  rw [Fine.fullMember, Fine.pairRead_leftUnitor hcard hA h_vv]
  exact (Fine.pairOpened_one_kron _ sort).eq_lastPairOpen.symm

/-- The full member of the inverse right unitor. -/
theorem fullMember_rightUnitor_inv (u : Word L) :
    Fine.fullMember R hV hp P pass B
        (@MonoidalCategoryStruct.rightUnitor (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ _ u).inv =
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (CodeFamily.Carrier.rightUnitorMat (Fine.wordTy Y u) :
          Matrix (Fine.wordTy Y u) (Fine.wordTy Y u × Unit) ℂ))ᴴ := by
  have h := Fine.fullMember_adjoint hcard hA h_vv
    ((Fine.pairOpenedAct R hV hp P pass B).rightUnitor_mem u)
  rw [(ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor] at h
  rw [h, Fine.fullMember, Fine.pairRead_rightUnitor hcard hA h_vv]
  exact congrArg conjTranspose (Fine.pairOpened_one_kron _ sort).eq_lastPairOpen.symm

/-- **The full member of an actual map is any regular frame matrix opened by the slots before the last two whose
compression transports the map**: the reading at the last two slots is unique without asking the matrix to be a member
of the bank. -/
theorem fullMember_eq_of_reads {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {M : Matrix (F.Tup sort × Fine.wordTy Y v) (F.Tup sort × Fine.wordTy Y u) ℂ}
    {f : Matrix (F.Tup (Fine.lastTwo sort) × Fine.wordTy Y v) (F.Tup (Fine.lastTwo sort) × Fine.wordTy Y u) ℂ}
    (hM : Fine.PairOpened sort M f) (rM : Fine.FrameBank.Regular (R := R) M)
    (g : Matrix (Fin k × Fine.wordTy Y v) (Fin k × Fine.wordTy Y u) ℂ)
    (hb : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) g)
    (hgM : g = Fine.FrameBank.cmp (R := R) M)
    (e : Fine.wordTransport R hV hp P pass φ.hom = Fine.OpenedCarrierData.cmpHom g hb) :
    Fine.fullMember R hV hp P pass B φ = M := by
  obtain ⟨M₀, -, hM₀, rM₀, g₀, hb₀, hgM₀, e₀⟩ := Fine.pairReads_pairRead hφ
  have hcmp : Fine.FrameBank.cmp (R := R) M₀ = Fine.FrameBank.cmp (R := R) M :=
    hgM₀.symm.trans ((Fine.cmpHom_injective h_vv hb₀ hb (e₀.symm.trans e)).trans hgM)
  have hQ : (F.regularProjectionOn sort ⊗ₖ (1 : Matrix (Fine.wordTy Y v) (Fine.wordTy Y v) ℂ)) * (M₀ - M) = 0 := by
    rw [Matrix.mul_sub, ← Fine.regular_cmp M₀ rM₀, ← Fine.regular_cmp M rM, hcmp, sub_self]
  have hf := sub_eq_zero.mp ((hM₀.sub hM).eq_zero_of_regular hcard hA hQ)
  rw [Fine.fullMember, hf]
  exact hM.eq_lastPairOpen.symm

/-- **The full member of the opening of a natural map `g` of word carriers is `1 ⊗ g`** when the opening is actual. -/
theorem fullMember_wordHom {u v : Word L} {g : Matrix (Fine.wordTy Y v) (Fine.wordTy Y u) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P u) (Fine.wordCar P v) g)
    {f : Words.real (Fine.letterRead R hV hp P pass) u ⟶ Words.real (Fine.letterRead R hV hp P pass) v}
    (e : f = (Fine.wordIso R hV hp P pass u).hom ≫ Fine.wordHom R hV hp P pass hg ≫
      (Fine.wordIso R hV hp P pass v).inv)
    (hφ : (InducedCategory.homMk f : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v) ∈
      (Fine.pairOpenedAct R hV hp P pass B).actual) :
    Fine.fullMember R hV hp P pass B
        (InducedCategory.homMk f : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ u v) =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g := by
  subst e
  have hn := Fine.passNatural_of_hom R hV hp hg (pass u) (pass v)
  refine fullMember_eq_of_reads hcard hA h_vv hφ (Fine.pairOpened_one_kron g sort) (Fine.FrameBank.regular_one_kron _)
    ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ g) (Fine.OpenedCarrierData.isBimMat_opening hn)
    (Fine.FrameBank.cmp_one_kron _).symm ?_
  change (Fine.wordIso R hV hp P pass u).inv ≫ ((Fine.wordIso R hV hp P pass u).hom ≫
      Fine.wordHom R hV hp P pass hg ≫ (Fine.wordIso R hV hp P pass v).inv) ≫ (Fine.wordIso R hV hp P pass v).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  exact Fine.wordHom_eq_cmpHom hg (Fine.OpenedCarrierData.isBimMat_opening hn)

end Laws

section Squares

variable {Z D : BimCat (Fine.cornerRefFrobenius hV)}
  (rZ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) Z)
  (rD : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) D)

/-- **The transport `j_(D Z)ᴴ c j_(Z D)` of a map `c : D ⊗ Z → Z ⊗ D` of ranges** to their base words, the map whose
full member is `padPassMember`. -/
abbrev padWords (c : D ⊗ Z ⟶ Z ⊗ D) :
    @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (.tensor rD.base rZ.base)
      (.tensor rZ.base rD.base) :=
  baseHom (BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ c ≫ (rangeTensor _ rZ rD).j)

/-- **The COPY square of a passage, transported to the base words** (Lemma 15.16): if the product `m_D` of `D`
corresponds to itself across the two-strand dictionary of `c` and `c`, and `m'` on the base word of `D` restricts to
`m_D` along the inclusion `j_D` in both directions, then the transport `T = j_(D Z)ᴴ c j_(Z D)` satisfies
`(m' ⊗ 1) T = α (1 ⊗ T) α⁻¹ (T ⊗ 1) α (1 ⊗ m')` in the word category. -/
theorem padPass_wordsCopy {c : D ⊗ Z ⟶ Z ⊗ D} {mD : D ⊗ D ⟶ D}
    (hmul : MoritaDict.Rel (MoritaDict.tens c c) c mD mD)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor rD.base rD.base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint rD.j =
      (BimCat.bimMonoidalDagger.adjoint rD.j ⊗ₘ BimCat.bimMonoidalDagger.adjoint rD.j) ≫ mD)
    (h2 : mD ≫ rD.j = (rD.j ⊗ₘ rD.j) ≫ m') :
    (baseHom m' ▷ rZ.base) ≫ padWords rZ rD c =
      (MonoidalCategoryStruct.associator (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rD.base rD.base
          rZ.base).hom ≫
        MonoidalCategoryStruct.whiskerLeft (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rD.base
          (padWords rZ rD c) ≫
        (MonoidalCategoryStruct.associator (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rD.base rZ.base
          rD.base).inv ≫
        (padWords rZ rD c ▷ rD.base) ≫
        (MonoidalCategoryStruct.associator (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rZ.base rD.base
          rD.base).hom ≫
        MonoidalCategoryStruct.whiskerLeft (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rZ.base
          (baseHom m') := by
  have h := MoritaDict.Rel.transport (d := BimCat.bimMonoidalDagger) hmul rD.j rZ.j rZ.iso h1 h2
  unfold MoritaDict.Rel MoritaDict.tens at h
  ext
  change (m' ▷ Words.real (Fine.letterRead R hV hp P pass) rZ.base) ≫
      (BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j)) =
    (α_ (Words.real (Fine.letterRead R hV hp P pass) rD.base) (Words.real (Fine.letterRead R hV hp P pass) rD.base)
        (Words.real (Fine.letterRead R hV hp P pass) rZ.base)).hom ≫
      (Words.real (Fine.letterRead R hV hp P pass) rD.base ◁
        (BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j))) ≫
      (α_ (Words.real (Fine.letterRead R hV hp P pass) rD.base) (Words.real (Fine.letterRead R hV hp P pass) rZ.base)
        (Words.real (Fine.letterRead R hV hp P pass) rD.base)).inv ≫
      ((BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j)) ▷
        Words.real (Fine.letterRead R hV hp P pass) rD.base) ≫
      (α_ (Words.real (Fine.letterRead R hV hp P pass) rZ.base) (Words.real (Fine.letterRead R hV hp P pass) rD.base)
        (Words.real (Fine.letterRead R hV hp P pass) rD.base)).hom ≫
      (Words.real (Fine.letterRead R hV hp P pass) rZ.base ◁ m')
  rw [ReadWords.adjoint_tensorHom', h]
  simp only [Category.assoc]

/-- **The unit square of a passage, transported to the base words** (Lemma 15.16, the unit
flip): if the unit `u_D` of
`D` passes `c` literally and `u'` restricts to `u_D` along `j_D`, then `(u' ⊗ 1) T = λ ρ⁻¹ (E_Z ⊗ 1) (1 ⊗ u')`, when the
range of `Z ⊗ D` is the range of `Z` beside all of the base word of `D`. -/
theorem padPass_wordsUnit {c : D ⊗ Z ⟶ Z ⊗ D} {uD : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ D}
    (hunit : MoritaDict.Rel (MoritaDict.unitDict Z) c uD uD)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : u' ≫ BimCat.bimMonoidalDagger.adjoint rD.j = uD)
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base) :
    (baseHom u' ▷ rZ.base) ≫ padWords rZ rD c =
      (MonoidalCategoryStruct.leftUnitor (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rZ.base).hom ≫
        (MonoidalCategoryStruct.rightUnitor (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rZ.base).inv ≫
        (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Word.empty) ≫
        MonoidalCategoryStruct.whiskerLeft (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rZ.base
          (baseHom u') := by
  have hR' : (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ⊗ₘ (BimCat.bimMonoidalDagger.adjoint rD.j ≫ rD.j) =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base := by
    have e : BimCat.bimMonoidalDagger.adjoint (rZ.j ⊗ₘ rD.j) ≫ (rZ.j ⊗ₘ rD.j) =
        (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ⊗ₘ (BimCat.bimMonoidalDagger.adjoint rD.j ≫ rD.j) := by
      rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom]
    exact e.symm.trans hR
  have h := MoritaDict.transport_unit (d := BimCat.bimMonoidalDagger) hunit rD.j rZ.j h1 hR'
  ext
  change (u' ▷ Words.real (Fine.letterRead R hV hp P pass) rZ.base) ≫
      (BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j)) =
    (λ_ (Words.real (Fine.letterRead R hV hp P pass) rZ.base)).hom ≫
      (ρ_ (Words.real (Fine.letterRead R hV hp P pass) rZ.base)).inv ≫
      ((BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ 𝟙_ (BimCat (Fine.cornerRefFrobenius hV))) ≫
      (Words.real (Fine.letterRead R hV hp P pass) rZ.base ◁ u')
  rw [ReadWords.adjoint_tensorHom']
  exact h

/-- **The transported passage lies in the range of `Z` on its output.** -/
theorem padPass_wordsSupport (c : D ⊗ Z ⟶ Z ⊗ D) :
    padWords rZ rD c ≫ (baseHom (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ rD.base) = padWords rZ rD c := by
  ext
  change (BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j)) ≫
      ((BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base) =
    BimCat.bimMonoidalDagger.adjoint (rD.j ⊗ₘ rZ.j) ≫ c ≫ (rZ.j ⊗ₘ rD.j)
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
    ← Category.assoc rZ.j, rZ.iso, Category.id_comp, Category.comp_id]

section Full

variable (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
  (h_vv : V * Vᴴ = 1)
  {c : D ⊗ Z ⟶ Z ⊗ D}
  (hc : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rD rZ) (rangeTensor _ rZ rD) c)

include hcard hA h_vv hc

set_option maxHeartbeats 400000 in
/-- **The COPY square in full members** (Lemma 15.16): `N_T (1 ⊗ g ⊗ 1) = (1 ⊗ 1 ⊗ g)` times the full member of the
two-strand passage, for the full member `1 ⊗ g` of the product `m'` of the base word of `D`. -/
theorem padPassMember_copy {mD : D ⊗ D ⟶ D} (hmul : MoritaDict.Rel (MoritaDict.tens c c) c mD mD)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor rD.base rD.base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint rD.j =
      (BimCat.bimMonoidalDagger.adjoint rD.j ⊗ₘ BimCat.bimMonoidalDagger.adjoint rD.j) ≫ mD)
    (h2 : mD ≫ rD.j = (rD.j ⊗ₘ rD.j) ≫ m') (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {g : Matrix (Fine.wordTy Y rD.base) (Fine.wordTy Y rD.base × Fine.wordTy Y rD.base) ℂ}
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g) :
    Fine.CopyMember (F.framePassage (Fine.wordCar P rD.base) sort) g (F.framePassage (Fine.wordCar P rZ.base) sort)
      (padPassMember B rZ rD c) := by
  have e := congrArg (Fine.fullMember R hV hp P pass B) (padPass_wordsCopy rZ rD hmul m' h1 h2)
  have hT : padWords rZ rD c ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := hc
  have wμ := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem rZ.base hμ
  have a1 := (Fine.pairOpenedAct R hV hp P pass B).associator_mem rD.base rD.base rZ.base
  have wl := (Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem rD.base hT
  have a2 : (MonoidalCategoryStruct.associator (C := ReadWords.Words (Fine.letterRead R hV hp P pass)) rD.base
      rZ.base rD.base).inv ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := by
    rw [← (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_associator]
    exact (Fine.pairOpenedAct R hV hp P pass B).adjoint_mem
      ((Fine.pairOpenedAct R hV hp P pass B).associator_mem _ _ _)
  have wr := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem rD.base hT
  have a3 := (Fine.pairOpenedAct R hV hp P pass B).associator_mem rZ.base rD.base rD.base
  have wμ' := (Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem rZ.base hμ
  have cm : ∀ {X₁ X₂ X₃ : ReadWords.Words (Fine.letterRead R hV hp P pass)} {f : X₁ ⟶ X₂} {f' : X₂ ⟶ X₃},
      f ∈ (Fine.pairOpenedAct R hV hp P pass B).actual → f' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual →
        f ≫ f' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual :=
    fun h₁ h₂ => (Fine.pairOpenedAct R hV hp P pass B).comp_mem h₁ h₂
  rw [Fine.fullMember_comp hcard hA h_vv wμ hT] at e
  rw [Fine.fullMember_whiskerRight hcard hA h_vv hμ] at e
  rw [hfm] at e
  rw [Fine.fullMember_comp hcard hA h_vv a1 (cm wl (cm a2 (cm wr (cm a3 wμ'))))] at e
  rw [Fine.fullMember_comp hcard hA h_vv wl (cm a2 (cm wr (cm a3 wμ')))] at e
  rw [Fine.fullMember_comp hcard hA h_vv a2 (cm wr (cm a3 wμ'))] at e
  rw [Fine.fullMember_comp hcard hA h_vv wr (cm a3 wμ')] at e
  rw [Fine.fullMember_comp hcard hA h_vv a3 wμ'] at e
  rw [Fine.fullMember_whiskerLeft hcard hA h_vv hμ, hfm] at e
  rw [Fine.fullMember_whiskerLeft hcard hA h_vv hT, Fine.fullMember_whiskerRight hcard hA h_vv hT] at e
  rw [fullMember_associator (R := R) (hV := hV) (hp := hp) (pass := pass) (B := B) hcard hA h_vv rD.base rD.base
      rZ.base,
    fullMember_associator (R := R) (hV := hV) (hp := hp) (pass := pass) (B := B) hcard hA h_vv rZ.base rD.base
      rD.base,
    fullMember_associator_inv (R := R) (hV := hV) (hp := hp) (pass := pass) (B := B) hcard hA h_vv rD.base rZ.base
      rD.base] at e
  exact e

/-- **The unit square in full members** (Lemma 15.16, the unit flip):
`N_T (η ⊗ 1) = (1 ⊗ 1 ⊗ η) (E_T ⊗ 1) ρ⁻¹ λ` for
the full member `1 ⊗ η` of the unit `u'` of the base word of `D`. -/
theorem padPassMember_unit {uD : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ D}
    (hunit : MoritaDict.Rel (MoritaDict.unitDict Z) c uD uD)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : u' ≫ BimCat.bimMonoidalDagger.adjoint rD.j = uD)
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfm : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y rD.base)) :
    Fine.UnitMember (F.framePassage (Fine.wordCar P rZ.base) sort) (padPassMember B rZ rD c)
      (padRangeMember B rZ) := by
  have e := congrArg (Fine.fullMember R hV hp P pass B) (padPass_wordsUnit rZ rD hunit u' h1 hR)
  have hT : padWords rZ rD c ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := hc
  have wη := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem rZ.base hη
  have l := (Fine.pairOpenedAct R hV hp P pass B).leftUnitor_mem rZ.base
  have ρi : (MonoidalCategoryStruct.rightUnitor (C := ReadWords.Words (Fine.letterRead R hV hp P pass))
      rZ.base).inv ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := by
    rw [← (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor]
    exact (Fine.pairOpenedAct R hV hp P pass B).adjoint_mem
      ((Fine.pairOpenedAct R hV hp P pass B).rightUnitor_mem _)
  have wE := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem Word.empty rZ.proj
  have wη' := (Fine.pairOpenedAct R hV hp P pass B).whiskerLeft_mem rZ.base hη
  have cm : ∀ {X₁ X₂ X₃ : ReadWords.Words (Fine.letterRead R hV hp P pass)} {f : X₁ ⟶ X₂} {f' : X₂ ⟶ X₃},
      f ∈ (Fine.pairOpenedAct R hV hp P pass B).actual → f' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual →
        f ≫ f' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual :=
    fun h₁ h₂ => (Fine.pairOpenedAct R hV hp P pass B).comp_mem h₁ h₂
  rw [Fine.fullMember_comp hcard hA h_vv wη hT, Fine.fullMember_whiskerRight hcard hA h_vv hη, hfm,
    Fine.fullMember_comp hcard hA h_vv l (cm ρi (cm wE wη')), Fine.fullMember_comp hcard hA h_vv ρi (cm wE wη'),
    Fine.fullMember_comp hcard hA h_vv wE wη', Fine.fullMember_whiskerLeft hcard hA h_vv hη, hfm,
    Fine.fullMember_whiskerRight hcard hA h_vv rZ.proj,
    fullMember_leftUnitor (R := R) (hV := hV) (hp := hp) (pass := pass) (B := B) hcard hA h_vv rZ.base,
    fullMember_rightUnitor_inv (R := R) (hV := hV) (hp := hp) (pass := pass) (B := B) hcard hA h_vv rZ.base] at e
  exact e

/-- **The padded passage lies in the range of `E_T` on its output** in full members. -/
theorem padPassMember_support : Fine.RangeSupported (padRangeMember B rZ) (padPassMember B rZ rD c) := by
  have e := congrArg (Fine.fullMember R hV hp P pass B) (padPass_wordsSupport rZ rD c)
  have hT : padWords rZ rD c ∈ (Fine.pairOpenedAct R hV hp P pass B).actual := hc
  have wE := (Fine.pairOpenedAct R hV hp P pass B).whiskerRight_mem rD.base rZ.proj
  rw [Fine.fullMember_comp hcard hA h_vv hT wE, Fine.fullMember_whiskerRight hcard hA h_vv rZ.proj] at e
  exact e

variable {K : Type} [Fintype K] [DecidableEq K] {ι : Matrix (F.Tup sort × Fine.wordTy Y rZ.base) K ℂ}

/-- **The ordinary passage is natural for the product `g` of the coordinates of `D_L`** (Lemma 15.16):
on the range of `E_T`, the restricted full-frame padded passage `c^A` satisfies `c^A (g ⊗ 1) = (1 ⊗ g) (c^A ⊗ c^A)`,
when the product `m_D` of `D` corresponds to itself across `c`, `m'` restricts to `m_D` along `j_D`, the full member of
`m'` is `1 ⊗ g`, and `gᴴ` is natural for the carrier of the base word of `D`. -/
theorem padPass_rangeCopy {mD : D ⊗ D ⟶ D} (hmul : MoritaDict.Rel (MoritaDict.tens c c) c mD mD)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor rD.base rD.base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint rD.j =
      (BimCat.bimMonoidalDagger.adjoint rD.j ⊗ₘ BimCat.bimMonoidalDagger.adjoint rD.j) ≫ mD)
    (h2 : mD ≫ rD.j = (rD.j ⊗ₘ rD.j) ≫ m') (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {g : Matrix (Fine.wordTy Y rD.base) (Fine.wordTy Y rD.base × Fine.wordTy Y rD.base) ℂ}
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ g)
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P rD.base) ((Fine.wordCar P rD.base).tensor (Fine.wordCar P rD.base))
      gᴴ)
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    MatrixPassNatural
      (successiveCablePassage
        (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι)
        (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι))
      (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι) g :=
  Fine.rangePass_copyNatural (F.framePassage (Fine.wordCar P rD.base) sort)
    (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P rD.base).magic (sort i)).1
    (F.framePassage ((Fine.wordCar P rD.base).tensor (Fine.wordCar P rD.base)) sort)
    (fun A C => CodeFamily.passageBlock_framePassage_tensor _ _ A C) g
    (fun A C => Fine.framePassage_hom_block hg sort A C) (F.framePassage (Fine.wordCar P rZ.base) sort)
    (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P rZ.base).magic (sort i)).2 (padPassMember B rZ rD c)
    (padPassMember_copy rZ rD hcard hA h_vv hc hmul m' h1 h2 hμ hfm) (padRangeMember B rZ)
    (padPassMember_support rZ rD hcard hA h_vv hc) ι iso range

/-- **The ordinary passage passes the uniform unit of `D_L`** (Lemma 15.16: the unit flip): the blocks of the
restricted full-frame padded passage at each output label sum to the identity, when the unit of `D` passes `c`
literally, `u'` restricts to it along `j_D`, the full member of `u'` is `1 ⊗ η` for the column of ones, the code
passages through the carrier of the base word of `D` have carrier row sums, and the range of `Z ⊗ D` is the range of
`Z` beside the base word of `D`. -/
theorem padPass_rangeUnit {uD : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ D}
    (hunit : MoritaDict.Rel (MoritaDict.unitDict Z) c uD uD)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : u' ≫ BimCat.bimMonoidalDagger.adjoint rD.j = uD)
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfm : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y rD.base))
    (hrow : ∀ t, Fine.CarrierRowUnit ((Fine.wordCar P rD.base).pass t))
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) (a : Fine.wordTy Y rD.base) :
    ∑ x, passageBlock (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι)
      a x = 1 :=
  Fine.rangePass_unit (F.framePassage (Fine.wordCar P rD.base) sort)
    (Fine.carrierRowUnit_cablePass (fun i => (Fine.wordCar P rD.base).pass (sort i)) fun i => hrow (sort i))
    (F.framePassage (Fine.wordCar P rZ.base) sort)
    (CodeFamily.cablePass_unitary _ fun i => (Fine.wordCar P rZ.base).magic (sort i)).2 (padPassMember B rZ rD c)
    (padRangeMember B rZ) (padPassMember_unit rZ rD hcard hA h_vv hc hunit u' h1 hR hη hfm) ι iso range a

/-- **The checkerboard block projections of the ordinary passage** (Theorem 15.11 at the restricted full-frame padded
passage): a unitary passage natural for the COPY product and the uniform unit of `D_L`; the blocks of `c^A` are
orthogonal projections resolving the identity in rows and in columns. -/
theorem padPass_rangeBlocks
    (uc : c ≫ BimCat.bimMonoidalDagger.adjoint c = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint c ≫ c = 𝟙 _)
    (hL : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rD rZ).j ≫ (rangeTensor _ rD rZ).j =
      Words.real (Fine.letterRead R hV hp P pass) rD.base ◁ (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j))
    (hR : BimCat.bimMonoidalDagger.adjoint (rangeTensor _ rZ rD).j ≫ (rangeTensor _ rZ rD).j =
      (BimCat.bimMonoidalDagger.adjoint rZ.j ≫ rZ.j) ▷ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    {mD : D ⊗ D ⟶ D} (hmul : MoritaDict.Rel (MoritaDict.tens c c) c mD mD)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor rD.base rD.base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint rD.j =
      (BimCat.bimMonoidalDagger.adjoint rD.j ⊗ₘ BimCat.bimMonoidalDagger.adjoint rD.j) ≫ mD)
    (h2 : mD ≫ rD.j = (rD.j ⊗ₘ rD.j) ≫ m') (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (coordinateCopy (C := Fine.wordTy Y rD.base))ᴴ)
    (hM : ∀ t, Fine.CarrierMagic ((Fine.wordCar P rD.base).pass t))
    {uD : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ D} (hunit : MoritaDict.Rel (MoritaDict.unitDict Z) c uD uD)
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶ Words.real (Fine.letterRead R hV hp P pass) rD.base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint rD.j = uD)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y rD.base))
    (hrow : ∀ t, Fine.CarrierRowUnit ((Fine.wordCar P rD.base).pass t))
    (iso : ιᴴ * ι = 1) (range : ι * ιᴴ = padRangeMember B rZ) :
    CheckerboardBlockProjections
      (Fine.rangePass (F.framePassage (Fine.wordCar P rD.base) sort) (padPassMember B rZ rD c) ι) :=
  checkerboardBlockProjections_of_copyNatural _
    (padPass_restrict_unitary rZ rD hc hcard hA h_vv uc hL hR iso range).1
    (padPass_restrict_unitary rZ rD hc hcard hA h_vv uc hL hR iso range).2
    (padPass_rangeCopy rZ rD hcard hA h_vv hc hmul m' h1 h2 hμ hfm
      (CodeFamily.Carrier.hom_copy_of_carrierMagic _ hM).adjoint iso range)
    (padPass_rangeUnit rZ rD hcard hA h_vv hc hunit u' h1u hR hη hfmη hrow iso range)

end Full

end Squares

end Members

section Shores

open ReadWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}
  {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  (Sh : ReadWords.Shores act' τ)
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (ha : Sh.ShoreActual s (Sh.rangeAct (Fine.pairOpenedAct R hV hp P pass B) rl))
  (hunit : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeUnit _)
    (rangeTensor _ (rl (.M s)) (rl (.Md s))) (Sh.sh s).S.A.unit)

include ha hunit in
/-- **The checkerboard block projections of the padded passage of a shore** (Lemma 15.16 and Theorem 15.11): for a
range-actual unitary passage `F` of the descended probe of the shore through a carrier `T` read as a range, natural for
its product and unit, the restricted full-frame padded passage `c^A` of `padPass χ χ' F` has checkerboard block
projections, when the product and the unit of the cut `D` are the restrictions along `j_D` of the opened COPY product
and unit `m'`, `u'` of the base word of `D` (with full members `1 ⊗ μ` and `1 ⊗ η`), the range of `D` is the cut of its
base word by the seed position and the position passes the base word. -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ReadWords.Shores.chainPadding_rangeBlocks
    (hsd : (Sh.sh s).S.A.SnakeDual) {T : BimCat (Fine.cornerRefFrobenius hV)}
    (rT : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T)
    (Fm : Sh.read (.P s) ⊗ T ⟶ T ⊗ Sh.read (.P s))
    (hr : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.P s)) rT)
      (rangeTensor _ rT (rl (.P s))) Fm)
    (ur : Fm ≫ BimCat.bimMonoidalDagger.adjoint Fm = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint Fm ≫ Fm = 𝟙 _)
    (hmulF : MoritaDict.Rel (MoritaDict.tens Fm Fm) Fm (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (hunitF : MoritaDict.Rel (MoritaDict.unitDict T) Fm (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hAp : UnitCommutes (Sh.sh s).S.G.p (Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base))
    (hcard : ∀ s, F.slotCount sort s ≤ Fintype.card (F.X s)) (hA : Fine.lastTwo sort 0 ≠ Fine.lastTwo sort 1)
    (h_vv : V * Vᴴ = 1)
    (m' : Words.real (Fine.letterRead R hV hp P pass) (.tensor (rl (.D s)).base (rl (.D s)).base) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j =
      (BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ⊗ₘ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j) ≫
        (Sh.sh s).S.X.DF.mul)
    (h2 : (Sh.sh s).S.X.DF.mul ≫ (rl (.D s)).j = ((rl (.D s)).j ⊗ₘ (rl (.D s)).j) ≫ m')
    (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (coordinateCopy (C := Fine.wordTy Y (rl (.D s)).base))ᴴ)
    (hM : ∀ t, Fine.CarrierMagic ((Fine.wordCar P (rl (.D s)).base).pass t))
    (u' : Words.real (Fine.letterRead R hV hp P pass) Word.empty ⟶
      Words.real (Fine.letterRead R hV hp P pass) (rl (.D s)).base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j = (Sh.sh s).S.X.DF.unit)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y (rl (.D s)).base))
    (hrow : ∀ t, Fine.CarrierRowUnit ((Fine.wordCar P (rl (.D s)).base).pass t))
    {K : Type} [Fintype K] [DecidableEq K]
    {ι : Matrix (F.Tup sort × Fine.wordTy Y (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))).base) K ℂ}
    (iso : ιᴴ * ι = 1)
    (range : ι * ιᴴ = padRangeMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s)))) :
    CheckerboardBlockProjections
      (Fine.rangePass (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort)
        (padPassMember B (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s))
          (Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
            (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) Fm)) ι) :=
  padPass_rangeBlocks (rangeTensor _ (rangeTensor _ (rl (.M s)) rT) (rl (.Md s))) (rl (.D s)) hcard hA h_vv
    (Sh.rangeActual_padPass rl s ha hunit rT hr) (Sh.padPass_unitary s hsd ur) (Sh.padRange_left rl s hk hAp rT)
    (Sh.padRange_right rl s hk hsd rT)
    (Chains.padPass_mul ((Sh.sh s).S.X.rel_mul (Sh.sh s).S.he)
      (Chains.evMate_chi_mul (Sh.sh s).S.X hsd (Sh.sh s).S.he)
      (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) hmulF) m' h1 h2 hμ hfm hM
    (Chains.padPass_unit ((Sh.sh s).S.X.rel_unit (Sh.sh s).S.he)
      (Chains.evMate_chi_unit (Sh.sh s).S.X hsd (Sh.sh s).S.he)
      (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he).1 hunitF) u' h1u hη hfmη hrow iso range

end Shores

end SymPlGH.Evaluation.Odd.Record
