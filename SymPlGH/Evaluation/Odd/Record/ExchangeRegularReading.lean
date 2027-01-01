module

public import SymPlGH.Evaluation.Odd.Record.ExchangePadWitness

@[expose] public section

attribute [local simp] Function.swap

/-!
# The regular readings of the full-frame witnesses at two positions of one sort (Section 15)

Lemmas 13.27 and 15.16: the regular reading of a witness of `ExchangePadWitness` is read off the transports of the
maps its leaves read, the slot conjugates being read as the conjugates by the compressed slot action (`slotConjHom`).

* `Fine.RegularReads B f M`: the regular member `M` of the bank reads the map `f` of word readings (its compression is
  the transport of `f`). It is closed under products, adjoints and the two word whiskerings (`RegularReads.comp`,
  `.adjoint`, `.whiskerLeft`, `.whiskerRight`), with the full members at the cell, the slot conjugates and the
  coherence maps as leaves (`regularReads_fullMember`, `regularReads_slotConj`, `regularReads_associator`,
  `regularReads_leftUnitor`, `regularReads_rightUnitor`); `RegularReads.regularReading_eq`: **two members reading one
  map have the same regular reading**.
* At the second position `b`: an isometry `jY : Y_b → T` onto the range of the transported lift, with the slot
  conjugate of the range projection of the lift at the cell read as `jYᴴ jY`, and (for the second passage) a passage
  `cYU` of `Y_b` through `U` whose supported form is the slot conjugate of the passage of the lift at the cell.
  `exchR₁_reads`, `exchR₂_reads`, `exchPadRange_reads`, `exchPadPass_reads`: the relative passages read the supported
  passages of the probe through `Y_b` and of the inverse of the passage of `Y_b` through the probe, `E` reads the range
  projection of `M Y_b H`, and the padded passage reads the padded passage at `b`, supported on these ranges.
* `exchPadRange_mul_self_reading`, `exchPadRange_conjTranspose_reading`, `exchPadPass_gram_reading`,
  `exchPadPass_cogram_reading`, `exchPadPass_support_reading`, `exchPadPass_copy_reading`, `exchPadPass_unit_reading`:
  **the regular readings of the identities of the witnesses**, the hypotheses `hreg` of `exchPadRange_mul_self`, …,
  `exchPadPass_unit`, from the same identities of the padded passage at `b`.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ} {sort : Fin (n + 2) → σ}
  {k : ℕ} (R : F.SlotResolution sort k) {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  (hV : CornerData R.refAlg V) (hp : V * Vᴴ ∈ R.refAlg)
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] (P : ∀ a, F.Carrier (Y a))
  (pass : ∀ w : Word L, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ))
  (B : FrameBank (sort := sort) (Y := Y) P)

local notation "rd" => Words.real (letterRead R hV hp P pass)

/-- **A regular member of the bank reading a map of word readings**: its compression to the regular range is the
transport of the map to the openings of the word carriers. -/
def RegularReads {u v : Word L} (f : rd u ⟶ rd v)
    (M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ) : Prop :=
  M ∈ B.mem u v ∧ FrameBank.Regular (R := R) M ∧
    ∃ hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v)
      (FrameBank.cmp (R := R) M), wordTransport R hV hp P pass f = OpenedCarrierData.cmpHom _ hb

variable {R hV hp P pass B}

namespace RegularReads

/-- A regular member reading a map reads every equal map. -/
theorem congr {u v : Word L} {f f' : rd u ⟶ rd v}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (h : RegularReads R hV hp P pass B f M) (e : f = f') : RegularReads R hV hp P pass B f' M :=
  e ▸ h

/-- A map read by a regular member is read by every equal matrix. -/
theorem congr_mat {u v : Word L} {f : rd u ⟶ rd v}
    {M M' : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (h : RegularReads R hV hp P pass B f M) (e : M = M') : RegularReads R hV hp P pass B f M' :=
  e ▸ h

/-- **A product of members reads the composite.** -/
theorem comp {u v w : Word L} {f : rd u ⟶ rd v} {g : rd v ⟶ rd w}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    {N : Matrix (F.Tup sort × wordTy Y w) (F.Tup sort × wordTy Y v) ℂ}
    (hf : RegularReads R hV hp P pass B f M) (hg : RegularReads R hV hp P pass B g N) :
    RegularReads R hV hp P pass B (f ≫ g) (N * M) := by
  obtain ⟨hM, rM, hb, ef⟩ := hf
  obtain ⟨hN, rN, hb', eg⟩ := hg
  refine ⟨B.comp_mem hM hN, FrameBank.regular_mul rM rN, FrameBank.cmp_mul (N := N) rM ▸ hb.comp hb', ?_⟩
  rw [wordTransport_comp, ef, eg, OpenedCarrierData.cmpHom_comp]
  exact OpenedCarrierData.cmpHom_congr (FrameBank.cmp_mul (N := N) rM) _ _

/-- **The adjoint of a member reads the adjoint.** -/
theorem adjoint {u v : Word L} {f : rd u ⟶ rd v}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (h : RegularReads R hV hp P pass B f M) :
    RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint f) Mᴴ := by
  obtain ⟨hM, rM, hb, ef⟩ := h
  refine ⟨B.adjoint_mem hM, FrameBank.regular_adjoint rM, FrameBank.cmp_adjoint M ▸ hb.adjoint, ?_⟩
  change wordTransport R hV hp P pass (BimCat.adj f) = _
  rw [wordTransport_adj, ef, OpenedCarrierData.adj_cmpHom]
  exact OpenedCarrierData.cmpHom_congr (FrameBank.cmp_adjoint M) _ _

/-- **The right tensor rule of a member reads the right whiskering.** -/
theorem whiskerRight {u v : Word L} {f : rd u ⟶ rd v}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (h : RegularReads R hV hp P pass B f M) (w : Word L) :
    RegularReads R hV hp P pass B (u := .tensor u w) (v := .tensor v w) (f ▷ rd w) (rtensorMat M (wordTy Y w)) := by
  obtain ⟨hM, rM, hb, ef⟩ := h
  have hmem := (FrameBank.compress R hV hp P pass B).rtensor_mem w ⟨hb, M, hM, rM, rfl⟩
  have e : rtensor w (FrameBank.cmp (R := R) M) = FrameBank.cmp (R := R) (rtensorMat M (wordTy Y w)) :=
    (FrameBank.cmp_rtensor M _).symm
  refine ⟨B.rtensor_mem w hM, FrameBank.regular_rtensor rM _, e ▸ hmem.1, ?_⟩
  change wordTransport R hV hp P pass (u := .tensor u w) (v := .tensor v w) (f ▷ rd w) = _
  rw [← MonoidalCategory.tensorHom_id, wordTransport_tensor, wordTransport_id, ef, MonoidalCategory.tensorHom_id,
    ← (word_tensor_rules R hV hp P pass).right w hb hmem.1, Iso.inv_hom_id_assoc]
  exact OpenedCarrierData.cmpHom_congr e _ _

/-- **The left tensor rule of a member reads the left whiskering.** -/
theorem whiskerLeft {u v : Word L} {f : rd u ⟶ rd v}
    {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (h : RegularReads R hV hp P pass B f M) (w : Word L) :
    RegularReads R hV hp P pass B (u := .tensor w u) (v := .tensor w v) (rd w ◁ f)
      (ltensorMat (F.framePassage (wordCar P w) sort) M) := by
  obtain ⟨hM, rM, hb, ef⟩ := h
  have hmem := (FrameBank.compress R hV hp P pass B).ltensor_mem w ⟨hb, M, hM, rM, rfl⟩
  have e : ltensor R P w (FrameBank.cmp (R := R) M) =
      FrameBank.cmp (R := R) (ltensorMat (F.framePassage (wordCar P w) sort) M) :=
    FrameBank.cmp_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) w) rM
  refine ⟨B.ltensor_mem w hM, FrameBank.regular_ltensor _ (FrameBank.compPass_regular (R := R) (P := P) w) rM,
    e ▸ hmem.1, ?_⟩
  change wordTransport R hV hp P pass (u := .tensor w u) (v := .tensor w v) (rd w ◁ f) = _
  rw [← MonoidalCategory.id_tensorHom, wordTransport_tensor, wordTransport_id, ef, MonoidalCategory.id_tensorHom,
    ← (word_tensor_rules R hV hp P pass).left w hb hmem.1, Iso.inv_hom_id_assoc]
  exact OpenedCarrierData.cmpHom_congr e _ _

/-- **Two members reading one map have the same regular reading** (for a unitary corner). -/
theorem regularReading_eq (h_vv : V * Vᴴ = 1) {u v : Word L} {f : rd u ⟶ rd v}
    {G H : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ}
    (hG : RegularReads R hV hp P pass B f G) (hH : RegularReads R hV hp P pass B f H) :
    regularReading sort G = regularReading sort H := by
  obtain ⟨-, rG, hbG, eG⟩ := hG
  obtain ⟨-, rH, hbH, eH⟩ := hH
  have e : FrameBank.cmp (R := R) G = FrameBank.cmp (R := R) H := cmpHom_injective h_vv hbG hbH (eG.symm.trans eH)
  unfold regularReading
  rw [← regular_cmp G rG, ← regular_cmp H rH, e]

end RegularReads

/-- **The full member of an actual map at the cell reads the map.** -/
theorem regularReads_fullMember {u v : Word L}
    {φ : @Quiver.Hom (ReadWords.Words (letterRead R hV hp P pass)) _ u v}
    (hφ : φ ∈ (pairOpenedAct R hV hp P pass B).actual) :
    RegularReads R hV hp P pass B φ.hom (fullMember R hV hp P pass B φ) :=
  fullMember_spec hφ

/-- **The slot conjugate of a regular member reads the slot conjugate of the transport** (Lemma 13.27): when the slot
exchanges beside the words are members. -/
theorem regularReads_slotConj (g : SlotPerm (F.slotCount sort))
    (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (wordTy Y u) (wordTy Y u) ℂ)) ∈ B.mem u u)
    {u v : Word L} {M : Matrix (F.Tup sort × wordTy Y v) (F.Tup sort × wordTy Y u) ℂ} (hM : M ∈ B.mem u v)
    (rM : FrameBank.Regular (R := R) M)
    (hb : OpenedCarrierData.IsBimMat (wordData R hV hp P pass u) (wordData R hV hp P pass v)
      (FrameBank.cmp (R := R) M)) :
    RegularReads R hV hp P pass B (slotConjHom hV hp P pass g hb).hom (slotConj g M) := by
  have hc := isBimMat_conj (D₁ := wordData R hV hp P pass u) (D₂ := wordData R hV hp P pass v)
    (slotAct_adj_mul R g) (R.α_unitary g) (slotAct_mul_hom R g) (slotAct_unit R g)
    (slotAct_pass R (wordCar P u) g) (slotAct_pass R (wordCar P v) g) hb
  refine ⟨?_, regular_slotConj g rM, (cmp_slotConj R g M).symm ▸ hc, ?_⟩
  · have h := B.comp_mem (B.comp_mem (B.adjoint_mem (hS u)) hM) (hS v)
    rwa [← Matrix.mul_assoc] at h
  · change (wordIso R hV hp P pass u).inv ≫ ((wordIso R hV hp P pass u).hom ≫ _ ≫
      (wordIso R hV hp P pass v).inv) ≫ (wordIso R hV hp P pass v).hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    exact OpenedCarrierData.cmpHom_congr (cmp_slotConj R g M).symm _ _

/-- **The reassociation beside the frame reads the associator.** -/
theorem regularReads_associator (u v w : Word L) :
    RegularReads R hV hp P pass B (u := .tensor (.tensor u v) w) (v := .tensor u (.tensor v w))
      (α_ (rd u) (rd v) (rd w)).hom ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ
        (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ) := by
  have hn := passNatural_of_hom R hV hp
    (CodeFamily.Carrier.Hom.assoc (wordCar P u) (wordCar P v) (wordCar P w)).adjoint
    (pass (.tensor (.tensor u v) w)) (pass (.tensor u (.tensor v w)))
  have e := FrameBank.cmp_one_kron (R := R)
    (CodeFamily.Carrier.assocMat (wordTy Y u) (wordTy Y v) (wordTy Y w))ᴴ
  exact ⟨B.assoc_mem u v w, FrameBank.regular_one_kron _, e ▸ OpenedCarrierData.isBimMat_opening hn,
    (wordTransport_associator (word_coherence R hV hp P pass) u v w).trans
      ((wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn)).trans
        (OpenedCarrierData.cmpHom_congr e.symm _ _))⟩

/-- **The left unit map beside the frame reads the left unitor.** -/
theorem regularReads_leftUnitor (u : Word L) :
    RegularReads R hV hp P pass B (u := .tensor .empty u) (v := u) (λ_ (rd u)).hom
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
        Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)) := by
  have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_unitor (wordCar P u))
    (pass (.tensor .empty u)) (pass u)
  have e := FrameBank.cmp_one_kron (R := R) (CodeFamily.Carrier.leftUnitorMat (wordTy Y u) :
    Matrix (wordTy Y u) (wordTy Y (.tensor .empty u)) ℂ)
  exact ⟨B.leftUnitor_mem u, FrameBank.regular_one_kron _, e ▸ OpenedCarrierData.isBimMat_opening hn,
    (wordTransport_leftUnitor (word_coherence R hV hp P pass) u).trans
      ((wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn)).trans
        (OpenedCarrierData.cmpHom_congr e.symm _ _))⟩

/-- **The right unit map beside the frame reads the right unitor.** -/
theorem regularReads_rightUnitor (u : Word L) :
    RegularReads R hV hp P pass B (u := .tensor u .empty) (v := u) (ρ_ (rd u)).hom
      ((1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
        Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)) := by
  have hn := passNatural_of_hom R hV hp (CodeFamily.Carrier.hom_rightUnitor (wordCar P u))
    (pass (.tensor u .empty)) (pass u)
  have e := FrameBank.cmp_one_kron (R := R) (CodeFamily.Carrier.rightUnitorMat (wordTy Y u) :
    Matrix (wordTy Y u) (wordTy Y (.tensor u .empty)) ℂ)
  exact ⟨B.rightUnitor_mem u, FrameBank.regular_one_kron _, e ▸ OpenedCarrierData.isBimMat_opening hn,
    (wordTransport_rightUnitor (word_coherence R hV hp P pass) u).trans
      ((wordHom_eq_cmpHom _ (OpenedCarrierData.isBimMat_opening hn)).trans
        (OpenedCarrierData.cmpHom_congr e.symm _ _))⟩

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

universe u v

section Supported

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] (d : MonoidalDagger C)

/-- The tensor of two isometries is an isometry. -/
theorem tensor_isometry {X X' Y Y' : C} {jX : X ⟶ X'} {jY : Y ⟶ Y'} (hX : jX ≫ d.adjoint jX = 𝟙 X)
    (hY : jY ≫ d.adjoint jY = 𝟙 Y) : (jX ⊗ₘ jY) ≫ d.adjoint (jX ⊗ₘ jY) = 𝟙 (X ⊗ Y) := by
  rw [ReadWords.adjoint_tensorHom', tensorHom_comp_tensorHom, hX, hY, id_tensorHom_id]

/-- The range projection of an isometry is idempotent. -/
theorem rangeProj_idem {Z Z' : C} (jZ : Z ⟶ Z') (hZ : jZ ≫ d.adjoint jZ = 𝟙 Z) :
    (d.adjoint jZ ≫ jZ) ≫ (d.adjoint jZ ≫ jZ) = d.adjoint jZ ≫ jZ := by
  rw [Category.assoc, reassoc_of% hZ]

/-- The range projection is self-adjoint. -/
theorem rangeProj_adjoint {Z Z' : C} (jZ : Z ⟶ Z') :
    d.adjoint (d.adjoint jZ ≫ jZ) = d.adjoint jZ ≫ jZ := by
  rw [d.adjoint_comp, d.adjoint_adjoint]

/-- **The Gram identity of a supported unitary**: `(jIᴴ c jO)(jIᴴ c jO)ᴴ = jIᴴ jI` for an isometry `jO`. -/
theorem supported_gram {X X' Y Y' : C} (jI : X ⟶ X') (jO : Y ⟶ Y') (hO : jO ≫ d.adjoint jO = 𝟙 Y) {c : X ⟶ Y}
    (uc : c ≫ d.adjoint c = 𝟙 X) :
    (d.adjoint jI ≫ c ≫ jO) ≫ d.adjoint (d.adjoint jI ≫ c ≫ jO) = d.adjoint jI ≫ jI := by
  simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  rw [reassoc_of% hO, reassoc_of% uc]

/-- **The co-Gram identity of a supported unitary**: `(jIᴴ c jO)ᴴ (jIᴴ c jO) = jOᴴ jO` for an isometry `jI`. -/
theorem supported_cogram {X X' Y Y' : C} (jI : X ⟶ X') (jO : Y ⟶ Y') (hI : jI ≫ d.adjoint jI = 𝟙 X)
    {c : X ⟶ Y} (uc : d.adjoint c ≫ c = 𝟙 Y) :
    d.adjoint (d.adjoint jI ≫ c ≫ jO) ≫ (d.adjoint jI ≫ c ≫ jO) = d.adjoint jO ≫ jO := by
  simp only [d.adjoint_comp, d.adjoint_adjoint, Category.assoc]
  rw [reassoc_of% hI, reassoc_of% uc]

/-- **A map supported on `jZ ⊗ j_d` lies in the range of `jZ` on its output.** -/
theorem supported_support {X X' Z Z' D D' : C} (jI : X ⟶ X') (jZ : Z ⟶ Z') (j_d : D ⟶ D')
    (hZ : jZ ≫ d.adjoint jZ = 𝟙 Z) (c : X ⟶ Z ⊗ D) :
    (d.adjoint jI ≫ c ≫ (jZ ⊗ₘ j_d)) ≫ ((d.adjoint jZ ≫ jZ) ▷ D') = d.adjoint jI ≫ c ≫ (jZ ⊗ₘ j_d) := by
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.tensorHom_id, tensorHom_comp_tensorHom,
    ← Category.assoc jZ, hZ, Category.id_comp, Category.comp_id]

/-- **The COPY square of a supported passage** (Lemma 15.16): if the product `m_D` corresponds to itself across the
two-strand dictionary of `c`, and `m'` restricts to `m_D` along `j_d` in both directions, the supported passage
`T = (j_d ⊗ jZ)ᴴ c (jZ ⊗ j_d)` satisfies `(m' ⊗ 1) T = α (1 ⊗ T) α⁻¹ (T ⊗ 1) α (1 ⊗ m')`. -/
theorem supported_copy {D D' Z Z' : C} {c : D ⊗ Z ⟶ Z ⊗ D} {mD : D ⊗ D ⟶ D}
    (hc : MoritaDict.Rel (MoritaDict.tens c c) c mD mD) (j_d : D ⟶ D') (jZ : Z ⟶ Z')
    (hZ : jZ ≫ d.adjoint jZ = 𝟙 Z) (m' : D' ⊗ D' ⟶ D')
    (h1 : m' ≫ d.adjoint j_d = (d.adjoint j_d ⊗ₘ d.adjoint j_d) ≫ mD) (h2 : mD ≫ j_d = (j_d ⊗ₘ j_d) ≫ m') :
    (m' ▷ Z') ≫ (d.adjoint (j_d ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ j_d)) =
      (α_ D' D' Z').hom ≫ (D' ◁ (d.adjoint (j_d ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ j_d))) ≫ (α_ D' Z' D').inv ≫
        ((d.adjoint (j_d ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ j_d)) ▷ D') ≫ (α_ Z' D' D').hom ≫ (Z' ◁ m') := by
  have h := MoritaDict.Rel.transport (d := d) hc j_d jZ hZ h1 h2
  unfold MoritaDict.Rel MoritaDict.tens at h
  rw [ReadWords.adjoint_tensorHom', h]
  simp only [Category.assoc]

/-- **The unit square of a supported passage** (Lemma 15.16, the unit flip): if the unit `u_D`
passes `c` literally,
`u'` restricts to it along `j_d`, and the range of `Z ⊗ D` is the range of `Z` beside all of `D'`. -/
theorem supported_unit {D D' Z Z' : C} {c : D ⊗ Z ⟶ Z ⊗ D} {uD : 𝟙_ C ⟶ D}
    (hc : MoritaDict.Rel (MoritaDict.unitDict Z) c uD uD) (j_d : D ⟶ D') (jZ : Z ⟶ Z') (u' : 𝟙_ C ⟶ D')
    (h1 : u' ≫ d.adjoint j_d = uD) (hR : d.adjoint (jZ ⊗ₘ j_d) ≫ (jZ ⊗ₘ j_d) = (d.adjoint jZ ≫ jZ) ▷ D') :
    (u' ▷ Z') ≫ (d.adjoint (j_d ⊗ₘ jZ) ≫ c ≫ (jZ ⊗ₘ j_d)) =
      (λ_ Z').hom ≫ (ρ_ Z').inv ≫ ((d.adjoint jZ ≫ jZ) ▷ 𝟙_ C) ≫ (Z' ◁ u') := by
  have h := MoritaDict.transport_unit (d := d) hc j_d jZ h1 ((tensor_rangeProj d jZ j_d).trans hR)
  rw [ReadWords.adjoint_tensorHom']
  exact h

end Supported

private theorem one_kron_adj_adj (X : Type) [Fintype X] [DecidableEq X] {A B : Type} (M : Matrix A B ℂ) :
    ((1 : Matrix X X ℂ) ⊗ₖ Mᴴ)ᴴ = (1 : Matrix X X ℂ) ⊗ₖ M := by
  rw [conjTranspose_kronecker, conjTranspose_one, conjTranspose_conjTranspose]

section Readings

open ReadWords

variable {σ : Type} [Fintype σ] [DecidableEq σ] {F : CodeFamily σ} {n : ℕ}
  {sort : Fin (n + 2) → σ} {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg}
  {L : Type} {Y : L → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word L, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : Fine.FrameBank (sort := sort) (Y := Y) P}

local notation "rd" => Words.real (Fine.letterRead R hV hp P pass)

/-- **The frame tensor of two members reads the tensor of the maps they read.** -/
theorem regularReads_frameTensor {u u' v v' : Word L} {f : rd u ⟶ rd u'} {g : rd v ⟶ rd v'}
    {A : Matrix (F.Tup sort × Fine.wordTy Y u') (F.Tup sort × Fine.wordTy Y u) ℂ}
    {B' : Matrix (F.Tup sort × Fine.wordTy Y v') (F.Tup sort × Fine.wordTy Y v) ℂ}
    (hA : Fine.RegularReads R hV hp P pass B f A) (hB : Fine.RegularReads R hV hp P pass B g B') :
    Fine.RegularReads R hV hp P pass B (u := .tensor u v) (v := .tensor u' v') (f ⊗ₘ g) (frameTensor P A B') :=
  ((hB.whiskerLeft u).comp (hA.whiskerRight v')).congr (MonoidalCategory.tensorHom_def' f g).symm

variable {act' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))} {τ : Type}
  {Sh : ReadWords.Shores act' τ}
  (rl : ∀ a, ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read a)) (s : τ)
  (g : SlotPerm (F.slotCount sort))
  {T₀ : BimCat (Fine.cornerRefFrobenius hV)}
  (rT₀ : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) T₀)
  {rU : ReadWords.RangeLetterData (Fine.pairOpenedAct R hV hp P pass B) (Sh.read (.P s))}
  {Yb : BimCat (Fine.cornerRefFrobenius hV)} (jY : Yb ⟶ Words.real (Fine.letterRead R hV hp P pass) rT₀.base)

/-- **The padded passage at `b`**: a relative passage reading `(jU ⊗ jY)ᴴ F (jY ⊗ jU)` gives a padded passage
reading the padded passage of `F` supported on `j_d ⊗ jZ`, `jZ = (jM ⊗ jY) ⊗ jH` (`padPass_supported`). -/
theorem exchPadPass_reads
    (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
      (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
    (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
      (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
    {F' : Sh.read (.P s) ⊗ Yb ⟶ Yb ⊗ Sh.read (.P s)}
    {R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
      (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ}
    (hR' : Fine.RegularReads R hV hp P pass B (u := .tensor rU.base rT₀.base) (v := .tensor rT₀.base rU.base)
      (BimCat.bimMonoidalDagger.adjoint (rU.j ⊗ₘ jY) ≫ F' ≫ (jY ⊗ₘ rU.j)) R') :
    Fine.RegularReads R hV hp P pass B
      (u := .tensor (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base))
      (v := .tensor (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base) (rl (.D s)).base)
      (BimCat.bimMonoidalDagger.adjoint ((rl (.D s)).j ⊗ₘ (((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j)) ≫
        Chains.padPass BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
          (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) F' ≫
        ((((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) ⊗ₘ (rl (.D s)).j))
      (exchPadPass rl s rT₀ rU R') :=
  ((Fine.regularReads_fullMember (exchPadLeft_actual rl s rT₀ hχ)).comp
    (((hR'.whiskerLeft (rl (.M s)).base).whiskerRight (rl (.Md s)).base).comp
      (Fine.regularReads_fullMember (exchPadRight_actual rl s rT₀ hχ')))).congr
    (padPass_supported BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL
      (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL) (rl (.D s)).j (rl (.M s)).j (rl (.Md s)).j rU.j jY
      (rl (.M s)).iso (rl (.Md s)).iso rU.iso F')

variable (hS : ∀ u, (F.slotExchange sort g ⊗ₖ (1 : Matrix (Fine.wordTy Y u) (Fine.wordTy Y u) ℂ)) ∈ B.mem u u)
  (hb₀ : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass rT₀.base)
    (Fine.wordData R hV hp P pass rT₀.base) (Fine.FrameBank.cmp (R := R) (padRangeMember B rT₀)))
  (hY : (Fine.slotConjHom hV hp P pass g hb₀).hom = BimCat.bimMonoidalDagger.adjoint jY ≫ jY)

include hS hY

/-- **The slot conjugate of the range projection of the lift at the cell reads the range projection at `b`.** -/
theorem exchEY_reads :
    Fine.RegularReads R hV hp P pass B (BimCat.bimMonoidalDagger.adjoint jY ≫ jY) (exchEY g rT₀) :=
  (Fine.regularReads_slotConj g hS (Fine.fullMember_spec rT₀.proj).1 (Fine.fullMember_spec rT₀.proj).2.1
    hb₀).congr hY

/-- **The first relative passage reads the supported passage of the probe through the lift at `b`**
(`supported_restrict` with the range `jY`). -/
theorem exchR₁_reads {cPT : Sh.read (.P s) ⊗ rd rT₀.base ⟶ rd rT₀.base ⊗ Sh.read (.P s)}
    (hPT : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rU (rangeBase _ rT₀.base))
      (rangeTensor _ (rangeBase _ rT₀.base) rU) cPT) :
    Fine.RegularReads R hV hp P pass B (u := .tensor rU.base rT₀.base) (v := .tensor rT₀.base rU.base)
      (BimCat.bimMonoidalDagger.adjoint (rU.j ⊗ₘ jY) ≫
        ((Sh.read (.P s) ◁ jY) ≫ cPT ≫ (BimCat.bimMonoidalDagger.adjoint jY ▷ Sh.read (.P s))) ≫ (jY ⊗ₘ rU.j))
      (exchR₁ s g rT₀ rU cPT) := by
  have hY' := exchEY_reads g rT₀ jY hS hb₀ hY
  have hP := Fine.regularReads_fullMember rU.proj
  exact ((regularReads_frameTensor hP hY').comp ((Fine.regularReads_fullMember hPT).comp
    (regularReads_frameTensor hY' hP))).congr (supported_restrict BimCat.bimMonoidalDagger rU.j jY rU.iso cPT)

/-- **The second relative passage reads the supported inverse of the passage of the lift at `b` through the probe**,
when the slot conjugate of the passage of the lift at the cell through `U` is the supported passage `cYU` of the lift
at `b` (`supported_restrict_adjoint` with the range `jY`). -/
theorem exchR₂_reads (isoY : jY ≫ BimCat.bimMonoidalDagger.adjoint jY = 𝟙 Yb)
    {cTU : T₀ ⊗ rd rU.base ⟶ rd rU.base ⊗ T₀}
    (hTU : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ rT₀ (rangeBase _ rU.base))
      (rangeTensor _ (rangeBase _ rU.base) rT₀) cTU)
    (hbB₀ : Fine.OpenedCarrierData.IsBimMat (Fine.wordData R hV hp P pass (.tensor rT₀.base rU.base))
      (Fine.wordData R hV hp P pass (.tensor rU.base rT₀.base)) (Fine.FrameBank.cmp (R := R) (exchB0 s rT₀ rU cTU)))
    {cYU : Yb ⊗ rd rU.base ⟶ rd rU.base ⊗ Yb}
    (hBY : (Fine.slotConjHom hV hp P pass g hbB₀).hom =
      BimCat.bimMonoidalDagger.adjoint (jY ⊗ₘ 𝟙 (rd rU.base)) ≫ cYU ≫ (𝟙 (rd rU.base) ⊗ₘ jY)) :
    Fine.RegularReads R hV hp P pass B (u := .tensor rU.base rT₀.base) (v := .tensor rT₀.base rU.base)
      (BimCat.bimMonoidalDagger.adjoint (rU.j ⊗ₘ jY) ≫ BimCat.bimMonoidalDagger.adjoint
        ((Yb ◁ rU.j) ≫ cYU ≫ (BimCat.bimMonoidalDagger.adjoint rU.j ▷ Yb)) ≫ (jY ⊗ₘ rU.j))
      (exchR₂ s g rT₀ rU cTU) := by
  have hY' := exchEY_reads g rT₀ jY hS hb₀ hY
  have hP := Fine.regularReads_fullMember rU.proj
  have hB := ((Fine.regularReads_slotConj g hS (Fine.fullMember_spec hTU).1 (Fine.fullMember_spec hTU).2.1
    hbB₀).congr hBY).adjoint
  exact ((regularReads_frameTensor hP hY').comp (hB.comp (regularReads_frameTensor hY' hP))).congr
    (supported_restrict_adjoint BimCat.bimMonoidalDagger jY rU.j isoY cYU)

/-- **The range projection of the padded transported lift reads the range projection of `M Y_b H`.** -/
theorem exchPadRange_reads :
    Fine.RegularReads R hV hp P pass B
      (u := .tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)
      (v := .tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)
      (BimCat.bimMonoidalDagger.adjoint (((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) ≫
        (((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j)) (exchPadRange rl s g rT₀) := by
  have e₁ := tensor_rangeProj BimCat.bimMonoidalDagger (rl (.M s)).j jY
  have e₂ := tensor_rangeProj BimCat.bimMonoidalDagger ((rl (.M s)).j ⊗ₘ jY) (rl (.Md s)).j
  rw [← e₁] at e₂
  exact (regularReads_frameTensor (regularReads_frameTensor (Fine.regularReads_fullMember (rl (.M s)).proj)
    (exchEY_reads g rT₀ jY hS hb₀ hY)) (Fine.regularReads_fullMember (rl (.Md s)).proj)).congr e₂

/-! ### The regular readings of the identities of the witnesses -/

variable (h_vv : V * Vᴴ = 1) (isoY : jY ≫ BimCat.bimMonoidalDagger.adjoint jY = 𝟙 Yb)

include h_vv isoY

/-- **The regular reading of `E² = E`**, the hypothesis of `exchPadRange_mul_self`. -/
theorem exchPadRange_mul_self_reading :
    Fine.regularReading sort (exchPadRange rl s g rT₀ * exchPadRange rl s g rT₀) =
      Fine.regularReading sort (exchPadRange rl s g rT₀) := by
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  exact Fine.RegularReads.regularReading_eq h_vv ((hE.comp hE).congr (rangeProj_idem BimCat.bimMonoidalDagger _
    (tensor_isometry BimCat.bimMonoidalDagger (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso isoY)
      (rl (.Md s)).iso))) hE

/-- **The regular reading of `Eᴴ = E`**, the hypothesis of `exchPadRange_conjTranspose`. -/
theorem exchPadRange_conjTranspose_reading :
    Fine.regularReading sort (exchPadRange rl s g rT₀)ᴴ = Fine.regularReading sort (exchPadRange rl s g rT₀) := by
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  exact Fine.RegularReads.regularReading_eq h_vv (hE.adjoint.congr (rangeProj_adjoint BimCat.bimMonoidalDagger _)) hE

variable
  (hχ : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.D s)) (rl (.M s)))
    (rangeTensor _ (rl (.M s)) rU) (Sh.sh s).S.X.chiL)
  (hχ' : RangeActual (Fine.pairOpenedAct R hV hp P pass B) (rangeTensor _ (rl (.Md s)) (rl (.D s)))
    (rangeTensor _ rU (rl (.Md s))) (Chains.evMate (A := (Sh.sh s).S.A) (Sh.sh s).S.X.chiL))
  {F' : Sh.read (.P s) ⊗ Yb ⟶ Yb ⊗ Sh.read (.P s)}
  {R' : Matrix (F.Tup sort × Fine.wordTy Y (.tensor rT₀.base rU.base))
    (F.Tup sort × Fine.wordTy Y (.tensor rU.base rT₀.base)) ℂ}
  (hR' : Fine.RegularReads R hV hp P pass B (u := .tensor rU.base rT₀.base) (v := .tensor rT₀.base rU.base)
    (BimCat.bimMonoidalDagger.adjoint (rU.j ⊗ₘ jY) ≫ F' ≫ (jY ⊗ₘ rU.j)) R')

include hχ hχ' hR'

/-- **The regular reading of the Gram identity of the padded passage**, the hypothesis of `exchPadPass_gram`, from the
unitarity of the passage `F` at `b`. -/
theorem exchPadPass_gram_reading
    (uF : F' ≫ BimCat.bimMonoidalDagger.adjoint F' = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F' ≫ F' = 𝟙 _)
    (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (rd (rl (.D s)).base))
    (hAp : UnitCommutes (Sh.sh s).S.G.p (rd (rl (.D s)).base)) :
    Fine.regularReading sort ((exchPadPass rl s rT₀ rU R')ᴴ * exchPadPass rl s rT₀ rU R') =
      Fine.regularReading sort
        (Fine.ltensorMat (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) (exchPadRange rl s g rT₀)) := by
  have hN := exchPadPass_reads rl s rT₀ jY hχ hχ' hR'
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  have isoZ := tensor_isometry BimCat.bimMonoidalDagger
    (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso isoY) (rl (.Md s)).iso
  have uc := Chains.padPass_unitary BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL_unitary
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) uF
  have hZ : unitLeft (Sh.sh s).S.G.p ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) = 𝟙 _ := by
    rw [← unitLeft_whiskerRight, ← unitLeft_whiskerRight]
    change (unitLeft (Sh.sh s).S.G.p (Sh.sh s).S.A.M ▷ Yb) ▷ (Sh.sh s).S.A.Md = _
    rw [(Sh.sh s).S.M_supp, id_whiskerRight, id_whiskerRight]
    rfl
  exact Fine.RegularReads.regularReading_eq h_vv ((hN.comp hN.adjoint).congr
    ((supported_gram BimCat.bimMonoidalDagger _ _ (tensor_isometry BimCat.bimMonoidalDagger isoZ (rl (.D s)).iso)
      uc.1).trans (Chains.cut_tensor_range BimCat.bimMonoidalDagger
        (J := ((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) hk hAp hZ)))
    (hE.whiskerLeft (rl (.D s)).base)

/-- **The regular reading of the co-Gram identity of the padded passage**, the hypothesis of `exchPadPass_cogram`,
from the unitarity of the passage `F` at `b`. -/
theorem exchPadPass_cogram_reading
    (uF : F' ≫ BimCat.bimMonoidalDagger.adjoint F' = 𝟙 _ ∧ BimCat.bimMonoidalDagger.adjoint F' ≫ F' = 𝟙 _)
    (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (rd (rl (.D s)).base)) :
    Fine.regularReading sort (exchPadPass rl s rT₀ rU R' * (exchPadPass rl s rT₀ rU R')ᴴ) =
      Fine.regularReading sort (Fine.rtensorMat (exchPadRange rl s g rT₀) (Fine.wordTy Y (rl (.D s)).base)) := by
  have hN := exchPadPass_reads rl s rT₀ jY hχ hχ' hR'
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  have isoZ := tensor_isometry BimCat.bimMonoidalDagger
    (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso isoY) (rl (.Md s)).iso
  have uc := Chains.padPass_unitary BimCat.bimMonoidalDagger (Sh.sh s).S.X.chiL_unitary
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) uF
  have hZ : unitRight (Sh.sh s).S.G.p ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) = 𝟙 _ := by
    rw [MoritaWire.unitRight_tensor]
    change ((Sh.sh s).S.A.M ⊗ Yb) ◁ unitRight (Sh.sh s).S.G.p (Sh.sh s).S.A.Md = _
    rw [unitRight_Md hsd (Sh.sh s).S.M_supp, MonoidalCategory.whiskerLeft_id]
    rfl
  exact Fine.RegularReads.regularReading_eq h_vv ((hN.adjoint.comp hN).congr
    ((supported_cogram BimCat.bimMonoidalDagger _ _ (tensor_isometry BimCat.bimMonoidalDagger (rl (.D s)).iso isoZ)
      uc.2).trans (Chains.tensor_cut_range BimCat.bimMonoidalDagger
        (J := ((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) hk hZ)))
    (hE.whiskerRight (rl (.D s)).base)

/-- **The regular reading of the support of the padded passage in the range of `E`**, the hypothesis of
`exchPadPass_support`. -/
theorem exchPadPass_support_reading :
    Fine.RegularRangeSupported sort (exchPadRange rl s g rT₀) (exchPadPass rl s rT₀ rU R') := by
  have hN := exchPadPass_reads rl s rT₀ jY hχ hχ' hR'
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  have isoZ := tensor_isometry BimCat.bimMonoidalDagger
    (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso isoY) (rl (.Md s)).iso
  exact Fine.RegularReads.regularReading_eq h_vv ((hN.comp (hE.whiskerRight (rl (.D s)).base)).congr
    (supported_support BimCat.bimMonoidalDagger _ _ (rl (.D s)).j isoZ _)) hN

/-- **The regular reading of the COPY square of the padded passage**, the hypothesis of `exchPadPass_copy`, from the
product square of the passage `F` at `b`. -/
theorem exchPadPass_copy_reading (hsd : (Sh.sh s).S.A.SnakeDual)
    (hmulF : MoritaDict.Rel (MoritaDict.tens F' F') F' (Sh.sh s).S.X.mulP (Sh.sh s).S.X.mulP)
    (m' : rd (.tensor (rl (.D s)).base (rl (.D s)).base) ⟶ rd (rl (.D s)).base)
    (h1 : m' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j =
      (BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ⊗ₘ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j) ≫
        (Sh.sh s).S.X.DF.mul)
    (h2 : (Sh.sh s).S.X.DF.mul ≫ (rl (.D s)).j = ((rl (.D s)).j ⊗ₘ (rl (.D s)).j) ≫ m')
    (hμ : baseHom m' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    {gm : Matrix (Fine.wordTy Y (rl (.D s)).base) (Fine.wordTy Y (rl (.D s)).base × Fine.wordTy Y (rl (.D s)).base) ℂ}
    (hfm : Fine.fullMember R hV hp P pass B (baseHom m') = (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ gm) :
    Fine.RegularCopyMember sort (F.framePassage (Fine.wordCar P (rl (.D s)).base) sort) gm
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R') := by
  have hN := exchPadPass_reads rl s rT₀ jY hχ hχ' hR'
  have isoZ := tensor_isometry BimCat.bimMonoidalDagger
    (tensor_isometry BimCat.bimMonoidalDagger (rl (.M s)).iso isoY) (rl (.Md s)).iso
  have hm := (Fine.regularReads_fullMember hμ).congr_mat hfm
  have hc := Chains.padPass_mul ((Sh.sh s).S.X.rel_mul (Sh.sh s).S.he)
    (Chains.evMate_chi_mul (Sh.sh s).S.X hsd (Sh.sh s).S.he)
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he) hmulF
  have a₁ := Fine.regularReads_associator (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) (B := B)
    (rl (.D s)).base (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)
  have a₂ := ((Fine.regularReads_associator (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) (B := B)
    (rl (.D s)).base (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base) (rl (.D s)).base).adjoint.congr
      (BimCat.bimMonoidalDagger.adjoint_associator _ _ _)).congr_mat (one_kron_adj_adj (F.Tup sort) _)
  have a₃ := Fine.regularReads_associator (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) (B := B)
    (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base) (rl (.D s)).base (rl (.D s)).base
  exact Fine.RegularReads.regularReading_eq h_vv
    (((hm.whiskerRight (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)).comp hN).congr
      (supported_copy BimCat.bimMonoidalDagger hc (rl (.D s)).j _ isoZ m' h1 h2))
    (a₁.comp ((hN.whiskerLeft (rl (.D s)).base).comp (a₂.comp ((hN.whiskerRight (rl (.D s)).base).comp
      (a₃.comp (hm.whiskerLeft (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)))))))

/-- **The regular reading of the unit square of the padded passage**, the hypothesis of `exchPadPass_unit`, from the
unit square of the passage `F` at `b`. -/
theorem exchPadPass_unit_reading (hsd : (Sh.sh s).S.A.SnakeDual)
    (hk : BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j ≫ (rl (.D s)).j =
      unitLeft (Sh.sh s).S.G.p (rd (rl (.D s)).base))
    (hunitF : MoritaDict.Rel (MoritaDict.unitDict Yb) F' (Sh.sh s).S.X.unitP (Sh.sh s).S.X.unitP)
    (u' : rd Word.empty ⟶ rd (rl (.D s)).base)
    (h1u : u' ≫ BimCat.bimMonoidalDagger.adjoint (rl (.D s)).j = (Sh.sh s).S.X.DF.unit)
    (hη : baseHom u' ∈ (Fine.pairOpenedAct R hV hp P pass B).actual)
    (hfmη : Fine.fullMember R hV hp P pass B (baseHom u') =
      (1 : Matrix (F.Tup sort) (F.Tup sort) ℂ) ⊗ₖ Fine.onesCol (Fine.wordTy Y (rl (.D s)).base)) :
    Fine.RegularUnitMember sort
      (F.framePassage (Fine.wordCar P (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)) sort)
      (exchPadPass rl s rT₀ rU R') (exchPadRange rl s g rT₀) := by
  have hN := exchPadPass_reads rl s rT₀ jY hχ hχ' hR'
  have hE := exchPadRange_reads rl s g rT₀ jY hS hb₀ hY
  have hη' := (Fine.regularReads_fullMember hη).congr_mat hfmη
  have hc := Chains.padPass_unit ((Sh.sh s).S.X.rel_unit (Sh.sh s).S.he)
    (Chains.evMate_chi_unit (Sh.sh s).S.X hsd (Sh.sh s).S.he)
    (Chains.evMate_chi_unitary (Sh.sh s).S.X hsd (Sh.sh s).S.he).1 hunitF
  have hZ : unitRight (Sh.sh s).S.G.p ((Sh.read (.M s) ⊗ Yb) ⊗ Sh.read (.Md s)) = 𝟙 _ := by
    rw [MoritaWire.unitRight_tensor]
    change ((Sh.sh s).S.A.M ⊗ Yb) ◁ unitRight (Sh.sh s).S.G.p (Sh.sh s).S.A.Md = _
    rw [unitRight_Md hsd (Sh.sh s).S.M_supp, MonoidalCategory.whiskerLeft_id]
    rfl
  have ρi := ((Fine.regularReads_rightUnitor (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) (B := B)
    (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)).adjoint.congr
      (BimCat.bimMonoidalDagger.adjoint_rightUnitor _))
  exact Fine.RegularReads.regularReading_eq h_vv
    (((hη'.whiskerRight (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)).comp hN).congr
      (supported_unit BimCat.bimMonoidalDagger hc (rl (.D s)).j (((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) u' h1u
        (Chains.tensor_cut_range BimCat.bimMonoidalDagger (J := ((rl (.M s)).j ⊗ₘ jY) ⊗ₘ (rl (.Md s)).j) hk hZ)))
    ((Fine.regularReads_leftUnitor (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) (B := B)
      (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)).comp (ρi.comp
        ((hE.whiskerRight Word.empty).comp
          (hη'.whiskerLeft (.tensor (.tensor (rl (.M s)).base rT₀.base) (rl (.Md s)).base)))))

end Readings

end SymPlGH.Evaluation.Odd.Record
