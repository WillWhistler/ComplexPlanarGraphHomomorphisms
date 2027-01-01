module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftNatural
public import SymPlGH.Evaluation.Odd.Record.Lift.LiftSlotCovariance
public import SymPlGH.Evaluation.Odd.Record.MiddleCut

/-!
# The readers and the slot translates of the whole lifts of realized vacua

Lemma 15.16 (the projection rule for the readers of the pieces on the targets of the passages;
the slot closure of the scalar algebra), Lemma 15.16.

For realized vacua at a component with their laws in the corner:

* a map of a letter natural for the passages of the vacua through the letter is natural for the passages of the
  whole types (`passR_reader_gen`), so the readers of the pieces and their mates pass the whole types
  (`wholeLifts_readerLaws`);
* the slot translate of a central element acting equally on both sides of the range of every whole type acts equally
  on both sides of the range of every whole type (`wholeLifts_slot_scalar`), the whole types being closed under the
  slot translates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open scoped Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (RangeCentre RangeVacua RangeBlockAt RangeBlock cutBy cab twoCable
  cutBy_comp cutBy_whiskerRight whiskerLeft_cutBy adjoint_cutBy twoCable_cutBy cutBy_smul)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordVacua

variable {X : RecordVacua laws}

/-! ### The slot translates -/

/-- A slot in the slot group moves a whole projection to the twisted projection. -/
theorem projR_slot (g : R.Perms) (hg : g ∈ X.slotGroup) (v : X.V) (i j : X.ι v) (d : X.Inc v) :
    X.projR (⟨X.slotV g v, X.slotι g v i, X.slotι g v j, X.slotInc g v d⟩ : X.WT) =
      ocast R (by rw [X.slot_host]) (by rw [X.slot_host]) (otwist laws g (X.projR ⟨v, i, j, d⟩)) := by
  simp only [projR]
  rw [← X.slot_Q g hg v i, ← X.slot_Q g hg v j, ← X.slot_z g hg v d, otwist_ocut laws g (X.z_central v d),
    otwist_otensor,
    ← ocast_otensor, ocut_ocast]

/-- **The scalar algebra of the whole lifts is closed under the slot translates** (the law `slot_scalar`). -/
theorem wholeLifts_slot_scalar (g : R.Perms) (hg : g ∈ X.slotGroup) (z : R.Reg → L.K) (hz : R.IsCentral z)
    (hzt : ∀ t, ocut R z (X.wholeLifts.proj t) = rcut laws z (X.wholeLifts.proj t)) :
    R.IsCentral (R.slotAction g *ᵥ z) ∧
      ∀ t, ocut R (R.slotAction g *ᵥ z) (X.wholeLifts.proj t) =
        rcut laws (R.slotAction g *ᵥ z) (X.wholeLifts.proj t) := by
  refine ⟨PhaseMember.isCentral_slotAction laws g hz, ?_⟩
  rintro ⟨v', i', j', d'⟩
  obtain ⟨v, i, j, d, ht⟩ := X.slot_surj g hg v' i' j' d'
  cases ht
  show ocut R _ (X.projR _) = rcut laws _ (X.projR _)
  have h := hzt ⟨v, i, j, d⟩
  change ocut R z (X.projR ⟨v, i, j, d⟩) = rcut laws z (X.projR ⟨v, i, j, d⟩) at h
  rw [projR_slot g hg, ocut_ocast, rcut_ocast, ← otwist_ocut laws g hz, ← otwist_rcut laws g hz, h]

/-! ### The cups and the caps of the letters -/

/-- The left cable of a type along `x` is the two-cable of the cables of its two block projections,
    cut by the central element of the type. -/
theorem L_twoCable (t : X.WT) (x : List (Fin R.letters)) :
    wcable laws (wordRd laws (X.projR t)) (fun c => wordRd laws (X.passR t c)) x =
      cutBy (wordCentral laws (X.z_central t.1 t.2.2.2))
        (twoCable (wcable laws (wordRd laws (X.Q t.1 t.2.2.1)) (fun c => wordRd laws (X.bpassR t.1 t.2.2.1 c)) x)
          (wcable laws (wordRd laws (X.Q t.1 t.2.1)) (fun c => wordRd laws (X.bpassR t.1 t.2.1 c)) x)) := by
  simp only [wordRd_projR, wordRd_passR]
  rw [wcable_cutBy (X.zW_idem _ _) (X.zW_comm _ _), wcable_twoCable]

/-- The transport from `w ++ []` to `𝟙 ⊗ w` is the right unitor followed by the inverse left
    unitor. -/
theorem eqToHom_nil_comm (w : List (Fin R.letters)) :
    eqToHom (show (⟨w ++ []⟩ : WordCat laws) = 𝟙_ (WordCat laws) ⊗ ⟨w⟩ from congrArg WordCat.mk (List.append_nil _)) =
      (ρ_ (⟨w⟩ : WordCat laws)).hom ≫ (λ_ (⟨w⟩ : WordCat laws)).inv := by
  rw [show (λ_ (⟨w⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.comp_id]
  rfl

/-- The transport from `w ⊗ 𝟙` to `[] ++ w` is the right unitor followed by the inverse left
    unitor. -/
theorem eqToHom_nil_comm' (w : List (Fin R.letters)) :
    eqToHom (show (⟨w⟩ : WordCat laws) ⊗ 𝟙_ (WordCat laws) = ⟨[] ++ w⟩ from congrArg WordCat.mk (List.append_nil _)) =
      (ρ_ (⟨w⟩ : WordCat laws)).hom ≫ (λ_ (⟨w⟩ : WordCat laws)).inv := by
  rw [show (λ_ (⟨w⟩ : WordCat laws)).inv = 𝟙 _ from rfl, Category.comp_id]
  rfl

/-- Right whiskering by the empty word commutes with the right unitor. -/
theorem whiskerRight_nil_rightUnitor_assoc {A B C : WordCat laws} (f : A ⟶ B) (h : B ⟶ C) :
    f ▷ (⟨[]⟩ : WordCat laws) ≫ (ρ_ B).hom ≫ h = (ρ_ A).hom ≫ f ≫ h :=
  MonoidalCategory.rightUnitor_naturality_assoc f h

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-! ### The readers -/

/-- **A map of a letter natural for the passages of the vacua is natural for the passages of the whole types.** -/
theorem passR_reader_gen (t : X.WT) {c : Fin R.letters} {r : R.OMap [c] [c]} (hr : R.OBimod laws r)
    (hv : ∀ v, ocomp laws (X.pass v c) (otensor laws (oid laws (X.host v)) r) =
      ocomp laws (otensor laws r (oid laws (X.host v))) (X.pass v c)) :
    ocomp laws (X.passR t c) (otensor laws (X.projR t) r) = ocomp laws (otensor laws r (X.projR t)) (X.passR t c) := by
  have hP := X.obimod_passR t c
  have hQ := X.obimod_projR t
  -- the vacuum passages on the opened words
  have hvw : ∀ v, ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws r) ≫ wordRd laws (X.pass v c) =
      wordRd laws (X.pass v c) ≫ (wordRd laws r ▷ (⟨X.host v⟩ : WordCat laws)) := by
    intro v
    have h := congrArg (wordRd laws) (hv v)
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hr) (X.obimod_pass v c),
      wordRd_ocomp laws (X.obimod_pass v c) (obimod_otensor hr (obimod_oid laws _)),
      wordRd_otensor laws (obimod_oid laws _) hr, wordRd_otensor laws hr (obimod_oid laws _), wordRd_oid,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id] at h
    exact h
  -- the block passages
  have hb : ∀ k : X.ι t.1, ((⟨X.host t.1⟩ : WordCat laws) ◁ wordRd laws r) ≫ wordRd laws (X.bpassR t.1 k c) =
      wordRd laws (X.bpassR t.1 k c) ≫ (wordRd laws r ▷ (⟨X.host t.1⟩ : WordCat laws)) := by
    intro k
    rw [wordRd_bpassR, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc,
      reassoc_of% (hvw t.1), ← MonoidalCategory.whisker_exchange]
    simp only [Category.assoc]
  -- the whole passage
  have hw : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws r) ≫ wordRd laws (X.passR t c) =
      wordRd laws (X.passR t c) ≫ (wordRd laws r ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
    rw [wordRd_passR, Structure.comp_cutBy, Structure.cutBy_comp_left]
    congr 1
    exact Structure.twoCable_natural (wordRd laws r) (hb t.2.2.1) (hb t.2.1)
  have hout : wordRd laws (X.passR t c) ≫ ((⟨[c]⟩ : WordCat laws) ◁ wordRd laws (X.projR t)) =
      wordRd laws (X.passR t c) := by
    rw [← Pw_unitary' hY, ← Category.assoc, Pw_unitary hY, Pw_supp hY]
  refine wordRd_injective laws (obimod_ocomp hP (obimod_otensor hQ hr)) (obimod_ocomp (obimod_otensor hr hQ) hP) ?_
  rw [wordRd_ocomp laws (obimod_otensor hQ hr) hP, wordRd_ocomp laws hP (obimod_otensor hr hQ),
    wordRd_otensor laws hQ hr, wordRd_otensor laws hr hQ, MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_def, Category.assoc, Pw_supp hY, hw, ← MonoidalCategory.whisker_exchange,
    reassoc_of% hout]

/-- The passage of a block through the word of a cup, on the cup, is the cup beside the block cut. -/
theorem block_cup (hcc : X.CupCap) (v : X.V) (k : X.ι v) (c : Fin R.letters) :
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (ocup laws c)) ≫
      wcable laws (wordRd laws (X.Q v k)) (fun b => wordRd laws (X.bpassR v k b)) [c, R.dual c] =
    ((ρ_ (⟨X.host v⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q v k) ≫ (λ_ (⟨X.host v⟩ : WordCat laws)).inv) ≫
      (wordRd laws (ocup laws c) ▷ (⟨X.host v⟩ : WordCat laws)) := by
  have hv : ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (ocup laws c)) ≫
      wcable laws (wordRd laws (X.e v)) (fun b => wordRd laws (X.pass v b)) [c, R.dual c] =
      eqToHom (show (⟨X.host v ++ []⟩ : WordCat laws) = 𝟙_ (WordCat laws) ⊗ ⟨X.host v⟩ from
        congrArg WordCat.mk (List.append_nil _)) ≫ (wordRd laws (ocup laws c) ⊗ₘ wordRd laws (X.e v)) := by
    have h := congrArg (wordRd laws) (hcc.cup v c)
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) (obimod_ocup laws c)) (X.obimod_vcable v _),
      wordRd_otensor laws (obimod_oid laws _) (obimod_ocup laws c), wordRd_oid, wordRd_vcable,
      MonoidalCategory.id_tensorHom, wordRd_ocast, wordRd_otensor laws (obimod_ocup laws c) (X.obimod_e v)] at h
    simp only [eqToHom_refl, Category.comp_id] at h
    exact h
  simp only [wordRd_bpassR]
  rw [wcable_restrict (wQ_e hY v k) (wQ_idem hY v k) (fun b => wp_cut hY v k b), ← Category.assoc,
    MonoidalCategory.whisker_exchange, Category.assoc, hv, eqToHom_nil_comm, MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  refine (whiskerRight_nil_rightUnitor_assoc _ _).trans ?_
  rw [← MonoidalCategory.leftUnitor_inv_naturality_assoc, reassoc_of% (wQ_e hY v k)]

/-- The passage of a block through the word of a cap, before the cap, is the cap beside the block cut. -/
theorem block_cap (hcc : X.CupCap) (v : X.V) (k : X.ι v) (c : Fin R.letters) :
    wcable laws (wordRd laws (X.Q v k)) (fun b => wordRd laws (X.bpassR v k b)) [R.dual c, c] ≫
      (wordRd laws (ocap laws c) ▷ (⟨X.host v⟩ : WordCat laws)) =
    ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (ocap laws c)) ≫
      ((ρ_ (⟨X.host v⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q v k) ≫ (λ_ (⟨X.host v⟩ : WordCat laws)).inv) := by
  have hv : wcable laws (wordRd laws (X.e v)) (fun b => wordRd laws (X.pass v b)) [R.dual c, c] ≫
      (wordRd laws (ocap laws c) ▷ (⟨X.host v⟩ : WordCat laws)) =
      (wordRd laws (X.e v) ⊗ₘ wordRd laws (ocap laws c)) ≫
        eqToHom (show (⟨X.host v⟩ : WordCat laws) ⊗ 𝟙_ (WordCat laws) = ⟨[] ++ X.host v⟩ from
          congrArg WordCat.mk (List.append_nil _)) := by
    have h := congrArg (wordRd laws) (hcc.cap v c)
    rw [wordRd_ocomp laws (X.obimod_vcable v _) (obimod_otensor (obimod_ocap laws c) (obimod_oid laws _)),
      wordRd_otensor laws (obimod_ocap laws c) (obimod_oid laws _), wordRd_oid, wordRd_vcable,
      MonoidalCategory.tensorHom_id, wordRd_ocast, wordRd_otensor laws (X.obimod_e v) (obimod_ocap laws c)] at h
    simp only [eqToHom_refl, Category.id_comp] at h
    exact h
  simp only [wordRd_bpassR]
  rw [wcable_restrict (wQ_e hY v k) (wQ_idem hY v k) (fun b => wp_cut hY v k b), Category.assoc, hv,
    eqToHom_nil_comm', MonoidalCategory.tensorHom_def']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, wQ_e hY]
  exact congrArg (fun g => ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws (ocap laws c)) ≫ g)
    (whiskerRight_nil_rightUnitor_assoc (wordRd laws (X.Q v k)) (λ_ (⟨X.host v⟩ : WordCat laws)).inv)


/-- **The passages of a whole type through the word of a cup are trivial on the cup** (the law `pass_cup`). -/
theorem passPhys_cup (hcc : X.CupCap) (t : X.WT) (c : Fin R.letters) :
    ocomp laws (X.wholeLifts.passPhys t [c, R.dual c]) (otensor laws (oid laws (X.wholeLifts.word t)) (ocup laws c)) =
      ocast R (by simp) rfl (otensor laws (ocup laws c) (X.wholeLifts.proj t)) := by
  have hL := X.obimod_passPhysW t [c, R.dual c]
  have hQ := X.obimod_projR t
  have hC := obimod_ocup laws c
  have hnat : (((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩) ◁ wordRd laws (ocup laws c)) ≫
      twoCable
        (wcable laws (wordRd laws (X.Q t.1 t.2.2.1)) (fun b => wordRd laws (X.bpassR t.1 t.2.2.1 b)) [c, R.dual c])
        (wcable laws (wordRd laws (X.Q t.1 t.2.1)) (fun b => wordRd laws (X.bpassR t.1 t.2.1 b)) [c, R.dual c]) =
      twoCable ((ρ_ (⟨X.host t.1⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q t.1 t.2.2.1) ≫
          (λ_ (⟨X.host t.1⟩ : WordCat laws)).inv)
        ((ρ_ (⟨X.host t.1⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q t.1 t.2.1) ≫
          (λ_ (⟨X.host t.1⟩ : WordCat laws)).inv) ≫
        (wordRd laws (ocup laws c) ▷ ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩)) :=
    Structure.twoCable_natural _ (block_cup hY hcc t.1 t.2.2.1 c) (block_cup hY hcc t.1 t.2.1 c)
  rw [Structure.twoCable_unit] at hnat
  have key : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws (ocup laws c)) ≫
      wcable laws (wordRd laws (X.projR t)) (fun b => wordRd laws (X.passR t b)) [c, R.dual c] =
      eqToHom (show (⟨(X.host t.1 ++ X.host t.1) ++ []⟩ : WordCat laws) =
        𝟙_ (WordCat laws) ⊗ ⟨X.host t.1 ++ X.host t.1⟩ from congrArg WordCat.mk (List.append_nil _)) ≫
        (wordRd laws (ocup laws c) ⊗ₘ wordRd laws (X.projR t)) := by
    rw [L_twoCable, Structure.comp_cutBy, eqToHom_nil_comm, MonoidalCategory.tensorHom_def', wordRd_projR,
      whiskerLeft_cutBy (WordComponent.unitCommutes_unit _)]
    simp only [Category.assoc]
    rw [Structure.cutBy_comp_left, Structure.comp_cutBy, Structure.comp_cutBy]
    congr 1
    refine hnat.trans ?_
    simp only [Category.assoc]
    rw [MonoidalCategory.leftUnitor_inv_naturality_assoc]
    rfl
  refine wordRd_injective laws (obimod_ocomp hL (obimod_otensor (obimod_oid laws _) hC))
    (obimod_ocast _ _ (obimod_otensor hC hQ)) ?_
  rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hC) hL, wordRd_otensor laws (obimod_oid laws _) hC,
    wordRd_oid, wordRd_passPhys, MonoidalCategory.id_tensorHom, wordRd_ocast, wordRd_otensor laws hC hQ]
  simp only [eqToHom_refl, Category.comp_id]
  exact key

/-- **The passages of a whole type through the word of a cap are trivial before the cap** (the law `pass_cap`). -/
theorem passPhys_cap (hcc : X.CupCap) (t : X.WT) (c : Fin R.letters) :
    ocomp laws (otensor laws (ocap laws c) (oid laws (X.wholeLifts.word t))) (X.wholeLifts.passPhys t [R.dual c, c]) =
      ocast R rfl (by simp) (otensor laws (X.wholeLifts.proj t) (ocap laws c)) := by
  have hL := X.obimod_passPhysW t [R.dual c, c]
  have hQ := X.obimod_projR t
  have hC := obimod_ocap laws c
  have hnat : (((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩) ◁ wordRd laws (ocap laws c)) ≫
      twoCable ((ρ_ (⟨X.host t.1⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q t.1 t.2.2.1) ≫
          (λ_ (⟨X.host t.1⟩ : WordCat laws)).inv)
        ((ρ_ (⟨X.host t.1⟩ : WordCat laws)).hom ≫ wordRd laws (X.Q t.1 t.2.1) ≫
          (λ_ (⟨X.host t.1⟩ : WordCat laws)).inv) =
      twoCable
        (wcable laws (wordRd laws (X.Q t.1 t.2.2.1)) (fun b => wordRd laws (X.bpassR t.1 t.2.2.1 b)) [R.dual c, c])
        (wcable laws (wordRd laws (X.Q t.1 t.2.1)) (fun b => wordRd laws (X.bpassR t.1 t.2.1 b)) [R.dual c, c]) ≫
        (wordRd laws (ocap laws c) ▷ ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩)) :=
    Structure.twoCable_natural _ (block_cap hY hcc t.1 t.2.2.1 c).symm (block_cap hY hcc t.1 t.2.1 c).symm
  rw [Structure.twoCable_unit] at hnat
  have key : wcable laws (wordRd laws (X.projR t)) (fun b => wordRd laws (X.passR t b)) [R.dual c, c] ≫
      (wordRd laws (ocap laws c) ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) =
      (wordRd laws (X.projR t) ⊗ₘ wordRd laws (ocap laws c)) ≫
        eqToHom (show (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ⊗ 𝟙_ (WordCat laws) =
          ⟨[] ++ (X.host t.1 ++ X.host t.1)⟩ from congrArg WordCat.mk (List.append_nil _)) := by
    rw [L_twoCable, Structure.cutBy_comp_left, eqToHom_nil_comm', MonoidalCategory.tensorHom_def', wordRd_projR,
      cutBy_whiskerRight]
    simp only [Category.assoc]
    rw [Structure.cutBy_comp_left, Structure.comp_cutBy]
    congr 1
    refine hnat.symm.trans ?_
    exact (congrArg (fun g => (((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩) ◁ wordRd laws (ocap laws c)) ≫ g)
      (whiskerRight_nil_rightUnitor_assoc (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1))
        (λ_ ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩)).inv)).symm
  refine wordRd_injective laws (obimod_ocomp (obimod_otensor hC (obimod_oid laws _)) hL)
    (obimod_ocast _ _ (obimod_otensor hQ hC)) ?_
  rw [wordRd_ocomp laws hL (obimod_otensor hC (obimod_oid laws _)), wordRd_otensor laws hC (obimod_oid laws _),
    wordRd_oid, wordRd_passPhys, MonoidalCategory.tensorHom_id, wordRd_ocast, wordRd_otensor laws hQ hC]
  simp only [eqToHom_refl, Category.id_comp]
  exact key

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The readers of the pieces and their mates pass the whole types** (`ReaderLaws`). -/
theorem wholeLifts_readerLaws (rd : R.PieceReaders base) (hrd : ∀ a, R.OBimod laws (rd a)) (hR : X.Readers rd) :
    X.wholeLifts.ReaderLaws rd where
  pass_reader t a := passR_reader_gen hY t (hrd a) (fun v => hR.reader v a)
  pass_mateReader t a := passR_reader_gen hY t (obimod_mateLetter (hrd a)) (fun v => hR.mate v a)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
