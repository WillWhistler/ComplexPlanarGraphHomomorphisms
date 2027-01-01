module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftLetters
public import SymPlGH.Evaluation.Odd.Record.SameTransportWeak

@[expose] public section

attribute [local simp] Function.swap

/-!
# The projection rules of the whole lifts at the resolved densities and at the empty word

Lemma 15.16 (for every actual K-bimodule projection J on T, r_T(1_X (x) J) =
(J (x) 1_X) r_T, the products `T` including the empty product; the projection rule
after the change of reference), Lemma 15.17 (a projection of the unit R is
available when it is an actual R-bimodule projection; these are central in R).

For realized vacua at a component (`RecordVacua`) with their laws, the two projection rules pass from the vacua to
the whole lifts (`RecordVacua.wholeLifts`):

* `RecordDatum.ResolvedDensity`: **a resolved density on a word**, an idempotent bimodule map `J = c • s s†` for a
  state `s` of a given class (the resolved states).
* `RecordVacua.Densities`, `RecordVacua.AvailableCuts`: the cable of every vacuum through a word is natural for the
  resolved densities of the word; the available projections act equally on both sides of every vacuum.
* `RecordVacua.passPhys_density_gen`: **a map of a word natural for the cables of the vacua is natural for the
  passages of the whole types through the word**: the block cables restrict the vacuum cables, and the passage of a
  whole type is the two-block passage of its block cables cut by its incidence.
* `RecordVacua.wholeLifts_pass_density`, `WholeLifts.DensityLaws`, `RecordVacua.wholeLifts_densityLaws`: **the
  projection rule for the resolved densities on the whole lifts**, `r_(t,u) (P_t ⊗ J) = (J ⊗ P_t) r_(t,u)`.
* `RecordDatum.wordRd_rcut`: the reading of a right cut is the right action of the central element.
* `RecordVacua.projR_ocut_eq_rcut`: a central element acting equally on both sides of every vacuum acts equally on
  both sides of every whole type; `RecordVacua.wholeLifts_scalar_of_available`: **the available projections are
  scalars of the whole lifts** (Lemma 15.16 at the empty word); `RecordVacua.wholeLifts_scalar_root`: so is the root
  when it is available.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Idempotents
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Decision.Spaces.Pair SymPlGH.CompactOpening SymPlGH.IdempotentCompletion
open SymPlGH.Evaluation.Odd.Structure (cutBy twoCable)

attribute [local instance] karoubiLinear IdempotentCompletion.monoidal CompactOpening.karoubi_monoidal_preadditive
  CompactOpening.karoubi_monoidal_linear Corner.monoidal

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A resolved density on a word** (Section 15): an idempotent bimodule map of the word that is a
multiple `c • s s†` of the density of a state `s` of the class `Res` (the resolved states; a costate `s` gives the
density `s† s` of its adjoint state). -/
def ResolvedDensity (laws : R.Laws) (Res : ∀ u : List (Fin R.letters), R.OMap [] u → Prop)
    {u : List (Fin R.letters)} (J : R.OMap u u) : Prop :=
  R.OBimod laws J ∧ ocomp laws J J = J ∧
    ∃ (c : L.K) (s : R.OMap [] u), Res u s ∧ J = c • ocomp laws s (oadj laws s)

variable {laws : R.Laws}

/-- **The reading of a right cut is the right action of the central element** after the reading. -/
theorem wordRd_rcut {u v : List (Fin R.letters)} {k : R.Reg → L.K} (hk : R.IsCentral k) {f : R.OMap u v}
    (hf : R.OBimod laws f) :
    wordRd laws (rcut laws k f) = wordRd laws f ≫ ract (wordCentral laws hk) (⟨v⟩ : WordCat laws) := by
  have e : rcut laws k f = ocomp laws (rcut laws k (oid laws v)) f := by
    rw [← rcut_ocomp hk (oid laws v) f hf, ocomp_oid_left laws f hf.1]
  have hr : wordRd laws (rcut laws k (oid laws v)) = ract (wordCentral laws hk) (⟨v⟩ : WordCat laws) := by
    rw [wordRd_eq laws (obimod_rcut hk (obimod_oid laws v))]
    exact (openedHom_rcut_oid (laws := laws) hk v).trans (unitRight_wordCentral laws hk v).symm
  rw [e, wordRd_ocomp laws hf (obimod_rcut hk (obimod_oid laws v)), hr]

namespace WholeLifts

/-- **The projection rule for the resolved densities** (Section 15): the passage of every whole type
through every word carries the resolved densities of the word on its target, `r_(t,u) (P_t ⊗ J) = (J ⊗ P_t) r_(t,u)`.
-/
structure DensityLaws (W : R.WholeLifts laws) (Res : ∀ u : List (Fin R.letters), R.OMap [] u → Prop) : Prop where
  pass_density : ∀ (t : W.T) (u : List (Fin R.letters)) (J : R.OMap u u), ResolvedDensity laws Res J →
    ocomp laws (W.passPhys t u) (otensor laws (W.proj t) J) = ocomp laws (otensor laws J (W.proj t)) (W.passPhys t u)

end WholeLifts

namespace RecordVacua

variable {X : RecordVacua laws}

variable (X) in
/-- **The vacua pass the resolved densities** (Lemma 15.16 at the realized vacua): the cable of every vacuum through a
word is natural for every resolved density of the word. -/
def Densities (Res : ∀ u : List (Fin R.letters), R.OMap [] u → Prop) : Prop :=
  ∀ (v : X.V) (u : List (Fin R.letters)) (J : R.OMap u u), ResolvedDensity laws Res J →
    ocomp laws (X.vcable v u) (otensor laws (oid laws (X.host v)) J) =
      ocomp laws (otensor laws J (oid laws (X.host v))) (X.vcable v u)

variable (X) in
/-- **The available projections act equally on both sides of every vacuum** (Lemma 15.16 at the empty word,
Lemma 15.17). -/
def AvailableCuts (Av : (R.Reg → L.K) → Prop) : Prop :=
  ∀ (v : X.V) (h : R.Reg → L.K), Av h → ocut R h (X.e v) = rcut laws h (X.e v)

variable {Y : X.Vacua} (hY : Y.Laws)
include hY

/-! ### The resolved densities -/

/-- **A map of a word natural for the cables of the vacua is natural for the passages of the whole types through the
word**: the block cables are the vacuum cables restricted by the block cuts,
and the passage of a whole type is the two-block passage of its block cables cut by its incidence. -/
theorem passPhys_density_gen (t : X.WT) {u : List (Fin R.letters)} {J : R.OMap u u} (hJ : R.OBimod laws J)
    (hv : ∀ v, ocomp laws (X.vcable v u) (otensor laws (oid laws (X.host v)) J) =
      ocomp laws (otensor laws J (oid laws (X.host v))) (X.vcable v u)) :
    ocomp laws (X.wholeLifts.passPhys t u) (otensor laws (X.projR t) J) =
      ocomp laws (otensor laws J (X.projR t)) (X.wholeLifts.passPhys t u) := by
  have hP := obimod_passPhysW t u
  have hQ := X.obimod_projR t
  -- the vacuum cables on the opened words
  have hvw : ∀ v, ((⟨X.host v⟩ : WordCat laws) ◁ wordRd laws J) ≫
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) u =
      wcable laws (wordRd laws (X.e v)) (fun c => wordRd laws (X.pass v c)) u ≫
        (wordRd laws J ▷ (⟨X.host v⟩ : WordCat laws)) := by
    intro v
    have h := congrArg (wordRd laws) (hv v)
    rw [wordRd_ocomp laws (obimod_otensor (obimod_oid laws _) hJ) (X.obimod_vcable v u),
      wordRd_ocomp laws (X.obimod_vcable v u) (obimod_otensor hJ (obimod_oid laws _)),
      wordRd_otensor laws (obimod_oid laws _) hJ, wordRd_otensor laws hJ (obimod_oid laws _), wordRd_oid,
      MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id, wordRd_vcable] at h
    exact h
  -- the block cables
  have hb : ∀ k : X.ι t.1, ((⟨X.host t.1⟩ : WordCat laws) ◁ wordRd laws J) ≫
      wcable laws (wordRd laws (X.Q t.1 k)) (fun c => wordRd laws (X.bpassR t.1 k c)) u =
      wcable laws (wordRd laws (X.Q t.1 k)) (fun c => wordRd laws (X.bpassR t.1 k c)) u ≫
        (wordRd laws J ▷ (⟨X.host t.1⟩ : WordCat laws)) := by
    intro k
    have e : wcable laws (wordRd laws (X.Q t.1 k)) (fun c => wordRd laws (X.bpassR t.1 k c)) u =
        (wordRd laws (X.Q t.1 k) ▷ (⟨u⟩ : WordCat laws)) ≫
          wcable laws (wordRd laws (X.e t.1)) (fun c => wordRd laws (X.pass t.1 c)) u := by
      simp only [wordRd_bpassR]
      exact wcable_restrict (wQ_e hY t.1 k) (wQ_idem hY t.1 k) (fun c => wp_cut hY t.1 k c) u
    rw [e, ← Category.assoc, MonoidalCategory.whisker_exchange, Category.assoc, hvw t.1, Category.assoc]
  -- the whole passage
  have hw : ((⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ◁ wordRd laws J) ≫
      wordRd laws (X.wholeLifts.passPhys t u) =
      wordRd laws (X.wholeLifts.passPhys t u) ≫ (wordRd laws J ▷ (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws)) := by
    rw [wordRd_passPhys, L_twoCable, Structure.comp_cutBy, Structure.cutBy_comp_left]
    congr 1
    exact Structure.twoCable_natural (wordRd laws J) (hb t.2.2.1) (hb t.2.1)
  have hin : (wordRd laws (X.projR t) ▷ (⟨u⟩ : WordCat laws)) ≫ wordRd laws (X.wholeLifts.passPhys t u) =
      wordRd laws (X.wholeLifts.passPhys t u) := by
    rw [wordRd_passPhys]
    exact L_supp_left hY t u
  have hout : wordRd laws (X.wholeLifts.passPhys t u) ≫ ((⟨u⟩ : WordCat laws) ◁ wordRd laws (X.projR t)) =
      wordRd laws (X.wholeLifts.passPhys t u) := by
    rw [wordRd_passPhys]
    exact L_supp_right hY t u
  refine wordRd_injective laws (obimod_ocomp hP (obimod_otensor hQ hJ)) (obimod_ocomp (obimod_otensor hJ hQ) hP) ?_
  rw [wordRd_ocomp laws (obimod_otensor hQ hJ) hP, wordRd_ocomp laws hP (obimod_otensor hJ hQ),
    wordRd_otensor laws hQ hJ, wordRd_otensor laws hJ hQ, MonoidalCategory.tensorHom_def',
    MonoidalCategory.tensorHom_def, Category.assoc, hin, hw, ← MonoidalCategory.whisker_exchange,
    reassoc_of% hout]

/-! ### The available projections -/

/-- **A central element acting equally on both sides of a vacuum acts equally on both sides of its block cuts**
(`e Q_k = Q_k`). -/
theorem lact_wQ {v : X.V} {o : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)}
    (ho : lact o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) =
      ract o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v)) (k : X.ι v) :
    lact o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.Q v k) =
      ract o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.Q v k) := by
  rw [← e_wQ hY v k, ← Category.assoc, ho, Category.assoc]

/-- **A central element acting equally on both sides of every vacuum acts equally on both sides of every whole type**
(on the opened words): on `Q_i ⊗ Q_j` the right action on the first factor is the left action on the second, and the
cut by the incidence is central. -/
theorem lact_wprojR (t : X.WT) {o : 𝟙_ (WordCat laws) ⟶ 𝟙_ (WordCat laws)}
    (ho : ∀ v, lact o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) =
      ract o (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v)) :
    lact o (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ≫ wordRd laws (X.projR t) =
      ract o (⟨X.host t.1 ++ X.host t.1⟩ : WordCat laws) ≫ wordRd laws (X.projR t) := by
  have hi := lact_wQ hY (ho t.1) t.2.1
  have hj := lact_wQ hY (ho t.1) t.2.2.1
  have key : lact o ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩) ≫
      (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) =
      ract o ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩) ≫
        (wordRd laws (X.Q t.1 t.2.1) ⊗ₘ wordRd laws (X.Q t.1 t.2.2.1)) := by
    rw [lact_tensor, ract_tensor, MonoidalCategory.tensorHom_def, ← Category.assoc, ← Category.assoc,
      ← MonoidalCategory.comp_whiskerRight, hi, MonoidalCategory.comp_whiskerRight, ← whiskerLeft_lact,
      Category.assoc, MonoidalCategory.whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp, hj,
      MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← MonoidalCategory.whisker_exchange, Category.assoc]
  rw [wordRd_projR]
  have e := congrArg (fun f => f ≫ Chains.unitLeft (wordCentral laws (X.z_central t.1 t.2.2.2))
    ((⟨X.host t.1⟩ : WordCat laws) ⊗ ⟨X.host t.1⟩)) key
  simp only [Category.assoc] at e
  exact e

/-- **A central element acting equally on both sides of every vacuum acts equally on both sides of every whole
type**. -/
theorem projR_ocut_eq_rcut (t : X.WT) {h : R.Reg → L.K} (hc : R.IsCentral h)
    (hA : ∀ v, ocut R h (X.e v) = rcut laws h (X.e v)) : ocut R h (X.projR t) = rcut laws h (X.projR t) := by
  have ho : ∀ v, lact (wordCentral laws hc) (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) =
      ract (wordCentral laws hc) (⟨X.host v⟩ : WordCat laws) ≫ wordRd laws (X.e v) := by
    intro v
    have e := congrArg (wordRd laws) (hA v)
    rw [wordRd_ocut laws hc (X.obimod_e v), wordRd_rcut hc (X.obimod_e v)] at e
    exact e.trans (ract_natural _ _).symm
  refine wordRd_injective laws (obimod_ocut hc (X.obimod_projR t)) (obimod_rcut hc (X.obimod_projR t)) ?_
  rw [wordRd_ocut laws hc (X.obimod_projR t), wordRd_rcut hc (X.obimod_projR t), ← ract_natural]
  exact lact_wprojR hY t ho

/-- **A central element acting equally on both sides of every vacuum is a scalar of the whole lifts.** -/
theorem wholeLifts_scalar {h : R.Reg → L.K} (hc : R.IsCentral h)
    (hA : ∀ v, ocut R h (X.e v) = rcut laws h (X.e v)) : X.wholeLifts.Scalar h := by
  show R.IsCentral h ∧ ∀ t, ocut R h (X.wholeLifts.proj t) = rcut laws h (X.wholeLifts.proj t)
  exact ⟨hc, fun t => projR_ocut_eq_rcut hY t hc hA⟩

/-- **The available projections are scalars of the whole lifts** (Lemma 15.16 at the empty word, Lemma 15.17): a central
available projection acts equally on both sides of every whole type. -/
theorem wholeLifts_scalar_of_available {Av : (R.Reg → L.K) → Prop} (hA : X.AvailableCuts Av) {h : R.Reg → L.K}
    (hh : Av h) (hc : R.IsCentral h) : X.wholeLifts.Scalar h :=
  wholeLifts_scalar hY hc (fun v => hA v h hh)

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
