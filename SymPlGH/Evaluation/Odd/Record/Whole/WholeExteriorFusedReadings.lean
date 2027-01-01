module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorFusedPairs
public import SymPlGH.Evaluation.Odd.Record.Wire.WireCellDensity
public import SymPlGH.Evaluation.Odd.Record.Whole.Notation

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings of the fused pieces on their pair words

Lemma 15.17 (the bundles have actual half-passages through V and V^v, with the source
identification), Lemma 15.7 (every leg expanded by words of pairs `V^v ⊗ V` and `V ⊗ V^v`), Lemma 15.17 (the fused
letters identified with the wire words by unitaries, passed by the cable of the wire
letters).

For realized vacua whose letters are read on words of wire letters (`RecordVacua.FusedLetters`), every vacuum passes the
reading of every letter (`RecordVacua.vpasses_fusedLetters`): the passage through the letter is the cable through its
word transported along the unitary reading, and the cable with the projection of the passing vacuum is the cable
without it followed by the projection (`RecordDatum.wcable_eq_one_whisker`). A piece whose letter is read on a fused
pair word `[dᵛ, d]` or `[d, dᵛ]` has a side (`RecordVacua.FusedLetters.side`) and a reading on the pair word of that
side (`RecordVacua.FusedLetters.pieceφ`): a bimodule isometry passed by every vacuum, realized physically with its
adjoint when the reading of the letter is.

The pair actions cut by a central element are the pair actions on the cut readers
(`RecordVacua.ExteriorActions.ofPairs_cut_eq`). At a corner below the incidences of the types of the pieces the cut
readers lie in those incidences (`RecordVacua.prod_z_of_inc`), so the cut exterior actions of the fused pieces are
lawful from carriers at the live pieces alone (`ExteriorActions.fused_cut_laws'`), with no condition on the uncut
readers.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The cable with a projection is the cable without it followed by the projection.** -/
theorem wcable_eq_one_whisker {h : WordCat laws} (p : ∀ c, h ⊗ (⟨[c]⟩ : WordCat laws) ⟶ ⟨[c]⟩ ⊗ h) (E : h ⟶ h) :
    ∀ x : List (Fin R.letters), wcable laws E p x = wcable laws (𝟙 h) p x ≫ ((⟨x⟩ : WordCat laws) ◁ E)
  | [] => by
    rw [wcable_nil, wcable_nil, Category.id_comp, Category.assoc]
    exact congrArg ((ρ_ h).hom ≫ ·) (MonoidalCategory.leftUnitor_inv_naturality E)
  | c :: x => by
    rw [wcable_cons, wcable_cons, wcable_eq_one_whisker p E x, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_right]
    rfl

/-- **An isometry cast along its target is an isometry.** -/
theorem ocomp_oadj_ocast {u v v' : List (Fin R.letters)} (h : v = v') (f : R.OMap u v) :
    ocomp laws (oadj laws (ocast R rfl h f)) (ocast R rfl h f) = ocomp laws (oadj laws f) f := by
  subst h
  rfl

namespace RecordVacua

variable {X : RecordVacua laws}

/-- **Every vacuum passes the reading of every letter read on a word of wire letters** (Lemma 15.17): the
passage through the letter is the cable through its word transported along the unitary reading. -/
theorem vpasses_fusedLetters (hX : X.RecordLaws) (F : X.FusedLetters) (w : X.V) (c : Fin R.letters) :
    X.VPasses w (u := [c]) (u' := F.fl c) (wordRd laws (F.φ c)) := by
  have hco : (wordDagger laws).adjoint (wordRd laws (F.φ c)) ≫ wordRd laws (F.φ c) = 𝟙 _ := by
    have e := congrArg (wordRd laws) (F.φ_coiso c)
    rwa [wordRd_ocomp laws (obimod_oadj laws (F.obimod_φ c)) (F.obimod_φ c), wordRd_oadj laws (F.obimod_φ c),
      wordRd_oid] at e
  have hp := F.pass_fl w c
  unfold VPasses
  calc (X.rH w ◁ wordRd laws (F.φ c)) ≫ wcable laws (X.rE w) (fun c => X.rP w c) (F.fl c)
      = (X.rH w ◁ wordRd laws (F.φ c)) ≫ wcable laws (𝟙 (X.rH w)) (fun c => X.rP w c) (F.fl c) ≫
          ((⟨F.fl c⟩ : WordCat laws) ◁ X.rE w) := by rw [wcable_eq_one_whisker]
    _ = (X.rH w ◁ wordRd laws (F.φ c)) ≫ wcable laws (𝟙 (X.rH w)) (fun c => X.rP w c) (F.fl c) ≫
          (((wordDagger laws).adjoint (wordRd laws (F.φ c)) ≫ wordRd laws (F.φ c)) ▷ X.rH w) ≫
          ((⟨F.fl c⟩ : WordCat laws) ◁ X.rE w) := by
        rw [hco, MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = (X.rP w c ≫ (wordRd laws (F.φ c) ▷ X.rH w)) ≫ ((⟨F.fl c⟩ : WordCat laws) ◁ X.rE w) := by
        rw [show X.rP w c = wordRd laws (X.pass w c) from rfl, hp]
        unfold passAlong
        simp only [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = X.rP w c ≫ ((⟨[c]⟩ : WordCat laws) ◁ X.rE w) ≫ (wordRd laws (F.φ c) ▷ X.rH w) := by
        rw [Category.assoc, ← MonoidalCategory.whisker_exchange]
    _ = wcable laws (X.rE w) (fun c => X.rP w c) [c] ≫ (wordRd laws (F.φ c) ▷ X.rH w) := by
        rw [← Category.assoc, ExteriorActions.rP_e hX, ExteriorActions.wcable_one_letter hX]

/-- **A corner below the incidence of a whole type lies below the central projection of its incidence.** -/
theorem prod_z_of_inc {c : R.Reg → L.K} (t : X.WT) (hinc : R.prod c (X.wholeLifts.inc t) = c) :
    R.prod (X.z t.1 t.2.2.2) c = c := by
  have hz := X.z_central t.1 t.2.2.2
  have hzz := X.z_idem t.1 t.2.2.2
  set ss := R.prod (X.s t.1 t.2.1) (X.s t.1 t.2.2.1)
  have hi : X.wholeLifts.inc t = R.prod (X.z t.1 t.2.2.2) ss := rfl
  have e : R.prod (R.prod (X.z t.1 t.2.2.2) ss) (X.z t.1 t.2.2.2) = R.prod (X.z t.1 t.2.2.2) ss := by
    rw [R.prod_assoc laws, ← prod_comm_of_central hz ss, ← R.prod_assoc laws, hzz]
  rw [prod_comm_of_central hz c]
  conv_lhs => rw [← hinc, hi]
  rw [R.prod_assoc laws, e, ← hi, hinc]

namespace ExteriorActions

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {ty : Fin p → X.WT} {x y : Fin p → Fin R.letters} {φ : ∀ a, R.OMap [base a] [x a, y a]}
  {μL : ∀ a, R.OMap (X.host (ty a).1 ++ [x a, y a]) [x a, y a]}
  {μR : ∀ a, R.OMap ([x a, y a] ++ X.host (ty a).1) [x a, y a]}

/-- **The pair actions cut by a central element are the pair actions on the cut readers.** -/
theorem ofPairs_cut_eq (c : R.Reg → L.K) :
    (ofPairs X rd ty φ μL μR).cut c = ofPairs X (fun a => ocut R c (rd a)) ty φ μL μR := by
  simp only [ExteriorActions.cut, ofPairs, ocut_ocomp]

open scoped Notation.Pf_Φf Notation.Ho Notation.MLf_MRf Notation.κf_whole

end ExteriorActions

namespace FusedLetters

variable (F : X.FusedLetters) {p : ℕ} {base : Fin p → Fin R.letters} (d : Fin R.letters)

/-- **The side of a piece read on a fused pair word**: `true` when its letter is read on `[d, dᵛ]`. -/
def side (a : Fin p) : Bool :=
  open Classical in decide (F.fl (base a) = [d, R.dual d])

variable {F d}

/-- **The letter of a piece is read on the pair word of its side** when it is read on `[dᵛ, d]` or `[d, dᵛ]`. -/
theorem fl_side (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) :
    F.fl (base a) = [fusedX R d (F.side d (base := base) a), fusedY R d (F.side d (base := base) a)] := by
  classical
  unfold side
  by_cases h : F.fl (base a) = [d, R.dual d]
  · simp only [h, decide_true]
    rfl
  · have h' : F.fl (base a) = [R.dual d, d] := (hfl a).resolve_right h
    simp only [h, decide_false]
    exact h'

variable (F d)

/-- **The reading of a piece on the pair word of its side**: the reading of its letter. -/
def pieceφ (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) :
    R.OMap [base a] [fusedX R d (F.side d (base := base) a), fusedY R d (F.side d (base := base) a)] :=
  ocast R rfl (fl_side hfl a) (F.φ (base a))

variable {F d}

/-- The piece map of every piece is a bimodule map. -/
theorem obimod_pieceφ (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) :
    R.OBimod laws (F.pieceφ d hfl a) :=
  obimod_ocast _ _ (F.obimod_φ (base a))

/-- **The reading of a piece is an isometry.** -/
theorem pieceφ_iso (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) :
    ocomp laws (oadj laws (F.pieceφ d hfl a)) (F.pieceφ d hfl a) = oid laws [base a] := by
  unfold pieceφ
  rw [ocomp_oadj_ocast]
  exact F.φ_iso (base a)

/-- **Every vacuum passes the reading of a piece.** -/
theorem vpasses_pieceφ (hX : X.RecordLaws)
    (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p) (w : X.V) :
    X.VPasses w (wordRd laws (F.pieceφ d hfl a)) :=
  vpasses_ocast _ _ (vpasses_fusedLetters hX F w (base a))

end FusedLetters

end RecordVacua

end RecordDatum

namespace OPhys

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {q : ℕ} {PF : PhysicalFrame R q}

/-- **The reading of a piece on its pair word is realized physically with its adjoint** when the reading of its letter
is. -/
theorem pieceφ {X : RecordDatum.RecordVacua laws} {F : X.FusedLetters} {p : ℕ} {base : Fin p → Fin R.letters}
    {d : Fin R.letters} (hfl : ∀ a, F.fl (base a) = [R.dual d, d] ∨ F.fl (base a) = [d, R.dual d]) (a : Fin p)
    (h : OPhys laws PF (F.φ (base a))) : OPhys laws PF (F.pieceφ d hfl a) :=
  OPhys.ocast _ _ h

end OPhys

end SymPlGH.Evaluation.Odd.Record
