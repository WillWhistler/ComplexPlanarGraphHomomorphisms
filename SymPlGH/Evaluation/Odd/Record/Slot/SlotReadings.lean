module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftSlots
public import SymPlGH.Evaluation.Odd.Record.ReadingAtom
public import SymPlGH.Evaluation.Odd.Record.SameTransportPiece
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeNeutral
public import SymPlGH.Evaluation.Odd.Record.PassageWord
public import SymPlGH.Evaluation.Odd.Record.PassageRange
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedCasts

@[expose] public section

attribute [local simp] Function.swap

/-!
# The readings at the atoms moved by a slot move

Section 15 (under a slot move the reading is transported by precomposition with the inverse
automorphism; only at the base is the original reading required), Lemma 15.17
(the slot arrows act on the members, with the dimensions and the traces of the parity operators transported),
the proof of Lemma 15.24 (the curl of a whole letter).

For a group `G` of slot permutations under which the whole lifts are slot covariant (`WholeLifts.SlotCovariant`),
a map between the words of the types moved by `g ∈ G` is carried back to the words of the types by the slot twist
by `g⁻¹` (`WholeLifts.slotBack`). It carries the composites, tensor products, adjoints, the range projections, the
products, units and crossings of the moved types to those of the types, and the cut by `α_g e` to the cut by `e`;
it carries the neutral maps at `α_g e` to the neutral maps at `e` (`WholeLifts.neutralAt_slotBack`).

* `WholeLifts.AtomReading.slotMove`: a reading at `e` of the types `ty` read at `α_g e` of the moved types
  `slot g ∘ ty`, by precomposition with the inverse slot twist; its twists are those of the reading.
* `WholeLifts.AtomReading.Laws.slotMove`: it is lawful when the reading is and the moves keep the dimensions of the
  types; the curls are carried by `loop_slot_cut`.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-! ### The slot twists as linear maps -/

/-- **The slot twist by the identity fixes the left-linear maps.** -/
theorem otwist_one {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) : otwist laws 1 f = f := by
  have h1 : slotTwist (R := R) 1 (atUnit (R.regAlgebra laws) f) = atUnit (R.regAlgebra laws) f := by
    unfold slotTwist
    rw [inv_one, laws.slotAction_one, Matrix.one_kronecker_one, Matrix.one_kronecker_one, Matrix.one_mul,
      Matrix.mul_one]
  unfold otwist
  rw [h1]
  exact (R.eq_leftExtend_atUnit laws hf).symm

/-- **The slot twist by the inverse undoes the slot twist** on the left-linear maps. -/
theorem otwist_inv_otwist (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) :
    otwist laws g⁻¹ (otwist laws g f) = f := by
  rw [← otwist_mul, inv_mul_cancel, otwist_one laws hf]

/-- **The slot twist undoes the slot twist by the inverse** on the left-linear maps. -/
theorem otwist_otwist_inv (g : R.Perms) {u v : List (Fin R.letters)} {f : R.OMap u v} (hf : R.LeftLinear f) :
    otwist laws g (otwist laws g⁻¹ f) = f := by
  rw [← otwist_mul, mul_inv_cancel, otwist_one laws hf]

/-- The twist respects heterogeneous equality along equalities of words. -/
theorem heq_otwist_of (g : R.Perms) {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v')
    {f : R.OMap u v} {f' : R.OMap u' v'} (h : HEq f f') : HEq (otwist laws g f) (otwist laws g f') := by
  subst hu hv
  cases eq_of_heq h
  rfl

/-- Transport commutes with the cut. -/
theorem ocast_ocut_comm {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (z : R.Reg → L.K)
    (f : R.OMap u v) : ocast R hu hv (ocut R z f) = ocut R z (ocast R hu hv f) := by
  subst hu hv
  rfl

/-- **The slot twist is additive.** -/
theorem otwist_add (g : R.Perms) {u v : List (Fin R.letters)} (f f' : R.OMap u v) :
    otwist laws g (f + f') = otwist laws g f + otwist laws g f' := by
  have h := otwist_finset_sum laws g ![f, f']
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using h

/-- **The slot twist as a linear map.** -/
def otwistL (g : R.Perms) (u v : List (Fin R.letters)) : R.OMap u v →ₗ[L.K] R.OMap u v where
  toFun := otwist laws g
  map_add' := otwist_add laws g
  map_smul' c f := otwist_smul laws g c f

/-- **The slot twist on the complex readings of opened maps.** -/
def otwistC (g : R.Perms) (u v : List (Fin R.letters)) : R.OMapC u v →ₗ[ℂ] R.OMapC u v :=
  cplxLin (otwistL laws g u v)

/-- The complex reading of a slot twist is the slot twist of the complex reading. -/
theorem cplx_otwist (g : R.Perms) {u v : List (Fin R.letters)} (f : R.OMap u v) :
    cplx (otwist laws g f) = otwistC laws g u v (cplx f) :=
  (cplxLin_map (otwistL laws g u v) f).symm

/-- **The cast of the complex readings of opened maps along equal words.** -/
def ocastC {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') : R.OMapC u v →ₗ[ℂ] R.OMapC u' v' := by
  subst hu hv
  exact LinearMap.id

/-- The complex reading of a cast is the cast of the complex reading. -/
theorem cplx_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    cplx (ocast R hu hv f) = ocastC hu hv (cplx f) := by
  subst hu hv
  rfl

namespace WholeLifts

variable {laws} {W : R.WholeLifts laws} {p : ℕ} {G : Subgroup R.Perms}

/-! ### The structure maps of the moved types -/

/-- **The ambient words of the moved types are those of the types.** -/
theorem wword_map_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (ty : Fin p → W.T)
    (U : List (Fin p)) : W.wword (U.map (W.slot g ∘ ty)) = W.wword (U.map ty) := by
  simp only [wword, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => hS.word_slot g hg (ty a)

/-- The projection at a moved type is the twisted projection. -/
theorem heq_proj_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (t : W.T) :
    HEq (W.proj (W.slot g t)) (otwist laws g (W.proj t)) := by
  rw [hS.proj_slot g hg t]
  exact heq_ocast _ _ _

/-- The product at a moved type is the twisted product. -/
theorem heq_mul_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (t : W.T) :
    HEq (W.mul (W.slot g t)) (otwist laws g (W.mul t)) := by
  rw [hS.mul_slot g hg t]
  exact heq_ocast _ _ _

/-- The unit at a moved type is the twisted unit. -/
theorem heq_unit_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (t : W.T) :
    HEq (W.unit (W.slot g t)) (otwist laws g (W.unit t)) := by
  rw [hS.unit_slot g hg t]
  exact heq_ocast _ _ _

/-- The crossing at moved types is the twisted crossing. -/
theorem heq_cross_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (t t' : W.T) :
    HEq (W.cross (W.slot g t) (W.slot g t')) (otwist laws g (W.cross t t')) := by
  rw [hS.cross_slot g hg t t']
  exact heq_ocast _ _ _

/-- The cast of an opened map along equal words is the cast of its slot twist. -/
theorem heq_otwist_ocast {g : R.Perms} {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    HEq (otwist laws g f) (otwist laws g (ocast R hu hv f)) :=
  heq_otwist_of laws g hu hv (heq_ocast _ _ _).symm

/-- **The range projection of a word of moved types is the slot twist of the range projection.** -/
theorem heq_projWord_map_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (ty : Fin p → W.T) :
    ∀ U : List (Fin p), HEq (W.projWord (U.map (W.slot g ∘ ty))) (otwist laws g (W.projWord (U.map ty)))
  | [] => by
    show HEq (oid laws []) (otwist laws g (oid laws []))
    rw [otwist_oid]
  | a :: U => by
    show HEq (ocast R _ _ (otensor laws (W.proj (W.slot g (ty a))) (W.projWord (U.map (W.slot g ∘ ty)))))
      (otwist laws g (ocast R _ _ (otensor laws (W.proj (ty a)) (W.projWord (U.map ty)))))
    rw [otwist_ocast, otwist_otensor]
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_otensor (hS.word_slot g hg _) (hS.word_slot g hg _) (wword_map_slot hS hg ty U)
      (wword_map_slot hS hg ty U) (heq_proj_slot hS hg _) (heq_projWord_map_slot hS hg ty U)

/-- **The crossing of a moved type with a word of moved types is the slot twist of the crossing.** -/
theorem heq_crossT_map_slot (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (ty : Fin p → W.T) (t : W.T) :
    ∀ U : List (Fin p), HEq (W.crossT (W.slot g t) (U.map (W.slot g ∘ ty)))
      (otwist laws g (W.crossT t (U.map ty)))
  | [] => by
    show HEq (ocast R _ _ (W.proj (W.slot g t))) (otwist laws g (ocast R _ _ (W.proj t)))
    rw [otwist_ocast]
    exact (heq_ocast _ _ _).trans ((heq_proj_slot hS hg t).trans (heq_ocast _ _ _).symm)
  | a :: U => by
    show HEq (ocast R _ _ (ocomp laws (otensor laws (oid laws (W.word (W.slot g (ty a))))
        (W.crossT (W.slot g t) (U.map (W.slot g ∘ ty))))
        (ocast R _ _ (otensor laws (W.cross (W.slot g t) (W.slot g (ty a)))
          (oid laws (W.wword (U.map (W.slot g ∘ ty))))))))
      (otwist laws g (ocast R _ _ (ocomp laws (otensor laws (oid laws (W.word (ty a))) (W.crossT t (U.map ty)))
        (ocast R _ _ (otensor laws (W.cross t (ty a)) (oid laws (W.wword (U.map ty))))))))
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_otwist_ocast _ _ _))
    rw [otwist_ocomp laws g (leftLinear_otensor laws _ _)]
    simp only [otwist_ocast, otwist_otensor, otwist_oid]
    have hw := hS.word_slot g hg
    have hU := wword_map_slot hS hg ty U
    have hc : ∀ x, (W.slot g ∘ ty) x = W.slot g (ty x) := fun _ => rfl
    refine heq_ocomp (by simp only [hw, hU, hc]) (by simp only [hw, hU]) (by simp only [hw, hU])
      (heq_otensor (hw _) (hw _) (by simp only [hw, hU]) (by simp only [hw, hU]) (heq_oid (hw _))
        (heq_crossT_map_slot hS hg ty t U))
      ((heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm))
    exact heq_otensor (by simp only [hw]) (by simp only [hw]) hU hU (heq_cross_slot hS hg t (ty a))
      (heq_oid hU)

/-! ### Maps between the words of the moved types, carried back -/

/-- **A map between the words of the moved types carried back to the words of the types**: the slot twist by the
inverse after the cast of the words. -/
def slotBack (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (ty : Fin p → W.T) {U V : List (Fin p)}
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    R.OMap (W.wword (U.map ty)) (W.wword (V.map ty)) :=
  otwist laws g⁻¹ (ocast R (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V) f)

variable (hS : W.SlotCovariant G) {g : R.Perms} (hg : g ∈ G) (ty : Fin p → W.T)

/-- Moving back along a slot is heterogeneously the twist by the inverse. -/
theorem heq_slotBack {U V : List (Fin p)}
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    HEq (slotBack hS hg ty f) (otwist laws g⁻¹ f) := by
  unfold slotBack
  rw [otwist_ocast]
  exact heq_ocast _ _ _

/-- A moved map that is the slot twist of a left-linear map is carried back to it. -/
theorem slotBack_eq_of_heq {U V : List (Fin p)}
    {f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))}
    {f₀ : R.OMap (W.wword (U.map ty)) (W.wword (V.map ty))} (hf₀ : R.LeftLinear f₀) (h : HEq f (otwist laws g f₀)) :
    slotBack hS hg ty f = f₀ := by
  apply eq_of_heq
  refine (heq_slotBack hS hg ty f).trans ?_
  refine (heq_otwist_of laws g⁻¹ (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V) h).trans ?_
  exact heq_of_eq (otwist_inv_otwist laws g hf₀)

/-- Moving back along a slot commutes with composition. -/
theorem slotBack_ocomp {U V X : List (Fin p)}
    {f' : R.OMap (W.wword (V.map (W.slot g ∘ ty))) (W.wword (X.map (W.slot g ∘ ty)))} (hf' : R.LeftLinear f')
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    slotBack hS hg ty (ocomp laws f' f) = ocomp laws (slotBack hS hg ty f') (slotBack hS hg ty f) := by
  unfold slotBack
  rw [ocast_ocomp laws (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V) (wword_map_slot hS hg ty X),
    otwist_ocomp laws g⁻¹ (leftLinear_ocast _ _ hf')]

/-- Moving back along a slot commutes with the adjoint. -/
theorem slotBack_oadj {U V : List (Fin p)}
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    slotBack hS hg ty (oadj laws f) = oadj laws (slotBack hS hg ty f) := by
  unfold slotBack
  rw [ocast_oadj laws (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V), otwist_oadj]

/-- Moving back along a slot commutes with tensor products. -/
theorem slotBack_otensor {U V U' V' : List (Fin p)}
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty))))
    (f' : R.OMap (W.wword (U'.map (W.slot g ∘ ty))) (W.wword (V'.map (W.slot g ∘ ty)))) :
    slotBack hS hg ty (ocast R (W.wword_map_append_ty (W.slot g ∘ ty) U U').symm
        (W.wword_map_append_ty (W.slot g ∘ ty) V V').symm (otensor laws f f')) =
      ocast R (W.wword_map_append_ty ty U U').symm (W.wword_map_append_ty ty V V').symm
        (otensor laws (slotBack hS hg ty f) (slotBack hS hg ty f')) := by
  apply eq_of_heq
  refine (heq_slotBack hS hg ty _).trans ?_
  refine (heq_otwist_of laws g⁻¹ (W.wword_map_append_ty _ U U') (W.wword_map_append_ty _ V V')
    (heq_ocast _ _ _)).trans ?_
  rw [otwist_otensor]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  exact heq_otensor (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V) (wword_map_slot hS hg ty U')
    (wword_map_slot hS hg ty V') (heq_slotBack hS hg ty f).symm (heq_slotBack hS hg ty f').symm

/-- **The cut by the moved element is carried back to the cut by the element.** -/
theorem slotBack_ocut {e e' : R.Reg → L.K} (he' : R.IsCentral e') (hee : e' = R.slotAction g *ᵥ e)
    {U V : List (Fin p)} (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    slotBack hS hg ty (ocut R e' f) = ocut R e (slotBack hS hg ty f) := by
  unfold slotBack
  rw [ocast_ocut_comm, otwist_ocut laws g⁻¹ he', hee, PhaseMember.slotAction_cancel_inv laws g e]

/-- Moving back the word projection of the moved types gives the word projection of the types. -/
theorem slotBack_projWord (hW : W.Laws) (U : List (Fin p)) :
    slotBack hS hg ty (W.projWord (U.map (W.slot g ∘ ty))) = W.projWord (U.map ty) :=
  slotBack_eq_of_heq hS hg ty (obimod_projWord hW _).1 (heq_projWord_map_slot hS hg ty U)

/-- Moving back the product at a moved type gives the product at the type. -/
theorem slotBack_mul (hW : W.Laws) (a : Fin p) :
    slotBack hS hg ty (ocast R (W.wword_map_pair (W.slot g ∘ ty) a a).symm
        (W.wword_map_single (W.slot g ∘ ty) a).symm (W.mul ((W.slot g ∘ ty) a))) =
      ocast R (W.wword_map_pair ty a a).symm (W.wword_map_single ty a).symm (W.mul (ty a)) :=
  slotBack_eq_of_heq hS hg ty (leftLinear_ocast _ _ (hW.obimod_mul _).1)
    ((heq_ocast _ _ _).trans ((heq_mul_slot hS hg (ty a)).trans (heq_otwist_ocast _ _ _)))

/-- Moving back the unit at a moved type gives the unit at the type. -/
theorem slotBack_unit (hW : W.Laws) (a : Fin p) :
    slotBack hS hg ty (U := []) (V := [a])
        (ocast R rfl (W.wword_map_single (W.slot g ∘ ty) a).symm (W.unit ((W.slot g ∘ ty) a))) =
      ocast R rfl (W.wword_map_single ty a).symm (W.unit (ty a)) :=
  slotBack_eq_of_heq hS hg ty (U := []) (V := [a]) (leftLinear_ocast _ _ (hW.obimod_unit _).1)
    ((heq_ocast _ _ _).trans ((heq_unit_slot hS hg (ty a)).trans (heq_otwist_ocast _ _ _)))

/-- Moving back the crossing at moved types gives the crossing at the types. -/
theorem slotBack_cross (hW : W.Laws) (a c : Fin p) :
    slotBack hS hg ty (ocast R (W.wword_map_pair (W.slot g ∘ ty) a c).symm (W.wword_map_pair (W.slot g ∘ ty) c a).symm
        (W.cross ((W.slot g ∘ ty) a) ((W.slot g ∘ ty) c))) =
      ocast R (W.wword_map_pair ty a c).symm (W.wword_map_pair ty c a).symm (W.cross (ty a) (ty c)) :=
  slotBack_eq_of_heq hS hg ty (leftLinear_ocast _ _ (hW.obimod_cross _ _).1)
    ((heq_ocast _ _ _).trans ((heq_cross_slot hS hg (ty a) (ty c)).trans (heq_otwist_ocast _ _ _)))

/-- **Carrying back is injective on the left-linear maps.** -/
theorem slotBack_injective {U V : List (Fin p)}
    {f f' : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))} (hf : R.LeftLinear f)
    (hf' : R.LeftLinear f') (h : slotBack hS hg ty f = slotBack hS hg ty f') : f = f' := by
  have h1 := congrArg (otwist laws g) h
  unfold slotBack at h1
  rw [otwist_otwist_inv laws g (leftLinear_ocast _ _ hf), otwist_otwist_inv laws g (leftLinear_ocast _ _ hf')] at h1
  exact eq_of_heq ((heq_ocast _ _ f).symm.trans ((heq_of_eq h1).trans (heq_ocast _ _ f')))

/-- **The complex reading of a moved left-linear map is recovered from that of the map carried back.** -/
theorem cplx_of_slotBack {U V : List (Fin p)}
    {f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))} (hf : R.LeftLinear f) :
    ocastC (wword_map_slot hS hg ty U).symm (wword_map_slot hS hg ty V).symm
      (otwistC laws g _ _ (cplx (slotBack hS hg ty f))) = cplx f := by
  unfold slotBack
  rw [← cplx_otwist, otwist_otwist_inv laws g (leftLinear_ocast _ _ hf), ← cplx_ocast, ocast_ocast]
  rfl

/-! ### Neutral maps carried back -/

/-- **The neutral maps between the words of the moved types are carried back to neutral maps.** -/
theorem neutralMap_slotBack (hW : W.Laws) {U V : List (Fin p)}
    {f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))} (hf : W.NeutralMap f) :
    W.NeutralMap (slotBack hS hg ty f) := by
  obtain ⟨hb, hc, hx⟩ := hf
  have hU := wword_map_slot hS hg ty U
  have hV := wword_map_slot hS hg ty V
  have hw := hS.word_slot g hg
  refine ⟨obimod_otwist laws g⁻¹ (obimod_ocast _ _ hb), ?_, fun t => ?_⟩
  · rw [← slotBack_projWord hS hg ty hW U, ← slotBack_projWord hS hg ty hW V,
      ← slotBack_ocomp hS hg ty hb.1, ← slotBack_ocomp hS hg ty (obimod_projWord hW _).1, hc]
  · have hL : HEq (otwist laws g⁻¹ (ocomp laws (W.crossT (W.slot g t) (V.map (W.slot g ∘ ty)))
        (otensor laws (W.proj (W.slot g t)) f)))
        (ocomp laws (W.crossT t (V.map ty)) (otensor laws (W.proj t) (slotBack hS hg ty f))) := by
      rw [otwist_ocomp laws g⁻¹ (obimod_crossT hW _ _).1, otwist_otensor]
      refine heq_ocomp (by simp only [hw, hU]) (by simp only [hw, hV]) (by simp only [hw, hV])
        ((heq_otwist_of laws g⁻¹ (by simp only [hw, hV]) (by simp only [hw, hV])
          (heq_crossT_map_slot hS hg ty t V)).trans (heq_of_eq (otwist_inv_otwist laws g (obimod_crossT hW _ _).1)))
        (heq_otensor (hw t) (hw t) hU hV ((heq_otwist_of laws g⁻¹ (hw t) (hw t) (heq_proj_slot hS hg t)).trans
          (heq_of_eq (otwist_inv_otwist laws g (hW.obimod_proj t).1))) (heq_slotBack hS hg ty f).symm)
    have hR : HEq (otwist laws g⁻¹ (ocomp laws (otensor laws f (W.proj (W.slot g t)))
        (W.crossT (W.slot g t) (U.map (W.slot g ∘ ty)))))
        (ocomp laws (otensor laws (slotBack hS hg ty f) (W.proj t)) (W.crossT t (U.map ty))) := by
      rw [otwist_ocomp laws g⁻¹ (leftLinear_otensor laws _ _), otwist_otensor]
      refine heq_ocomp (by simp only [hw, hU]) (by simp only [hw, hU]) (by simp only [hw, hV])
        (heq_otensor hU hV (hw t) (hw t) (heq_slotBack hS hg ty f).symm
          ((heq_otwist_of laws g⁻¹ (hw t) (hw t) (heq_proj_slot hS hg t)).trans
            (heq_of_eq (otwist_inv_otwist laws g (hW.obimod_proj t).1))))
        ((heq_otwist_of laws g⁻¹ (by simp only [hw, hU]) (by simp only [hw, hU])
          (heq_crossT_map_slot hS hg ty t U)).trans (heq_of_eq (otwist_inv_otwist laws g (obimod_crossT hW _ _).1)))
    exact eq_of_heq (hL.symm.trans ((heq_of_eq (congrArg (otwist laws g⁻¹) (hx (W.slot g t)))).trans hR))

/-- **The neutral maps at the moved atom are carried back to the neutral maps at the atom.** -/
theorem neutralAt_slotBack (hW : W.Laws) {e e' : W.Atom} (he' : e'.1 = R.slotAction g *ᵥ e.1) {U V : List (Fin p)}
    {f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))} (hf : W.NeutralAt e' f) :
    W.NeutralAt e (slotBack hS hg ty f) :=
  ⟨neutralMap_slotBack hS hg ty hW hf.1, by rw [← slotBack_ocut hS hg ty e'.2.1.1 he', hf.2]⟩

/-! ### The moved readings -/

variable {sp : Fin p → ℕ} {par : Fin p → ℕ → ZMod 2}

/-- **The reading moved by a slot move** (Section 15): at the moved atom `e'`, of the moved types, the reading at the
atom precomposed with the inverse slot twist; the twists are those of the reading. -/
def AtomReading.slotMove {e : W.Atom} (ρ : W.AtomReading ty sp par e) (e' : W.Atom) :
    W.AtomReading (W.slot g ∘ ty) sp par e' where
  twist := ρ.twist
  omega U V := (ρ.omega U V).comp ((otwistC laws g⁻¹ _ _).comp
    (ocastC (wword_map_slot hS hg ty U) (wword_map_slot hS hg ty V)))

/-- **The moved reading of a map is the reading of the map carried back.** -/
theorem AtomReading.slotMove_omega {e : W.Atom} (ρ : W.AtomReading ty sp par e) (e' : W.Atom) (U V : List (Fin p))
    (f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))) :
    (ρ.slotMove hS hg ty e').omega U V (cplx f) = ρ.omega U V (cplx (slotBack hS hg ty f)) := by
  show ρ.omega U V (otwistC laws g⁻¹ _ _ (ocastC _ _ (cplx f))) = _
  rw [← cplx_ocast, ← cplx_otwist]
  rfl

/-- **The moved reading is lawful** (Section 15): at `e'` with `e' = α_g e`, when the
reading is lawful at `e` and the moves keep the dimensions of the types. -/
theorem AtomReading.Laws.slotMove (hW : W.Laws) {e : W.Atom} {ρ : W.AtomReading ty sp par e} (hρ : ρ.Laws)
    {e' : W.Atom} (he' : e'.1 = R.slotAction g *ᵥ e.1) (hdim : ∀ a, W.dim (W.slot g (ty a)) = W.dim (ty a)) :
    (ρ.slotMove hS hg ty e').Laws := by
  have hN : ∀ {U V : List (Fin p)} {f : R.OMap (W.wword (U.map (W.slot g ∘ ty))) (W.wword (V.map (W.slot g ∘ ty)))},
      W.NeutralAt e' f → W.NeutralAt e (slotBack hS hg ty f) := fun hf => neutralAt_slotBack hS hg ty hW he' hf
  have hcut := fun {U V : List (Fin p)} => slotBack_ocut (U := U) (V := V) hS hg ty e'.2.1.1 he'
  refine
    { spin_eq := ?_
      twist_sq := fun a => ?_
      twist_le := hρ.twist_le
      parity_eq := hρ.parity_eq
      omega_comp := fun {U V X} f f' hf hf' => ?_
      omega_id := fun U => ?_
      omega_tensor := fun {U V U' V'} f f' hf hf' => ?_
      omega_adj := fun {U V} f hf => ?_
      omega_mul := fun a => ?_
      omega_unit := fun a => ?_
      omega_cross := fun a c => ?_
      omega_even := fun {U V} f hf => ?_
      omega_faithful := fun {U V} s z hs h0 => ?_ }
  · rw [hρ.spin_eq]
    funext a
    exact (hdim a).symm
  · have h := loop_slot_cut hW hS hg (ty a) e.2.1.1 _ (hρ.twist_sq a)
    rw [he']
    exact h
  · rw [AtomReading.slotMove_omega, AtomReading.slotMove_omega, AtomReading.slotMove_omega,
      slotBack_ocomp hS hg ty hf'.1.1.1]
    exact hρ.omega_comp _ _ (hN hf) (hN hf')
  · rw [AtomReading.slotMove_omega, hcut, slotBack_projWord hS hg ty hW]
    exact hρ.omega_id U
  · rw [AtomReading.slotMove_omega, AtomReading.slotMove_omega, AtomReading.slotMove_omega, slotBack_otensor]
    exact hρ.omega_tensor _ _ (hN hf) (hN hf')
  · rw [AtomReading.slotMove_omega, AtomReading.slotMove_omega, slotBack_oadj]
    exact hρ.omega_adj _ (hN hf)
  · rw [AtomReading.slotMove_omega, hcut, slotBack_mul hS hg ty hW]
    exact hρ.omega_mul a
  · rw [AtomReading.slotMove_omega, hcut, slotBack_unit hS hg ty hW]
    exact hρ.omega_unit a
  · rw [AtomReading.slotMove_omega, hcut, slotBack_cross hS hg ty hW]
    exact hρ.omega_cross a c
  · rw [AtomReading.slotMove_omega]
    exact hρ.omega_even _ (hN hf)
  · classical
    have hl : ∀ f ∈ s, R.LeftLinear f := fun f hf => (hs f hf).1.1.1
    have hback : ∀ f ∈ s, ocast R (wword_map_slot hS hg ty U).symm (wword_map_slot hS hg ty V).symm
        (otwist laws g (slotBack hS hg ty f)) = f := fun f hf => by
      unfold slotBack
      rw [otwist_otwist_inv laws g (leftLinear_ocast _ _ (hl f hf)), ocast_ocast]
      rfl
    have hinj : Set.InjOn (slotBack hS hg ty) (s : Set _) := fun f hf f' hf' h =>
      slotBack_injective hS hg ty (hl f hf) (hl f' hf') h
    have h1 : ∑ f ∈ s, z f • ρ.omega U V (cplx (slotBack hS hg ty f)) = 0 := by
      simpa only [AtomReading.slotMove_omega] using h0
    have h2 := hρ.omega_faithful (s.image (slotBack hS hg ty))
      (fun f₀ => z (ocast R (wword_map_slot hS hg ty U).symm (wword_map_slot hS hg ty V).symm
        (otwist laws g f₀)))
      (fun f₀ hf₀ => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf₀
        exact hN (hs f hf))
      (by
        refine (Finset.sum_image hinj).trans ((Finset.sum_congr rfl fun f hf => ?_).trans h1)
        simp only [hback f hf])
    rw [Finset.sum_image hinj] at h2
    have h3 := congrArg ((ocastC (wword_map_slot hS hg ty U).symm (wword_map_slot hS hg ty V).symm).comp
      (otwistC laws g _ _)) h2
    rw [map_sum, map_zero] at h3
    refine (Finset.sum_congr rfl fun f hf => ?_).trans h3
    simp only [map_smul, LinearMap.comp_apply, cplx_of_slotBack hS hg ty (hl f hf), hback f hf]

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
