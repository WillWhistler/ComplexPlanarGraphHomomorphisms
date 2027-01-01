module

public import SymPlGH.Evaluation.Odd.Record.Wire.WireCut
public import SymPlGH.Evaluation.Odd.Record.PlacedCycle

@[expose] public section

attribute [local simp] Function.swap

/-!
# Structural maps uncut, and routings behind a word

Lemma 15.24 (for three occurrences of one letter in a word the structural state is inserted there,
reordered in the neutral product, with I on the other factors, and it passes the earlier
letters as the unit), Lemmas 15.16 and 15.17.

* `IsStructural.uncut`: a structural map is the cut by `e` of a neutral uncut map (the generators are the cuts of
  the compressed structure maps; the cut moves to the left end through composites, tensor products and adjoints).
* `ConjBy.idTensorWord`: a routing tensored with the identity of a word in front acts by the routing shifted past
  the word.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)
open scoped Kronecker

namespace VerificationData
open VerShared (RouteValid gradedRoute gradedRoute_congr opCoords)

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **A structural map is the cut of a neutral uncut map** (Lemma 15.16: the structure maps are neutral; Lemma 15.17:
the component `e` is a central idempotent passing the ranges of the letter algebras). -/
theorem IsStructural.uncut {U W : List (Fin V.pieces)} {f : V.NMor U W} (hf : V.IsStructural f) :
    ∃ f₀ ∈ V.neutral U W, f.1 = ocut R V.comp f₀ := by
  induction hf with
  | id U => exact ⟨projWord laws V.proj U, V.neutral_id U, rfl⟩
  | symm a c => exact ⟨compress laws V.proj (RecordDatum.symm laws V.pass a c), V.neutral_symm a c, rfl⟩
  | unit a => exact ⟨compress laws V.proj (letterUnit laws a), V.neutral_unit a, rfl⟩
  | mul a => exact ⟨compress laws V.proj (letterMul laws a), V.neutral_mul a, rfl⟩
  | @comp U W X g f _ _ ihg ihf =>
    obtain ⟨g₀, hg₀, hgv⟩ := ihg
    obtain ⟨f₀, hf₀, hfv⟩ := ihf
    refine ⟨ocomp laws g₀ f₀, V.neutral_comp f₀ g₀ hf₀ hg₀, ?_⟩
    have hgb := V.obimod_neutral hg₀
    change ocomp laws g.1 f.1 = _
    rw [hgv, hfv, ← ocut_ocomp, ocomp_ocut_right laws V.comp_central _ _ hgb.1 hgb.2.1, ocut_ocut laws,
      V.comp_idem]
  | @tensor U W U' W' f g _ _ ihf ihg =>
    obtain ⟨f₀, hf₀, hfv⟩ := ihf
    obtain ⟨g₀, hg₀, hgv⟩ := ihg
    refine ⟨_, V.neutral_tensor f₀ g₀ hf₀ hg₀, ?_⟩
    change ocast R _ _ (otensor laws f.1 g.1) = _
    rw [hfv, hgv, otensor_ocut_left laws V.comp_central,
      V.otensor_ocut_compressed f₀ g₀ (V.neutral_proj f₀ hf₀) (V.obimod_neutral hf₀), ocut_ocut laws, V.comp_idem,
      ocut_ocast]
  | @adj U W f _ ih =>
    obtain ⟨f₀, hf₀, hfv⟩ := ih
    refine ⟨oadj laws f₀, V.neutral_adj f₀ hf₀, ?_⟩
    change oadj laws f.1 = _
    rw [hfv, oadj_ocut laws V.comp_central f₀ (V.obimod_neutral hf₀).2.1,
      (V.avail_central _ V.comp_avail).2.2]

/-- The identity of the empty word tensored with a map reads as the map. -/
theorem NMor.ω_id_nil_tensor {W U : List (Fin V.pieces)} (φ : V.NMor W U) :
    ((NMor.id V []).tensor φ).ω = φ.ω := by
  rw [NMor.ω_tensor, NMor.ω_id [] (VerComp.liveWord_nil _)]
  ext z x
  simp [siteKron, Overlap.siteAppendEquiv]

/-- The identity of `u A` tensored with a map reads as the identity of `u` tensored with that of `A` and the
map. -/
theorem NMor.ω_id_cons_tensor (u : Fin V.pieces) (A : List (Fin V.pieces)) {W U : List (Fin V.pieces)}
    (φ : V.NMor W U) :
    ((NMor.id V (u :: A)).tensor φ).ω = ((NMor.id V [u]).tensor ((NMor.id V A).tensor φ)).ω := by
  by_cases h : V.LiveWord (u :: A)
  swap
  · have h1 : ¬ V.LiveWord ((u :: A) ++ U) := fun h' => h (VerComp.LiveWord.left h')
    have h2 : ¬ V.LiveWord ([u] ++ (A ++ U)) := fun h' => h fun q hq => h' q (by
      simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hq ⊢
      tauto)
    rw [((NMor.id V (u :: A)).tensor φ).ω_eq_zero_of_not_liveWord_tgt h1,
      ((NMor.id V [u]).tensor ((NMor.id V A).tensor φ)).ω_eq_zero_of_not_liveWord_tgt h2]
  have hu : V.Live u := h u (by simp)
  have hA : V.LiveWord A := fun q hq => h q (by simp [hq])
  rw [NMor.ω_tensor, NMor.ω_tensor, NMor.ω_tensor, NMor.ω_id (u :: A) h, NMor.ω_id [u] (liveWord_single hu),
    NMor.ω_id A hA]
  ext ⟨z₁, zr⟩ ⟨x₁, xr⟩
  rw [siteKron_cons_apply]
  simp only [siteKron, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Overlap.siteAppendEquiv,
    Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map, id, Equiv.prodAssoc_symm_apply,
    Equiv.punitProd_symm_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- **A routing behind the identity of a word** acts by the routing shifted past the word. -/
theorem ConjBy.idTensorWord : ∀ (A : List (Fin V.pieces)) {W U : List (Fin V.pieces)} {φ : V.NMor W U}
    {f : ℕ → ℕ}, RouteValid W U f → ConjBy φ f →
      RouteValid (A ++ W) (A ++ U) (appendFun A.length (fun p => p) f) ∧
        ConjBy ((NMor.id V A).tensor φ) (appendFun A.length (fun p => p) f)
  | [], W, U, φ, f, hv, hc => by
    have hfun : ∀ p, appendFun ([] : List (Fin V.pieces)).length (fun p => p) f p = f p := fun p => by
      simp [appendFun]
    refine ⟨hv.congr fun p _ => (hfun p).symm, fun hW X => ?_⟩
    have h := hc hW X
    rw [NMor.ω_id_nil_tensor, gradedRoute_congr ([] ++ W) ([] ++ U) (fun p _ => hfun p)]
    exact h
  | u :: A, W, U, φ, f, hv, hc => by
    obtain ⟨hv', hc'⟩ := ConjBy.idTensorWord A hv hc
    have hfun : ∀ p, shiftFun (appendFun A.length (fun p => p) f) p =
        appendFun (u :: A).length (fun p => p) f p := fun p => by
      rcases p with _ | p
      · simp [shiftFun, appendFun]
      · simp only [shiftFun, appendFun, List.length_cons, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
        split_ifs <;> omega
    refine ⟨(hv'.shift u).congr fun p _ => hfun p, fun hW X => ?_⟩
    have h := (hc'.idTensor u).congr (fun p _ => hfun p) hW X
    rw [NMor.ω_id_cons_tensor]
    exact h

/-- **A cut factor behind an actual state is uncut** (Lemma 15.17: `e` passes the ranges of the letter algebras
and the state is cut): for `z = e z₀` with `z₀` neutral, `(1_A ⊗ z) y = (1_{H_A} ⊗ z₀) y`. -/
theorem comp_idTensor_uncut (A W B : List (Fin V.pieces)) (y : V.NMor [] (A ++ W)) (z : V.NMor W B)
    {z₀ : R.OMap (R.jflat V.base W) (R.jflat V.base B)} (hz₀ : z₀ ∈ V.neutral W B) (hz : z.1 = ocut R V.comp z₀) :
    (((NMor.id V A).tensor z).comp y).1 = ocomp laws (V.idTensor A z₀) y.1 := by
  obtain ⟨yv, hyv⟩ := y
  have hzb := V.obimod_neutral hz₀
  have hP := V.obimod_projWord0 A
  have hPc : compress laws V.proj (projWord laws V.proj A) = projWord laws V.proj A := by
    unfold compress
    rw [V.projWord_idem', V.projWord_idem']
  have hX : R.OBimod laws (ocast R (jflat_append V.base A W).symm (jflat_append V.base A B).symm
      (otensor laws (projWord laws V.proj A) z₀)) := obimod_ocast _ _ (obimod_otensor hP hzb)
  -- the cut moves to the left end and is absorbed by `y`
  have e1 : (((NMor.id V A).tensor z).comp ⟨yv, hyv⟩).1 =
      ocomp laws (ocast R (jflat_append V.base A W).symm (jflat_append V.base A B).symm
        (otensor laws (projWord laws V.proj A) z₀)) yv := by
    change ocomp laws (ocast R _ _ (otensor laws (ocut R V.comp (projWord laws V.proj A)) z.1)) yv = _
    rw [hz, otensor_ocut_left laws V.comp_central, V.otensor_ocut_compressed _ z₀ hPc hP, ocut_ocut laws,
      V.comp_idem, ← ocut_ocast, ← ocut_ocomp, ← ocomp_ocut_right laws V.comp_central _ _ hX.1 hX.2.1,
      V.actual_cut [] _ yv hyv]
  rw [e1]
  -- `P_A ⊗ z₀ = (1 ⊗ z₀)(P_A ⊗ 1)` and `P_A ⊗ 1` fixes `y`
  have e2 : otensor laws (projWord laws V.proj A) z₀ =
      ocomp laws (otensor laws (oid laws (R.jflat V.base A)) z₀)
        (otensor laws (projWord laws V.proj A) (oid laws (R.jflat V.base W))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hP hzb, ocomp_oid_left laws _ hP.1, ocomp_oid_right]
  have hy : ocomp laws (ocast R (jflat_append V.base A W).symm (jflat_append V.base A W).symm
      (otensor laws (projWord laws V.proj A) (oid laws (R.jflat V.base W)))) yv = yv := by
    have h1 : compress laws V.proj yv = yv := V.actual_proj [] _ yv hyv
    unfold compress at h1
    change ocomp laws (projWord laws V.proj (A ++ W)) (ocomp laws yv (oid laws (R.jflat V.base []))) = yv at h1
    rw [ocomp_oid_right, projWord_append laws V.proj V.obimod_proj A W] at h1
    conv_lhs => rw [← h1, ocomp_assoc, ← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _),
      V.projWord_idem', ocomp_oid_left laws _ (V.obimod_projWord0 W).1]
    exact h1
  rw [e2, ocast_ocomp (hv := (jflat_append V.base A W).symm), ← ocomp_assoc, hy]

/-- The identity of a word tensored with a composite is the composite of the tensor products. -/
theorem NMor.id_tensor_comp (A : List (Fin V.pieces)) {W X B : List (Fin V.pieces)} (φ : V.NMor X B)
    (c : V.NMor W X) :
    (NMor.id V A).tensor (φ.comp c) = ((NMor.id V A).tensor φ).comp ((NMor.id V A).tensor c) := by
  apply Subtype.ext
  change ocast R _ _ (otensor laws (V.idCut A) (ocomp laws φ.1 c.1)) =
    ocomp laws (ocast R _ _ (otensor laws (V.idCut A) φ.1)) (ocast R _ _ (otensor laws (V.idCut A) c.1))
  rw [← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ (V.obimod_idCut A) (V.obimod_actual φ.2), V.idCut_idem]

/-- The value of a state transported along an equality of words. -/
theorem NMor.castSrc_val {W W' X : List (Fin V.pieces)} (h : W = W') (f : V.NMor W' X) :
    HEq (NMor.castSrc V h f).1 f.1 := by
  subst h
  rfl

/-- **The fibre image of a state transported along an equality of words** (`ω` reads the same coordinates). -/
theorem ω_of_heq {U U' : List (Fin V.pieces)} (h : U = U') (f : V.NMor [] U) (g : V.NMor [] U')
    (hfg : HEq f.1 g.1) (X : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) (hX : f.ω = opCoords U X) :
    g.ω = opCoords U' (X.submatrix (Equiv.cast (congrArg (WordIdx V.spin) h.symm))
      (Equiv.cast (congrArg (WordIdx V.spin) h.symm))) := by
  subst h
  have : f = g := Subtype.ext (eq_of_heq hfg)
  subst this
  simpa using hX

/-- A graded routing transported along an equality of words. -/
theorem gradedRoute_cast {U U' : List (Fin V.pieces)} (h : U = U') (f : ℕ → ℕ) :
    (gradedRoute U U f).submatrix (Equiv.cast (congrArg (WordIdx V.spin) h.symm))
      (Equiv.cast (congrArg (WordIdx V.spin) h.symm)) = gradedRoute U' U' f := by
  subst h
  rfl

/-- **The units placed behind a state through the identity of its word**: `(1_A ⊗ (1_W ⊗ η)) y = y ⊗ η`. -/
theorem heq_idTensor_unit_comp (A W C : List (Fin V.pieces)) (y : V.NMor [] (A ++ W)) (η : V.NMor [] C) :
    HEq (((NMor.id V A).tensor (NMor.castSrc V (List.append_nil W).symm ((NMor.id V W).tensor η))).comp y).1
      (y.tensor η).1 := by
  obtain ⟨yv, hyv⟩ := y
  obtain ⟨ηv, hηv⟩ := η
  have hy := V.obimod_actual hyv
  have hη := V.obimod_actual hηv
  have kη : HEq ((NMor.id V W).tensor ⟨ηv, hηv⟩).1 (otensor laws (V.idCut W) ηv) :=
    heq_ocast (jflat_append V.base W []).symm (jflat_append V.base W C).symm _
  have k1 : HEq (ocast R (jflat_append V.base A W).symm (jflat_append V.base A (W ++ C)).symm
        (otensor laws (V.idCut A) (NMor.castSrc V (List.append_nil W).symm ((NMor.id V W).tensor ⟨ηv, hηv⟩)).1))
      (otensor laws (V.idCut (A ++ W)) ηv) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl ?a0 ?a4 ?a1 HEq.rfl ((NMor.castSrc_val _ _).trans kη)).trans ?km
    case km =>
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      refine heq_otensor ?a2 ?a3 rfl rfl (V.heq_idCut_append A W).symm HEq.rfl
      all_goals simp [jflat_append, jflat_nil]
    all_goals simp [jflat_append, jflat_nil]
  have k2 : HEq yv (otensor laws yv (oid laws (R.jflat V.base []))) :=
    (heq_ocast _ _ _).symm.trans (heq_of_eq (otensor_oid_nil laws yv hy.1)).symm
  have k3 : HEq (NMor.tensor (V := V) ⟨yv, hyv⟩ ⟨ηv, hηv⟩).1 (otensor laws yv ηv) :=
    heq_ocast (jflat_append V.base [] []).symm (jflat_append V.base (A ++ W) C).symm _
  refine HEq.trans ?_ k3.symm
  refine (heq_ocomp ?b2 ?b0 ?b1 k1 k2).trans ?bm
  case bm =>
    have hid : ocomp laws (V.idCut (A ++ W)) yv = yv := V.idCut_state yv hyv
    rw [otensor_ocomp_obimod laws _ _ _ _ hy hη, hid, ocomp_oid_right]
  all_goals simp [jflat_append, jflat_nil]

end VerificationData

end SymPlGH.Evaluation.Odd.Record
