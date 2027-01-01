module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeCross

/-!
# The neutral maps are closed under tensor products

Lemma 15.16 (the neutral maps are closed under tensor products; the symmetry by cabling).

The range projection of a joined word of whole types is the tensor product of the projections of the parts
(`heq_projWord_append`), and the crossing of a type with a joined word is the cable of its crossings with the parts
(`heq_crossT_append`). So a tensor product of neutral maps is neutral (`neutralMap_otensor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open Matrix

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The range projection of a joined word is the tensor product of the projections of the parts.** -/
theorem heq_projWord_append (hW : W.Laws) : ∀ U V : List W.T,
    HEq (W.projWord (U ++ V)) (otensor laws (W.projWord U) (W.projWord V))
  | [], V => by
    show HEq (W.projWord V) (otensor laws (oid laws []) (W.projWord V))
    rw [oid_nil_otensor laws _ (leftLinear_projWord hW V)]
  | t :: U, V => by
    refine (W.heq_projWord_cons t (U ++ V)).trans ?_
    refine HEq.trans (heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U V) HEq.rfl
      (heq_projWord_append hW U V)) ?_
    refine (heq_otensor_assoc (W.proj t) (W.projWord U) (W.projWord V)).symm.trans ?_
    exact heq_otensor (W.wword_cons t U).symm (W.wword_cons t U).symm rfl rfl (W.heq_projWord_cons t U).symm HEq.rfl

/-- Tensoring with an identity on the left is compatible with composition. -/
theorem otensor_oid_ocomp {u v w : List (Fin R.letters)} (x : List (Fin R.letters)) (g : R.OMap v w) (f : R.OMap u v)
    (hg : R.OBimod laws g) :
    otensor laws (oid laws x) (ocomp laws g f) = ocomp laws (otensor laws (oid laws x) g) (otensor laws (oid laws x)
        f) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hg, ocomp_oid_right]

/-- Tensoring with an identity on the right is compatible with composition. -/
theorem otensor_ocomp_oid {u v w : List (Fin R.letters)} (x : List (Fin R.letters)) (g : R.OMap v w) (f : R.OMap u v)
    (hf : R.OBimod laws f) :
    otensor laws (ocomp laws g f) (oid laws x) = ocomp laws (otensor laws g (oid laws x)) (otensor laws f (oid laws
        x)) := by
  rw [otensor_ocomp_obimod laws _ _ _ _ hf (obimod_oid laws _), ocomp_oid_right]

/-- The identity of a concatenation is heterogeneously the tensor of the identities. -/
theorem heq_oid_append (w w' : List (Fin R.letters)) :
    HEq (oid laws (w ++ w')) (otensor laws (oid laws w) (oid laws w')) := by
  rw [otensor_oid_oid]

/-- **The crossing of a type with a joined word is the cable of its crossings with the parts.** -/
theorem heq_crossT_append (hW : W.Laws) (t : W.T) : ∀ U V : List W.T,
    HEq (W.crossT t (U ++ V)) (ocomp laws (otensor laws (oid laws (W.wword U)) (W.crossT t V))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.crossT t U) (oid laws (W.wword
          V)))))
  | [], V => by
    have e : HEq (ocomp laws (otensor laws (oid laws (W.wword [])) (W.crossT t V))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.crossT t []) (oid laws
            (W.wword V)))))
        (ocomp laws (W.crossT t V) (otensor laws (W.proj t) (oid laws (W.wword V)))) := by
      refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
      · show HEq (otensor laws (oid laws []) (W.crossT t V)) (W.crossT t V)
        rw [oid_nil_otensor laws _ (leftLinear_crossT hW t V)]
      · exact (heq_ocast _ _ _).trans (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_crossT_nil t)
          HEq.rfl)
    rw [crossT_proj_left hW] at e
    exact e.symm
  | t' :: U, V => by
    have ih := heq_crossT_append hW t U V
    set XV := W.crossT t V
    set XU := W.crossT t U
    set CUV := ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws XU (oid laws (W.wword V)))
        with hCUV
    set H2 : R.OMap (W.word t ++ (W.word t' ++ (W.wword U ++ W.wword V)))
        (W.word t' ++ (W.word t ++ (W.wword U ++ W.wword V))) :=
      ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.cross t t') (oid laws (W.wword U ++ W.wword V))) with hH2
    have hH2a : HEq (W.crossHead t t' (U ++ V)) H2 := by
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U V) HEq.rfl (heq_oid (W.wword_append U V))
    have hH2b : HEq (otensor laws (W.crossHead t t' U) (oid laws (W.wword V))) H2 := by
      refine HEq.trans (heq_otensor (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm rfl rfl
        (heq_ocast _ _ _) HEq.rfl) ?_
      refine (heq_otensor_assoc (W.cross t t') (oid laws (W.wword U)) (oid laws (W.wword V))).trans ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _).symm
    -- the left side
    have hL : HEq (W.crossT t (t' :: U ++ V))
        (ocomp laws (otensor laws (oid laws (W.word t')) (ocomp laws (otensor laws (oid laws (W.wword U)) XV) CUV))
            H2) := by
      rw [List.cons_append, crossT_cons]
      refine (heq_ocast _ _ _).trans ?_
      exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
        (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ih) hH2a
    have hK : HEq (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.crossT t (t' :: U)) (oid laws (W.wword V))))
        (ocomp laws (otensor laws (oid laws (W.word t')) CUV) H2) := by
      have e1 : HEq (otensor laws (W.crossT t (t' :: U)) (oid laws (W.wword V)))
          (otensor laws (ocomp laws (otensor laws (oid laws (W.word t')) XU) (W.crossHead t t' U))
            (oid laws (W.wword V))) :=
        heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_crossT_cons t t' U) HEq.rfl
      refine (heq_ocast _ _ _).trans (e1.trans ?_)
      rw [otensor_ocomp_oid _ _ _ (obimod_crossHead hW t t' U)]
      exact heq_ocomp (by simp) (by simp) (by simp)
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          HEq.rfl (heq_ocast _ _ _).symm)) hH2b
    have hA : HEq (otensor laws (oid laws (W.wword (t' :: U))) XV)
        (otensor laws (oid laws (W.word t')) (otensor laws (oid laws (W.wword U)) XV)) :=
      (heq_otensor (W.wword_cons t' U) (W.wword_cons t' U) rfl rfl
        ((heq_oid (W.wword_cons t' U)).trans (heq_oid_append _ _)) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    refine hL.trans ?_
    rw [otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) (obimod_crossT hW t V)), ← ocomp_assoc]
    exact (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) hA hK).symm

/-- **The neutral maps are closed under tensor products.** -/
theorem neutralMap_otensor (hW : W.Laws) {U U' V V' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    {g : R.OMap (W.wword V) (W.wword V')} (hf : W.NeutralMap f) (hg : W.NeutralMap g) :
    W.NeutralMap (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g)) := by
  refine ⟨obimod_ocast _ _ (obimod_otensor hf.1 hg.1), ?_, fun t => ?_⟩
  · apply eq_of_heq
    refine HEq.trans (heq_ocomp (W.wword_append U V) (W.wword_append U' V') (W.wword_append U' V')
      (heq_projWord_append hW U' V') (heq_ocomp (W.wword_append U V) (W.wword_append U V) (W.wword_append U' V')
        (heq_ocast _ _ _) (heq_projWord_append hW U V))) ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord hW U) hg.1,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_ocomp hf.1 (obimod_projWord hW U)) (obimod_projWord hW V'), hf.2.1,
      hg.2.1]
  · have hB : ocomp laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (W.crossT t U') (oid laws (W.wword V'))))
          (otensor laws (W.proj t) (otensor laws f g)) =
        ocomp laws (otensor laws f (otensor laws (W.proj t) g))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.crossT t U) (oid laws (W.wword V)))) := by
      apply eq_of_heq
      have e1 : HEq (ocomp laws (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.crossT t U') (oid laws (W.wword V'))))
            (otensor laws (W.proj t) (otensor laws f g)))
          (ocomp laws (otensor laws (W.crossT t U') (oid laws (W.wword V')))
            (otensor laws (otensor laws (W.proj t) f) g)) :=
        heq_ocomp (List.append_assoc (W.word t) (W.wword U) (W.wword V)).symm
          (List.append_assoc (W.word t) (W.wword U') (W.wword V')).symm
          (List.append_assoc (W.wword U') (W.word t) (W.wword V')).symm (heq_ocast _ _ _)
          (heq_otensor_assoc (W.proj t) f g).symm
      have hsplit : otensor laws (ocomp laws (otensor laws f (W.proj t)) (W.crossT t U)) g =
          ocomp laws (otensor laws (otensor laws f (W.proj t)) g) (otensor laws (W.crossT t U) (oid laws (W.wword
              V))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_crossT hW t U) hg.1, ocomp_oid_right]
      refine e1.trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (hW.obimod_proj t) hf.1) (obimod_oid laws _), hf.2.2 t,
        ocomp_oid_left laws _ hg.1.1, hsplit]
      exact heq_ocomp (List.append_assoc (W.word t) (W.wword U) (W.wword V))
        (List.append_assoc (W.wword U) (W.word t) (W.wword V))
        (List.append_assoc (W.wword U') (W.word t) (W.wword V'))
        (heq_otensor_assoc f (W.proj t) g)
        (heq_ocast (List.append_assoc (W.word t) (W.wword U) (W.wword V))
          (List.append_assoc (W.wword U) (W.word t) (W.wword V)) (otensor laws (W.crossT t U) (oid laws (W.wword
              V)))).symm
    have hA : ocomp laws (otensor laws (oid laws (W.wword U')) (W.crossT t V'))
          (otensor laws f (otensor laws (W.proj t) g)) =
        ocomp laws (otensor laws f (otensor laws g (W.proj t))) (otensor laws (oid laws (W.wword U)) (W.crossT t V))
            := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hf.1 (obimod_crossT hW t V'), ocomp_oid_left laws _ hf.1.1, hg.2.2 t,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hg.1 (hW.obimod_proj t)),
        ocomp_oid_right]
    have hu : W.word t ++ W.wword (U ++ V) = W.word t ++ (W.wword U ++ W.wword V) := by rw [W.wword_append]
    have hv : W.word t ++ W.wword (U' ++ V') = W.word t ++ (W.wword U' ++ W.wword V') := by rw [W.wword_append]
    have hw : W.wword (U' ++ V') ++ W.word t = W.wword U' ++ (W.wword V' ++ W.word t) := by
      rw [W.wword_append, List.append_assoc]
    have hw' : W.wword (U ++ V) ++ W.word t = W.wword U ++ (W.wword V ++ W.word t) := by
      rw [W.wword_append, List.append_assoc]
    have hL : HEq (ocomp laws (W.crossT t (U' ++ V'))
          (otensor laws (W.proj t) (ocast R (W.wword_append U V).symm (W.wword_append U' V').symm (otensor laws f g))))
        (ocomp laws (ocomp laws (otensor laws (oid laws (W.wword U')) (W.crossT t V'))
          (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
            (otensor laws (W.crossT t U') (oid laws (W.wword V')))))
          (otensor laws (W.proj t) (otensor laws f g))) :=
      heq_ocomp hu hv hw (heq_crossT_append hW t U' V')
        (heq_otensor rfl rfl (W.wword_append U V) (W.wword_append U' V') HEq.rfl (heq_ocast _ _ _))
    apply eq_of_heq
    refine hL.trans ?_
    rw [← ocomp_assoc, hB, ocomp_assoc, hA, ← ocomp_assoc]
    refine heq_ocomp hu.symm hw'.symm hw.symm ?_ (heq_crossT_append hW t U V).symm
    exact (heq_otensor_assoc f g (W.proj t)).symm.trans (heq_otensor (W.wword_append U V).symm
      (W.wword_append U' V').symm rfl rfl (heq_ocast _ _ _).symm HEq.rfl)

/-! ### The passage through a joined physical word -/

/-- **The passage of a type through the first letter of a physical word**, on the whole word. -/
def passHead (t : W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    R.OMap ((W.word t ++ [c]) ++ w) ([c] ++ (W.word t ++ w)) :=
  ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pass t c) (oid laws w))

/-- The physical passage past `c :: w` in terms of the head passage. -/
theorem passPhys_cons (t : W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    W.passPhys t (c :: w) = ocast R (by simp) (by simp)
      (ocomp laws (otensor laws (oid laws [c]) (W.passPhys t w)) (W.passHead t c w)) := rfl

/-- The head passage is heterogeneously the passage past `c` beside the identity. -/
theorem heq_passHead (t : W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    HEq (W.passHead t c w) (otensor laws (W.pass t c) (oid laws w)) := heq_ocast _ _ _

/-- The head passage is a bimodule map. -/
theorem obimod_passHead (hW : W.Laws) (t : W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    R.OBimod laws (W.passHead t c w) :=
  obimod_ocast _ _ (obimod_otensor (hW.obimod_pass t c) (obimod_oid laws _))

/-- **The passage through a joined physical word is the cable of the passages through the parts.** -/
theorem heq_passPhys_append (hW : W.Laws) (t : W.T) : ∀ w w' : List (Fin R.letters),
    HEq (W.passPhys t (w ++ w')) (ocomp laws (otensor laws (oid laws w) (W.passPhys t w'))
      (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.passPhys t w) (oid laws w'))))
  | [], w' => by
    have e : HEq (ocomp laws (otensor laws (oid laws []) (W.passPhys t w'))
        (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _) (otensor laws (W.passPhys t []) (oid laws w'))))
        (ocomp laws (W.passPhys t w') (otensor laws (W.proj t) (oid laws w'))) := by
      refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
      · rw [oid_nil_otensor laws _ (obimod_passPhys hW t w').1]
      · exact (heq_ocast _ _ _).trans (heq_otensor (by simp) (by simp) rfl rfl (W.heq_passPhys_nil t) HEq.rfl)
    rw [passPhys_proj hW] at e
    exact e.symm
  | c :: w, w' => by
    have ih := heq_passPhys_append hW t w w'
    set CW := ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
      (otensor laws (W.passPhys t w) (oid laws w')) with hCW
    set H2 : R.OMap ((W.word t ++ [c]) ++ (w ++ w')) ([c] ++ (W.word t ++ (w ++ w'))) := W.passHead t c (w ++ w')
      with hH2
    have hH2b : HEq (otensor laws (W.passHead t c w) (oid laws w')) H2 := by
      refine HEq.trans (heq_otensor rfl (List.append_assoc _ _ _).symm rfl rfl (W.heq_passHead t c w) HEq.rfl) ?_
      refine (heq_otensor_assoc (W.pass t c) (oid laws w) (oid laws w')).trans ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_oid_append _ _).symm
    have hL : HEq (W.passPhys t (c :: w ++ w'))
        (ocomp laws (otensor laws (oid laws [c]) (ocomp laws (otensor laws (oid laws w) (W.passPhys t w')) CW)) H2)
            := by
      rw [List.cons_append, passPhys_cons]
      refine (heq_ocast _ _ _).trans ?_
      exact heq_ocomp rfl (by simp) (by simp) (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ih) HEq.rfl
    have hK : HEq (ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        (otensor laws (W.passPhys t (c :: w)) (oid laws w')))
        (ocomp laws (otensor laws (oid laws [c]) CW) H2) := by
      have e1 : HEq (otensor laws (W.passPhys t (c :: w)) (oid laws w'))
          (otensor laws (ocomp laws (otensor laws (oid laws [c]) (W.passPhys t w)) (W.passHead t c w)) (oid laws w')) :=
        heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl
      refine (heq_ocast _ _ _).trans (e1.trans ?_)
      rw [otensor_ocomp_oid _ _ _ (obimod_passHead hW t c w)]
      exact heq_ocomp (by simp) (by simp) (by simp)
        ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          HEq.rfl (heq_ocast _ _ _).symm)) hH2b
    have hA : HEq (otensor laws (oid laws (c :: w)) (W.passPhys t w'))
        (otensor laws (oid laws [c]) (otensor laws (oid laws w) (W.passPhys t w'))) :=
      heq_otensor_cons_oid (W.passPhys t w') c w
    refine hL.trans ?_
    rw [otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) (obimod_passPhys hW t w')), ← ocomp_assoc]
    exact (heq_ocomp (by simp) (by simp) (by simp) hA hK).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
