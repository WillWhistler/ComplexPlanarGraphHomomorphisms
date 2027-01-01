module

public import SymPlGH.Evaluation.Odd.Record.PhaseWireFused
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.PathMul

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cut law of the opened action at the whole lifts

Lemma 15.17 (the transport of the supports through the pieces), Lemma 15.24.

* The nested cap of a physical word turns the readers of a word of pieces into their mates
  (`RecordDatum.capWord_mateWord`, from the letter by the snake), and it slides along the passage of a word of whole
  types (`WholeLifts.passPhysWord_capWord`, from the letter by `passWord_cap`).
* `WholeLifts.wcapK`: the cap of a path with the wires passing it. It splits along a joined word of wires
  (`WholeLifts.wcapK_wappend`) and along a joined path (`WholeLifts.wcapK_append`).
* The action on a joined path is the action on the second part after the action on the first, with the charted word of
  the second part among the wires of the first (`WholeLifts.wE_split`).
* The readers of the path before its cap are absorbed by the chart (`WholeLifts.capChart_reader`), so wires passing the
  readers of the path as a map `g` carry `g` out of the action (`WholeLifts.wcap_transport`,
  `WholeLifts.wactW_transport`).
* `WholeLifts.wactW_append`: for a map `g` of the wires leaving the first part and a map `y` passing the readers of the
  first part as `g`, the opened action on the joined path of the map placed after the first part is the action on the
  first part followed by the action of `g` on the second part.
* `WholeLifts.phaseWire_cutLaws`: the cut law in the family of the atoms; `WholeLifts.phaseWire_cutLaws_cut` at the
  readers cut by the corner.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace RecordDatum

/-- **The cap of a letter turns a map on the letter into its mate on the dual letter**: `cap (1 ⊗ Θ) = cap (Θ^∨ ⊗ 1)`,
by the snake. -/
theorem ocap_otensor_mateLetter (snake : R.Snake) {b : Fin R.letters} {Θ : R.OMap [b] [b]} (hΘ : R.OBimod laws Θ) :
    ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b]) Θ) =
      ocomp laws (ocap laws b) (otensor laws (mateLetter laws b Θ) (oid laws [b])) := by
  have hcap := obimod_ocap laws b
  have hcup := obimod_ocup laws b
  have h1Θ : R.OBimod laws (otensor laws (oid laws [R.dual b]) Θ) := obimod_otensor (obimod_oid laws _) hΘ
  have hC : R.OBimod laws (ocast R (v' := [R.dual b] ++ ([b] ++ [R.dual b])) rfl (by simp)
      (otensor laws (oid laws [R.dual b]) (ocup laws b))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hcup)
  have hBm : R.OBimod laws (otensor laws (oid laws [R.dual b]) (otensor laws Θ (oid laws [R.dual b]))) :=
    obimod_otensor (obimod_oid laws _) (obimod_otensor hΘ (obimod_oid laws _))
  -- the mate beside the letter, in three layers
  have h1 : HEq (otensor laws (mateLetter laws b Θ) (oid laws [b]))
      (ocomp laws (otensor laws (ocast R (u' := [R.dual b] ++ ([b] ++ [R.dual b])) (by simp) rfl
          (otensor laws (ocap laws b) (oid laws [R.dual b]))) (oid laws [b]))
        (ocomp laws (otensor laws (otensor laws (oid laws [R.dual b]) (otensor laws Θ (oid laws [R.dual b])))
            (oid laws [b]))
          (otensor laws (ocast R (v' := [R.dual b] ++ ([b] ++ [R.dual b])) rfl (by simp)
            (otensor laws (oid laws [R.dual b]) (ocup laws b))) (oid laws [b])))) := by
    rw [← tensor_post _ _ hC.2.2, ← tensor_post _ _ (obimod_ocomp hBm hC).2.2]
    unfold mateLetter
    exact heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl
  -- the cap after the cap of the mate: both are `cap ⊗ cap`
  have h2 : HEq (ocomp laws (ocap laws b) (otensor laws (ocast R (u' := [R.dual b] ++ ([b] ++ [R.dual b])) (by simp)
        rfl (otensor laws (ocap laws b) (oid laws [R.dual b]))) (oid laws [b])))
      (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b, b]) (ocap laws b))) := by
    have hT : HEq (ocomp laws (ocap laws b) (otensor laws (ocap laws b) (oid laws [R.dual b, b])))
        (otensor laws (ocap laws b) (ocap laws b)) :=
      (heq_ocomp rfl rfl rfl (heq_of_eq (oid_nil_otensor laws (ocap laws b) hcap.1)).symm HEq.rfl).trans
        (heq_of_eq (ocomp_oid_otensor_otensor_oid _ _ hcap hcap))
    have hT2 : HEq (ocomp laws (ocap laws b) (otensor laws (oid laws [R.dual b, b]) (ocap laws b)))
        (otensor laws (ocap laws b) (ocap laws b)) :=
      (heq_ocomp rfl rfl rfl ((heq_of_eq (otensor_oid_nil laws (ocap laws b) hcap.1)).trans
        (heq_ocast _ _ _)).symm HEq.rfl).trans (heq_of_eq (ocomp_otensor_oid_oid_otensor _ _ hcap))
    refine HEq.trans ?_ (hT.trans hT2.symm)
    refine heq_ocomp (by simp) (by simp) rfl HEq.rfl ?_
    refine (heq_otensor (by simp) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
  -- the map on the letter passes the second cap
  have h3 : HEq (ocomp laws
        (otensor laws (u := [R.dual b, b]) (v := [R.dual b, b]) (u' := [R.dual b, b]) (v' := [])
          (oid laws [R.dual b, b]) (ocap laws b))
        (otensor laws (u := [R.dual b] ++ ([b] ++ [R.dual b])) (v := [R.dual b] ++ ([b] ++ [R.dual b])) (u' := [b])
          (v' := [b]) (otensor laws (oid laws [R.dual b]) (otensor laws Θ (oid laws [R.dual b]))) (oid laws [b])))
      (ocomp laws (otensor laws (otensor laws (oid laws [R.dual b]) Θ) (oid laws []))
        (otensor laws (oid laws [R.dual b, b]) (ocap laws b))) := by
    have e1 := ocomp_oid_otensor_otensor_oid (otensor laws (oid laws [R.dual b]) Θ) (ocap laws b) h1Θ hcap
    have e2 := ocomp_otensor_oid_oid_otensor (otensor laws (oid laws [R.dual b]) Θ) (ocap laws b) hcap
    refine HEq.trans ?_ ((heq_of_eq e1).trans (heq_of_eq e2).symm)
    refine heq_ocomp (by simp) (by simp) (by simp) HEq.rfl ?_
    refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor_assoc _ _ _).symm HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
  -- the snake on the letter
  have h4 : HEq (ocomp laws
        (otensor laws (u := [R.dual b, b]) (v := [R.dual b, b]) (u' := [R.dual b, b]) (v' := [])
          (oid laws [R.dual b, b]) (ocap laws b))
        (otensor laws (u := [R.dual b] ++ []) (v := [R.dual b] ++ ([b] ++ [R.dual b])) (u' := [b]) (v' := [b])
          (ocast R (v' := [R.dual b] ++ ([b] ++ [R.dual b])) rfl (by simp)
          (otensor laws (oid laws [R.dual b]) (ocup laws b))) (oid laws [b])))
      (oid laws [R.dual b, b]) := by
    have hbc : R.OBimod laws (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b])
        (ocap laws b)) := obimod_otensor (obimod_oid laws _) hcap
    have e := WholeLifts.otensor_oid_ocomp [R.dual b]
      (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b))
      (otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (ocup laws b) (oid laws [b])) hbc
    have hs : HEq (otensor laws (oid laws [R.dual b]) (ocomp laws (v := [b, R.dual b, b])
        (otensor laws (u := [b]) (v := [b]) (u' := [R.dual b, b]) (v' := []) (oid laws [b]) (ocap laws b))
        (otensor laws (u := []) (v := [b, R.dual b]) (u' := [b]) (v' := [b]) (ocup laws b) (oid laws [b]))))
        (oid laws [R.dual b, b]) :=
      (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (snake_opened laws snake b))).trans
        (heq_of_eq (otensor_oid_oid laws [R.dual b] [b]))
    refine HEq.trans ?_ ((heq_of_eq e).symm.trans hs)
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine HEq.trans ?_ (heq_otensor_assoc _ _ _)
      exact heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws [R.dual b] [b])).symm HEq.rfl
    · refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      exact heq_otensor_assoc _ _ _
  -- the chain
  have hΘ0 : HEq (otensor laws (otensor laws (oid laws [R.dual b]) Θ) (oid laws []))
      (otensor laws (oid laws [R.dual b]) Θ) :=
    (heq_of_eq (otensor_oid_nil laws _ h1Θ.1)).trans (heq_ocast _ _ _)
  symm
  apply eq_of_heq
  refine (heq_ocomp (by simp) rfl rfl HEq.rfl h1).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).trans ?_
  refine (heq_ocomp rfl rfl rfl (heq_ocomp (by simp) rfl rfl h2 HEq.rfl) HEq.rfl).trans ?_
  refine (heq_ocomp rfl rfl rfl (heq_of_eq (ocomp_assoc laws _ _ _)).symm HEq.rfl).trans ?_
  refine (heq_ocomp rfl rfl rfl (heq_ocomp (by simp) (by simp) rfl HEq.rfl h3) HEq.rfl).trans ?_
  refine (heq_ocomp rfl rfl rfl (heq_of_eq (ocomp_assoc laws _ _ _)) HEq.rfl).trans ?_
  refine (heq_of_eq (ocomp_assoc laws _ _ _)).symm.trans ?_
  refine (heq_ocomp (by simp) (by simp) rfl HEq.rfl h4).trans ?_
  refine (heq_of_eq (ocomp_oid_right laws _)).trans ?_
  exact heq_ocomp (by simp) (by simp) rfl HEq.rfl hΘ0

variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- **The nested cap of a word turns the readers of the word into their mates**: `cap_T (1 ⊗ Θ_U) = cap_T (Θ_U^∨ ⊗ 1)`,
the mates of the readers on the reversed dual word. -/
theorem capWord_mateWord (snake : R.Snake) {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a)) :
    ∀ U : List (Fin p), ocomp laws (capWord laws (U.map base))
        (otensor laws (oid laws (R.revDual (U.map base))) (readerWord laws rd U)) =
      ocomp laws (capWord laws (U.map base)) (otensor laws (mateWord laws rd U) (oid laws (U.map base)))
  | [] => rfl
  | a :: U => by
    have ih := capWord_mateWord snake hrb U
    have hra := hrb a
    have hm := obimod_mateLetter (laws := laws) hra
    have hmU := obimod_mateWord laws hrb U
    have hΘU := obimod_readerWord_of laws hrb U
    have hcap := obimod_ocap laws (base a)
    have hcapT : R.OBimod laws (otensor laws (ocap laws (base a)) (oid laws (U.map base))) :=
      obimod_otensor hcap (obimod_oid laws _)
    have h1r : R.OBimod laws (otensor laws (oid laws [R.dual (base a)]) (rd a)) :=
      obimod_otensor (obimod_oid laws _) hra
    have hKb : R.OBimod laws (ocomp laws (ocap laws (base a))
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base a]))) :=
      obimod_ocomp hcap (obimod_otensor hm (obimod_oid laws _))
    have hKbT : R.OBimod laws (otensor laws (ocomp laws (ocap laws (base a))
        (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base a]))) (oid laws (U.map base))) :=
      obimod_otensor hKb (obimod_oid laws _)
    have h0Θ : R.OBimod laws (otensor laws (oid laws []) (readerWord laws rd U)) :=
      obimod_otensor (obimod_oid laws _) hΘU
    have hlet := ocap_otensor_mateLetter snake hra
    -- the left side: the readers pass the cap of the letter as its mate, then the readers of `U` meet the cap of `U`
    have hL : HEq (ocomp laws (capWord laws ((a :: U).map base))
        (otensor laws (oid laws (R.revDual ((a :: U).map base))) (readerWord laws rd (a :: U))))
        (ocomp laws (capWord laws (U.map base)) (otensor laws (mateWord laws rd U)
          (otensor laws (ocomp laws (ocap laws (base a)) (otensor laws (mateLetter laws (base a) (rd a))
            (oid laws [base a]))) (oid laws (U.map base))))) := by
      show HEq (ocomp laws (ocomp laws (capWord laws (U.map base)) (ocast R (by simp [revDual_cons]) rfl
          (otensor laws (oid laws (R.revDual (U.map base))) (otensor laws (ocap laws (base a))
            (oid laws (U.map base))))))
        (otensor laws (oid laws (R.revDual (base a :: U.map base))) (otensor laws (rd a) (readerWord laws rd U)))) _
      have hY : HEq (otensor laws (oid laws (R.revDual (base a :: U.map base)))
          (otensor laws (rd a) (readerWord laws rd U)))
          (otensor laws (oid laws (R.revDual (U.map base))) (otensor laws
            (otensor laws (oid laws [R.dual (base a)]) (rd a)) (readerWord laws rd U))) := by
        refine (heq_otensor (revDual_cons _ _) (revDual_cons _ _) rfl rfl
          ((heq_oid (revDual_cons _ _)).trans (heq_of_eq (otensor_oid_oid laws _ _)).symm) HEq.rfl).trans ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_otensor_assoc _ _ _).symm
      have eI : ocomp laws (otensor laws (oid laws (R.revDual (U.map base)))
            (otensor laws (ocap laws (base a)) (oid laws (U.map base))))
          (otensor laws (oid laws (R.revDual (U.map base))) (otensor laws
            (otensor laws (oid laws [R.dual (base a)]) (rd a)) (readerWord laws rd U))) =
          otensor laws (oid laws (R.revDual (U.map base))) (otensor laws (ocomp laws (ocap laws (base a))
            (otensor laws (oid laws [R.dual (base a)]) (rd a))) (readerWord laws rd U)) := by
        rw [← WholeLifts.otensor_oid_ocomp _ _ _ hcapT, otensor_ocomp_obimod laws _ _ _ _ h1r (obimod_oid laws _),
          ocomp_oid_left laws _ hΘU.1]
      have eS : otensor laws (ocomp laws (ocap laws (base a)) (otensor laws (mateLetter laws (base a) (rd a))
            (oid laws [base a]))) (readerWord laws rd U) =
          ocomp laws (otensor laws (oid laws []) (readerWord laws rd U))
            (otensor laws (ocomp laws (ocap laws (base a)) (otensor laws (mateLetter laws (base a) (rd a))
              (oid laws [base a]))) (oid laws (U.map base))) :=
        (ocomp_oid_otensor_otensor_oid _ _ hKb hΘU).symm
      refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
      refine (heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl ((heq_ocomp (by simp [revDual_cons])
        (by simp [revDual_cons]) rfl (heq_ocast _ _ _) hY).trans (heq_of_eq eI))).trans ?_
      rw [hlet, eS, WholeLifts.otensor_oid_ocomp _ _ _ h0Θ, ocomp_assoc laws]
      have hΘ : HEq (ocomp laws (capWord laws (U.map base)) (otensor laws (oid laws (R.revDual (U.map base)))
          (otensor laws (oid laws []) (readerWord laws rd U))))
          (ocomp laws (capWord laws (U.map base)) (otensor laws (mateWord laws rd U) (oid laws (U.map base)))) :=
        (heq_ocomp rfl rfl rfl HEq.rfl (heq_otensor rfl rfl rfl rfl HEq.rfl
          (heq_of_eq (oid_nil_otensor laws _ hΘU.1)))).trans (heq_of_eq ih)
      refine (heq_ocomp rfl (by simp) rfl hΘ HEq.rfl).trans ?_
      refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
      exact heq_ocomp rfl rfl rfl HEq.rfl (heq_of_eq (ocomp_otensor_oid_oid_otensor _ _ hKbT))
    -- the right side: the mate of the letter meets the cap of the letter beside the mates of `U`
    have hR : HEq (ocomp laws (capWord laws ((a :: U).map base))
        (otensor laws (mateWord laws rd (a :: U)) (oid laws ((a :: U).map base))))
        (ocomp laws (capWord laws (U.map base)) (otensor laws (mateWord laws rd U)
          (otensor laws (ocomp laws (ocap laws (base a)) (otensor laws (mateLetter laws (base a) (rd a))
            (oid laws [base a]))) (oid laws (U.map base))))) := by
      show HEq (ocomp laws (ocomp laws (capWord laws (U.map base)) (ocast R (by simp [revDual_cons]) rfl
          (otensor laws (oid laws (R.revDual (U.map base))) (otensor laws (ocap laws (base a))
            (oid laws (U.map base))))))
        (otensor laws (ocast R (revDual_cons (base a) (U.map base)).symm (revDual_cons (base a) (U.map base)).symm
          (otensor laws (mateWord laws rd U) (mateLetter laws (base a) (rd a)))) (oid laws (base a :: U.map base)))) _
      have hM : R.OLin laws (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base a])) :=
        (obimod_otensor hm (obimod_oid laws _)).2.2
      have hX : HEq (otensor laws (ocast R (revDual_cons (base a) (U.map base)).symm
          (revDual_cons (base a) (U.map base)).symm (otensor laws (mateWord laws rd U)
            (mateLetter laws (base a) (rd a)))) (oid laws (base a :: U.map base)))
          (otensor laws (mateWord laws rd U) (otensor laws (otensor laws (mateLetter laws (base a) (rd a))
            (oid laws [base a])) (oid laws (U.map base)))) := by
        refine (heq_otensor (revDual_cons _ _) (revDual_cons _ _) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        refine heq_otensor rfl rfl rfl rfl HEq.rfl ?_
        refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
        exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws [base a] (U.map base))).symm
      have eI : ocomp laws (otensor laws (oid laws (R.revDual (U.map base)))
            (otensor laws (ocap laws (base a)) (oid laws (U.map base))))
          (otensor laws (mateWord laws rd U) (otensor laws (otensor laws (mateLetter laws (base a) (rd a))
            (oid laws [base a])) (oid laws (U.map base)))) =
          otensor laws (mateWord laws rd U) (otensor laws (ocomp laws (ocap laws (base a))
            (otensor laws (mateLetter laws (base a) (rd a)) (oid laws [base a]))) (oid laws (U.map base))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hmU hcapT, ocomp_oid_left laws _ hmU.1, ← tensor_post _ _ hM]
      refine (heq_of_eq (ocomp_assoc laws _ _ _).symm).trans ?_
      exact heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl ((heq_ocomp (by simp [revDual_cons])
        (by simp [revDual_cons]) rfl (heq_ocast _ _ _) hX).trans (heq_of_eq eI))
    exact eq_of_heq (hL.trans hR.symm)

end RecordDatum

namespace RecordDatum.WholeLifts

variable {W : R.WholeLifts laws}

/-! ### The passage of a concatenated word of whole types -/

section Wires

variable (hW : W.Laws)
include hW

/-- The inverse passage through a concatenated physical word: back through the second part, then through the first. -/
theorem heq_oadj_passPhysWord_append (U : List W.T) (w w' : List (Fin R.letters)) :
    HEq (oadj laws (W.passPhysWord U (w ++ w')))
      (ocomp laws (ocast R (List.append_assoc w (W.wword U) w') rfl
          (otensor laws (oadj laws (W.passPhysWord U w)) (oid laws w')))
        (otensor laws (oid laws w) (oadj laws (W.passPhysWord U w')))) := by
  refine (heq_oadj (by simp) (by simp) (heq_passPhysWord_append hW U w w')).trans ?_
  rw [oadj_ocomp, ← ocast_oadj, oadj_otensor laws _ _ (obimod_passPhysWord hW U w).2.2 (leftComm_oid laws w'),
    oadj_oid, oadj_otensor laws _ _ (olin_oid w) (obimod_passPhysWord hW U w').2.1, oadj_oid]

/-- The physical passage of a word of types respects heterogeneous equality along an equality of
words. -/
theorem heq_passPhysWord_of_eq (U : List W.T) {w w' : List (Fin R.letters)} (h : w = w') :
    HEq (W.passPhysWord U w) (W.passPhysWord U w') := by
  subst h; rfl

omit hW in
/-- The caps of equal words are heterogeneously equal. -/
theorem heq_capWord_of_eq {w w' : List (Fin R.letters)} (h : w = w') : HEq (capWord laws w) (capWord laws w') := by
  subst h; rfl

/-- **The letter step of the cap passage on the right**: the passage of a word of whole types through `c T`, followed
by the cap of `c`, is the cap of `c` after the passage through `c`, followed by the passage through `T`. -/
theorem heq_passCap_letter_right (U : List W.T) (c : Fin R.letters) (T : List (Fin R.letters)) :
    HEq (ocomp laws (otensor laws (otensor laws (ocap laws c) (oid laws T)) (oid laws (W.wword U)))
    (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl (by simp)
      (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))))
    (ocomp laws (W.passPhysWord U T) (ocast R (v' := W.wword U ++ T) rfl (by simp)
      (otensor laws (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp) (by simp)
          (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))))
        (oid laws T)))) := by
  have hpc := obimod_passWord hW c U
  have hpT := obimod_passPhysWord hW U T
  have hcap := obimod_ocap laws c
  have hKG : [R.dual c] ++ (([c] ++ W.wword U) ++ T) = [R.dual c, c] ++ (W.wword U ++ T) := by simp
  -- the cap of `c` beside the passage of `T`
  have hCP : HEq (ocomp laws (otensor laws (otensor laws (ocap laws c) (oid laws T)) (oid laws (W.wword U)))
      (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl (by simp)
        (otensor laws (oid laws [R.dual c]) (otensor laws (oid laws [c]) (W.passPhysWord U T)))))
      (otensor laws (ocap laws c) (W.passPhysWord U T)) := by
    have e : otensor laws (ocap laws c) (W.passPhysWord U T) = ocomp laws
        (otensor laws (ocap laws c) (oid laws (T ++ W.wword U)))
        (otensor laws (oid laws [R.dual c, c]) (W.passPhysWord U T)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hpT.1]
    rw [e]
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor rfl rfl rfl rfl (heq_of_eq (otensor_oid_oid laws _ _)) HEq.rfl
  have hpT' : R.OBimod laws (otensor laws (oid laws [c]) (W.passPhysWord U T)) :=
    obimod_otensor (obimod_oid laws _) hpT
  have hL : HEq (ocomp laws (otensor laws (otensor laws (ocap laws c) (oid laws T)) (oid laws (W.wword U)))
      (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl (by simp)
        (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))))
      (ocomp laws (otensor laws (ocap laws c) (W.passPhysWord U T))
        (ocast R rfl hKG (otensor laws (oid laws [R.dual c]) (otensor laws (W.passWord c U) (oid laws T))))) := by
    have e1 : HEq (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))
        (ocomp laws (otensor laws (oid laws [R.dual c]) (otensor laws (oid laws [c]) (W.passPhysWord U T)))
          (otensor laws (oid laws [R.dual c]) (ocast R (u' := W.wword U ++ (c :: T))
            (v' := [c] ++ (W.wword U ++ T)) (by simp) (by simp) (otensor laws (W.passWord c U) (oid laws T))))) := by
      refine (heq_otensor rfl rfl rfl rfl HEq.rfl (W.heq_passPhysWord_cons U c T)).trans ?_
      rw [otensor_oid_ocomp _ _ _ hpT']
    refine (heq_ocomp rfl (by simp) rfl HEq.rfl ((heq_ocast _ _ _).trans e1)).trans ?_
    rw [ocomp_assoc laws]
    refine heq_ocomp (by simp) (by simp) rfl ((heq_ocomp rfl rfl rfl HEq.rfl (heq_ocast _ _ _).symm).trans hCP) ?_
    refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
    exact (heq_ocast _ _ _).symm
  -- the right side: the letter cap after the passage of the letter, then the passage of `T`
  have hER : R.OLin laws (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U)
      (by simp) (by simp) (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c])
        (W.passWord c U))) :=
    (obimod_ocast (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp)
      (by simp) (obimod_otensor (u := [R.dual c]) (v := [R.dual c]) (obimod_oid laws [R.dual c]) hpc)).2.2
  have hR : HEq (ocomp laws (W.passPhysWord U T) (ocast R (v' := W.wword U ++ T) rfl (by simp)
      (otensor laws (ocomp laws (otensor laws (ocap laws c) (oid laws (W.wword U)))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp) (by simp)
          (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))))
        (oid laws T))))
      (ocomp laws (otensor laws (ocap laws c) (W.passPhysWord U T))
        (ocast R rfl hKG (otensor laws (oid laws [R.dual c]) (otensor laws (W.passWord c U) (oid laws T))))) := by
    have e1 := tensor_post (otensor laws (ocap laws c) (oid laws (W.wword U)))
      (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp) (by simp)
        (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))) hER T
    -- the cap of `c` beside the identities, then the passage of `T`
    have hG : HEq (ocomp laws (W.passPhysWord U T) (ocast R (v' := W.wword U ++ T) rfl (by simp)
        (otensor laws (otensor laws (ocap laws c) (oid laws (W.wword U))) (oid laws T))))
        (otensor laws (ocap laws c) (W.passPhysWord U T)) := by
      have e : otensor laws (ocap laws c) (W.passPhysWord U T) = ocomp laws
          (otensor laws (oid laws []) (W.passPhysWord U T))
          (otensor laws (ocap laws c) (oid laws (W.wword U ++ T))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hcap hpT, ocomp_oid_left laws _ hcap.1, ocomp_oid_right]
      rw [e]
      refine heq_ocomp (by simp) (by simp) (by simp) (heq_of_eq (oid_nil_otensor laws _ hpT.1)).symm ?_
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws _ _))
    have hH : HEq (otensor laws (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U)
        (by simp) (by simp) (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c])
          (W.passWord c U))) (oid laws T))
        (ocast R rfl hKG (otensor laws (oid laws [R.dual c]) (otensor laws (W.passWord c U) (oid laws T)))) := by
      refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact (heq_ocast _ _ _).symm
    rw [e1, ← ocomp_ocast_rfl_left, ocomp_assoc laws]
    exact heq_ocomp rfl (by simp) rfl hG hH
  exact hL.trans hR.symm

/-- The cap of a letter beside the cap of a word: the right side of the cap passage at `c T`, as the right side at `T`
after the letter step. -/
theorem heq_passCap_step_right (U : List W.T) (c : Fin R.letters) (T : List (Fin R.letters)) :
    HEq (ocomp laws (otensor laws (capWord laws (c :: T)) (oid laws (W.wword U)))
        (ocast R (u' := (R.revDual (c :: T) ++ W.wword U) ++ (c :: T))
          (v' := (R.revDual (c :: T) ++ (c :: T)) ++ W.wword U) (by simp) (by simp)
          (otensor laws (oid laws (R.revDual (c :: T))) (W.passPhysWord U (c :: T)))))
      (ocomp laws (ocomp laws (otensor laws (capWord laws T) (oid laws (W.wword U)))
          (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := (R.revDual T ++ T) ++ W.wword U) (by simp) (by simp)
            (otensor laws (oid laws (R.revDual T)) (W.passPhysWord U T))))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocomp laws (otensor laws (ocap laws c)
            (oid laws (W.wword U)))
            (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := [R.dual c, c] ++ W.wword U) (by simp) (by simp)
              (otensor laws (u := [R.dual c]) (v := [R.dual c]) (oid laws [R.dual c]) (W.passWord c U))))
            (oid laws T))))) := by
  have hpT := obimod_passPhysWord hW U T
  have hcap := obimod_ocap laws c
  have hcT := obimod_capWord laws T
  have hXo : R.OBimod laws (otensor laws (otensor laws (ocap laws c) (oid laws T)) (oid laws (W.wword U))) :=
    obimod_otensor (obimod_otensor hcap (obimod_oid laws T)) (obimod_oid laws _)
  -- the cap of `c T` beside the whole word: the cap of `c`, then the cap of `T`
  have hR1 : HEq (otensor laws (capWord laws (c :: T)) (oid laws (W.wword U)))
      (ocomp laws (otensor laws (capWord laws T) (oid laws (W.wword U)))
        (otensor laws (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws c) (oid laws T)))
          (oid laws (W.wword U)))) := by
    have hC1 := obimod_ocast (u' := R.revDual (c :: T) ++ (c :: T)) (v' := R.revDual T ++ T)
      (by simp [revDual_cons]) rfl (obimod_otensor (obimod_oid laws (R.revDual T))
        (obimod_otensor hcap (obimod_oid laws T)))
    show HEq (otensor laws (ocomp laws (capWord laws T) (ocast R (by simp [revDual_cons]) rfl
      (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws c) (oid laws T))))) (oid laws (W.wword U))) _
    rw [tensor_post _ _ hC1.2.2]
    exact heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl
      (heq_otensor (by simp [revDual_cons]) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl)
  -- the cap of `c` and the passage, beside the passive dual word of `T`
  have hM : HEq (ocomp laws (otensor laws (otensor laws (oid laws (R.revDual T))
        (otensor laws (ocap laws c) (oid laws T))) (oid laws (W.wword U)))
        (ocast R (v' := (R.revDual T ++ ([R.dual c, c] ++ T)) ++ W.wword U) rfl (by simp [revDual_cons])
          (otensor laws (oid laws (R.revDual (c :: T))) (W.passPhysWord U (c :: T)))))
      (otensor laws (oid laws (R.revDual T)) (ocomp laws (otensor laws (otensor laws (ocap laws c) (oid laws T))
        (oid laws (W.wword U))) (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl (by simp)
          (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))))) := by
    rw [otensor_oid_ocomp _ _ _ hXo]
    have h1 := heq_otensor_assoc (laws := laws) (oid laws (R.revDual T)) (otensor laws (ocap laws c) (oid laws T))
      (oid laws (W.wword U))
    have hP1 : HEq (otensor laws (oid laws (R.revDual T)) (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl
        (by simp) (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))))
        (otensor laws (oid laws (R.revDual T)) (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T)))) :=
      heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)
    have h2 : HEq (ocast R (v' := (R.revDual T ++ ([R.dual c, c] ++ T)) ++ W.wword U) rfl (by simp [revDual_cons])
        (otensor laws (oid laws (R.revDual (c :: T))) (W.passPhysWord U (c :: T))))
        (otensor laws (oid laws (R.revDual T)) (ocast R (v' := ([R.dual c, c] ++ T) ++ W.wword U) rfl
          (by simp) (otensor laws (oid laws [R.dual c]) (W.passPhysWord U (c :: T))))) := by
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ hP1.symm)
      refine (heq_otensor (by simp [revDual_cons]) (by simp [revDual_cons]) rfl rfl
        (heq_oid (u' := R.revDual T ++ [R.dual c]) (by simp [revDual_cons])) HEq.rfl).trans ?_
      rw [← otensor_oid_oid laws]
      exact heq_otensor_assoc _ _ _
    exact heq_ocomp (by simp [revDual_cons]) (by simp) (by simp) h1 h2
  refine (heq_ocomp (by simp [revDual_cons]) (by simp [revDual_cons]) rfl hR1 ((heq_ocast _ _ _).trans
    (heq_ocast (v' := (R.revDual T ++ ([R.dual c, c] ++ T)) ++ W.wword U) rfl (by simp [revDual_cons])
      _).symm)).trans ?_
  rw [← ocomp_assoc laws, ← ocomp_assoc laws]
  refine heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl ?_
  refine hM.trans ?_
  refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_passCap_letter_right hW U c T)).trans ?_
  rw [otensor_oid_ocomp _ _ _ hpT]
  refine heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _).symm ?_
  refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
  exact (heq_ocast _ _ _).symm

/-- **The letter step of the cap passage on the left**: the inverse passage of a word of whole types back through the
dual letter, followed by the cap of the letter beside `T`, is the cap of the letter after the inverse passage, beside
`T`. -/
theorem heq_passCap_letter_left (U : List W.T) (c : Fin R.letters) (T : List (Fin R.letters)) :
    HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (ocap laws c) (oid laws T)))
        (ocast R (v' := W.wword U ++ ([R.dual c, c] ++ T)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U [R.dual c])) (oid laws (c :: T)))))
      (otensor laws (ocomp laws (otensor laws (oid laws (W.wword U)) (ocap laws c))
        (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
          (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) (oid laws T)) := by
  have hq := obimod_passWord hW (R.dual c) U
  have hF : R.OLin laws (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl
      (by simp) (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c]))) :=
    (obimod_ocast (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
      (obimod_otensor (obimod_oadj laws hq) (obimod_oid laws [c]))).2.2
  rw [tensor_post _ _ hF T]
  refine heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm ?_
  refine (heq_ocast _ _ _).trans ?_
  refine HEq.trans ?_ (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).symm
  refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
  refine HEq.trans ?_ (heq_otensor rfl rfl rfl rfl HEq.rfl
    ((heq_of_eq (otensor_oid_oid laws [c] T)).trans (heq_oid (u' := c :: T) rfl))).symm
  exact heq_otensor rfl rfl rfl rfl (heq_oadj rfl rfl (heq_passPhysWord_single hW U (R.dual c))) HEq.rfl

/-- The inverse passage back through the dual word of `c T`, then the nested cap of `c T`: the left side of the cap
passage at `c T`, as the left side at `T` after the letter step. -/
theorem heq_passCap_step_left (U : List W.T) (c : Fin R.letters) (T : List (Fin R.letters)) :
    HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws (c :: T)))
        (ocast R (u' := (R.revDual (c :: T) ++ W.wword U) ++ (c :: T))
          (v' := W.wword U ++ (R.revDual (c :: T) ++ (c :: T))) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual (c :: T)))) (oid laws (c :: T)))))
      (ocomp laws (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws T))
          (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := W.wword U ++ (R.revDual T ++ T)) rfl (by simp)
            (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws T))))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocomp laws (otensor laws (oid laws (W.wword U))
            (ocap laws c)) (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl
              (by simp) (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) (oid laws T))))) := by
  have hqa := obimod_oadj laws (obimod_passPhysWord hW U (R.revDual T))
  have hq1a := obimod_oadj laws (obimod_passPhysWord hW U [R.dual c])
  have hcT := obimod_capWord laws T
  have hK : R.OBimod laws (otensor laws (ocap laws c) (oid laws T)) :=
    obimod_otensor (obimod_ocap laws c) (obimod_oid laws T)
  have hUK : R.OBimod laws (otensor laws (oid laws (W.wword U)) (otensor laws (ocap laws c) (oid laws T))) :=
    obimod_otensor (obimod_oid laws _) hK
  -- the nested cap of `c T` beside the word: the cap of `c`, then the cap of `T`
  have hL1 : HEq (otensor laws (oid laws (W.wword U)) (capWord laws (c :: T)))
      (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws T))
        (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (R.revDual T))
          (otensor laws (ocap laws c) (oid laws T))))) := by
    show HEq (otensor laws (oid laws (W.wword U)) (ocomp laws (capWord laws T) (ocast R (by simp [revDual_cons]) rfl
      (otensor laws (oid laws (R.revDual T)) (otensor laws (ocap laws c) (oid laws T)))))) _
    rw [otensor_oid_ocomp _ _ _ hcT]
    exact heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl
      (heq_otensor rfl rfl (by simp [revDual_cons]) rfl HEq.rfl (heq_ocast _ _ _))
  -- the inverse passage back through `T^v c^v`: back through `c^v`, then through `T^v`
  have hG2 : R.OLin laws (otensor laws (oid laws (R.revDual T)) (oadj laws (W.passPhysWord U [R.dual c]))) :=
    (obimod_otensor (obimod_oid laws _) hq1a).2.2
  have hB : HEq (otensor laws (oadj laws (W.passPhysWord U (R.revDual (c :: T)))) (oid laws (c :: T)))
      (ocomp laws (otensor laws (ocast R (List.append_assoc (R.revDual T) (W.wword U) [R.dual c]) rfl
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws [R.dual c]))) (oid laws (c :: T)))
        (otensor laws (otensor laws (oid laws (R.revDual T)) (oadj laws (W.passPhysWord U [R.dual c])))
          (oid laws (c :: T)))) := by
    rw [← tensor_post _ _ hG2]
    refine heq_otensor (by simp [revDual_cons]) (by simp [revDual_cons]) rfl rfl ?_ HEq.rfl
    exact (heq_oadj (by simp [revDual_cons]) (by simp [revDual_cons])
      (heq_passPhysWord_of_eq hW U (revDual_cons c T))).trans
        (heq_oadj_passPhysWord_append hW U (R.revDual T) [R.dual c])
  -- the left side: the cap of `c` meets the inverse passage through `T^v` beside it
  have hIL : HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (R.revDual T))
        (otensor laws (ocap laws c) (oid laws T))))
        (ocast R (v' := W.wword U ++ (R.revDual T ++ ([R.dual c, c] ++ T))) rfl (by simp)
          (otensor laws (ocast R (List.append_assoc (R.revDual T) (W.wword U) [R.dual c]) rfl
            (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws [R.dual c]))) (oid laws (c :: T)))))
      (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T))) := by
    have e : ocomp laws (otensor laws (oid laws (W.wword U ++ R.revDual T)) (otensor laws (ocap laws c) (oid laws T)))
        (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws ([R.dual c, c] ++ T))) =
        otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ hqa hK, ocomp_oid_left laws _ hqa.1, ocomp_oid_right]
    refine HEq.trans ?_ (heq_of_eq e)
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid laws]
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (by simp) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl
        ((heq_of_eq (otensor_oid_oid laws [R.dual c] (c :: T))).trans (heq_oid (u' := [R.dual c, c] ++ T) rfl))
  have hLc : HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (R.revDual T))
        (otensor laws (ocap laws c) (oid laws T))))
        (ocast R (v' := W.wword U ++ (R.revDual T ++ ([R.dual c, c] ++ T))) rfl (by simp [revDual_cons])
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual (c :: T)))) (oid laws (c :: T)))))
      (ocomp laws (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T)))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ ([R.dual c, c] ++ T)) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (oadj laws (W.passPhysWord U [R.dual c]))
            (oid laws (c :: T)))))) := by
    have hX : HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (R.revDual T))
          (otensor laws (ocap laws c) (oid laws T))))
          (ocast R (v' := W.wword U ++ (R.revDual T ++ ([R.dual c, c] ++ T))) rfl (by simp [revDual_cons])
            (otensor laws (oadj laws (W.passPhysWord U (R.revDual (c :: T)))) (oid laws (c :: T)))))
        (ocomp laws (ocomp laws (otensor laws (oid laws (W.wword U)) (otensor laws (oid laws (R.revDual T))
          (otensor laws (ocap laws c) (oid laws T))))
          (ocast R (v' := W.wword U ++ (R.revDual T ++ ([R.dual c, c] ++ T))) rfl (by simp)
            (otensor laws (ocast R (List.append_assoc (R.revDual T) (W.wword U) [R.dual c]) rfl
              (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws [R.dual c]))) (oid laws (c :: T)))))
          (otensor laws (otensor laws (oid laws (R.revDual T)) (oadj laws (W.passPhysWord U [R.dual c])))
            (oid laws (c :: T)))) := by
      rw [← ocomp_assoc laws, ocomp_ocast_rfl_left]
      exact heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl
        ((heq_ocast _ _ _).trans (hB.trans (heq_ocast _ _ _).symm))
    exact hX.trans (heq_ocomp (by simp) (by simp) (by simp) hIL
      ((heq_otensor_assoc _ _ _).trans (heq_ocast _ _ _).symm))
  -- the right side: the letter step beside the dual word of `T`, then the cap of `c` past the passage through `T^v`
  have hR1 : HEq (otensor laws (oid laws (R.revDual T)) (otensor laws (ocomp laws (otensor laws
        (oid laws (W.wword U)) (ocap laws c)) (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c])
          (v' := W.wword U ++ [R.dual c, c]) rfl (by simp)
            (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) (oid laws T)))
      (ocomp laws (otensor laws (oid laws (R.revDual T)) (otensor laws (oid laws (W.wword U))
          (otensor laws (ocap laws c) (oid laws T))))
        (otensor laws (oid laws (R.revDual T)) (ocast R (v' := W.wword U ++ ([R.dual c, c] ++ T)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U [R.dual c])) (oid laws (c :: T)))))) := by
    rw [← otensor_oid_ocomp _ _ _ hUK]
    exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_passCap_letter_left hW U c T).symm
  have hIR : HEq (ocomp laws (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := W.wword U ++ (R.revDual T ++ T))
        rfl (by simp) (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws T)))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp) (otensor laws (oid laws (R.revDual T))
          (otensor laws (oid laws (W.wword U)) (otensor laws (ocap laws c) (oid laws T))))))
      (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T))) := by
    have e : ocomp laws (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws ([] ++ T)))
        (otensor laws (oid laws (R.revDual T ++ W.wword U)) (otensor laws (ocap laws c) (oid laws T))) =
        otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hK.1]
    refine HEq.trans ?_ (heq_of_eq e)
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · exact (heq_ocast _ _ _).trans (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_oid (by simp)))
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid laws]
  have hRc : HEq (ocomp laws (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := W.wword U ++ (R.revDual T ++ T))
        rfl (by simp) (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws T)))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocomp laws (otensor laws (oid laws (W.wword U))
            (ocap laws c)) (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl
              (by simp) (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) (oid laws T)))))
      (ocomp laws (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (otensor laws (ocap laws c) (oid laws T)))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ ([R.dual c, c] ++ T)) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (oadj laws (W.passPhysWord U [R.dual c]))
            (oid laws (c :: T)))))) := by
    have hR2 : HEq (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (ocomp laws (otensor laws (oid laws (W.wword U))
            (ocap laws c)) (ocast R (u' := ([R.dual c] ++ W.wword U) ++ [c]) (v' := W.wword U ++ [R.dual c, c]) rfl
              (by simp) (otensor laws (oadj laws (W.passWord (R.dual c) U)) (oid laws [c])))) (oid laws T))))
        (ocomp laws (ocast R (v' := (R.revDual T ++ W.wword U) ++ T) rfl (by simp)
            (otensor laws (oid laws (R.revDual T)) (otensor laws (oid laws (W.wword U))
              (otensor laws (ocap laws c) (oid laws T)))))
          (otensor laws (oid laws (R.revDual T)) (ocast R (v' := W.wword U ++ ([R.dual c, c] ++ T)) rfl (by simp)
            (otensor laws (oadj laws (W.passPhysWord U [R.dual c])) (oid laws (c :: T)))))) := by
      rw [ocomp_ocast_rfl_left]
      exact (heq_ocast _ _ _).trans (hR1.trans (heq_ocast _ _ _).symm)
    have hR3 : HEq (otensor laws (oid laws (R.revDual T)) (ocast R (v' := W.wword U ++ ([R.dual c, c] ++ T)) rfl
          (by simp) (otensor laws (oadj laws (W.passPhysWord U [R.dual c])) (oid laws (c :: T)))))
        (ocast R (v' := (R.revDual T ++ W.wword U) ++ ([R.dual c, c] ++ T)) rfl (by simp)
          (otensor laws (oid laws (R.revDual T)) (otensor laws (oadj laws (W.passPhysWord U [R.dual c]))
            (oid laws (c :: T))))) :=
      (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans (heq_ocast _ _ _).symm
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl hR2).trans ?_
    rw [ocomp_assoc laws]
    exact heq_ocomp rfl (by simp) (by simp) hIR hR3
  -- the two sides
  refine (heq_ocomp rfl (by simp [revDual_cons]) rfl hL1 ((heq_ocast _ _ _).trans
    (heq_ocast (v' := W.wword U ++ (R.revDual T ++ ([R.dual c, c] ++ T))) rfl (by simp [revDual_cons])
      _).symm)).trans ?_
  rw [← ocomp_assoc laws, ← ocomp_assoc laws]
  refine heq_ocomp (by simp [revDual_cons]) rfl rfl HEq.rfl ?_
  exact hLc.trans hRc.symm

/-- **The nested cap of a physical word carried across a word of whole types**: the inverse passage back through the
dual word, followed by the nested cap, is the nested cap after the passage through the word. -/
theorem passPhysWord_capWord (U : List W.T) : ∀ T : List (Fin R.letters),
    HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws T))
        (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := W.wword U ++ (R.revDual T ++ T)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual T))) (oid laws T))))
      (ocomp laws (otensor laws (capWord laws T) (oid laws (W.wword U)))
        (ocast R (u' := (R.revDual T ++ W.wword U) ++ T) (v' := (R.revDual T ++ T) ++ W.wword U) (by simp) (by simp)
          (otensor laws (oid laws (R.revDual T)) (W.passPhysWord U T))))
  | [] => by
    have hp : HEq (W.passPhysWord U (R.revDual [])) (oid laws (W.wword U)) :=
      (heq_passPhysWord_of_eq hW U (w' := []) (by simp [revDual])).trans (heq_ocast _ _ _)
    have hpa : HEq (oadj laws (W.passPhysWord U (R.revDual []))) (oid laws (W.wword U)) :=
      (heq_oadj (by simp [revDual]) (by simp [revDual]) hp).trans (heq_of_eq (oadj_oid _))
    have hL : HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws []))
        (ocast R (u' := (R.revDual [] ++ W.wword U) ++ []) (v' := W.wword U ++ (R.revDual [] ++ [])) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual []))) (oid laws []))))
        (oid laws (W.wword U)) := by
      refine (heq_ocomp (w' := W.wword U) (v' := W.wword U) (by simp [revDual]) (by simp [revDual]) (by simp)
        ?_ ?_).trans (heq_of_eq (ocomp_oid_right laws _))
      · show HEq (otensor laws (oid laws (W.wword U)) (oid laws [])) _
        rw [otensor_oid_oid laws]
        exact heq_oid (by simp)
      · refine (heq_ocast _ _ _).trans ((heq_otensor (by simp [revDual]) (by simp [revDual]) rfl rfl hpa
          HEq.rfl).trans ?_)
        rw [otensor_oid_oid laws]
        exact heq_oid (by simp)
    have hR : HEq (ocomp laws (otensor laws (capWord laws []) (oid laws (W.wword U)))
        (ocast R (u' := (R.revDual [] ++ W.wword U) ++ []) (v' := (R.revDual [] ++ []) ++ W.wword U) (by simp)
          (by simp) (otensor laws (oid laws (R.revDual [])) (W.passPhysWord U []))))
        (oid laws (W.wword U)) := by
      refine (heq_ocomp (w' := W.wword U) (v' := W.wword U) (by simp [revDual]) (by simp [revDual]) (by simp)
        ?_ ?_).trans (heq_of_eq (ocomp_oid_right laws _))
      · show HEq (otensor laws (oid laws []) (oid laws (W.wword U))) _
        rw [otensor_oid_oid laws]
        exact heq_oid (by simp)
      · have hp0 : HEq (W.passPhysWord U []) (oid laws (W.wword U)) := heq_ocast _ _ _
        refine (heq_ocast _ _ _).trans ((heq_otensor (by simp [revDual]) (by simp [revDual]) (by simp) (by simp)
          (heq_oid (u' := ([] : List (Fin R.letters))) (by simp [revDual])) hp0).trans ?_)
        rw [otensor_oid_oid laws]
        exact heq_oid (by simp)
    exact hL.trans hR.symm
  | c :: T => by
    have ih := passPhysWord_capWord U T
    refine (heq_passCap_step_left hW U c T).trans (HEq.trans ?_ (heq_passCap_step_right hW U c T).symm)
    refine heq_ocomp rfl rfl (by simp) ih ?_
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    exact heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_otensor rfl (by simp) rfl rfl (passWord_cap hW U c) HEq.rfl)

end Wires

section CapPass

variable {p : ℕ} {base : Fin p → Fin R.letters}

variable (W base) in
/-- **The cap of a path with the wires passing it, without the physical letters of the path**:
`(cap_I ⊗ 1_V) (1_{I^v} ⊗ pass_V^I)`. -/
def wcapK (I : List (Fin p)) (V : List W.T) :
    R.OMap (R.revDual (I.map base) ++ (W.wword V ++ I.map base)) ([] ++ W.wword V) :=
  ocomp laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V)))
    (ocast R (v' := (R.revDual (I.map base) ++ I.map base) ++ W.wword V) rfl (by simp)
      (otensor laws (oid laws (R.revDual (I.map base))) (W.passPhysWord V (I.map base))))

variable (hW : W.Laws)
include hW

/-- The fused cap of a word of pieces against a word of types is a bimodule map. -/
theorem obimod_wcapK (I : List (Fin p)) (V : List W.T) : R.OBimod laws (W.wcapK base I V) :=
  obimod_ocomp (obimod_otensor (obimod_capWord laws _) (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_passPhysWord hW V _)))

omit hW in
/-- The cap of a path with the passing wires is the cap without the physical letters, beside them. -/
theorem heq_wcap_wcapK (I : List (Fin p)) (V : List W.T) :
    HEq (W.wcap base I V) (otensor laws (oid laws (I.map base)) (W.wcapK base I V)) := by
  have hcV : R.OBimod laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))) :=
    obimod_otensor (obimod_capWord laws _) (obimod_oid laws _)
  unfold wcap wcapK
  rw [WholeLifts.otensor_oid_ocomp _ _ _ hcV]
  refine (heq_ocast _ _ _).trans (heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl ?_)
  refine (heq_ocast _ _ _).trans ?_
  refine HEq.trans ?_ (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).symm
  refine HEq.trans ?_ (heq_otensor_assoc _ _ _)
  exact heq_otensor (by simp [nflat]) (by simp [nflat]) rfl rfl ((heq_oid (by simp [nflat])).trans
    (heq_of_eq (otensor_oid_oid laws (I.map base) (R.revDual (I.map base)))).symm) HEq.rfl

/-- **The cap of a path with a joined word of wires passing it**: the first word passes back through the dual letters of
the path, then the cap of the path with the second word passing it. -/
theorem wcapK_wappend (I : List (Fin p)) (U V : List W.T) :
    HEq (W.wcapK base I (U ++ V))
      (ocomp laws (otensor laws (oid laws (W.wword U)) (W.wcapK base I V))
        (ocast R (u' := R.revDual (I.map base) ++ (W.wword (U ++ V) ++ I.map base))
          (v' := W.wword U ++ (R.revDual (I.map base) ++ (W.wword V ++ I.map base))) (by simp [wword]) (by simp)
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (oid laws
              (W.wword V ++ I.map base))))) := by
  have hq := obimod_oadj laws (obimod_passPhysWord hW U (R.revDual (I.map base)))
  have hpU := obimod_passPhysWord hW U (I.map base)
  have hpV := obimod_passPhysWord hW V (I.map base)
  have hcap := obimod_capWord laws (I.map base)
  have hcV : R.OBimod laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))) := obimod_otensor hcap
      (obimod_oid laws _)
  have hpU1 : R.OBimod laws (otensor laws (W.passPhysWord U (I.map base)) (oid laws (W.wword V))) := obimod_otensor hpU
      (obimod_oid laws _)
  -- the target, as the passages of both words before the cap
  have hT : HEq (ocomp laws (otensor laws (oid laws (W.wword U)) (W.wcapK base I V))
      (ocast R (u' := R.revDual (I.map base) ++ (W.wword (U ++ V) ++ I.map base))
        (v' := W.wword U ++ (R.revDual (I.map base) ++ (W.wword V ++ I.map base))) (by simp [wword]) (by simp)
        (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (oid laws (W.wword V ++ I.map base)))))
      (ocomp laws (otensor laws (otensor laws (oid laws (W.wword U)) (capWord laws (I.map base))) (oid laws
          (W.wword V)))
        (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ (W.wword V ++ I.map base)) (v' := (W.wword U ++
            (R.revDual (I.map base) ++ I.map base)) ++ W.wword V) rfl
          (by simp) (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (W.passPhysWord V
              (I.map base))))) := by
    unfold wcapK
    rw [WholeLifts.otensor_oid_ocomp _ _ _ hcV, ← ocomp_assoc laws]
    refine heq_ocomp (by simp [wword]) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm ?_
    have hX : HEq (otensor laws (oid laws (W.wword U)) (ocast R (v' := (R.revDual
        (I.map base) ++ I.map base) ++ W.wword V) rfl (by simp)
        (otensor laws (oid laws (R.revDual (I.map base))) (W.passPhysWord V (I.map base)))))
        (otensor laws (oid laws (W.wword U ++ R.revDual (I.map base))) (W.passPhysWord V (I.map base))) := by
      refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid laws]
    refine (heq_ocomp (by simp [wword]) (by simp) (by simp) hX (heq_ocast _ _ _)).trans ?_
    rw [ocomp_oid_otensor_otensor_oid _ _ hq hpV]
    exact (heq_ocast _ _ _).symm
  -- the passage of the joined word: the second word, then the first
  have hA : HEq (W.wcapK base I (U ++ V))
      (ocomp laws (otensor laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword U))) (oid laws
          (W.wword V)))
        (ocomp laws (ocast R (u' := R.revDual (I.map base) ++ ((W.wword U ++ I.map base) ++ W.wword V))
            (v' := ((R.revDual (I.map base) ++ I.map base) ++ W.wword U) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I.map base))) (otensor laws (W.passPhysWord U (I.map base)) (oid laws
                (W.wword V)))))
          (otensor laws (oid laws (R.revDual (I.map base))) (ocast R rfl (List.append_assoc (W.wword U) (I.map base)
              (W.wword V)).symm (otensor laws (oid laws (W.wword U)) (W.passPhysWord V (I.map base))))))) := by
    unfold wcapK
    refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
    · refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl ((heq_oid (W.wword_append U V)).trans
        (heq_of_eq (otensor_oid_oid laws (W.wword U) (W.wword V))).symm)).trans ?_
      exact (heq_otensor_assoc _ _ _).symm
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl
        (heq_passPhysWord_append_left hW U V (I.map base))).trans ?_
      rw [WholeLifts.otensor_oid_ocomp _ _ _ hpU1]
      exact heq_ocomp rfl rfl (by simp) (heq_ocast _ _ _).symm HEq.rfl
  -- the cap of the path after the passage of the first word, as the first word passing back through the dual
  have hS3 := passPhysWord_capWord hW U (I.map base)
  have hB : HEq (ocomp laws (otensor laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword U))) (oid laws
      (W.wword V)))
        (ocast R (u' := R.revDual (I.map base) ++ ((W.wword U ++ I.map base) ++ W.wword V))
          (v' := ((R.revDual (I.map base) ++ I.map base) ++ W.wword U) ++ W.wword V) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I.map base))) (otensor laws (W.passPhysWord U (I.map base)) (oid laws
              (W.wword V))))))
      (otensor laws (ocomp laws (otensor laws (oid laws (W.wword U)) (capWord laws (I.map base)))
        (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ I.map base) (v' := W.wword U ++ (R.revDual
            (I.map base) ++ I.map base)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (oid laws (I.map base))))) (oid laws
              (W.wword V))) := by
    have hO : R.OLin laws (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ I.map base) (v' := (R.revDual
        (I.map base) ++ I.map base) ++ W.wword U)
        (by simp) (by simp) (otensor laws (oid laws (R.revDual (I.map base))) (W.passPhysWord U (I.map base)))) :=
      (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hpU)).2.2
    refine HEq.trans ?_ (heq_otensor rfl (by simp) rfl rfl hS3.symm HEq.rfl)
    rw [tensor_post _ _ hO]
    refine heq_ocomp (by simp) rfl rfl HEq.rfl ?_
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    exact heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _).symm HEq.rfl
  -- the two passages beside each other
  have hO2 : R.OLin laws (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ I.map base) (v' := W.wword U ++
      (R.revDual (I.map base) ++ I.map base)) rfl
      (by simp) (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (oid laws (I.map base)))) :=
    (obimod_ocast _ _ (obimod_otensor hq (obimod_oid laws _))).2.2
  have hC : HEq (ocomp laws (otensor laws (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ I.map base)
        (v' := W.wword U ++ (R.revDual (I.map base) ++ I.map base)) rfl (by simp) (otensor laws (oadj laws
            (W.passPhysWord U (R.revDual (I.map base)))) (oid laws (I.map base)))) (oid laws (W.wword V)))
        (ocast R (v' := ((R.revDual (I.map base) ++ W.wword U) ++ I.map base) ++ W.wword V) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I.map base))) (ocast R rfl (List.append_assoc (W.wword U) (I.map base)
              (W.wword V)).symm (otensor laws (oid laws (W.wword U)) (W.passPhysWord V (I.map base)))))))
      (ocast R (u' := (R.revDual (I.map base) ++ W.wword U) ++ (W.wword V ++ I.map base)) (v' := (W.wword U ++
          (R.revDual (I.map base) ++ I.map base)) ++ W.wword V) rfl
        (by simp) (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (W.passPhysWord V
            (I.map base)))) := by
    have e : ocomp laws (otensor laws (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (oid laws
        (I.map base ++ W.wword V)))
        (otensor laws (oid laws (R.revDual (I.map base) ++ W.wword U)) (W.passPhysWord V (I.map base))) = otensor laws
            (oadj laws (W.passPhysWord U (R.revDual (I.map base)))) (W.passPhysWord V (I.map base)) :=
      ocomp_otensor_oid_oid_otensor _ _ hpV
    refine HEq.trans ?_ ((heq_of_eq e).trans (heq_ocast _ _ _).symm)
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws (I.map base) (W.wword V)))
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid laws]
  refine hA.trans (HEq.trans ?_ hT.symm)
  rw [ocomp_assoc laws]
  refine (heq_ocomp rfl (by simp) (by simp) hB
    (heq_ocast (v' := ((R.revDual (I.map base) ++ W.wword U) ++ I.map base) ++ W.wword V) rfl
        (by simp) _).symm).trans ?_
  rw [tensor_post _ _ hO2, ← ocomp_assoc laws]
  exact heq_ocomp (by simp) rfl rfl HEq.rfl hC

/-- **The cap of a joined path with the wires passing it**: the cap of the first part with the wires passing it, nested
inside the cap of the second part with the wires passing it. -/
theorem wcapK_append (I₁ I₂ : List (Fin p)) (V : List W.T) :
    HEq (W.wcapK base (I₁ ++ I₂) V)
      (ocomp laws (W.wcapK base I₂ V)
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword V ++ I₁.map base)) ++ I₂.map base))
          (v' := R.revDual (I₂.map base) ++ (W.wword V ++ I₂.map base)) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (W.wcapK base I₁ V) (oid laws
              (I₂.map base)))))) := by
  have hc1 := obimod_capWord laws (I₁.map base)
  have hp1 := obimod_passPhysWord hW V (I₁.map base)
  have hp2 := obimod_passPhysWord hW V (I₂.map base)
  have hc1V : R.OBimod laws (otensor laws (capWord laws (I₁.map base)) (oid laws (W.wword V))) := obimod_otensor hc1
      (obimod_oid laws _)
  have hc1TV : R.OBimod laws (otensor laws (capWord laws (I₁.map base)) (oid laws (I₂.map base ++ W.wword V))) :=
    obimod_otensor hc1 (obimod_oid laws _)
  have h1p2 : R.OBimod laws (otensor laws (oid laws (I₁.map base)) (W.passPhysWord V (I₂.map base))) := obimod_otensor
      (obimod_oid laws _) hp2
  have hK1T : R.OLin laws (ocast R (v' := (R.revDual (I₁.map base) ++ I₁.map base) ++ W.wword V) rfl (by simp)
      (otensor laws (oid laws (R.revDual (I₁.map base))) (W.passPhysWord V (I₁.map base)))) := (obimod_ocast _ _
      (obimod_otensor (obimod_oid laws _) hp1)).2.2
  have hD2c : R.OLin laws (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base))
      (oid laws (I₂.map base)))) :=
    (obimod_otensor (obimod_oid laws _) (obimod_otensor hc1 (obimod_oid laws _))).2.2
  -- the first part's cap beside the second part's passage: both sides meet in `1 ⊗ (cap_1 ⊗ pass_2)`
  have hF : HEq (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (ocast R (v' := (R.revDual
      (I₁.map base) ++ I₁.map base) ++ W.wword V) rfl (by simp) (otensor laws (oid laws (R.revDual (I₁.map base)))
      (W.passPhysWord V (I₁.map base)))) (oid laws (I₂.map base)))) (ocast R (u' := R.revDual (I₂.map base) ++
      ((R.revDual (I₁.map base) ++ (W.wword V ++ I₁.map base)) ++ I₂.map base))
            (v' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++
                (W.wword V ++ I₂.map base))) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (otensor laws (oid laws (R.revDual
                (I₁.map base))) (W.passPhysWord V (I₁.map base))) (oid laws (I₂.map base))))) :=
    (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl)).trans
      (heq_ocast _ _ _).symm
  have hPA : HEq (ocomp laws (W.passPhysWord V (I₂.map base)) (otensor laws (otensor laws (capWord laws (I₁.map base))
      (oid laws (W.wword V))) (oid laws (I₂.map base))))
      (otensor laws (capWord laws (I₁.map base)) (W.passPhysWord V (I₂.map base))) := by
    have e : ocomp laws (otensor laws (oid laws []) (W.passPhysWord V (I₂.map base))) (otensor laws (capWord laws
        (I₁.map base)) (oid laws (W.wword V ++ I₂.map base))) =
        otensor laws (capWord laws (I₁.map base)) (W.passPhysWord V
            (I₂.map base)) := ocomp_oid_otensor_otensor_oid _ _ hc1 hp2
    refine HEq.trans ?_ (heq_of_eq e)
    exact heq_ocomp (by simp) (by simp) (by simp) (heq_of_eq (oid_nil_otensor laws _ hp2.1)).symm
      ((heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
        (heq_of_eq (otensor_oid_oid laws (W.wword V) (I₂.map base)))))
  -- the right side
  have hR : HEq (ocomp laws (W.wcapK base I₂ V)
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword V ++ I₁.map base)) ++ I₂.map base))
          (v' := R.revDual (I₂.map base) ++ (W.wword V ++ I₂.map base)) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (W.wcapK base I₁ V) (oid laws
              (I₂.map base))))))
      (ocomp laws (otensor laws (capWord laws (I₂.map base)) (oid laws (W.wword V))) (ocomp laws (ocast R
          (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++ (W.wword V ++ I₂.map base)))
            (v' := (R.revDual (I₂.map base) ++ I₂.map base) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base))
                (W.passPhysWord V (I₂.map base)))))
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword V ++ I₁.map base)) ++ I₂.map base))
            (v' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++
                (W.wword V ++ I₂.map base))) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (otensor laws (oid laws (R.revDual
                (I₁.map base))) (W.passPhysWord V (I₁.map base))) (oid laws (I₂.map base))))))) := by
    have hX : R.OBimod laws (otensor laws (otensor laws (capWord laws (I₁.map base)) (oid laws (W.wword V))) (oid laws
        (I₂.map base))) :=
      obimod_otensor hc1V (obimod_oid laws _)
    unfold wcapK
    rw [← ocomp_assoc laws, tensor_post _ _ hK1T, WholeLifts.otensor_oid_ocomp _ _ _ hX, ← ocomp_ocast_rfl_left,
      ocomp_assoc laws (ocast R (v' := (R.revDual (I₂.map base) ++ I₂.map base) ++ W.wword V) rfl (by simp)
        (otensor laws (oid laws (R.revDual (I₂.map base))) (W.passPhysWord V (I₂.map base))))]
    refine heq_ocomp rfl rfl rfl HEq.rfl (heq_ocomp rfl (by simp) rfl ?_ hF)
    refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
    refine (heq_of_eq (WholeLifts.otensor_oid_ocomp _ _ _ hp2)).symm.trans ?_
    exact (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl hPA).trans (heq_ocast _ _ _).symm
  -- the left side
  have hL : HEq (W.wcapK base (I₁ ++ I₂) V)
      (ocomp laws (otensor laws (capWord laws (I₂.map base)) (oid laws (W.wword V))) (ocomp laws (ocast R
          (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++ (W.wword V ++ I₂.map base)))
            (v' := (R.revDual (I₂.map base) ++ I₂.map base) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base))
                (W.passPhysWord V (I₂.map base)))))
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword V ++ I₁.map base)) ++ I₂.map base))
            (v' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++
                (W.wword V ++ I₂.map base))) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (otensor laws (oid laws (R.revDual
                (I₁.map base))) (W.passPhysWord V (I₁.map base))) (oid laws (I₂.map base))))))) := by
    have hC : HEq (otensor laws (capWord laws ((I₁ ++ I₂).map base)) (oid laws (W.wword V)))
        (ocomp laws (otensor laws (capWord laws (I₂.map base)) (oid laws (W.wword V))) (otensor laws (otensor laws
            (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base)) (oid laws (I₂.map base))))
            (oid laws (W.wword V)))) := by
      rw [← tensor_post _ _ hD2c]
      exact heq_otensor (by simp [revDual_append]) (by simp) rfl rfl
        ((heq_capWord_of_eq (laws := laws)
            (by simp : List.map base (I₁ ++ I₂) = List.map base I₁ ++ List.map base I₂)).trans
            (capWord_append _ _)) HEq.rfl
    have hP : HEq (otensor laws (oid laws (R.revDual ((I₁ ++ I₂).map base))) (W.passPhysWord V ((I₁ ++ I₂).map base)))
        (ocomp laws (otensor laws (oid laws (R.revDual (I₂.map base) ++ R.revDual (I₁.map base))) (otensor laws
            (oid laws (I₁.map base)) (W.passPhysWord V (I₂.map base))))
          (otensor laws (oid laws (R.revDual (I₂.map base) ++ R.revDual (I₁.map base))) (ocast R rfl (List.append_assoc
              (I₁.map base) (W.wword V) (I₂.map base)) (otensor laws (W.passPhysWord V (I₁.map base)) (oid laws
              (I₂.map base)))))) := by
      rw [← WholeLifts.otensor_oid_ocomp _ _ _ h1p2]
      exact heq_otensor (by simp [revDual_append]) (by simp [revDual_append]) (by simp) (by simp)
        (heq_oid (by simp [revDual_append]))
        ((heq_passPhysWord_of_eq hW V
            (by simp : List.map base (I₁ ++ I₂) = List.map base I₁ ++ List.map base I₂)).trans
            (heq_passPhysWord_append hW V _ _))
    have hM : HEq (ocomp laws (otensor laws (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws
        (capWord laws (I₁.map base)) (oid laws (I₂.map base)))) (oid laws (W.wword V))) (ocast R (v' := (R.revDual
        (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++ I₂.map base)) ++ W.wword V) rfl
          (by simp) (otensor laws (oid laws (R.revDual (I₂.map base) ++ R.revDual (I₁.map base))) (otensor laws
              (oid laws (I₁.map base)) (W.passPhysWord V (I₂.map base))))))
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++
            (W.wword V ++ I₂.map base)))
            (v' := (R.revDual (I₂.map base) ++ I₂.map base) ++ W.wword V) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base))
                (W.passPhysWord V (I₂.map base))))) := by
      have e : HEq (ocomp laws (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws
          (I₁.map base)) (oid laws (I₂.map base ++ W.wword V))))
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (oid laws (R.revDual
              (I₁.map base) ++ I₁.map base)) (W.passPhysWord V (I₂.map base)))))
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (capWord laws (I₁.map base))
              (W.passPhysWord V (I₂.map base)))) := by
        rw [← WholeLifts.otensor_oid_ocomp _ _ _ hc1TV, ocomp_otensor_oid_oid_otensor _ _ hp2]
      refine HEq.trans ?_ (e.trans (heq_ocast _ _ _).symm)
      refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
      · refine (heq_otensor_assoc _ _ _).trans ?_
        refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        exact heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws (I₂.map base) (W.wword V)))
      · refine (heq_ocast _ _ _).trans ?_
        refine (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws (R.revDual (I₂.map base))
            (R.revDual (I₁.map base)))).symm
          HEq.rfl).trans ?_
        refine (heq_otensor_assoc _ _ _).trans ?_
        refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
        refine (heq_otensor_assoc _ _ _).symm.trans ?_
        rw [otensor_oid_oid laws]
    have hFi : HEq (otensor laws (oid laws (R.revDual (I₂.map base) ++ R.revDual (I₁.map base))) (ocast R rfl
        (List.append_assoc (I₁.map base) (W.wword V) (I₂.map base)) (otensor laws (W.passPhysWord V (I₁.map base))
        (oid laws (I₂.map base))))) (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
        (W.wword V ++ I₁.map base)) ++ I₂.map base))
            (v' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ I₁.map base) ++
                (W.wword V ++ I₂.map base))) rfl (by simp)
            (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (otensor laws (oid laws (R.revDual
                (I₁.map base))) (W.passPhysWord V (I₁.map base))) (oid laws (I₂.map base))))) := by
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      refine (heq_otensor (by simp) (by simp) rfl rfl (heq_of_eq (otensor_oid_oid laws (R.revDual (I₂.map base))
          (R.revDual (I₁.map base)))).symm
        HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
      refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
      exact (heq_otensor_assoc _ _ _).symm
    unfold wcapK
    refine (heq_ocomp (by simp [revDual_append]) (by simp [revDual_append]) rfl hC ((heq_ocast _ _ _).trans
      (hP.trans (heq_ocomp rfl (by simp) (by simp) (heq_ocast (v' := (R.revDual (I₂.map base) ++ ((R.revDual
          (I₁.map base) ++ I₁.map base) ++ I₂.map base)) ++ W.wword V)
        rfl (by simp) _).symm HEq.rfl)))).trans ?_
    rw [← ocomp_assoc laws, ocomp_assoc laws (otensor laws (otensor laws (oid laws (R.revDual (I₂.map base)))
        (otensor laws (capWord laws (I₁.map base)) (oid laws (I₂.map base)))) (oid laws (W.wword V)))]
    exact heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocomp (by simp) (by simp) (by simp) hM hFi)
  exact hL.trans hR.symm

end CapPass

section Split

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
variable (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws)
include hW hC

/-- The tail of the split on the right: the cap of the second part after its chart, after the transported cap of the
first part, is the cap of the second part after the chart of the second part beside the cap of the first part. -/
theorem wE_tail_right (I₁ I₂ : List (Fin p)) (B : List W.T) :
    HEq (ocomp laws (ocomp laws (W.wcap base I₂ B) (otensor laws (otensor laws (W.pathChart Ch I₂) (oid laws
        (W.wword B)))
        (oid laws (I₂.map base)))) (otensor laws (ocomp laws (otensor laws (oid laws (W.wword (I₂.map Ch.ty)))
            (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base))))) (oid laws (I₂.map base))))
      (ocomp laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base I₂ B))
        (ocomp laws (ocast R (u' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
            (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl (by simp [nflat])
          (otensor laws (W.pathChart Ch I₂) (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base)))))
        (ocast R (u' := (R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++
            ((W.wword B ++ I₁.map base) ++ I₂.map base))
          (v' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
              (W.wword B ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
              ((W.wword B ++ I₁.map base) ++ I₂.map base)))))) := by
  have hK1 := obimod_wcapK (base := base) hW I₁ B
  have hq := obimod_oadj laws (obimod_passPhysWord hW (I₂.map Ch.ty) (R.revDual (I₁.map base)))
  have h1K : R.OBimod laws (otensor laws (oid laws (W.wword (I₂.map Ch.ty))) (W.wcapK base I₁ B)) := obimod_otensor
      (obimod_oid laws _) hK1
  have hqc : R.OLin laws (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base))
      (v' := W.wword (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base)))) := (obimod_ocast _ _ (obimod_otensor hq (obimod_oid laws _))).2.2
  refine (heq_ocomp rfl rfl (by simp) (heq_ocomp rfl (by simp [nflat]) (by simp) (heq_wcap_wcapK I₂ B)
    (heq_ocast (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl
        (by simp [nflat]) _).symm) HEq.rfl).trans ?_
  rw [← ocomp_assoc laws]
  refine heq_ocomp (by simp [wword]) rfl rfl HEq.rfl ?_
  rw [tensor_post _ _ hqc, ocomp_assoc laws]
  have hX : HEq (ocomp laws (ocast R (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl
      (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base))))
        (otensor laws (otensor laws (oid laws (W.wword (I₂.map Ch.ty))) (W.wcapK base I₁ B)) (oid laws (I₂.map base))))
      (ocast R (u' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
          (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl (by simp [nflat])
          (otensor laws (W.pathChart Ch I₂) (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base))))) := by
    refine (heq_ocomp rfl (by simp) (by simp [nflat]) (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_of_eq (tensor_post _ _ h1K.2.2 _)).symm.trans ?_
    refine (heq_otensor (by simp) rfl rfl rfl (heq_of_eq (ocomp_otensor_oid_oid_otensor _ _ hK1)) HEq.rfl).trans ?_
    exact (heq_otensor_assoc _ _ _).trans (heq_ocast _ _ _).symm
  have hY : HEq (otensor laws (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base))
      (v' := W.wword (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base)))) (oid laws (I₂.map base)))
      (ocast R (u' := (R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++
          ((W.wword B ++ I₁.map base) ++ I₂.map base))
          (v' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
              (W.wword B ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
              ((W.wword B ++ I₁.map base) ++ I₂.map base)))) := by
    refine (heq_otensor (by simp [wword]) (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    exact (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_of_eq (otensor_oid_oid laws (W.wword B ++ I₁.map base)
        (I₂.map base)))).trans
      (heq_ocast _ _ _).symm
  exact heq_ocomp (by simp [wword]) (by simp) rfl hX hY

/-- The tail of the split on the left: the cap of the joined path after the tail of its chart. -/
theorem wE_tail_left (I₁ I₂ : List (Fin p)) (B : List W.T) :
    HEq (ocomp laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base (I₁ ++ I₂) B))
        (ocast R (u' := ((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++ (I₁ ++ I₂).map base)
        (v' := I₂.map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++ (I₁ ++ I₂).map base))) rfl
            (by simp [nflat, revDual_append])
        (otensor laws (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base))))
            (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))) (oid laws (W.wword B))) (oid laws
            ((I₁ ++ I₂).map base)))))
      (ocomp laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base I₂ B))
        (ocomp laws (ocast R (u' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
            (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl (by simp [nflat])
          (otensor laws (W.pathChart Ch I₂) (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base)))))
        (ocast R (u' := (R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++
            ((W.wword B ++ I₁.map base) ++ I₂.map base))
          (v' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
              (W.wword B ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
              ((W.wword B ++ I₁.map base) ++ I₂.map base)))))) := by
  have hK1 := obimod_wcapK (base := base) hW I₁ B
  have hK2 := obimod_wcapK (base := base) hW I₂ B
  have hP2 := obimod_pathChart hW hC I₂
  have hq := obimod_oadj laws (obimod_passPhysWord hW (I₂.map Ch.ty) (R.revDual (I₁.map base)))
  have hK1T : R.OBimod laws (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base))) := obimod_otensor hK1
      (obimod_oid laws _)
  have hqB : R.OLin laws (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
      (W.wword B))) := (obimod_otensor hq (obimod_oid laws _)).2.2
  -- the cap of the joined path: the cap of the first part nested in the cap of the second
  have h1 : HEq (otensor laws (oid laws (I₂.map base)) (W.wcapK base (I₁ ++ I₂) B))
      (ocomp laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base I₂ B)) (otensor laws (oid laws (I₂.map base))
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base)) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (W.wcapK base I₁ B) (oid laws
              (I₂.map base))))))) := by
    rw [← WholeLifts.otensor_oid_ocomp _ _ _ hK2]
    exact heq_otensor rfl rfl (by simp [revDual_append]) rfl HEq.rfl (wcapK_append hW I₁ I₂ B)
  -- the tail of the chart: the inverse passage, then the chart of the second part
  have h2 : HEq (ocast R (u' := ((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++
      (I₁ ++ I₂).map base)
        (v' := I₂.map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++ (I₁ ++ I₂).map base))) rfl
            (by simp [nflat, revDual_append])
        (otensor laws (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base))))
            (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))) (oid laws (W.wword B))) (oid laws
            ((I₁ ++ I₂).map base))))
      (ocomp laws (ocast R (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
          (W.wword B ++ I₁.map base)) ++ I₂.map base))) rfl
          (by simp [nflat]) (otensor laws (otensor laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual
              (I₁.map base)))) (oid laws (W.wword B)))
            (oid laws ((I₁ ++ I₂).map base))))
        (otensor laws (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
            (W.wword B))) (oid laws ((I₁ ++ I₂).map base)))) := by
    rw [ocomp_ocast_rfl_left, ← tensor_post _ _ hqB, ← tensor_post _ _ hq.2.2]
    exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm
  have hX : HEq (ocomp laws (otensor laws (oid laws (I₂.map base))
        (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base)) rfl (by simp)
          (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (W.wcapK base I₁ B) (oid laws
              (I₂.map base))))))
        (ocast R (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++
            (W.wword B ++ I₁.map base)) ++ I₂.map base))) rfl
          (by simp [nflat]) (otensor laws (otensor laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual
              (I₁.map base)))) (oid laws (W.wword B)))
            (oid laws ((I₁ ++ I₂).map base)))))
      (ocast R (u' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
          (W.wword B ++ I₁.map base)) ++ I₂.map base))
          (v' := I₂.map base ++ (R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base))) rfl (by simp [nflat])
          (otensor laws (W.pathChart Ch I₂) (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base))))) := by
    have e := ocomp_oid_otensor_otensor_oid _ _ hP2 hK1T
    refine HEq.trans ?_ ((heq_of_eq e).trans (heq_ocast _ _ _).symm)
    refine heq_ocomp (by simp) (by simp [nflat]) (by simp [nflat]) ?_ ?_
    · refine (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp [nflat]) (by simp [nflat]) rfl rfl
        ((heq_of_eq (otensor_oid_oid laws (I₂.map base) (R.revDual (I₂.map base)))).trans (heq_oid
            (by simp [nflat]))) HEq.rfl
    · refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor_assoc _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
      rw [otensor_oid_oid laws, otensor_oid_oid laws]
      exact heq_oid (by simp)
  have hY : HEq (otensor laws (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
      (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base)))
      (ocast R (u' := (R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++
          ((W.wword B ++ I₁.map base) ++ I₂.map base))
          (v' := W.wword (I₂.map Ch.ty) ++ ((R.revDual (I₁.map base) ++
              (W.wword B ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
          (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))) (oid laws
              ((W.wword B ++ I₁.map base) ++ I₂.map base)))) := by
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl
      ((heq_of_eq (otensor_oid_oid laws (W.wword B) ((I₁ ++ I₂).map base))).trans (heq_oid (by simp)))
  refine (heq_ocomp (by simp) (by simp [revDual_append]) rfl h1 h2).trans ?_
  rw [← ocomp_assoc laws, ocomp_assoc laws (otensor laws (oid laws (I₂.map base))
    (ocast R (u' := R.revDual (I₂.map base) ++ ((R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)) ++ I₂.map base))
      (v' := R.revDual (I₂.map base) ++ (W.wword B ++ I₂.map base)) rfl (by simp)
      (otensor laws (oid laws (R.revDual (I₂.map base))) (otensor laws (W.wcapK base I₁ B) (oid laws (I₂.map base))))))]
  exact heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocomp (by simp) (by simp) rfl hX hY)

/-- **The split of the action on a joined path, on the identity of the charted wires**: the cap of `I₁ I₂` after the
chart of `I₁ I₂` is the cap of `I₂` after its chart, after the cap of `I₁` after its chart with the charted word of
`I₂` and the wires `B` passing `I₁`. -/
theorem wE_split (I₁ I₂ : List (Fin p)) (B : List W.T) :
    HEq (ocomp laws (W.wcap base (I₁ ++ I₂) B) (otensor laws (otensor laws (W.pathChart Ch (I₁ ++ I₂)) (oid laws
        (W.wword B))) (oid laws ((I₁ ++ I₂).map base))))
      (ocomp laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (W.wcap base I₂ B) (otensor laws (otensor laws
          (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base)))))
        (ocast R rfl (by simp [wword]) (otensor laws (ocomp laws (W.wcap base I₁ (I₂.map Ch.ty ++ B)) (otensor laws
            (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws (I₁.map base))))
            (oid laws (I₂.map base))))) := by
  have hP1 := obimod_pathChart hW hC I₁
  have hP2 := obimod_pathChart hW hC I₂
  have hK12 := obimod_wcapK (base := base) hW (I₁ ++ I₂) B
  have hPA : R.OLin laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword
      (I₂.map Ch.ty))))) := (obimod_ocast _ _ (obimod_otensor hP1 (obimod_oid laws _))).2.2
  have hPAB : R.OLin laws (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pathChart Ch I₁)
      (oid laws (W.wword (I₂.map Ch.ty))))) (oid laws (W.wword B))) :=
    (obimod_otensor (obimod_ocast _ _ (obimod_otensor hP1 (obimod_oid laws _))) (obimod_oid laws _)).2.2
  have hP1c : R.OLin laws (ocast R (v' := I₁.map base ++ (R.revDual (I₁.map base) ++ (W.wword
      (I₂.map Ch.ty ++ B) ++ I₁.map base))) rfl (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws
            (I₁.map base)))) :=
    (obimod_ocast _ _ (obimod_otensor (obimod_otensor hP1 (obimod_oid laws _)) (obimod_oid laws _))).2.2
  have h1K : R.OBimod laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base (I₁ ++ I₂) B)) := obimod_otensor
      (obimod_oid laws _) hK12
  have hwE2 : R.OBimod laws (ocomp laws (W.wcap base I₂ B) (otensor laws (otensor laws (W.pathChart Ch I₂) (oid laws
      (W.wword B))) (oid laws (I₂.map base)))) := obimod_ocomp (obimod_wcap hW I₂ B)
    (obimod_otensor (obimod_otensor hP2 (obimod_oid laws _)) (obimod_oid laws _))
  -- the left side: the cap of the joined path beside the physical letters of the first part
  have hX : HEq (otensor laws (otensor laws (W.pathChart Ch (I₁ ++ I₂)) (oid laws (W.wword B))) (oid laws
      ((I₁ ++ I₂).map base)))
      (ocomp laws (otensor laws (otensor laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws
          (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base)))) (oadj laws (W.passPhysWord (I₂.map Ch.ty)
          (R.revDual (I₁.map base)))))) (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base))) (otensor laws
          (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword
          (I₂.map Ch.ty))))) (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base)))) := by
    rw [← tensor_post _ _ hPAB, ← tensor_post _ _ hPA]
    exact heq_otensor (by simp [wword]) (by simp [nflat, revDual_append]) rfl rfl
      (heq_otensor (by simp [wword]) (by simp [nflat, revDual_append]) rfl rfl
          (pathChart_append hW hC I₁ I₂) HEq.rfl) HEq.rfl
  have hY : HEq (ocomp laws (otensor laws (oid laws ((I₁ ++ I₂).map base)) (W.wcapK base (I₁ ++ I₂) B))
        (ocast R (v' := (I₁ ++ I₂).map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++
            (I₁ ++ I₂).map base))) rfl (by simp [nflat, revDual_append])
          (otensor laws (otensor laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws
              (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base)))) (oadj laws (W.passPhysWord (I₂.map Ch.ty)
              (R.revDual (I₁.map base)))))) (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base)))))
      (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws (oid laws (I₂.map base)) (W.wcapK base
          (I₁ ++ I₂) B))
        (ocast R (u' := ((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++ (I₁ ++ I₂).map base)
        (v' := I₂.map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++ (I₁ ++ I₂).map base))) rfl
            (by simp [nflat, revDual_append])
        (otensor laws (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base))))
            (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))) (oid laws (W.wword B))) (oid laws
            ((I₁ ++ I₂).map base)))))) := by
    rw [WholeLifts.otensor_oid_ocomp _ _ _ h1K]
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ ?_
    · refine (heq_otensor (by simp) (by simp) rfl rfl ((heq_oid (by simp)).trans
        (heq_of_eq (otensor_oid_oid laws (I₁.map base) (I₂.map base))).symm) HEq.rfl).trans ?_
      exact heq_otensor_assoc _ _ _
    · refine (heq_ocast _ _ _).trans ?_
      refine HEq.trans ?_ (heq_otensor rfl rfl rfl (by simp [nflat, revDual_append]) HEq.rfl
        (heq_ocast _ _ _)).symm
      refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor_assoc _ _ _) HEq.rfl).trans ?_
      exact heq_otensor_assoc _ _ _
  have hL : HEq (ocomp laws (W.wcap base (I₁ ++ I₂) B) (otensor laws (otensor laws (W.pathChart Ch (I₁ ++ I₂))
      (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base))))
      (ocomp laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws (oid laws (I₂.map base))
          (W.wcapK base (I₁ ++ I₂) B))
        (ocast R (u' := ((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++ (I₁ ++ I₂).map base)
        (v' := I₂.map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++ (I₁ ++ I₂).map base))) rfl
            (by simp [nflat, revDual_append])
        (otensor laws (otensor laws (ocomp laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base))))
            (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))) (oid laws (W.wword B))) (oid laws
            ((I₁ ++ I₂).map base))))))
        (ocast R (u' := ((W.wword (I₁.map Ch.ty) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++ (I₁ ++ I₂).map base)
        (v' := I₁.map base ++ (((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++
            (I₁ ++ I₂).map base)) rfl (by simp)
        (otensor laws (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pathChart Ch I₁) (oid laws
            (W.wword (I₂.map Ch.ty))))) (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base))))) := by
    have hX' : HEq (otensor laws (otensor laws (W.pathChart Ch (I₁ ++ I₂)) (oid laws (W.wword B))) (oid laws
        ((I₁ ++ I₂).map base)))
        (ocomp laws (ocast R (v' := (I₁ ++ I₂).map base ++ (R.revDual ((I₁ ++ I₂).map base) ++ (W.wword B ++
            (I₁ ++ I₂).map base))) rfl
          (by simp [nflat, revDual_append]) (otensor laws (otensor laws (otensor laws (oid laws (I₁.map base))
              (ocomp laws (otensor laws (W.pathChart Ch I₂) (oid laws (R.revDual (I₁.map base)))) (oadj laws
              (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base)))))) (oid laws (W.wword B))) (oid laws
              ((I₁ ++ I₂).map base)))) (otensor laws (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws
              (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty))))) (oid laws (W.wword B))) (oid laws
              ((I₁ ++ I₂).map base)))) :=
      hX.trans (heq_ocomp rfl rfl (by simp [nflat, revDual_append]) (heq_ocast _ _ _).symm HEq.rfl)
    refine (heq_ocomp (by simp [wword]) (by simp [nflat, revDual_append]) (by simp) (heq_wcap_wcapK (I₁ ++ I₂) B)
      hX').trans ?_
    rw [ocomp_assoc laws]
    exact heq_ocomp rfl (by simp) (by simp) hY (heq_ocast _ _ _).symm
  -- the right side: the cap of the second part after the cap of the first, beside the physical letters of the first
  have hW1 : HEq (ocomp laws (W.wcap base I₁ (I₂.map Ch.ty ++ B)) (otensor laws (otensor laws (W.pathChart Ch I₁)
      (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws (I₁.map base)))) (ocomp laws (otensor laws (oid laws
      (I₁.map base)) (ocomp laws (otensor laws (oid laws (W.wword (I₂.map Ch.ty))) (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base)))))) (ocast R (v' := I₁.map base ++ (R.revDual (I₁.map base) ++
            (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base))) rfl (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws
            (I₁.map base))))) :=
    heq_ocomp rfl (by simp [nflat]) (by simp [wword]) ((heq_wcap_wcapK I₁ (I₂.map Ch.ty ++ B)).trans
      (heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl (wcapK_wappend hW I₁ (I₂.map Ch.ty) B)))
      (heq_ocast _ _ _).symm
  have hZ : HEq (ocomp laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (W.wcap base I₂ B) (otensor laws
      (otensor laws (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base)))))
        (ocast R (v' := I₁.map base ++ ((W.wword (I₂.map Ch.ty) ++ W.wword B) ++ I₂.map base)) rfl (by simp)
          (otensor laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws (oid laws (W.wword
              (I₂.map Ch.ty))) (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base)))))) (oid laws (I₂.map base)))))
      (otensor laws (oid laws (I₁.map base)) (ocomp laws (ocomp laws (W.wcap base I₂ B) (otensor laws (otensor laws
          (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base)))) (otensor laws (ocomp laws
          (otensor laws (oid laws (W.wword (I₂.map Ch.ty))) (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base))))) (oid laws (I₂.map base))))) := by
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))).trans ?_
    exact heq_of_eq (WholeLifts.otensor_oid_ocomp _ _ _ hwE2).symm
  have hR : HEq (ocomp laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (W.wcap base I₂ B) (otensor laws
      (otensor laws (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base)))))
        (ocast R rfl (by simp [wword]) (otensor laws (ocomp laws (W.wcap base I₁ (I₂.map Ch.ty ++ B)) (otensor laws
            (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws (I₁.map base))))
            (oid laws (I₂.map base)))))
      (ocomp laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (ocomp laws (W.wcap base I₂ B) (otensor laws
          (otensor laws (W.pathChart Ch I₂) (oid laws (W.wword B))) (oid laws (I₂.map base)))) (otensor laws
          (ocomp laws (otensor laws (oid laws (W.wword (I₂.map Ch.ty))) (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base))))) (oid laws (I₂.map base))))) (ocast R (v' := I₁.map base ++
            ((R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
        (otensor laws (ocast R (v' := I₁.map base ++ (R.revDual (I₁.map base) ++ (W.wword
            (I₂.map Ch.ty ++ B) ++ I₁.map base))) rfl (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws
            (I₁.map base)))) (oid laws (I₂.map base))))) := by
    have hF : HEq (ocast R (v' := I₁.map base ++ ((W.wword (I₂.map Ch.ty) ++ W.wword B) ++ I₂.map base)) rfl
        (by simp [wword])
          (otensor laws (ocomp laws (W.wcap base I₁ (I₂.map Ch.ty ++ B)) (otensor laws (otensor laws
              (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws (I₁.map base)))) (oid laws
              (I₂.map base))))
        (ocomp laws (ocast R (v' := I₁.map base ++ ((W.wword (I₂.map Ch.ty) ++ W.wword B) ++ I₂.map base)) rfl (by simp)
          (otensor laws (otensor laws (oid laws (I₁.map base)) (ocomp laws (otensor laws (oid laws (W.wword
              (I₂.map Ch.ty))) (W.wcapK base I₁ B))
      (ocast R (u' := R.revDual (I₁.map base) ++ (W.wword (I₂.map Ch.ty ++ B) ++ I₁.map base)) (v' := W.wword
          (I₂.map Ch.ty) ++ (R.revDual (I₁.map base) ++ (W.wword B ++ I₁.map base)))
        (by simp [wword]) (by simp) (otensor laws (oadj laws (W.passPhysWord (I₂.map Ch.ty) (R.revDual (I₁.map base))))
            (oid laws (W.wword B ++ I₁.map base)))))) (oid laws (I₂.map base))))
          (otensor laws (ocast R (v' := I₁.map base ++ (R.revDual (I₁.map base) ++ (W.wword
              (I₂.map Ch.ty ++ B) ++ I₁.map base))) rfl (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws
            (I₁.map base)))) (oid laws (I₂.map base)))) := by
      rw [ocomp_ocast_rfl_left, ← tensor_post _ _ hP1c]
      exact (heq_ocast _ _ _).trans ((heq_otensor (by simp) (by simp [wword]) rfl rfl hW1 HEq.rfl).trans
        (heq_ocast _ _ _).symm)
    refine (heq_ocomp rfl rfl rfl HEq.rfl hF).trans ?_
    rw [ocomp_assoc laws]
    exact heq_ocomp rfl (by simp) rfl hZ (heq_ocast _ _ _).symm
  -- the physical letters of the first part on both sides
  have hPL1 : HEq (ocast R (u' := ((W.wword (I₁.map Ch.ty) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++
      (I₁ ++ I₂).map base)
        (v' := I₁.map base ++ (((R.revDual (I₁.map base) ++ W.wword (I₂.map Ch.ty)) ++ W.wword B) ++
            (I₁ ++ I₂).map base)) rfl (by simp)
        (otensor laws (otensor laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (W.pathChart Ch I₁) (oid laws
            (W.wword (I₂.map Ch.ty))))) (oid laws (W.wword B))) (oid laws ((I₁ ++ I₂).map base)))) (otensor laws
            (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty) ++ (W.wword B ++ (I₁ ++ I₂).map base)))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor (by simp) (by simp) rfl rfl (heq_ocast _ _ _)
      HEq.rfl) HEq.rfl).trans ?_
    refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor_assoc _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
    rw [otensor_oid_oid laws, otensor_oid_oid laws]
    exact heq_oid (by simp)
  have hPL2 : HEq (ocast R (v' := I₁.map base ++ ((R.revDual (I₁.map base) ++ (W.wword
      (I₂.map Ch.ty ++ B) ++ I₁.map base)) ++ I₂.map base)) rfl (by simp)
        (otensor laws (ocast R (v' := I₁.map base ++ (R.revDual (I₁.map base) ++ (W.wword
            (I₂.map Ch.ty ++ B) ++ I₁.map base))) rfl (by simp [nflat])
        (otensor laws (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword (I₂.map Ch.ty ++ B)))) (oid laws
            (I₁.map base)))) (oid laws (I₂.map base)))) (otensor laws (W.pathChart Ch I₁) (oid laws (W.wword
            (I₂.map Ch.ty ++ B) ++ (I₁.map base ++ I₂.map base)))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by simp) (by simp [nflat]) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor (by simp) (by simp) rfl rfl (heq_otensor_assoc _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
    rw [otensor_oid_oid laws, otensor_oid_oid laws]
    exact heq_oid (by simp)
  refine hL.trans (HEq.trans ?_ hR.symm)
  exact heq_ocomp (by simp [wword]) (by simp [wword]) (by simp)
    (heq_otensor rfl rfl (by simp [wword]) (by simp) HEq.rfl
      ((wE_tail_left hW hC I₁ I₂ B).trans (wE_tail_right hW hC I₁ I₂ B).symm))
    (hPL1.trans ((heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (heq_oid (by simp [wword]))).trans
      hPL2.symm))

end Split

section Readers

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
variable (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))
include hW hC hrb

/-- **The readers of a path before its cap are absorbed by the chart**: on the chart of the path, the readers of the
path on the physical letters entering the cap act as the identity. -/
theorem capChart_reader (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (I : List (Fin p)) (M V : List W.T) {G : R.OMap (W.wword M ++ I.map base) (I.map base ++ W.wword V)}
    (hG : R.OBimod laws G) :
    ocomp laws (ocomp laws (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
      (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
        (otensor laws (oid laws (R.nflat base I))
          (ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword V))) G))))
      (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base))) =
    ocomp laws (ocomp laws (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
      (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
        (otensor laws (oid laws (R.nflat base I)) G)))
      (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base))) := by
  have hΘ := obimod_readerWord_of laws hrb I
  have hm := obimod_mateWord laws hrb I
  have hP := obimod_pathChart hW hC I
  have hcV : R.OBimod laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))) :=
    obimod_otensor (obimod_capWord laws _) (obimod_oid laws _)
  have hΘV : R.OBimod laws (otensor laws (readerWord laws rd I) (oid laws (W.wword V))) :=
    obimod_otensor hΘ (obimod_oid laws _)
  have hMt : R.OBimod laws (ocast R (nflat_map base I) (nflat_map base I)
      (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hm)
  -- the readers before the cap are the mates of the readers on the dual letters
  have key : ocomp laws (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
      (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
        (otensor laws (oid laws (R.nflat base I)) (otensor laws (readerWord laws rd I) (oid laws (W.wword V))))) =
    ocomp laws (otensor laws (oid laws (I.map base))
        (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
      (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
        (otensor laws (ocast R (nflat_map base I) (nflat_map base I)
          (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) (oid laws (I.map base ++ W.wword V)))) := by
    have h1Θ : R.OLin laws (otensor laws (oid laws (R.revDual (I.map base))) (readerWord laws rd I)) :=
      (obimod_otensor (obimod_oid laws _) hΘ).2.2
    have hm1 : R.OLin laws (otensor laws (mateWord laws rd I) (oid laws (I.map base))) :=
      (obimod_otensor hm (obimod_oid laws _)).2.2
    have e1 : HEq (ocomp laws (otensor laws (oid laws (I.map base))
          (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
        (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
          (otensor laws (oid laws (R.nflat base I)) (otensor laws (readerWord laws rd I) (oid laws (W.wword V))))))
        (otensor laws (oid laws (I.map base)) (otensor laws (ocomp laws (capWord laws (I.map base))
          (otensor laws (oid laws (R.revDual (I.map base))) (readerWord laws rd I))) (oid laws (W.wword V)))) := by
      rw [tensor_post _ _ h1Θ, WholeLifts.otensor_oid_ocomp _ _ _ hcV]
      refine heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl ?_
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (by simp) (by simp) rfl rfl
        (heq_of_eq (otensor_oid_oid laws (I.map base) (R.revDual (I.map base)))).symm HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      exact heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_otensor_assoc _ _ _).symm
    have e2 : HEq (ocomp laws (otensor laws (oid laws (I.map base))
          (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))
        (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
          (otensor laws (ocast R (nflat_map base I) (nflat_map base I)
            (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) (oid laws (I.map base ++ W.wword V)))))
        (otensor laws (oid laws (I.map base)) (otensor laws (ocomp laws (capWord laws (I.map base))
          (otensor laws (mateWord laws rd I) (oid laws (I.map base)))) (oid laws (W.wword V)))) := by
      rw [tensor_post _ _ hm1, WholeLifts.otensor_oid_ocomp _ _ _ hcV]
      refine heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl ?_
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (nflat_map base I).symm (nflat_map base I).symm rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
      exact (heq_otensor rfl rfl rfl rfl HEq.rfl
        (heq_of_eq (otensor_oid_oid laws (I.map base) (W.wword V))).symm).trans (heq_otensor_assoc _ _ _).symm
    exact eq_of_heq (e1.trans ((heq_of_eq (congrArg (fun K => otensor laws (oid laws (I.map base))
      (otensor laws K (oid laws (W.wword V)))) (capWord_mateWord snake hrb I))).trans e2.symm))
  -- the mates pass the map `G` and are absorbed by the chart
  have eG : ocomp laws (otensor laws (ocast R (nflat_map base I) (nflat_map base I)
        (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) (oid laws (I.map base ++ W.wword V)))
      (otensor laws (oid laws (R.nflat base I)) G) =
      ocomp laws (otensor laws (oid laws (R.nflat base I)) G)
        (otensor laws (ocast R (nflat_map base I) (nflat_map base I)
          (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) (oid laws (W.wword M ++ I.map base))) := by
    rw [ocomp_otensor_oid_oid_otensor _ _ hG, ocomp_oid_otensor_otensor_oid _ _ hMt hG]
  have eP : ocomp laws (otensor laws (ocast R (nflat_map base I) (nflat_map base I)
        (otensor laws (oid laws (I.map base)) (mateWord laws rd I))) (oid laws (W.wword M ++ I.map base)))
      (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base))) =
      otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)) := by
    rw [← tensor_post _ _ hP.2.2, mateWord_pathChart hW hC hrb hR hri snake I]
  conv_lhs => rw [WholeLifts.otensor_oid_ocomp _ _ _ hΘV, ← ocomp_ocast_rfl_left, ocomp_assoc laws, key,
    ← ocomp_assoc laws (otensor laws (oid laws (I.map base))
      (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V)))),
    ocomp_ocast_rfl_left, eG, ← ocomp_ocast_rfl_left, ocomp_assoc laws,
    ← ocomp_assoc laws _ _ (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base))), eP]

/-- **The wires passing the readers of the path as a map `g` carry it out of the cap** (Section 15): for maps
`y, g : H_M → H_V` with `rpass_I (y ⊗ Θ_I) = (Θ_I ⊗ g) rpass_I`, the cap of the path after the chart beside `y` is `g`
after the cap of the path after the chart. -/
theorem wcap_transport (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (I : List (Fin p)) (M V : List W.T) {g y : R.OMap (W.wword M) (W.wword V)} (hg : R.OBimod laws g)
    (hy : R.OBimod laws y)
    (hspec : ocomp laws (W.rpassWord rd I V) (otensor laws y (readerWord laws rd I)) =
      ocomp laws (otensor laws (readerWord laws rd I) g) (W.rpassWord rd I M)) :
    ocomp laws (W.wcap base I V) (otensor laws (otensor laws (W.pathChart Ch I) y) (oid laws (I.map base))) =
      ocomp laws (otensor laws (oid laws (I.map base)) g)
        (ocomp laws (W.wcap base I M) (otensor laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword M)))
          (oid laws (I.map base)))) := by
  have hΘ := obimod_readerWord_of laws hrb I
  have hΘi := readerWord_idem_of laws hrb hri I
  have hP := obimod_pathChart hW hC I
  have hpV := obimod_passPhysWord hW V (I.map base)
  have hpM := obimod_passPhysWord hW M (I.map base)
  have hcap := obimod_capWord laws (I.map base)
  have hcV : R.OBimod laws (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))) :=
    obimod_otensor hcap (obimod_oid laws _)
  have hyT : R.OBimod laws (otensor laws y (oid laws (I.map base))) := obimod_otensor hy (obimod_oid laws _)
  have h1g : R.OBimod laws (otensor laws (oid laws (I.map base)) g) := obimod_otensor (obimod_oid laws _) hg
  have h0g : R.OBimod laws (otensor laws (oid laws []) g) := obimod_otensor (obimod_oid laws _) hg
  have hG1 : R.OBimod laws (ocomp laws (W.passPhysWord V (I.map base)) (otensor laws y (oid laws
      (I.map base)))) := obimod_ocomp hpV hyT
  have hG2 : R.OBimod laws (ocomp laws (otensor laws (oid laws (I.map base)) g) (W.passPhysWord M
      (I.map base))) := obimod_ocomp h1g hpM
  -- the passages through the readers
  have e1 : ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword V))) (ocomp laws (W.passPhysWord V
      (I.map base)) (otensor laws y (oid laws (I.map base)))) =
      ocomp laws (W.rpassWord rd I V) (otensor laws y (readerWord laws rd I)) := by
    rw [rpassWord_eq hW hrb, ← ocomp_oid_otensor_otensor_oid _ _ hy hΘ, ← ocomp_assoc laws,
      ocomp_assoc laws (W.passPhysWord V (I.map base)), passPhysWord_readerWord hW hR hrb V I, ← ocomp_assoc laws,
      ocomp_assoc laws (otensor laws (readerWord laws rd I) (oid laws (W.wword V)))
        (otensor laws (readerWord laws rd I) (oid laws (W.wword V))),
      otensor_ocomp_obimod laws _ _ _ _ hΘ (obimod_oid laws _), hΘi, ocomp_oid_right]
  have e2 : ocomp laws (otensor laws (readerWord laws rd I) g) (W.rpassWord rd I M) =
      ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword V))) (ocomp laws (otensor laws (oid laws
          (I.map base)) g) (W.passPhysWord M (I.map base))) := by
    rw [rpassWord_eq hW hrb, ocomp_assoc laws, ocomp_assoc laws, otensor_ocomp_obimod laws _ _ _ _ hΘ hg, hΘi,
      ocomp_oid_right, ocomp_otensor_oid_oid_otensor _ _ hg]
  have hmid : (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
      (oid laws (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl
      (by simp [nflat]) (otensor laws (oid laws (R.nflat base I)) (ocomp laws (W.passPhysWord V (I.map base))
      (otensor laws y (oid laws (I.map base))))))) (otensor laws (W.pathChart Ch I) (oid laws
      (W.wword M ++ I.map base)))) =
      (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base)) (oid laws
          (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl
          (by simp [nflat]) (otensor laws (oid laws (R.nflat base I)) (ocomp laws (otensor laws (oid laws
          (I.map base)) g) (W.passPhysWord M (I.map base)))))) (otensor laws (W.pathChart Ch I) (oid laws
          (W.wword M ++ I.map base)))) := by
    rw [← capChart_reader hW hC hrb hR hri snake I M V hG1, e1, hspec, e2,
      capChart_reader hW hC hrb hR hri snake I M V hG2]
  -- the left side in the form of the absorption
  have hLT : HEq (ocomp laws (W.wcap base I V) (otensor laws (otensor laws (W.pathChart Ch I) y)
      (oid laws (I.map base)))) (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws
          (capWord laws (I.map base)) (oid laws (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual
          (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat]) (otensor laws (oid laws (R.nflat base I))
          (ocomp laws (W.passPhysWord V (I.map base)) (otensor laws y (oid laws (I.map base))))))) (otensor laws
          (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) := by
    have hZ : HEq (otensor laws (otensor laws (W.pathChart Ch I) y) (oid laws (I.map base)))
        (ocomp laws (otensor laws (oid laws (R.nflat base I)) (otensor laws y (oid laws (I.map base)))) (otensor laws
            (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) :=
      (heq_otensor_assoc _ _ _).trans (heq_of_eq (ocomp_oid_otensor_otensor_oid _ _ hP hyT).symm)
    have e : ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
        (oid laws (W.wword V))))
        (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
            (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord V (I.map base)))))
        (ocomp laws (otensor laws (oid laws (R.nflat base I)) (otensor laws y (oid laws (I.map base)))) (otensor laws
            (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) =
        (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
            (oid laws (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual
            (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat]) (otensor laws (oid laws (R.nflat base I))
            (ocomp laws (W.passPhysWord V (I.map base)) (otensor laws y (oid laws (I.map base))))))) (otensor laws
            (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) := by
      conv_lhs => rw [ocomp_assoc laws, ← ocomp_assoc laws (otensor laws (oid laws (I.map base)) (otensor laws
          (capWord laws (I.map base)) (oid laws (W.wword V)))), ocomp_ocast_rfl_left,
        ← WholeLifts.otensor_oid_ocomp _ _ _ hpV]
    unfold wcap
    exact (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) hZ).trans (heq_of_eq e)
  -- the right side in the form of the absorption
  have hRT : HEq (ocomp laws (otensor laws (oid laws (I.map base)) g)
        (ocomp laws (W.wcap base I M) (otensor laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword M)))
          (oid laws (I.map base))))) (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws
              (capWord laws (I.map base)) (oid laws (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual
              (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat]) (otensor laws (oid laws
              (R.nflat base I)) (ocomp laws (otensor laws (oid laws (I.map base)) g) (W.passPhysWord M
              (I.map base)))))) (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) := by
    have hZ : HEq (otensor laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword M))) (oid laws (I.map base)))
        (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base))) :=
      (heq_otensor_assoc _ _ _).trans (heq_otensor rfl rfl rfl rfl HEq.rfl
        (heq_of_eq (otensor_oid_oid laws (W.wword M) (I.map base))))
    have eCap : ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (oid laws []) g)) (otensor laws
        (oid laws (I.map base)) (otensor laws (capWord laws (I.map base)) (oid laws (W.wword M)))) =
        ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base)) (oid laws
            (W.wword V)))) (otensor laws (oid laws (I.map base))
          (otensor laws (oid laws (R.revDual (I.map base) ++ I.map base)) g)) := by
      rw [← WholeLifts.otensor_oid_ocomp _ _ _ h0g, ← WholeLifts.otensor_oid_ocomp _ _ _ hcV,
        ocomp_oid_otensor_otensor_oid _ _ hcap hg, ocomp_otensor_oid_oid_otensor _ _ hg]
    have hGG : HEq (otensor laws (oid laws (I.map base)) (otensor laws (oid laws (R.revDual (I.map base) ++ I.map base))
        g)) (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) g)) := by
      refine (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ((heq_otensor rfl rfl rfl rfl
        (heq_of_eq (otensor_oid_oid laws (R.revDual (I.map base)) (I.map base))).symm HEq.rfl).trans
          (heq_otensor_assoc _ _ _))).trans ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      exact heq_otensor (by simp [nflat]) (by simp [nflat]) rfl rfl
        ((heq_of_eq (otensor_oid_oid laws (I.map base) (R.revDual (I.map base)))).trans (heq_oid rfl)) HEq.rfl
    have eTail : HEq (ocomp laws (otensor laws (oid laws (I.map base))
          (otensor laws (oid laws (R.revDual (I.map base) ++ I.map base)) g))
          (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword M)) rfl (by simp [nflat])
              (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord M (I.map base)))))
        (ocast R (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat])
            (otensor laws (oid laws (R.nflat base I)) (ocomp laws (otensor laws (oid laws (I.map base)) g)
            (W.passPhysWord M (I.map base))))) := by
      rw [WholeLifts.otensor_oid_ocomp _ _ _ h1g, ← ocomp_ocast_rfl_left]
      exact heq_ocomp (by simp [nflat]) (by simp [nflat]) rfl ((hGG.trans (heq_ocast _ _ _).symm)) (heq_ocast _ _ _)
    have e : HEq (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (oid laws []) g))
        (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
            (oid laws (W.wword M)))) (ocast R (v' := I.map base ++ ((R.revDual
            (I.map base) ++ I.map base) ++ W.wword M)) rfl (by simp [nflat]) (otensor laws (oid laws (R.nflat base I))
            (W.passPhysWord M (I.map base))))) (otensor laws (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))))
        (ocomp laws (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
            (oid laws (W.wword V)))) (ocast R (v' := I.map base ++ ((R.revDual
            (I.map base) ++ I.map base) ++ W.wword V)) rfl (by simp [nflat]) (otensor laws (oid laws (R.nflat base I))
            (ocomp laws (otensor laws (oid laws (I.map base)) g) (W.passPhysWord M (I.map base)))))) (otensor laws
            (W.pathChart Ch I) (oid laws (W.wword M ++ I.map base)))) := by
      rw [ocomp_assoc laws, ocomp_assoc laws, eCap, ← ocomp_assoc laws (otensor laws (oid laws (I.map base))
          (otensor laws (capWord laws (I.map base)) (oid laws (W.wword V))))]
      exact heq_ocomp rfl rfl rfl (heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl eTail) HEq.rfl
    unfold wcap
    refine HEq.trans ?_ e
    exact heq_ocomp (by simp) (by simp) (by simp)
      (heq_otensor rfl rfl (by simp) (by simp) HEq.rfl (heq_of_eq (oid_nil_otensor laws g hg.1)).symm)
      (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) hZ)
  exact eq_of_heq (hLT.trans ((heq_of_eq hmid).trans hRT.symm))

end Readers

section Path

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

variable (hW : W.Laws) {Ch : W.LocalCharts rd} (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd a))

omit hW hC hrb in
/-- The action of the wires on a right-linear map is the action on the identity of the charted wires after it. -/
theorem wactW_eq_wE (A : List W.T) (I : List (Fin p)) (B : List W.T)
    {z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)} (hz : R.OLin laws z) :
    W.wactW Ch A I B z = ocomp laws (ocomp laws (W.wcap base I B) (otensor laws (otensor laws (W.pathChart Ch I)
      (oid laws (W.wword B))) (oid laws (I.map base)))) (otensor laws z (oid laws (I.map base))) := by
  unfold wactW
  rw [tensor_post _ _ hz, ocomp_assoc laws]

include hW hC in
/-- The whole-lift wire action of an opened linear map is opened linear. -/
theorem olin_wactW (A : List W.T) (I : List (Fin p)) (B : List W.T)
    {z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword B)} (hz : R.OLin laws z) :
    R.OLin laws (W.wactW Ch A I B z) :=
  olin_ocomp (obimod_wcap hW I B).2.2 (olin_otensor (olin_ocomp (obimod_otensor (obimod_pathChart hW hC I)
    (obimod_oid laws _)).2.2 hz) (olin_oid _))

include hW hC hrb in
/-- **The wires passing the readers of the first part as a map `g` carry it out of the action** (Section 15). -/
theorem wactW_transport (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (A : List W.T) (I : List (Fin p)) (M V : List W.T) {z : R.OMap (W.wword A) (W.wword (I.map Ch.ty) ++ W.wword M)}
    (hz : R.OLin laws z) {g y : R.OMap (W.wword M) (W.wword V)} (hg : R.OBimod laws g) (hy : R.OBimod laws y)
    (hspec : ocomp laws (W.rpassWord rd I V) (otensor laws y (readerWord laws rd I)) =
      ocomp laws (otensor laws (readerWord laws rd I) g) (W.rpassWord rd I M)) :
    W.wactW Ch A I V (ocomp laws (otensor laws (oid laws (W.wword (I.map Ch.ty))) y) z) =
      ocomp laws (otensor laws (oid laws (I.map base)) g) (W.wactW Ch A I M z) := by
  unfold wactW
  rw [ocomp_assoc laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword V))), ocomp_otensor_oid_oid_otensor _ _ hy,
    tensor_post _ _ hz, tensor_post _ _ hz, ocomp_assoc laws (W.wcap base I V),
    wcap_transport hW hC hrb hR hri snake I M V hg hy hspec]
  simp only [ocomp_assoc]

include hW hC hrb in
/-- **The cut law at the whole lifts** (Section 15): for a map `g : H_M → H_{I₂} H_B` and a map `y`
passing the readers of `I₁` as `g`, the action on `I₁ I₂` of `(1_{H_{I₁}} ⊗ y) z₁` is the action of `z₁` on `I₁`, the
wires `M` leaving, followed by the action of `g` on `I₂`. -/
theorem wactW_append (hR : W.ReaderLaws rd) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (A : List W.T) (I₁ I₂ : List (Fin p)) (M B : List W.T)
    {z₁ : R.OMap (W.wword A) (W.wword (I₁.map Ch.ty) ++ W.wword M)}
    {g y : R.OMap (W.wword M) (W.wword (I₂.map Ch.ty ++ B))} (hz₁ : R.LeftLinear z₁ ∧ R.OLin laws z₁)
    (hg : R.OBimod laws g) (hy : R.OBimod laws y)
    (hspec : ocomp laws (W.rpassWord rd I₁ (I₂.map Ch.ty ++ B)) (otensor laws y (readerWord laws rd I₁)) =
      ocomp laws (otensor laws (readerWord laws rd I₁) g) (W.rpassWord rd I₁ M)) :
    W.wactW Ch A (I₁ ++ I₂) B (ocast R rfl (by simp [wword])
        (ocomp laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) z₁)) =
      ocast R (by simp) (by simp)
        (ocomp laws (otensor laws (oid laws (I₁.map base)) (W.wactW Ch M I₂ B (ocast R rfl (by simp [wword]) g)))
          (ocast R rfl (List.append_assoc _ _ _)
            (otensor laws (W.wactW Ch A I₁ M z₁) (oid laws (I₂.map base))))) := by
  have hz := hz₁.2
  have hP2 := obimod_pathChart hW hC I₂
  have h1y : R.OBimod laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) :=
    obimod_otensor (obimod_oid laws _) hy
  have hζ : R.OLin laws (ocomp laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) z₁) := olin_ocomp h1y.2.2 hz
  have hζT : R.OLin laws (otensor laws (ocomp laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) z₁)
      (oid laws (I₁.map base))) := olin_otensor hζ (olin_oid _)
  have hgc : R.OLin laws (ocast R rfl (by simp [wword]) g :
      R.OMap (W.wword M) (W.wword (I₂.map Ch.ty) ++ W.wword B)) := olin_ocast _ _ hg.2.2
  have hwE2 : R.OBimod laws (ocomp laws (W.wcap base I₂ B) (otensor laws (otensor laws (W.pathChart Ch I₂)
      (oid laws (W.wword B))) (oid laws (I₂.map base)))) :=
    obimod_ocomp (obimod_wcap hW I₂ B) (obimod_otensor (obimod_otensor hP2 (obimod_oid laws _)) (obimod_oid laws _))
  have hW1 := olin_wactW hW hC A I₁ M hz
  have hT := wactW_transport hW hC hrb hR hri snake A I₁ M (I₂.map Ch.ty ++ B) hz hg hy hspec
  rw [wactW_eq_wE A (I₁ ++ I₂) B (olin_ocast _ _ hζ), wactW_eq_wE M I₂ B hgc,
    WholeLifts.otensor_oid_ocomp _ _ _ hwE2]
  apply eq_of_heq
  -- the left side, split
  have hZ : HEq (otensor laws (ocast R (v' := W.wword ((I₁ ++ I₂).map Ch.ty) ++ W.wword B) rfl (by simp [wword])
        (ocomp laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) z₁)) (oid laws ((I₁ ++ I₂).map base)))
      (otensor laws (otensor laws (ocomp laws (otensor laws (oid laws (W.wword (I₁.map Ch.ty))) y) z₁)
        (oid laws (I₁.map base))) (oid laws (I₂.map base))) := by
    refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
    exact heq_otensor rfl (by simp [wword]) (by simp) (by simp) (heq_ocast _ _ _)
      ((heq_oid (by simp)).trans (heq_of_eq (otensor_oid_oid laws (I₁.map base) (I₂.map base))).symm)
  refine (heq_ocomp (by simp) (by simp [wword]) (by simp) (wE_split hW hC I₁ I₂ B) hZ).trans ?_
  rw [← ocomp_assoc laws, ocomp_ocast_rfl_left, ← tensor_post _ _ hζT, ← wactW_eq_wE A I₁ (I₂.map Ch.ty ++ B) hζ, hT,
    tensor_post _ _ hW1]
  refine HEq.trans ?_ (heq_ocast _ _ _).symm
  rw [← ocomp_assoc laws]
  refine heq_ocomp rfl rfl rfl HEq.rfl ?_
  refine (heq_ocast _ _ _).trans ?_
  have hG : HEq (otensor laws (oid laws (I₁.map base)) (otensor laws (ocast R rfl (by simp [wword]) g :
      R.OMap (W.wword M) (W.wword (I₂.map Ch.ty) ++ W.wword B)) (oid laws (I₂.map base))))
      (otensor laws (otensor laws (oid laws (I₁.map base)) g) (oid laws (I₂.map base))) :=
    (heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl (heq_otensor rfl (by simp [wword]) rfl rfl (heq_ocast _ _ _)
      HEq.rfl)).trans (heq_otensor_assoc _ _ _).symm
  exact (heq_ocomp rfl (by simp) (by simp [wword]) hG (heq_ocast _ _ _)).symm

end Path

/-- The square of the readers carried along an equality of the target word. -/
theorem rpass_spec_congr {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base} {Lw : List (Fin p)}
    {U V V' : List W.T} (hV : V = V') {f y : R.OMap (W.wword U) (W.wword V)}
    (h : ocomp laws (W.rpassWord rd Lw V) (otensor laws y (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) f) (W.rpassWord rd Lw U)) :
    ocomp laws (W.rpassWord rd Lw V') (otensor laws (ocast R rfl (congrArg W.wword hV) y) (readerWord laws rd Lw)) =
      ocomp laws (otensor laws (readerWord laws rd Lw) (ocast R rfl (congrArg W.wword hV) f))
        (W.rpassWord rd Lw U) := by
  subst hV
  exact h

variable {S : VerShared R laws} {rd₀ : R.PieceReaders S.base} {Ch : W.LocalCharts rd₀}

/-- **The cut law of the opened action in the family of the atoms** (Section 15): along a word
`I₁` reaching the atom `j` from the atom `i`, for a bimodule map `z₁` and a neutral map `g` at `j`, the action on
`I₁ I₂` of `(1 ⊗ τ g) z₁` is the action of `z₁` on `I₁` followed by the action of `g` on `I₂`, cut by `i`; the
readers of the charts being self-adjoint idempotent bimodule maps. -/
theorem phaseWire_cutLaws {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (hra : ∀ a, oadj laws (rd₀ a) = rd₀ a)
    (snake : R.Snake) : (phaseWire S Ch c₀).CutLaws (atomFamily S Ch c₀ hW hsplit hclose ρ hρ) where
  wact_append i I₁ j hij W₁ Wm I₂ W₂ z₁ g hz₁ hg := by
    have hg' := mem_neutralAtSpan.mp hg
    have hk : W.trm rd₀ i.1 I₁ = some j.1 := trmBelow_some hclose hij
    obtain ⟨hneu, -, hspec⟩ := transportPath_gap hW hrb hri hR hra snake hC I₁ hk hg'.1 hg'.2
    have hV : (I₂ ++ W₂).map Ch.ty = I₂.map Ch.ty ++ W₂.map Ch.ty := by simp
    have key := wactW_append hW hC hrb hR hri snake (W₁.map Ch.ty) I₁ I₂ (Wm.map Ch.ty) (W₂.map Ch.ty)
      (z₁ := ocast R (phaseAction_nw S Ch c₀ W₁) (phaseAction_nw_append S Ch c₀ I₁ Wm) z₁)
      ⟨leftLinear_ocast _ _ hz₁.1, olin_ocast _ _ hz₁.2.2⟩ (obimod_ocast rfl (congrArg W.wword hV) hg'.1.1)
      (obimod_ocast rfl (congrArg W.wword hV) hneu.1) (rpass_spec_congr hV hspec)
    refine congrArg (ocut R _) (eq_of_heq ?_)
    refine HEq.trans ?_ ((heq_of_eq key).trans ?_)
    · show HEq (W.wactW Ch (W₁.map Ch.ty) (I₁ ++ I₂) (W₂.map Ch.ty) _) _
      refine heq_of_eq (congrArg (W.wactW Ch (W₁.map Ch.ty) (I₁ ++ I₂) (W₂.map Ch.ty)) (eq_of_heq ?_))
      refine (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm))
      refine heq_ocomp rfl (phaseAction_nw_append S Ch c₀ I₁ Wm) (by rw [phaseAction_nw_append]; simp [wword]) ?_
        (heq_ocast _ _ _).symm
      unfold PhaseWire.idTensor
      exact (heq_ocast _ _ _).trans (heq_otensor rfl rfl rfl (by rw [phaseAction_nw_append]; simp [wword]) HEq.rfl
        (heq_ocast _ _ _).symm)
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      refine heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl ?_) HEq.rfl
      show HEq _ (W.wactW Ch (Wm.map Ch.ty) I₂ (W₂.map Ch.ty) _)
      refine heq_of_eq (congrArg (W.wactW Ch (Wm.map Ch.ty) I₂ (W₂.map Ch.ty)) (eq_of_heq ?_))
      exact (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)

/-- **The cut law of the opened action in the family of the atoms at the readers cut by the corner**
(Section 15): the charts being those of the readers cut by `c₀`, a central self-adjoint idempotent, the cut
readers are self-adjoint idempotent bimodule maps when the readers are. -/
theorem phaseWire_cutLaws_cut {c₀ : R.Reg → L.K} (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ c₀)
    (ρ : ∀ i : AtomsBelow W c₀, W.AtomReading Ch.ty S.spin S.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hrd : ∀ a, rd₀ a = ocut R c₀ (S.reader a)) (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (S.reader a))
    (hri : ∀ a, ocomp laws (S.reader a) (S.reader a) = S.reader a) (hra : ∀ a, oadj laws (S.reader a) = S.reader a)
    (snake : R.Snake) (hc₀ : R.IsCentral c₀) (hc₀i : R.prod c₀ c₀ = c₀) (hc₀s : R.star c₀ = c₀) :
    (phaseWire S Ch c₀).CutLaws (atomFamily S Ch c₀ hW hsplit hclose ρ hρ) := by
  have hrb₀ : ∀ a, R.OBimod laws (rd₀ a) := fun a => by rw [hrd a]; exact obimod_cutReaders hc₀ hrb a
  have hri₀ : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a := fun a => by
    rw [hrd a]; exact cutReaders_idem hc₀ hc₀i hrb hri a
  have hra₀ : ∀ a, oadj laws (rd₀ a) = rd₀ a := fun a => by rw [hrd a]; exact cutReaders_adj hc₀ hrb hc₀s hra a
  exact phaseWire_cutLaws hW hsplit hclose ρ hρ hC hR hrb₀ hri₀ hra₀ snake

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
