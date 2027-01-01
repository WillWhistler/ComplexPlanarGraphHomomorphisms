module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeStructural
public import SymPlGH.Evaluation.Odd.Record.Bent.BentNeutralAct

/-!
# The passages of words of whole types through physical words

Lemma 15.16 (the projection rule for the readers on the targets of the passages; the passage of a
word by cabling), Lemma 15.17 (the passages respect the cups of the letters).

The passage of a word of whole types through a physical word is the cable, over the letters, of the passages of the
word through the letters (`passPhysWord`). The readers of the pieces pass the cabled passages (`passWord_reader`), the
cup of a letter passes the cabled passage through the letter and its dual (`passPhysWord_cup`), and the passage through
the reader word of a path is the cabled passage followed by the readers (`rpassWord_eq`).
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

variable (W) in
/-- **The passage of a word of whole types through a physical word**, by cabling over the letters. -/
def passPhysWord (U : List W.T) : ∀ w : List (Fin R.letters), R.OMap (W.wword U ++ w) (w ++ W.wword U)
  | [] => ocast R (by simp) (by simp) (oid laws (W.wword U))
  | c :: w => ocast R rfl (by simp)
      (ocomp laws (otensor laws (oid laws [c]) (passPhysWord U w))
        (ocast R (u' := W.wword U ++ (c :: w)) (v' := [c] ++ (W.wword U ++ w)) (by simp) (by simp)
          (otensor laws (W.passWord c U) (oid laws w))))

variable {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **The reader of a piece passes the passage of a whole type through its letter.** -/
theorem pass_reader' (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (t : W.T) (a : Fin p) :
    ocomp laws (W.pass t (base a)) (otensor laws (oid laws (W.word t)) (rd a)) =
      ocomp laws (otensor laws (rd a) (oid laws (W.word t))) (W.pass t (base a)) := by
  have h1 : ocomp laws (otensor laws (W.proj t) (oid laws [base a])) (otensor laws (oid laws (W.word t)) (rd a)) =
      otensor laws (W.proj t) (rd a) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hrd a).1]
  have h2 : ocomp laws (otensor laws (rd a) (oid laws (W.word t))) (otensor laws (oid laws [base a]) (W.proj t)) =
      otensor laws (rd a) (W.proj t) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ (hW.obimod_proj t).1]
  conv_lhs => rw [← hW.pass_proj t (base a)]
  rw [← ocomp_assoc, h1, hR.pass_reader, ← h2, ← ocomp_assoc, pass_range hW]

/-- The passage of `t :: U` past `c` is the passage of `U` beside the word of `t`, followed by the
    passage of `t`. -/
theorem heq_passWord_cons (c : Fin R.letters) (t : W.T) (U : List W.T) :
    HEq (W.passWord c (t :: U)) (ocomp laws (otensor laws (W.pass t c) (oid laws (W.wword U)))
      (ocast R (v' := (W.word t ++ [c]) ++ W.wword U) rfl (by simp)
        (otensor laws (oid laws (W.word t)) (W.passWord c U)))) := heq_ocast _ _ _

/-- **The reader of a piece passes the passage of a word of whole types through its letter.** -/
theorem passWord_reader (hW : W.Laws) (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (a : Fin p) :
    ∀ U : List W.T, ocomp laws (W.passWord (base a) U) (otensor laws (oid laws (W.wword U)) (rd a)) =
      ocomp laws (otensor laws (rd a) (oid laws (W.wword U))) (W.passWord (base a) U)
  | [] => by
    apply eq_of_heq
    have e1 : HEq (otensor laws (oid laws (W.wword [])) (rd a)) (rd a) := by
      show HEq (otensor laws (oid laws []) (rd a)) (rd a)
      rw [oid_nil_otensor laws _ (hrd a).1]
    have e2 : HEq (otensor laws (rd a) (oid laws (W.wword []))) (rd a) := by
      show HEq (otensor laws (rd a) (oid laws [])) (rd a)
      rw [otensor_oid_nil laws _ (hrd a).1]
      exact heq_ocast _ _ _
    have e3 : HEq (W.passWord (base a) []) (oid laws [base a]) := heq_ocast _ _ _
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e3 e1).trans
      (HEq.trans ?_ (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) e2 e3).symm)
    rw [ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right]
  | t :: U => by
    have ih := passWord_reader hW hR hrd a U
    set X := otensor laws (W.pass t (base a)) (oid laws (W.wword U)) with hX
    set Y := ocast R (v' := (W.word t ++ [base a]) ++ W.wword U) rfl (by simp)
      (otensor laws (oid laws (W.word t)) (W.passWord (base a) U)) with hY
    have hR2 : ocast R (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
        (otensor laws (oid laws (W.word t)) (otensor laws (rd a) (oid laws (W.wword U)))) =
        otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (oid laws (W.wword U)) := by
      rw [otensor_assoc]
    have hYR : ocomp laws Y (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.wword U)) (rd a))) =
        ocomp laws (otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (oid laws (W.wword U))) Y := by
      rw [← hR2, hY, ocomp_ocast_rfl_left, ← ocast_ocomp]
      congr 1
      rw [← otensor_oid_ocomp _ _ _ (obimod_passWord hW _ U), ← otensor_oid_ocomp _ _ _
        (obimod_otensor (hrd a) (obimod_oid laws _)), ih]
    have hXR : ocomp laws X (otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (oid laws (W.wword U))) =
        ocomp laws (otensor laws (otensor laws (rd a) (oid laws (W.word t))) (oid laws (W.wword U))) X := by
      rw [hX, otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) (hrd a)) (obimod_oid laws _),
        pass_reader' hW hR hrd t a, otensor_ocomp_obimod laws _ _ _ _ (hW.obimod_pass t _) (obimod_oid laws _)]
    have h0 : HEq (otensor laws (oid laws (W.wword (t :: U))) (rd a))
        (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.wword U)) (rd a))) :=
      (heq_otensor (W.wword_cons t U) (W.wword_cons t U) rfl rfl
        ((heq_oid (W.wword_cons t U)).trans (heq_oid_append _ _)) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    have h3 : HEq (otensor laws (rd a) (oid laws (W.wword (t :: U))))
        (otensor laws (otensor laws (rd a) (oid laws (W.word t))) (oid laws (W.wword U))) :=
      (heq_otensor rfl rfl (W.wword_cons t U) (W.wword_cons t U) HEq.rfl
        ((heq_oid (W.wword_cons t U)).trans (heq_oid_append _ _))).trans (heq_otensor_assoc _ _ _).symm
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) (W.heq_passWord_cons (base a) t U) h0).trans
      ?_
    refine HEq.trans ?_ (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) h3
      (W.heq_passWord_cons (base a) t U)).symm
    rw [← ocomp_assoc, hYR, ocomp_assoc, hXR, ← ocomp_assoc]

/-- The physical passage of `U` past `c :: w` is the passage past `c`, then past `w`. -/
theorem heq_passPhysWord_cons (U : List W.T) (c : Fin R.letters) (w : List (Fin R.letters)) :
    HEq (W.passPhysWord U (c :: w)) (ocomp laws (otensor laws (oid laws [c]) (W.passPhysWord U w))
      (ocast R (u' := W.wword U ++ (c :: w)) (v' := [c] ++ (W.wword U ++ w)) (by simp) (by simp)
        (otensor laws (W.passWord c U) (oid laws w)))) := heq_ocast _ _ _

/-- The reader passage of `a :: L` is the reader passage of `a`, followed by the reader passage of
    `L`. -/
theorem heq_rpassWord_cons (rd : R.PieceReaders base) (a : Fin p) (L : List (Fin p)) (U : List W.T) :
    HEq (W.rpassWord rd (a :: L) U) (ocomp laws (otensor laws (oid laws [base a]) (W.rpassWord rd L U))
      (ocast R (u' := W.wword U ++ ([base a] ++ L.map base)) (v' := [base a] ++ (W.wword U ++ L.map base))
        (by simp) (by simp) (otensor laws (W.rpass rd a U) (oid laws (L.map base))))) := heq_ocast _ _ _

/-- Under the whole laws, the physical passage of every word is a bimodule map. -/
theorem obimod_passPhysWord (hW : W.Laws) (U : List W.T) : ∀ w : List (Fin R.letters),
    R.OBimod laws (W.passPhysWord U w)
  | [] => obimod_ocast _ _ (obimod_oid laws _)
  | c :: w => obimod_ocast _ _ (obimod_ocomp (obimod_otensor (obimod_oid laws _) (obimod_passPhysWord hW U w))
      (obimod_ocast _ _ (obimod_otensor (obimod_passWord hW c U) (obimod_oid laws _))))

/-- **The passage through the reader word of a path is the cabled passage followed by the readers.** -/
theorem rpassWord_eq (hW : W.Laws) (hrd : ∀ a, R.OBimod laws (rd a)) : ∀ (L : List (Fin p)) (U : List W.T),
    W.rpassWord rd L U =
      ocomp laws (otensor laws (readerWord laws rd L) (oid laws (W.wword U))) (W.passPhysWord U (L.map base))
  | [], U => by
    apply eq_of_heq
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocomp (by simp) (by simp) rfl HEq.rfl (heq_ocast _ _ _)).symm)
    show HEq (oid laws (W.wword U)) (ocomp laws (otensor laws (oid laws []) (oid laws (W.wword U))) (oid laws
        (W.wword U)))
    rw [otensor_oid_oid, ocomp_oid_right]
    exact HEq.rfl
  | a :: L, U => by
    have ih := rpassWord_eq hW hrd L U
    set PW := W.passWord (base a) U
    set PPW := W.passPhysWord U (L.map base)
    set RL := readerWord laws rd L
    -- the reader of the first piece commutes with the cabled passage through the rest
    have hswap : ocomp laws (otensor laws (oid laws [base a]) PPW) (otensor laws (rd a) (oid laws (W.wword U ++
        L.map base))) =
        ocomp laws (otensor laws (rd a) (oid laws (L.map base ++ W.wword U))) (otensor laws (oid laws [base a]) PPW)
            := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (hrd a) (obimod_passPhysWord hW U _),
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right, ocomp_oid_left laws _ (obimod_passPhysWord hW U _).1]
    have hcast : ocast R (u' := W.wword U ++ ([base a] ++ L.map base)) (v' := [base a] ++ (W.wword U ++ L.map base))
        (by simp) (by simp) (otensor laws (W.rpass rd a U) (oid laws (L.map base))) =
        ocomp laws (otensor laws (rd a) (oid laws (W.wword U ++ L.map base)))
          (ocast R (u' := W.wword U ++ ([base a] ++ L.map base)) (v' := [base a] ++ (W.wword U ++ L.map base))
            (by simp) (by simp) (otensor laws PW (oid laws (L.map base)))) := by
      have e1 : ocast R (List.append_assoc _ _ _) (List.append_assoc _ _ _)
          (otensor laws (otensor laws (rd a) (oid laws (W.wword U))) (oid laws (L.map base))) =
          otensor laws (rd a) (oid laws (W.wword U ++ L.map base)) := by
        rw [otensor_assoc, ocast_ocast, otensor_oid_oid]
        rfl
      rw [rpass, otensor_ocomp_oid _ _ _ (obimod_passWord hW _ U),
        ocast_ocomp (hv := List.append_assoc [base a] (W.wword U) (L.map base)), e1]
    apply eq_of_heq
    refine (W.heq_rpassWord_cons rd a L U).trans ?_
    rw [ih, hcast,
      otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_readerWord_of laws hrd L) (obimod_oid laws _)),
      ← ocomp_assoc, ocomp_assoc laws (otensor laws (oid laws [base a]) PPW), hswap, ← ocomp_assoc, ocomp_assoc]
    refine heq_ocomp (by simp) (by simp) (by simp) ?_ (W.heq_passPhysWord_cons U (base a) (L.map base)).symm
    refine HEq.trans ?_ (heq_otensor rfl rfl rfl rfl HEq.rfl HEq.rfl)
    rw [otensor_ocomp_obimod laws _ _ _ _ (hrd a)
        (obimod_otensor (obimod_readerWord_of laws hrd L) (obimod_oid laws _)),
      ocomp_oid_left laws _ (hrd a).1, ocomp_oid_right]
    exact (heq_otensor_assoc (rd a) RL (oid laws (W.wword U))).symm

/-- A composite of four maps can be rebracketed in the middle. -/
theorem ocomp_assoc_mid {u v w x y : List (Fin R.letters)} (k : R.OMap x y) (h : R.OMap w x) (g : R.OMap v w)
    (f : R.OMap u v) :
    ocomp laws (ocomp laws k h) (ocomp laws g f) = ocomp laws k (ocomp laws (ocomp laws h g) f) :=
  (ocomp_assoc laws k h (ocomp laws g f)).symm.trans (congrArg (ocomp laws k) (ocomp_assoc laws h g f))

/-- The passage of the empty word through a physical word is the identity. -/
theorem heq_passPhysWord_nil : ∀ w : List (Fin R.letters), HEq (W.passPhysWord [] w) (oid laws w)
  | [] => heq_ocast _ _ _
  | c :: w => by
    have e1 : HEq (otensor laws (oid laws [c]) (W.passPhysWord [] w)) (oid laws ([c] ++ w)) :=
      (heq_otensor rfl rfl rfl (List.append_nil w) HEq.rfl (heq_passPhysWord_nil w)).trans
        (heq_of_eq (otensor_oid_oid laws [c] w))
    have e2 : HEq (ocast R (u' := W.wword [] ++ (c :: w)) (v' := [c] ++ (W.wword [] ++ w)) (by simp) (by simp)
        (otensor laws (W.passWord c []) (oid laws w))) (oid laws ([c] ++ w)) :=
      (heq_ocast _ _ _).trans ((heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
        (heq_of_eq (otensor_oid_oid laws [c] w)))
    refine (W.heq_passPhysWord_cons [] c w).trans ((heq_ocomp rfl rfl (by simp [wword]) e1 e2).trans ?_)
    exact heq_of_eq (ocomp_oid_right laws _)

/-- The passage through two letters is the passage through the first followed by the passage through the second. -/
theorem heq_passPhysWord_two (hW : W.Laws) (U : List W.T) (c d : Fin R.letters) :
    HEq (W.passPhysWord U [c, d]) (ocomp laws (otensor laws (oid laws [c]) (W.passWord d U))
      (ocast R (u' := W.wword U ++ [c, d]) (v' := [c] ++ (W.wword U ++ [d])) (by simp) (by simp)
        (otensor laws (W.passWord c U) (oid laws [d])))) := by
  have hq := obimod_passWord hW d U
  have h1 : HEq (otensor laws (oid laws [d]) (W.passPhysWord U [])) (oid laws ([d] ++ W.wword U)) :=
    (heq_otensor rfl rfl (List.append_nil _) (List.nil_append _) HEq.rfl (heq_ocast _ _ _)).trans
      (heq_of_eq (otensor_oid_oid laws [d] (W.wword U)))
  have h2 : HEq (ocast R (u' := W.wword U ++ [d]) (v' := [d] ++ (W.wword U ++ [])) (by simp) (by simp)
      (otensor laws (W.passWord d U) (oid laws []))) (W.passWord d U) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [otensor_oid_nil laws _ hq.1]
    exact heq_ocast _ _ _
  have hs : HEq (W.passPhysWord U [d]) (W.passWord d U) :=
    (W.heq_passPhysWord_cons U d []).trans ((heq_ocomp rfl (by simp) rfl h1 h2).trans
      (heq_of_eq (ocomp_oid_left laws _ hq.1)))
  exact (W.heq_passPhysWord_cons U c [d]).trans
    (heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl hs) HEq.rfl)

/-- The passage of a whole type through one letter is its passage through the letter. -/
theorem heq_passPhys_single (hW : W.Laws) (t : W.T) (d : Fin R.letters) : HEq (W.passPhys t [d]) (W.pass t d) := by
  have e1 : HEq (otensor laws (oid laws [d]) (W.passPhys t [])) (otensor laws (oid laws [d]) (W.proj t)) :=
    heq_otensor rfl rfl (List.append_nil _) (List.nil_append _) HEq.rfl (W.heq_passPhys_nil t)
  have e2 : HEq (ocast R (u' := (W.word t ++ [d]) ++ []) (v' := [d] ++ (W.word t ++ [])) rfl (by simp)
      (otensor laws (W.pass t d) (oid laws []))) (W.pass t d) := by
    refine (heq_ocast _ _ _).trans ?_
    rw [otensor_oid_nil laws _ (hW.obimod_pass t d).1]
    exact heq_ocast _ _ _
  refine (W.heq_passPhys_cons t d []).trans ((heq_ocomp (List.append_nil _) (by simp) rfl e1 e2).trans ?_)
  exact heq_of_eq (pass_range hW t d)

/-- **The passage of a joined word through two letters** is the passage of its first type through the two letters
after the passage of the rest of the word: the passages of the first type through the first letter and of the rest
through the second letter commute. -/
theorem heq_passPhysWord_cons_two (hW : W.Laws) (t : W.T) (U : List W.T) (c d : Fin R.letters) :
    HEq (W.passPhysWord (t :: U) [c, d])
      (ocomp laws (otensor laws (W.passPhys t [c, d]) (oid laws (W.wword U)))
        (ocast R (u' := W.word t ++ (W.wword U ++ [c, d])) (v' := (W.word t ++ [c, d]) ++ W.wword U) rfl (by simp)
          (otensor laws (oid laws (W.word t)) (W.passPhysWord U [c, d])))) := by
  have hA := hW.obimod_pass t c
  have hB := hW.obimod_pass t d
  have hX := obimod_passWord hW c U
  have hY := obimod_passWord hW d U
  -- the passages of the first type through the first letter and of the rest through the second letter commute
  have hswap : ocomp laws (otensor laws (oid laws ([c] ++ W.word t)) (W.passWord d U))
      (ocast R (List.append_assoc (W.word t) [c] (W.wword U ++ [d])) rfl
        (otensor laws (W.pass t c) (oid laws (W.wword U ++ [d])))) =
      ocomp laws (ocast R (List.append_assoc (W.word t) [c] ([d] ++ W.wword U)) rfl
        (otensor laws (W.pass t c) (oid laws ([d] ++ W.wword U))))
        (otensor laws (oid laws (W.word t)) (otensor laws (oid laws [c]) (W.passWord d U))) := by
    apply eq_of_heq
    have e1 : HEq (ocomp laws (otensor laws (oid laws ([c] ++ W.word t)) (W.passWord d U))
        (ocast R (List.append_assoc (W.word t) [c] (W.wword U ++ [d])) rfl
          (otensor laws (W.pass t c) (oid laws (W.wword U ++ [d])))))
        (otensor laws (W.pass t c) (W.passWord d U)) := by
      refine (heq_ocomp (List.append_assoc _ _ _).symm rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ hA hY, ocomp_oid_left laws _ hA.1, ocomp_oid_right]
    have e3 : HEq (otensor laws (oid laws (W.word t)) (otensor laws (oid laws [c]) (W.passWord d U)))
        (otensor laws (oid laws (W.word t ++ [c])) (W.passWord d U)) :=
      (heq_otensor_assoc _ _ _).symm.trans
        (heq_of_eq (congrArg (fun F => otensor laws F (W.passWord d U)) (otensor_oid_oid laws (W.word t) [c])))
    have e2 : HEq (ocomp laws (ocast R (List.append_assoc (W.word t) [c] ([d] ++ W.wword U)) rfl
          (otensor laws (W.pass t c) (oid laws ([d] ++ W.wword U))))
          (otensor laws (oid laws (W.word t)) (otensor laws (oid laws [c]) (W.passWord d U))))
        (otensor laws (W.pass t c) (W.passWord d U)) := by
      refine (heq_ocomp (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm rfl (heq_ocast _ _ _) e3).trans
        ?_
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
        ocomp_oid_left laws _ hY.1]
    exact e1.trans e2.symm
  -- the left side as four layers
  have eL4 : HEq (otensor laws (oid laws [c]) (otensor laws (W.pass t d) (oid laws (W.wword U))))
      (ocast R (List.append_assoc [c] (W.word t) ([d] ++ W.wword U)).symm rfl
        (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.word t) [d] (W.wword U)) rfl
          (otensor laws (W.pass t d) (oid laws (W.wword U)))))) :=
    (heq_otensor rfl rfl (List.append_assoc _ _ _) rfl HEq.rfl (heq_ocast _ _ _).symm).trans (heq_ocast _ _ _).symm
  have eL3 : HEq (otensor laws (oid laws [c]) (ocast R (v' := (W.word t ++ [d]) ++ W.wword U) rfl (by simp)
        (otensor laws (oid laws (W.word t)) (W.passWord d U))))
      (otensor laws (oid laws ([c] ++ W.word t)) (W.passWord d U)) :=
    (heq_otensor rfl rfl rfl (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _)).trans
      ((heq_otensor_assoc _ _ _).symm.trans
        (heq_of_eq (congrArg (fun F => otensor laws F (W.passWord d U)) (otensor_oid_oid laws [c] (W.word t)))))
  have eD : HEq (otensor laws (oid laws [c]) (W.passWord d (t :: U)))
      (ocomp laws (ocast R (List.append_assoc [c] (W.word t) ([d] ++ W.wword U)).symm rfl
          (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.word t) [d] (W.wword U)) rfl
            (otensor laws (W.pass t d) (oid laws (W.wword U))))))
        (otensor laws (oid laws ([c] ++ W.word t)) (W.passWord d U))) := by
    refine (heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_passWord_cons d t U)).trans ?_
    rw [otensor_oid_ocomp _ _ _ (obimod_otensor hB (obimod_oid laws _))]
    exact heq_ocomp (by simp) (by simp) rfl eL4 eL3
  have eL2 : HEq (otensor laws (otensor laws (W.pass t c) (oid laws (W.wword U))) (oid laws [d]))
      (ocast R (List.append_assoc (W.word t) [c] (W.wword U ++ [d])) rfl
        (otensor laws (W.pass t c) (oid laws (W.wword U ++ [d])))) :=
    (heq_otensor_assoc _ _ _).trans ((heq_of_eq (congrArg (otensor laws (W.pass t c))
      (otensor_oid_oid laws (W.wword U) [d]))).trans (heq_ocast _ _ _).symm)
  have eL1 : HEq (otensor laws (ocast R (v' := (W.word t ++ [c]) ++ W.wword U) rfl (by simp)
        (otensor laws (oid laws (W.word t)) (W.passWord c U))) (oid laws [d]))
      (otensor laws (oid laws (W.word t)) (ocast R (List.append_assoc (W.wword U) [c] [d])
        (List.append_assoc [c] (W.wword U) [d]) (otensor laws (W.passWord c U) (oid laws [d])))) :=
    (heq_otensor rfl (List.append_assoc _ _ _) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      ((heq_otensor_assoc _ _ _).trans
        (heq_otensor rfl rfl (List.append_assoc _ _ _) (List.append_assoc _ _ _) HEq.rfl (heq_ocast _ _ _).symm))
  have eC : HEq (ocast R (u' := W.wword (t :: U) ++ [c, d]) (v' := [c] ++ (W.wword (t :: U) ++ [d])) (by simp)
        (by simp) (otensor laws (W.passWord c (t :: U)) (oid laws [d])))
      (ocomp laws (ocast R (List.append_assoc (W.word t) [c] (W.wword U ++ [d])) rfl
          (otensor laws (W.pass t c) (oid laws (W.wword U ++ [d]))))
        (otensor laws (oid laws (W.word t)) (ocast R (List.append_assoc (W.wword U) [c] [d])
          (List.append_assoc [c] (W.wword U) [d]) (otensor laws (W.passWord c U) (oid laws [d]))))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl (W.heq_passWord_cons c t U) HEq.rfl).trans ?_
    rw [otensor_ocomp_oid _ _ _ (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) hX))]
    exact heq_ocomp (by simp) (by simp) (by simp) eL2 eL1
  have hL : HEq (W.passPhysWord (t :: U) [c, d])
      (ocomp laws (ocast R (List.append_assoc [c] (W.word t) ([d] ++ W.wword U)).symm rfl
          (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.word t) [d] (W.wword U)) rfl
            (otensor laws (W.pass t d) (oid laws (W.wword U))))))
        (ocomp laws (ocomp laws (otensor laws (oid laws ([c] ++ W.word t)) (W.passWord d U))
          (ocast R (List.append_assoc (W.word t) [c] (W.wword U ++ [d])) rfl
            (otensor laws (W.pass t c) (oid laws (W.wword U ++ [d])))))
          (otensor laws (oid laws (W.word t)) (ocast R (List.append_assoc (W.wword U) [c] [d])
            (List.append_assoc [c] (W.wword U) [d]) (otensor laws (W.passWord c U) (oid laws [d])))))) :=
    (heq_passPhysWord_two hW (t :: U) c d).trans ((heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      eD eC).trans (heq_of_eq (ocomp_assoc_mid _ _ _ _)))
  -- the right side as four layers
  have eL4' : HEq (otensor laws (otensor laws (oid laws [c]) (W.pass t d)) (oid laws (W.wword U)))
      (ocast R (List.append_assoc [c] (W.word t) ([d] ++ W.wword U)).symm rfl
        (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.word t) [d] (W.wword U)) rfl
          (otensor laws (W.pass t d) (oid laws (W.wword U)))))) :=
    (heq_otensor_assoc _ _ _).trans eL4
  have eL2' : HEq (otensor laws (ocast R (u' := (W.word t ++ [c]) ++ [d]) (v' := [c] ++ (W.word t ++ [d])) rfl
        (by simp) (otensor laws (W.pass t c) (oid laws [d]))) (oid laws (W.wword U)))
      (ocast R (List.append_assoc (W.word t) [c] ([d] ++ W.wword U)) rfl
        (otensor laws (W.pass t c) (oid laws ([d] ++ W.wword U)))) :=
    (heq_otensor rfl rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ((heq_otensor_assoc _ _ _).trans
      ((heq_of_eq (congrArg (otensor laws (W.pass t c)) (otensor_oid_oid laws [d] (W.wword U)))).trans
        (heq_ocast _ _ _).symm))
  have e0 : HEq (W.passPhys t [c, d]) (ocomp laws (otensor laws (oid laws [c]) (W.pass t d))
      (ocast R (u' := (W.word t ++ [c]) ++ [d]) (v' := [c] ++ (W.word t ++ [d])) rfl (by simp)
        (otensor laws (W.pass t c) (oid laws [d])))) :=
    (W.heq_passPhys_cons t c [d]).trans
      (heq_ocomp rfl rfl rfl (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passPhys_single hW t d)) HEq.rfl)
  have ePP : HEq (otensor laws (W.passPhys t [c, d]) (oid laws (W.wword U)))
      (ocomp laws (ocast R (List.append_assoc [c] (W.word t) ([d] ++ W.wword U)).symm rfl
          (otensor laws (oid laws [c]) (ocast R (List.append_assoc (W.word t) [d] (W.wword U)) rfl
            (otensor laws (W.pass t d) (oid laws (W.wword U))))))
        (ocast R (List.append_assoc (W.word t) [c] ([d] ++ W.wword U)) rfl
          (otensor laws (W.pass t c) (oid laws ([d] ++ W.wword U))))) := by
    refine (heq_otensor (by simp) rfl rfl rfl e0 HEq.rfl).trans ?_
    rw [otensor_ocomp_oid _ _ _ (obimod_ocast _ _ (obimod_otensor hA (obimod_oid laws _)))]
    exact heq_ocomp (by simp) (by simp) (by simp) eL4' eL2'
  have eWW : HEq (ocast R (u' := W.word t ++ (W.wword U ++ [c, d])) (v' := (W.word t ++ [c, d]) ++ W.wword U) rfl
        (by simp) (otensor laws (oid laws (W.word t)) (W.passPhysWord U [c, d])))
      (ocomp laws (otensor laws (oid laws (W.word t)) (otensor laws (oid laws [c]) (W.passWord d U)))
        (otensor laws (oid laws (W.word t)) (ocast R (List.append_assoc (W.wword U) [c] [d])
          (List.append_assoc [c] (W.wword U) [d]) (otensor laws (W.passWord c U) (oid laws [d]))))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine (heq_otensor rfl rfl rfl rfl HEq.rfl (heq_passPhysWord_two hW U c d)).trans ?_
    rw [otensor_oid_ocomp _ _ _ (obimod_otensor (obimod_oid laws _) hY)]
  have hR := (heq_ocomp (by simp) (by simp) (by simp) ePP eWW).trans (heq_of_eq (ocomp_assoc_mid _ _ _ _))
  refine hL.trans ?_
  rw [hswap]
  exact hR.symm

/-- **The cup of a letter passes the cabled passage** (the passage of whole words through a genuine cup): the passage of
a word of whole types through a letter and its dual carries the cup of the letter after the word to the cup before it,
on the range of the word. -/
theorem passPhysWord_cup (hW : W.Laws) : ∀ (U : List W.T) (c : Fin R.letters),
    ocomp laws (W.passPhysWord U [c, R.dual c]) (otensor laws (oid laws (W.wword U)) (ocup laws c)) =
      ocast R (by simp) rfl (otensor laws (ocup laws c) (W.projWord U))
  | [], c => by
    have hcup : R.OBimod laws (ocup laws c) := obimod_ocup laws c
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_nil [c, R.dual c]) HEq.rfl).trans ?_
    refine (heq_of_eq (ocomp_oid_left laws (otensor laws (oid laws (W.wword [])) (ocup laws c))
      (obimod_otensor (obimod_oid laws _) hcup).1)).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    show HEq (otensor laws (oid laws []) (ocup laws c)) (otensor laws (ocup laws c) (oid laws []))
    rw [oid_nil_otensor laws _ hcup.1, otensor_oid_nil laws _ hcup.1]
    exact (heq_ocast _ _ _).symm
  | t :: U, c => by
    have ih := passPhysWord_cup hW U c
    have hcup : R.OBimod laws (ocup laws c) := obimod_ocup laws c
    have hPW := obimod_passPhysWord hW U [c, R.dual c]
    have e1 : HEq (otensor laws (oid laws (W.wword (t :: U))) (ocup laws c))
        (otensor laws (oid laws (W.word t)) (otensor laws (oid laws (W.wword U)) (ocup laws c))) :=
      (heq_otensor (W.wword_cons t U) (W.wword_cons t U) rfl rfl
        ((heq_oid (W.wword_cons t U)).trans (heq_oid_append _ _)) HEq.rfl).trans (heq_otensor_assoc _ _ _)
    apply eq_of_heq
    refine (heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword])
      (heq_passPhysWord_cons_two hW t U c (R.dual c)) e1).trans ?_
    rw [← ocomp_assoc, ocomp_ocast_rfl_left, ← otensor_oid_ocomp _ _ _ hPW, ih]
    have e2 : HEq (otensor laws (oid laws (W.word t)) (ocast R (u' := W.wword U ++ [])
        (v' := [c, R.dual c] ++ W.wword U) (by simp) rfl (otensor laws (ocup laws c) (W.projWord U))))
        (otensor laws (otensor laws (oid laws (W.word t)) (ocup laws c)) (W.projWord U)) :=
      (heq_otensor rfl rfl (by simp) rfl HEq.rfl (heq_ocast _ _ _)).trans (heq_otensor_assoc _ _ _).symm
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl ((heq_ocast _ _ _).trans e2)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws _) hcup) (obimod_oid laws _),
      hW.pass_cup, ocomp_oid_left laws _ (leftLinear_projWord hW U)]
    refine (heq_otensor (by simp) rfl rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
    refine (heq_otensor_assoc _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor rfl rfl (by simp [wword]) (by simp [wword]) HEq.rfl (W.heq_projWord_cons t U).symm

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
