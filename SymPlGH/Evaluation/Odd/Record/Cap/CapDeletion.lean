module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholePrefixFacts
public import SymPlGH.Evaluation.Odd.Record.PathGap
public import SymPlGH.Evaluation.Odd.Record.ClosedPasses
public import SymPlGH.Evaluation.Odd.Record.LetterUnitLaw
public import SymPlGH.Evaluation.Odd.Record.Cap.CapWindowPush
public import SymPlGH.Evaluation.Odd.Record.DoubledTests
public import SymPlGH.Evaluation.Odd.Record.ComponentTrace
public import SymPlGH.Evaluation.Odd.Record.PermittedTest
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftsAvail
public import SymPlGH.Evaluation.Odd.Record.TransportUnbend

@[expose] public section

attribute [local simp] Function.swap

/-!
# A genuine cap passes every whole word and has identity transport

Lemma 15.23 (the ordered genuine caps; on matching supports the cup and its adjoint give
the positive projection up to a scalar), Lemma 15.16 (the projection rule on the whole neutral lifts).

For a genuine cap on two consecutive pieces `[b, a]` with `base a` dual to `base b`, the vector `σ = Θ_M κ^†` is the
genuine cup of the letter read by the readers of the two pieces (`capState`).

* Every whole word passes `σ` (`WholeLifts.passCap_eq`): `r_{D, Y_M} (1_D ⊗ σ) = σ ⊗ 1_D`.
* The Gram `σ^†σ` is, at each atom `k`, a nonnegative real multiple `a₀` of the cut identity, positive when the cup
  does not vanish at `k` (`WholeLifts.exists_capState_gram`, `WholeLifts.exists_capState_gram_pos`).
* A cap whose Gram is a nonzero multiple of the atom `k` it returns to has identity transport on every neutral map at
  `k` (`WholeLifts.transportPath_capState`); deleting it from a path keeps the reached atoms and the transports
  (`WholeLifts.trm_transportPath_deleteCap`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
variable {p : ℕ} {base : Fin p → Fin R.letters}

/-- Composing with a map cast along its source is the cast of the composite. -/
theorem ocomp_ocast_source {u u' v w : List (Fin R.letters)} (hu : u = u') (g : R.OMap v w) (f : R.OMap u v) :
    ocomp laws g (ocast R hu rfl f) = ocast R hu rfl (ocomp laws g f) :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_ocast_src laws hu g f

/-- Composing a map cast along its source with a map cast along both words is the cast of the
    composite. -/
theorem ocomp_ocast_ocast_source {u u' v v' w : List (Fin R.letters)} (hu : u = u') (hv : v = v') (g : R.OMap v w)
    (f : R.OMap u v) : ocomp laws (ocast R hv rfl g) (ocast R hu hv f) = ocast R hu rfl (ocomp laws g f) :=
  SymPlGH.Evaluation.Odd.Record.RecordDatum.ocomp_ocast_ocast laws hu hv g f

/-- An endomorphism commuting with a map commutes with its recast along equalities of words. -/
theorem ocomp_ocast_intertwine {A A' B B' : List (Fin R.letters)} (hA : A = A') (hB : B = B') (G : R.OMap A B)
    (F : R.OMap A' A') (F' : R.OMap B' B')
    (h : ocomp laws G (ocast R hA.symm hA.symm F) = ocomp laws (ocast R hB.symm hB.symm F') G) :
    ocomp laws (ocast R hA hB G) F = ocomp laws F' (ocast R hA hB G) := by
  subst hA hB
  exact h

/-- **A map passing a state slides along it**: `(g ⊗ T)(1_X ⊗ s) = (1_{X'} ⊗ s) g` when `T s = s`. -/
theorem ocomp_otensor_slide {X X' M : List (Fin R.letters)} (g : R.OMap X X') (T : R.OMap M M) (s : R.OMap [] M)
    (hg : R.OBimod laws g) (hT : R.OBimod laws T) (hs : R.OBimod laws s) (hTs : ocomp laws T s = s) :
    ocomp laws (otensor laws g T) (ocast R (List.append_nil X) rfl (otensor laws (oid laws X) s)) =
      ocomp laws (ocast R (List.append_nil X') rfl (otensor laws (oid laws X') s)) g := by
  have hg' : g = ocast R (List.append_nil X) (List.append_nil X') (otensor laws g (oid laws [])) := by
    rw [otensor_oid_nil laws g hg.1, ocast_ocast]
    rfl
  conv_rhs => rw [hg']
  rw [ocomp_ocast_source, ocomp_ocast_ocast_source,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hT, ocomp_oid_right, hTs,
    otensor_ocomp_obimod laws _ _ _ _ hg hs, ocomp_oid_left laws _ hg.1, ocomp_oid_right]

variable (laws) in
/-- **The genuine cup of the letter of a cap on two pieces** `[b, a]` with `base a = dual (base b)`. -/
def capCup (b a : Fin p) (hba : base a = R.dual (base b)) : R.OMap [] ([b, a].map base) :=
  ocast R rfl (by simp [hba]) (ocup laws (base b))

variable (laws) in
/-- **The genuine cup of a cap on two pieces, read by their readers**: `σ = Θ_M κ^†` on `M = [b, a]`. -/
def capState (rd : R.PieceReaders base) (b a : Fin p) (hba : base a = R.dual (base b)) :
    R.OMap [] ([b, a].map base) :=
  ocomp laws (readerWord laws rd [b, a]) (capCup laws b a hba)

/-- The cup of a pair of dual pieces is a bimodule map. -/
theorem obimod_capCup (b a : Fin p) (hba : base a = R.dual (base b)) :
    R.OBimod laws (capCup laws b a hba) :=
  obimod_ocast _ _ (obimod_ocup laws _)

section Readers

variable {rd : R.PieceReaders base} (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hrb in
/-- The cap state of a pair of dual pieces is a bimodule map. -/
theorem obimod_capState (b a : Fin p) (hba : base a = R.dual (base b)) :
    R.OBimod laws (capState laws rd b a hba) :=
  obimod_ocomp (obimod_readerWord_of laws hrb _) (obimod_capCup b a hba)

include hrb hri in
/-- The readers of the cap fix its state. -/
theorem readerWord_capState (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (readerWord laws rd [b, a]) (capState laws rd b a hba) = capState laws rd b a hba := by
  unfold capState
  rw [ocomp_assoc, readerWord_idem_of laws hrb hri]

end Readers

namespace WholeLifts

variable {W : R.WholeLifts laws} {rd : R.PieceReaders base}

section Cables

variable (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hW in
/-- **The cabled cup through the letters of a cap on two pieces.** -/
theorem passPhysWord_capCup (U : List W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (W.passPhysWord U ([b, a].map base))
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capCup laws b a hba))) =
      otensor laws (capCup laws b a hba) (W.projWord U) := by
  have key : ∀ (d : Fin R.letters) (hd : d = R.dual (base b)),
      ocomp laws (W.passPhysWord U [base b, d])
          (ocast R (List.append_nil _) rfl
            (otensor laws (oid laws (W.wword U)) (ocast R rfl (by rw [hd]) (ocup laws (base b))))) =
        otensor laws (ocast R rfl (by rw [hd]) (ocup laws (base b)) : R.OMap [] [base b, d]) (W.projWord U) := by
    intro d hd
    subst hd
    change ocomp laws (W.passPhysWord U [base b, R.dual (base b)])
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (ocup laws (base b)))) =
      otensor laws (ocup laws (base b)) (W.projWord U)
    rw [ocomp_ocast_source, passPhysWord_cup hW U (base b), ocast_ocast]
    rfl
  exact key (base a) hba

include hW hRd hrb hri in
/-- **Every whole word passes the genuine cup of a cap**, `r_{D, Y_M} (1_D ⊗ σ) = σ ⊗ 1_D`: the cabled passage
through the readers, the readers passing the cabled passage, and the cabled cup. -/
theorem passCap_eq (b a : Fin p) (hba : base a = R.dual (base b)) (U : List W.T) :
    ocomp laws (W.rpassWord rd [b, a] U)
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capState laws rd b a hba))) =
      otensor laws (capState laws rd b a hba) (W.projWord U) := by
  have hΘ := obimod_readerWord_of laws hrb [b, a]
  have hO := obimod_oid laws (W.wword U)
  have hcup := obimod_capCup (laws := laws) b a hba
  have hidem : ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
      (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U))) =
      otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hO, readerWord_idem_of laws hrb hri, ocomp_oid_right]
  have e1 : otensor laws (oid laws (W.wword U)) (capState laws rd b a hba) =
      ocomp laws (otensor laws (oid laws (W.wword U)) (readerWord laws rd [b, a]))
        (otensor laws (oid laws (W.wword U)) (capCup laws b a hba)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hO hΘ, ocomp_oid_right]
    rfl
  rw [rpassWord_eq hW hrb [b, a] U]
  calc _ = ocomp laws (ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
          (W.passPhysWord U ([b, a].map base)))
        (ocomp laws (otensor laws (oid laws (W.wword U)) (readerWord laws rd [b, a]))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capCup laws b a hba)))) := by
        rw [e1, ← ocomp_ocast_source]
    _ = ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
        (ocomp laws (ocomp laws (W.passPhysWord U ([b, a].map base))
          (otensor laws (oid laws (W.wword U)) (readerWord laws rd [b, a])))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capCup laws b a hba)))) := by
        simp only [ocomp_assoc]
    _ = ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
        (ocomp laws (ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
          (W.passPhysWord U ([b, a].map base)))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capCup laws b a hba)))) := by
        rw [passPhysWord_readerWord hW hRd hrb U [b, a]]
    _ = ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
        (ocomp laws (W.passPhysWord U ([b, a].map base))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capCup laws b a hba)))) := by
        simp only [ocomp_assoc, hidem]
    _ = ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.wword U)))
        (otensor laws (capCup laws b a hba) (W.projWord U)) := by
        rw [passPhysWord_capCup hW U b a hba]
    _ = _ := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hcup hO, ocomp_oid_left laws _ (leftLinear_projWord hW U)]
        rfl

end Cables

/-! ### Each whole type passes the genuine cup -/

/-- Composing with a map cast along its target. -/
theorem ocomp_ocast_rfl_target {u v v' : List (Fin R.letters)} (hv : v = v') (g : R.OMap v' v') (f : R.OMap u v) :
    ocomp laws g (ocast R rfl hv f) = ocast R rfl hv (ocomp laws (ocast R hv.symm hv.symm g) f) := by
  subst hv
  rfl

section Types

variable (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)

include hW hRd hrb in
/-- The readers of a word of pieces with one more piece in front pass a whole type, if those of the word do. -/
theorem passPhys_readerWord_cons (t : W.T) (a : Fin p) (M : List (Fin p))
    (ih : ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t)) (readerWord laws rd M)) =
      ocomp laws (otensor laws (readerWord laws rd M) (oid laws (W.word t))) (W.passPhys t (M.map base))) :
    ocomp laws (W.passPhys t (base a :: M.map base))
        (otensor laws (oid laws (W.word t)) (otensor laws (rd a) (readerWord laws rd M))) =
      ocomp laws (otensor laws (otensor laws (rd a) (readerWord laws rd M)) (oid laws (W.word t)))
        (W.passPhys t (base a :: M.map base)) := by
  have hΘ := obimod_readerWord_of laws hrb M
  have hO := obimod_oid laws (W.word t)
  have hpass := hW.obimod_pass t (base a)
  have hP := obimod_passPhys hW t (M.map base)
  have hX : ocomp laws (otensor laws (W.pass t (base a)) (oid laws (M.map base)))
      (otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (readerWord laws rd M)) =
      ocomp laws (otensor laws (otensor laws (rd a) (oid laws (W.word t))) (readerWord laws rd M))
        (otensor laws (W.pass t (base a)) (oid laws (M.map base))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hO (hrb a)) (obimod_oid laws _),
      ocomp_oid_left laws _ hΘ.1, otensor_ocomp_obimod laws _ _ _ _ hpass hΘ, ocomp_oid_right,
      pass_reader' hW hRd hrb t a]
  have hH' : ocast R (u := [base a] ++ (W.word t ++ M.map base)) (v := [base a] ++ (W.word t ++ M.map base))
      (u' := ([base a] ++ W.word t) ++ M.map base) (v' := ([base a] ++ W.word t) ++ M.map base)
      (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
      (otensor laws (rd a) (otensor laws (oid laws (W.word t)) (readerWord laws rd M))) =
      otensor laws (otensor laws (rd a) (oid laws (W.word t))) (readerWord laws rd M) :=
    eq_of_heq ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm)
  have stepH : ocomp laws (W.passHead t (base a) (M.map base))
      (otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (readerWord laws rd M)) =
      ocomp laws (otensor laws (rd a) (otensor laws (oid laws (W.word t)) (readerWord laws rd M)))
        (W.passHead t (base a) (M.map base)) := by
    unfold passHead
    rw [ocomp_ocast_rfl_left, ocomp_ocast_rfl_target, hH', hX]
  have stepC : ocomp laws (otensor laws (oid laws [base a]) (W.passPhys t (M.map base)))
      (otensor laws (rd a) (otensor laws (oid laws (W.word t)) (readerWord laws rd M))) =
      ocomp laws (otensor laws (rd a) (otensor laws (readerWord laws rd M) (oid laws (W.word t))))
        (otensor laws (oid laws [base a]) (W.passPhys t (M.map base))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (hrb a) hP, ocomp_oid_left laws _ (hrb a).1, ih,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor hΘ hO), ocomp_oid_right]
  rw [passPhys_cons]
  refine ocomp_ocast_intertwine _ _ _ _ _ ?_
  have hF : ocast R (u := W.word t ++ (base a :: M.map base)) (v := W.word t ++ (base a :: M.map base))
      (u' := (W.word t ++ [base a]) ++ M.map base) (v' := (W.word t ++ [base a]) ++ M.map base)
      (by simp) (by simp) (otensor laws (oid laws (W.word t)) (otensor laws (rd a) (readerWord laws rd M))) =
      otensor laws (otensor laws (oid laws (W.word t)) (rd a)) (readerWord laws rd M) :=
    eq_of_heq ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _).symm)
  have hF' : ocast R (u := (base a :: M.map base) ++ W.word t) (v := (base a :: M.map base) ++ W.word t)
      (u' := [base a] ++ (M.map base ++ W.word t)) (v' := [base a] ++ (M.map base ++ W.word t))
      (by simp) (by simp) (otensor laws (otensor laws (rd a) (readerWord laws rd M)) (oid laws (W.word t))) =
      otensor laws (rd a) (otensor laws (readerWord laws rd M) (oid laws (W.word t))) :=
    eq_of_heq ((heq_ocast _ _ _).trans (heq_otensor_assoc _ _ _))
  rw [hF, hF', ← ocomp_assoc, stepH, ocomp_assoc, stepC, ← ocomp_assoc]

include hW hRd hrb in
/-- **The readers of a word of pieces pass every whole type.** -/
theorem passPhys_readerWord (t : W.T) (M : List (Fin p)) :
    ocomp laws (W.passPhys t (M.map base)) (otensor laws (oid laws (W.word t)) (readerWord laws rd M)) =
      ocomp laws (otensor laws (readerWord laws rd M) (oid laws (W.word t))) (W.passPhys t (M.map base)) := by
  induction M with
  | nil =>
    show ocomp laws (W.passPhys t []) (otensor laws (oid laws (W.word t)) (oid laws [])) =
      ocomp laws (otensor laws (oid laws []) (oid laws (W.word t))) (W.passPhys t [])
    rw [otensor_oid_oid, otensor_oid_oid, ocomp_oid_right]
    exact (ocomp_oid_left laws _ (obimod_passPhys hW t []).1).symm
  | cons a M ih => exact passPhys_readerWord_cons hW hRd hrb t a M ih

include hW in
/-- **Each whole type passes the genuine cup of the letter of a cap** (`WholeLifts.Laws.pass_cup`). -/
theorem passPhys_capCup (t : W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (W.passPhys t ([b, a].map base))
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (capCup laws b a hba))) =
      otensor laws (capCup laws b a hba) (W.proj t) := by
  have key : ∀ (d : Fin R.letters) (hd : d = R.dual (base b)),
      ocomp laws (W.passPhys t [base b, d])
          (ocast R (List.append_nil _) rfl
            (otensor laws (oid laws (W.word t)) (ocast R rfl (by rw [hd]) (ocup laws (base b))))) =
        otensor laws (ocast R rfl (by rw [hd]) (ocup laws (base b)) : R.OMap [] [base b, d]) (W.proj t) := by
    intro d hd
    subst hd
    change ocomp laws (W.passPhys t [base b, R.dual (base b)])
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (ocup laws (base b)))) =
      otensor laws (ocup laws (base b)) (W.proj t)
    rw [ocomp_ocast_source, hW.pass_cup t (base b), ocast_ocast]
    rfl
  exact key (base a) hba

include hW hRd hrb in
/-- **Each whole type passes the genuine cup of a cap**: `r_{t, Y_M} (1_t ⊗ σ) = σ ⊗ 1_t`. -/
theorem passPhys_capState (t : W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (W.passPhys t ([b, a].map base))
        (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (capState laws rd b a hba))) =
      otensor laws (capState laws rd b a hba) (W.proj t) := by
  have hΘ := obimod_readerWord_of laws hrb [b, a]
  have hO := obimod_oid laws (W.word t)
  have hcup := obimod_capCup (laws := laws) b a hba
  have e1 : otensor laws (oid laws (W.word t)) (capState laws rd b a hba) =
      ocomp laws (otensor laws (oid laws (W.word t)) (readerWord laws rd [b, a]))
        (otensor laws (oid laws (W.word t)) (capCup laws b a hba)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hO hΘ, ocomp_oid_right]
    rfl
  calc _ = ocomp laws (W.passPhys t ([b, a].map base))
        (ocomp laws (otensor laws (oid laws (W.word t)) (readerWord laws rd [b, a]))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (capCup laws b a hba)))) := by
        rw [e1, ← ocomp_ocast_source]
    _ = ocomp laws (ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.word t)))
          (W.passPhys t ([b, a].map base)))
          (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (capCup laws b a hba))) := by
        rw [ocomp_assoc, passPhys_readerWord hW hRd hrb t [b, a]]
    _ = ocomp laws (otensor laws (readerWord laws rd [b, a]) (oid laws (W.word t)))
        (otensor laws (capCup laws b a hba) (W.proj t)) := by
        rw [← ocomp_assoc, passPhys_capCup hW t b a hba]
    _ = _ := by
        rw [otensor_ocomp_obimod laws _ _ _ _ hcup hO, ocomp_oid_left laws _ (hW.obimod_proj t).1]
        rfl

omit hW hRd hrb in
/-- The adjoint of a cast map is the cast of the adjoint. -/
theorem oadj_ocast' {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    oadj laws (ocast R hu hv f) = ocast R hv hu (oadj laws f) := by
  subst hu hv
  rfl

omit hW hRd hrb in
/-- Composing two maps cast along the middle word is composing the maps. -/
theorem ocomp_ocast_mid {u v v' w : List (Fin R.letters)} (h : v = v') (A : R.OMap v w) (B : R.OMap u v) :
    ocomp laws (ocast R h rfl A) (ocast R rfl h B) = ocomp laws A B := by
  subst h
  rfl

omit hW hRd hrb in
/-- Composing `F` with its source cast and `G` with its target cast along the same equality gives
    the composite cast at both ends. -/
theorem ocomp_ocast_ocast_cancel {v w w' : List (Fin R.letters)} (h : w = w') (G : R.OMap v w) (F : R.OMap w v) :
    ocomp laws (ocast R rfl h G) (ocast R h rfl F) = ocast R h h (ocomp laws G F) := by
  subst h
  rfl

include hW hRd hrb in
/-- **The adjoint of the genuine cup passes each whole type**: `(σ^† ⊗ 1_t) r_{t, Y_M} = 1_t ⊗ σ^†` on the range. -/
theorem capState_adj_passPhys (t : W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (otensor laws (oadj laws (capState laws rd b a hba)) (oid laws (W.word t)))
        (W.passPhys t ([b, a].map base)) =
      ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba))) := by
  have hσ := obimod_capState hrb b a hba
  have hπ := hW.obimod_proj t
  have hO := obimod_oid laws (W.word t)
  have h3 := congrArg (oadj laws) (passPhys_capState hW hRd hrb t b a hba)
  rw [oadj_ocomp, oadj_otensor laws _ _ hσ.2.2 hπ.2.1, hW.proj_adj, oadj_ocast', oadj_otensor laws _ _ hO.2.2 hσ.2.1,
    oadj_oid] at h3
  calc _ = ocomp laws (otensor laws (oadj laws (capState laws rd b a hba)) (oid laws (W.word t)))
        (ocomp laws (otensor laws (oid laws ([b, a].map base)) (W.proj t)) (W.passPhys t ([b, a].map base))) := by
        rw [passPhys_range hW t]
    _ = ocomp laws (otensor laws (oadj laws (capState laws rd b a hba)) (W.proj t))
        (W.passPhys t ([b, a].map base)) := by
        rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
          ocomp_oid_left laws _ hπ.1]
    _ = ocomp laws (ocast R rfl (List.append_nil _)
          (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba))))
        (ocomp laws (oadj laws (W.passPhys t ([b, a].map base))) (W.passPhys t ([b, a].map base))) := by
        rw [← h3, ocomp_assoc]
    _ = _ := by
        rw [(passPhys_unitary hW t _).1, ocomp_ocast_rfl_left,
          otensor_ocomp_obimod laws _ _ _ _ hπ (obimod_oadj laws hσ), ocomp_oid_left laws _ hπ.1, ocomp_oid_right]

include hW hRd hrb in
/-- **The density `σσ^†` of the genuine cup passes each whole type** (the passage hypothesis of the neutrality of
bends). -/
theorem passPhys_capState_density (t : W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    ocomp laws (W.passPhys t ([b, a].map base))
        (otensor laws (oid laws (W.word t))
          (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))) =
      ocomp laws (otensor laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))
        (oid laws (W.word t))) (W.passPhys t ([b, a].map base)) := by
  have hσ := obimod_capState hrb b a hba
  have hσa := obimod_oadj laws hσ
  have hπ := hW.obimod_proj t
  have hO := obimod_oid laws (W.word t)
  -- both sides are `σ ⊗ Y`, `Y = (π ⊗ σ^†)` closed on the empty word
  have hY : ocomp laws (W.proj t) (ocast R rfl (List.append_nil _)
      (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba)))) =
      ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba))) := by
    rw [ocomp_ocast_rfl_target]
    have e : ocast R (List.append_nil (W.word t)).symm (List.append_nil (W.word t)).symm (W.proj t) =
        otensor laws (W.proj t) (oid laws []) := (otensor_oid_nil laws _ hπ.1).symm
    rw [e, otensor_ocomp_obimod laws _ _ _ _ hO (obimod_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hσa.1]
  have hL : ocomp laws (W.passPhys t ([b, a].map base))
      (otensor laws (oid laws (W.word t))
        (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))) =
      otensor laws (capState laws rd b a hba)
        (ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba)))) := by
    have hY1 := leftLinear_ocast (u := W.word t ++ [b, a].map base) (v := W.word t ++ []) rfl
      (List.append_nil (W.word t)) (obimod_otensor hO hσa).1
    calc _ = ocomp laws (W.passPhys t ([b, a].map base))
          (ocomp laws (otensor laws (oid laws (W.word t)) (capState laws rd b a hba))
            (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba)))) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hσ, ocomp_oid_right]
      _ = ocomp laws (W.passPhys t ([b, a].map base))
          (ocomp laws (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.word t)) (capState laws rd b a hba)))
            (ocast R rfl (List.append_nil _)
              (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba))))) := by
          rw [ocomp_ocast_mid]
      _ = ocomp laws (otensor laws (capState laws rd b a hba) (W.proj t))
          (ocast R rfl (List.append_nil _)
            (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba)))) := by
          rw [ocomp_assoc, passPhys_capState hW hRd hrb t b a hba]
      _ = otensor laws (capState laws rd b a hba) (ocomp laws (W.proj t) (ocast R rfl (List.append_nil _)
            (otensor laws (oid laws (W.word t)) (oadj laws (capState laws rd b a hba))))) := by
          conv_lhs => rw [← oid_nil_otensor laws _ hY1]
          rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) hπ, ocomp_oid_right]
      _ = _ := by rw [hY]
  have hR : ocomp laws (otensor laws (ocomp laws (capState laws rd b a hba) (oadj laws (capState laws rd b a hba)))
      (oid laws (W.word t))) (W.passPhys t ([b, a].map base)) =
      otensor laws (capState laws rd b a hba)
        (ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba)))) := by
    have hYl := leftLinear_ocast (u := W.word t ++ [b, a].map base) (v := W.word t ++ []) rfl
      (List.append_nil (W.word t)) (obimod_otensor hπ hσa).1
    calc _ = ocomp laws (ocomp laws (otensor laws (capState laws rd b a hba) (oid laws (W.word t)))
          (otensor laws (oadj laws (capState laws rd b a hba)) (oid laws (W.word t))))
          (W.passPhys t ([b, a].map base)) := by
          rw [otensor_ocomp_obimod laws _ _ _ _ hσa (obimod_oid laws _), ocomp_oid_right]
      _ = ocomp laws (otensor laws (capState laws rd b a hba) (oid laws (W.word t)))
          (ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba)))) := by
          rw [← ocomp_assoc, capState_adj_passPhys hW hRd hrb t b a hba]
      _ = otensor laws (capState laws rd b a hba) (ocomp laws (oid laws (W.word t))
          (ocast R rfl (List.append_nil _) (otensor laws (W.proj t) (oadj laws (capState laws rd b a hba))))) := by
          conv_lhs => rw [← oid_nil_otensor laws _ hYl]
          rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) hO, ocomp_oid_right]
      _ = _ := by rw [ocomp_oid_left laws _ hYl]
  rw [hL, hR]

include hW hRd hrb in
/-- **The Gram of the genuine cup acts equally on both sides of each whole type**: `σ^†σ ⊗ 1_t = 1_t ⊗ σ^†σ`. -/
theorem capState_gram_otensor (t : W.T) (b a : Fin p) (hba : base a = R.dual (base b)) :
    otensor laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) (W.proj t) =
      ocast R (List.append_nil _) (List.append_nil _)
        (otensor laws (W.proj t) (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba))) := by
  have hσ := obimod_capState hrb b a hba
  have hσa := obimod_oadj laws hσ
  have hπ := hW.obimod_proj t
  have hO := obimod_oid laws (W.word t)
  have h1 : ocomp laws (otensor laws (oadj laws (capState laws rd b a hba)) (oid laws (W.word t)))
      (otensor laws (capState laws rd b a hba) (W.proj t)) =
      otensor laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) (W.proj t) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hσ hO, ocomp_oid_left laws _ hπ.1]
  rw [← h1, ← passPhys_capState hW hRd hrb t b a hba, ocomp_assoc, capState_adj_passPhys hW hRd hrb t b a hba,
    ocomp_ocast_ocast_cancel, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hσa, ocomp_oid_right]

omit hW hRd hrb in
/-- The cut by a multiple is the multiple of the cut. -/
alias ocut_smul_cut := SymPlGH.Evaluation.Odd.Record.RecordDatum.ocut_smul_left

include hW hRd hrb in
open scoped ComplexOrder in
/-- **The Gram of the genuine cup at an atom**: `σ^†σ` is the cut identity of a scalar of the whole lifts, so, the
field splitting the scalars, it is a multiple `a₀` of the cut identity at each atom `k`; `a₀ = 0` only if the cup
vanishes at `k`, and `a₀` is a nonnegative real, the trace of the Gram at `k` being `a₀` times the positive trace of
`L_k`. -/
theorem exists_capState_gram (hsplit : W.Split) (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom) :
    ∃ a₀ : L.K, ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
        a₀ • ocut R k.1 (oid laws []) ∧ (a₀ = 0 → ocut R k.1 (capState laws rd b a hba) = 0) ∧
        0 ≤ L.complexEmbedding a₀ := by
  have hσ := obimod_capState hrb b a hba
  have hσa := obimod_oadj laws hσ
  have hX : R.OBimod laws (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) :=
    obimod_ocomp hσa hσ
  obtain ⟨z, hzc, hz⟩ := toReg_mem_centralMul laws _ hX
  have hXz : ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba) =
      ocut R z (oid laws []) := closed_eq_ocut laws hX hzc hz
  have hsc : W.Scalar z := by
    refine ⟨hzc, fun t => ?_⟩
    have h := capState_gram_otensor hW hRd hrb t b a hba
    rw [hXz, otensor_ocut_left laws hzc, oid_nil_otensor laws _ (hW.obimod_proj t).1] at h
    exact h
  obtain ⟨c, hc⟩ := hsplit z hsc k
  have hk1 : R.IsCentral k.1 := k.2.1.1
  have hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      c • ocut R k.1 (oid laws []) := by
    rw [hXz, ocut_ocut laws, hc, ocut_smul_cut]
  have hS : ocomp laws (oadj laws (ocut R k.1 (capState laws rd b a hba))) (ocut R k.1 (capState laws rd b a hba)) =
      ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) := by
    rw [oadj_ocut laws hk1 _ hσ.2.1, k.2.2.1, ← ocut_ocomp, ocomp_ocut_right laws hk1 _ _ hσa.1 hσa.2.1,
      ocut_ocut laws, k.2.2.2.1]
  refine ⟨c, hgram, fun h0 => ?_, ?_⟩
  · apply eq_zero_of_inner_self (obimod_ocut hk1 hσ).1
    rw [hS, hgram, h0, zero_smul]
  · have hkk : ocut R k.1 (oid laws []) = ocut R k.1 (ocut R k.1 (oid laws [])) := by
      rw [ocut_ocut laws, k.2.2.2.1]
    have ht := congrArg (fun f => Matrix.trace (atUnit (R.regAlgebra laws) f)) (hS.trans hgram)
    rw [atUnit_ocomp, atUnit_oadj, atUnit_smul, Matrix.trace_smul, hkk, trace_atUnit_ocut_ocut_oid,
      leftMul_mul_leftMul laws, k.2.2.2.1] at ht
    have h1 := R.emb_trace_adj_mul_self_nonneg laws
      (atUnit (R.regAlgebra laws) (ocut R k.1 (capState laws rd b a hba)))
    rw [ht, smul_eq_mul, map_mul] at h1
    have hL : R.adj (R.leftMul k.1) * R.leftMul k.1 = R.leftMul k.1 := by
      rw [adj_leftMul' laws, k.2.2.1, leftMul_mul_leftMul laws, k.2.2.2.1]
    have h2 := R.emb_trace_adj_mul_self_nonneg laws (R.leftMul k.1)
    rw [hL] at h2
    have h3 : L.complexEmbedding (R.leftMul k.1).trace ≠ 0 := by
      rw [map_ne_zero]
      exact trace_leftMul_ne_zero laws k.2.2.2.1 k.2.2.1 k.2.2.2.2.1
    exact complex_nonneg_of_mul_nonneg h1 (lt_of_le_of_ne h2 h3.symm)

include hW hRd hrb in
open scoped ComplexOrder in
/-- **The Gram of a genuine cup that does not vanish at an atom is a positive real multiple** of the cut identity. -/
theorem exists_capState_gram_pos (hsplit : W.Split) (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hσk : ocut R k.1 (capState laws rd b a hba) ≠ 0) :
    ∃ a₀ : L.K, ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
        a₀ • ocut R k.1 (oid laws []) ∧ ∃ r : ℝ, 0 < r ∧ L.complexEmbedding a₀ = r := by
  obtain ⟨a₀, hgram, h0, hpos⟩ := exists_capState_gram hW hRd hrb hsplit b a hba k
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hpos
  have hre' : 0 < (L.complexEmbedding a₀).re := by
    rcases hre.lt_or_eq with h | h
    · exact h
    · refine absurd (h0 ((map_eq_zero L.complexEmbedding).mp ?_)) hσk
      exact Complex.ext (by rw [Complex.zero_re]; exact h.symm) (by rw [Complex.zero_im]; exact him.symm)
  exact ⟨a₀, hgram, _, hre', Complex.ext (Complex.ofReal_re _).symm (by rw [Complex.ofReal_im]; exact him.symm)⟩

end Types

/-! ### A deleted cap has identity transport -/

/-- The atom reached along a concatenation. -/
theorem trm_append (rd : R.PieceReaders base) (e : W.Atom) (L₁ L₂ : List (Fin p)) :
    W.trm rd e (L₁ ++ L₂) = (W.trm rd e L₁).bind fun k => W.trm rd k L₂ := by
  induction L₁ generalizing e with
  | nil => rfl
  | cons a L₁ ih => simp only [List.cons_append, trm_cons, ih, Option.bind_assoc]

section Transport

variable {Ch : W.LocalCharts rd} (hW : W.Laws) (hRd : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hT : TransportFacts Ch)

include hW hRd hrb hri hT in
/-- **The genuine cup tensored with a neutral map, through the transport law**: for `f` at `k` and a cap returning to
`k`, `σ ⊗ τ_M f = σ ⊗ f`. -/
theorem otensor_capState_transport (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hret : W.trm rd k [b, a] = some k) {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')}
    (hf : W.NeutralMap f) (hk : ocut R k.1 f = f) :
    otensor laws (capState laws rd b a hba) (transportPath Ch [b, a] f) =
      otensor laws (capState laws rd b a hba) f := by
  obtain ⟨hgN, -, hτ⟩ := hT.spec [b, a] hret hf hk
  have hσ := obimod_capState hrb b a hba
  have hΘσ := readerWord_capState hrb hri b a hba
  have hΘ := obimod_readerWord_of laws hrb [b, a]
  have hl : ocomp laws (ocomp laws (W.rpassWord rd [b, a] U')
      (otensor laws (transportPath Ch [b, a] f) (readerWord laws rd [b, a])))
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capState laws rd b a hba))) =
      otensor laws (capState laws rd b a hba) (transportPath Ch [b, a] f) := by
    rw [← ocomp_assoc, ocomp_otensor_slide _ _ _ hgN.1 hΘ hσ hΘσ, ocomp_assoc,
      passCap_eq hW hRd hrb hri b a hba U']
    conv_lhs => rw [← oid_nil_otensor laws (transportPath Ch [b, a] f) hgN.1.1]
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (obimod_projWord hW U'), ocomp_oid_right,
      projWord_ocomp_of_neutral hW hgN]
  have hr : ocomp laws (ocomp laws (otensor laws (readerWord laws rd [b, a]) f) (W.rpassWord rd [b, a] U))
      (ocast R (List.append_nil _) rfl (otensor laws (oid laws (W.wword U)) (capState laws rd b a hba))) =
      otensor laws (capState laws rd b a hba) f := by
    rw [← ocomp_assoc, passCap_eq hW hRd hrb hri b a hba U, otensor_ocomp_obimod laws _ _ _ _ hσ hf.1, hΘσ,
      ocomp_projWord_of_neutral hW hf]
  rw [← hl, ← hr, hτ]

include hW hRd hrb hri hT in
/-- **A genuine cap whose Gram is a nonzero multiple of the atom it returns to has identity transport** on every
neutral map at that atom: `τ_M f = f`. -/
theorem transportPath_capState (b a : Fin p) (hba : base a = R.dual (base b)) (k : W.Atom)
    (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws []))
    {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')} (hf : W.NeutralMap f) (hk : ocut R k.1 f = f) :
    transportPath Ch [b, a] f = f := by
  obtain ⟨hgN, hgk, -⟩ := hT.spec [b, a] hret hf hk
  have h := otensor_capState_transport hW hRd hrb hri hT b a hba k hret hf hk
  have hσ := obimod_capState hrb b a hba
  have hk1 : R.IsCentral k.1 := k.2.1.1
  -- close the cup against its adjoint and cut at `k`
  have hclose : ∀ g : R.OMap (W.wword U) (W.wword U'), R.LeftLinear g →
      ocut R k.1 (ocomp laws (otensor laws (oadj laws (capState laws rd b a hba)) (oid laws (W.wword U')))
        (otensor laws (capState laws rd b a hba) g)) = a₀ • ocut R k.1 g := by
    intro g hg
    rw [otensor_ocomp_obimod laws _ _ _ _ hσ (obimod_oid laws _), ocomp_oid_left laws _ hg,
      ← otensor_ocut_left laws hk1, hgram, otensor_smul_left, otensor_ocut_left laws hk1, oid_nil_otensor laws _ hg]
  have h2 := congrArg (fun F => ocut R k.1 (ocomp laws (otensor laws (oadj laws (capState laws rd b a hba))
    (oid laws (W.wword U'))) F)) h
  rw [hclose _ hgN.1.1, hclose _ hf.1.1] at h2
  have h3 := smul_right_injective _ ha₀ h2
  rw [hgk, hk] at h3
  exact h3

include hW hRd hrb hri hT in
/-- **Deleting a successful cap keeps the reached atoms and the transports**: for a genuine cap on `[b, a]` returning to
the atom `k` reached after `L₁`, with Gram a nonzero multiple of `k`, the word `L₁ [b, a] L₂` reaches the same atom as
`L₁ L₂` and transports every neutral map at the end in the same way. -/
theorem trm_transportPath_deleteCap (L₁ L₂ : List (Fin p)) (b a : Fin p) (hba : base a = R.dual (base b))
    (e k : W.Atom) (hek : W.trm rd e L₁ = some k) (hret : W.trm rd k [b, a] = some k) (a₀ : L.K) (ha₀ : a₀ ≠ 0)
    (hgram : ocut R k.1 (ocomp laws (oadj laws (capState laws rd b a hba)) (capState laws rd b a hba)) =
      a₀ • ocut R k.1 (oid laws [])) :
    W.trm rd e (L₁ ++ [b, a] ++ L₂) = W.trm rd e (L₁ ++ L₂) ∧
      ∀ {k' : W.Atom}, W.trm rd e (L₁ ++ L₂) = some k' → ∀ {U U' : List W.T} {f : R.OMap (W.wword U) (W.wword U')},
        W.NeutralMap f → ocut R k'.1 f = f →
          transportPath Ch (L₁ ++ [b, a] ++ L₂) f = transportPath Ch (L₁ ++ L₂) f := by
  have hL : W.trm rd e (L₁ ++ L₂) = W.trm rd k L₂ := by
    rw [trm_append, hek]
    rfl
  have hM : W.trm rd e (L₁ ++ [b, a] ++ L₂) = W.trm rd k L₂ := by
    rw [List.append_assoc, trm_append, hek]
    show W.trm rd k ([b, a] ++ L₂) = W.trm rd k L₂
    rw [trm_append, hret]
    rfl
  refine ⟨hM.trans hL.symm, fun {k'} hk' {U U'} {f} hf hfk => ?_⟩
  rw [hL] at hk'
  obtain ⟨hgN, hgk, -⟩ := hT.spec L₂ hk' hf hfk
  rw [List.append_assoc, transportPath_append, transportPath_append, transportPath_append,
    transportPath_capState hW hRd hrb hri hT b a hba k hret a₀ ha₀ hgram hgN hgk]

end Transport

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
