module

public import SymPlGH.Evaluation.Odd.Record.PhaseWireCut
public import SymPlGH.Evaluation.Odd.Record.MarginalTransport
public import SymPlGH.Evaluation.Odd.Record.HullMarginalTest

@[expose] public section

attribute [local simp] Function.swap

/-!
# The query of a marginal along the perimeter

See Section 15.

The placement of a state of the marked letters of a word at a mask (`Diag.placeDR`: the identity at the marked
positions, the units at the others) is the adjoint of the marginal diagram (`phys_adj_maskDR`), a diagram passed by
every letter. A map passed by every letter passes the physical words and the reader words
(`passPhysWord_letterPasses`, `rpassWord_letterPasses`), so the cut law of the opened action of moving wires applies
to it at every position. Hence the action of a placed state is its wires moving along the word, delivered at the
marked letters (`wchain`, `act_placeAt_eq_wchain`), one letter at a time: the step delivering the first wire at a
marked letter (`wstepT`, `wchain_cons_true`) and the step passing the letter at an unmarked one (`wstepF`,
`wchain_cons_false`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-! ### The placement at a mask -/

section Placement

variable (G' : VGens R) (ty : Fin G'.pieces → W.T)

/-- **The placement at a mask**, as a diagram over the whole letters: the identity at the marked positions and the unit
of the letter algebra at the others, tensored in the order of the word. -/
def Diag.placeDR : ∀ (U : List (Fin G'.pieces)) (m : List Bool),
    Diag (readingGens ty G'.spin G'.parity) (maskW G' U m) U
  | [], _ => Diag.id (G := readingGens ty G'.spin G'.parity) []
  | a :: U, true :: m => (Diag.tensor (Diag.id (G := readingGens ty G'.spin G'.parity) [a]) (Diag.placeDR U m) :
      Diag (readingGens ty G'.spin G'.parity) ([a] ++ maskW G' U m) ([a] ++ U))
  | a :: U, false :: m => (Diag.tensor (Diag.unit (G := readingGens ty G'.spin G'.parity) a) (Diag.placeDR U m) :
      Diag (readingGens ty G'.spin G'.parity) ([] ++ maskW G' U m) ([a] ++ U))
  | a :: U, [] => (Diag.tensor (Diag.unit (G := readingGens ty G'.spin G'.parity) a) (Diag.placeDR U []) :
      Diag (readingGens ty G'.spin G'.parity) ([] ++ maskW G' U []) ([a] ++ U))

/-- The adjoint of a recast map is the adjoint of the map, recast. -/
theorem heq_oadj_ocast {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (f : R.OMap u v) :
    HEq (oadj laws (ocast R hu hv f)) (oadj laws f) := by
  subst hu hv
  rfl

variable {G' ty} (hW : W.Laws)
include hW

/-- **The adjoint of the uncut marginal diagram is the uncut placement.** -/
theorem phys_adj_maskDR : ∀ (U : List (Fin G'.pieces)) (m : List Bool),
    (Diag.adj (Diag.maskDR G' ty U m)).phys R.unit = (Diag.placeDR G' ty U m).phys R.unit
  | [], _ => by
    show oadj laws (ocut R R.unit (W.projWord _)) = ocut R R.unit (W.projWord _)
    rw [ocut_unit laws, oadj_projWord hW]
  | a :: U, true :: m => by
    have ih : oadj laws ((Diag.maskDR G' ty U m).phys R.unit) = (Diag.placeDR G' ty U m).phys R.unit :=
      phys_adj_maskDR U m
    have hf := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
      (Diag.id (G := readingGens ty G'.spin G'.parity) [a])
    have hg := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.maskDR G' ty U m)
    have hid : oadj laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit) =
        (Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit := by
      show oadj laws (ocut R R.unit (W.projWord _)) = ocut R R.unit (W.projWord _)
      rw [ocut_unit laws, oadj_projWord hW]
    apply eq_of_heq
    show HEq (oadj laws (ocast R _ _ (otensor laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit)
        ((Diag.maskDR G' ty U m).phys R.unit))))
      (ocast R _ _ (otensor laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit)
        ((Diag.placeDR G' ty U m).phys R.unit)))
    refine (heq_oadj_ocast _ _ _).trans ?_
    rw [oadj_otensor laws _ _ hf.2.2 hg.2.1, hid, ih]
    exact (heq_ocast _ _ _).symm
  | a :: U, false :: m => by
    have ih : oadj laws ((Diag.maskDR G' ty U m).phys R.unit) = (Diag.placeDR G' ty U m).phys R.unit :=
      phys_adj_maskDR U m
    have hu := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
      (Diag.unit (G := readingGens ty G'.spin G'.parity) a)
    have hf := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.traceLetterR G' ty a)
    have hg := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.maskDR G' ty U m)
    apply eq_of_heq
    show HEq (oadj laws (ocast R _ _ (otensor laws ((Diag.traceLetterR G' ty a).phys R.unit)
        ((Diag.maskDR G' ty U m).phys R.unit))))
      (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) a).phys R.unit)
        ((Diag.placeDR G' ty U m).phys R.unit)))
    refine (heq_oadj_ocast _ _ _).trans ?_
    rw [oadj_otensor laws _ _ hf.2.2 hg.2.1, ih]
    change HEq (otensor laws (oadj laws (oadj laws
      ((Diag.unit (G := readingGens ty G'.spin G'.parity) a).phys R.unit))) _) _
    rw [oadj_oadj laws _ hu.1]
    exact (heq_ocast _ _ _).symm
  | a :: U, [] => by
    have ih : oadj laws ((Diag.maskDR G' ty U []).phys R.unit) = (Diag.placeDR G' ty U []).phys R.unit :=
      phys_adj_maskDR U []
    have hu := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
      (Diag.unit (G := readingGens ty G'.spin G'.parity) a)
    have hf := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.traceLetterR G' ty a)
    have hg := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.maskDR G' ty U [])
    apply eq_of_heq
    show HEq (oadj laws (ocast R _ _ (otensor laws ((Diag.traceLetterR G' ty a).phys R.unit)
        ((Diag.maskDR G' ty U []).phys R.unit))))
      (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) a).phys R.unit)
        ((Diag.placeDR G' ty U []).phys R.unit)))
    refine (heq_oadj_ocast _ _ _).trans ?_
    rw [oadj_otensor laws _ _ hf.2.2 hg.2.1, ih]
    change HEq (otensor laws (oadj laws (oadj laws
      ((Diag.unit (G := readingGens ty G'.spin G'.parity) a).phys R.unit))) _) _
    rw [oadj_oadj laws _ hu.1]
    exact (heq_ocast _ _ _).symm

end Placement

/-! ### Maps passed by every letter pass the physical words and the reader words -/

section Passing

variable (hW : W.Laws)
include hW

/-- **A map passed by every letter passes every physical word**: `pass_{M'}^w (g ⊗ 1_w) = (1_w ⊗ g) pass_M^w`. -/
theorem passPhysWord_letterPasses {M M' : List W.T} {g : R.OMap (W.wword M) (W.wword M')} (hg : R.OBimod laws g)
    (pg : ∀ c, W.LetterPasses c g) : ∀ w : List (Fin R.letters),
    ocomp laws (W.passPhysWord M' w) (otensor laws g (oid laws w)) =
      ocomp laws (otensor laws (oid laws w) g) (W.passPhysWord M w)
  | [] => by
    apply eq_of_heq
    refine (heq_ocomp (by simp) (by simp) rfl (heq_ocast _ _ _) ((heq_of_eq (otensor_oid_nil laws g hg.1)).trans
      (heq_ocast _ _ _))).trans ?_
    refine HEq.trans ?_ (heq_ocomp (by simp) (by simp) rfl ((PhaseWire.heq_otensor_oid_left rfl g hg.1).symm)
      (heq_ocast _ _ _).symm)
    rw [ocomp_oid_left laws g hg.1, ocomp_oid_right]
  | c :: w => by
    have ih := passPhysWord_letterPasses hg pg w
    have hP := obimod_passWord hW c M
    have hQ := obimod_passPhysWord hW M w
    have hQ' := obimod_passPhysWord hW M' w
    have hc := pg c
    unfold LetterPasses at hc
    -- the passage through the first letter carries `g`
    have eC : ocomp laws (ocast R (u' := W.wword M' ++ (c :: w)) (v' := [c] ++ (W.wword M' ++ w)) (by simp) (by simp)
          (otensor laws (W.passWord c M') (oid laws w))) (otensor laws g (oid laws (c :: w))) =
        ocomp laws (otensor laws (oid laws [c]) (otensor laws g (oid laws w)))
          (ocast R (u' := W.wword M ++ (c :: w)) (v' := [c] ++ (W.wword M ++ w)) (by simp) (by simp)
            (otensor laws (W.passWord c M) (oid laws w))) := by
      have hsplit : HEq (otensor laws g (oid laws (c :: w)))
          (otensor laws (otensor laws g (oid laws [c])) (oid laws w)) := by
        refine HEq.trans ?_ (heq_otensor_assoc _ _ _).symm
        refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
        rw [otensor_oid_oid]
        exact heq_oid (by simp)
      apply eq_of_heq
      refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _) hsplit).trans ?_
      refine HEq.trans ?_ (heq_ocomp (by simp) (by simp) (by simp) (heq_otensor_assoc _ _ _).symm
        (heq_ocast _ _ _)).symm
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor hg (obimod_oid laws _)) (obimod_oid laws _), hc,
        otensor_ocomp_obimod laws _ _ _ _ hP (obimod_oid laws _)]
    have eA : ocomp laws (otensor laws (oid laws [c]) (W.passPhysWord M' w))
          (otensor laws (oid laws [c]) (otensor laws g (oid laws w))) =
        ocomp laws (otensor laws (oid laws [c]) (otensor laws (oid laws w) g))
          (otensor laws (oid laws [c]) (W.passPhysWord M w)) := by
      rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hQ', ih,
        otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_otensor (obimod_oid laws _) hg)]
    apply eq_of_heq
    refine (heq_ocomp rfl rfl rfl (W.heq_passPhysWord_cons M' c w) HEq.rfl).trans ?_
    rw [← ocomp_assoc, eC, ocomp_assoc, eA, ← ocomp_assoc]
    refine heq_ocomp rfl rfl (by simp) ?_ (W.heq_passPhysWord_cons M c w).symm
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine heq_otensor (by simp) (by simp) rfl rfl ?_ HEq.rfl
    rw [otensor_oid_oid]
    exact heq_oid (by simp)

/-- **A map passed by every letter passes the reader word of every path**: the reader square of `g` with itself,
`r_{M', I} (g ⊗ Θ_I) = (Θ_I ⊗ g) r_{M, I}`. -/
theorem rpassWord_letterPasses {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hR : W.ReaderLaws rd) (hrb : ∀ a, R.OBimod laws (rd a)) {M M' : List W.T} {g : R.OMap (W.wword M) (W.wword M')}
    (hg : R.OBimod laws g) (pg : ∀ c, W.LetterPasses c g) (I : List (Fin p)) :
    ocomp laws (W.rpassWord rd I M') (otensor laws g (readerWord laws rd I)) =
      ocomp laws (otensor laws (readerWord laws rd I) g) (W.rpassWord rd I M) := by
  have hΘ := obimod_readerWord_of laws hrb I
  have e1 : otensor laws g (readerWord laws rd I) = ocomp laws (otensor laws g (oid laws (I.map base)))
      (otensor laws (oid laws (W.wword M)) (readerWord laws rd I)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hΘ.1]
  have e2 : ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword M')))
      (otensor laws (oid laws (I.map base)) g) = otensor laws (readerWord laws rd I) g := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hg.1]
  rw [rpassWord_eq hW hrb, rpassWord_eq hW hrb, e1]
  simp only [← ocomp_assoc]
  rw [ocomp_assoc laws (W.passPhysWord M' (I.map base)), passPhysWord_letterPasses hW hg pg (I.map base),
    ← ocomp_assoc laws (otensor laws (oid laws (I.map base)) g), passPhysWord_readerWord hW hR hrb M I,
    ocomp_assoc laws (otensor laws (readerWord laws rd I) (oid laws (W.wword M'))), e2]

end Passing

/-! ### The moving inputs of a placement -/

section Chain

variable {V : VerShared R laws} {proj : R.LetterProjections V.base}
  {pass : R.Passages V.base} {rd : R.PieceReaders V.base} {Ch : W.LocalCharts rd}

variable (W Ch proj pass) in
/-- **The moving inputs of a placement along the word** (Section 15): the opened action of the placement at a
mask, the wires of the marked letters entering at the left end and nothing leaving. -/
def wchain (U : List (Fin V.pieces)) (m : List Bool) :
    R.OMap (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty) ++ U.map V.base) (U.map V.base) :=
  ocast R rfl (by simp [wword]) (W.wactW Ch ((maskW (V.gensWith proj pass) U m).map Ch.ty) U []
    (ocast R rfl (by simp [wword]) ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)))

/-- **The placement cut at an atom is the cut of the uncut placement** (Section 15): `placeAt e U pos s = e (P s)`, `P`
the placement at the mask of the positions. -/
theorem placeAt_eq_ocut (hW : W.Laws) (e : W.Atom) (U : List (Fin V.pieces)) (pos : List ℕ)
    (s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty))) :
    W.placeAt proj pass Ch e U pos s = ocut R e.1
      (ocomp laws ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit) s) :=
  ((congrArg (fun X => ocomp laws X s) (phys_cut hW readingGens_laws e.2.1 e.2.2.2.1 e.2.2.1
    (Diag.adj (Diag.maskDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos))))).trans
    (congrArg (fun X => ocomp laws (ocut R e.1 X) s)
      (phys_adj_maskDR (G' := (V.gensWith proj pass)) (ty := Ch.ty) hW U (maskOf U.length pos)))).trans
    (ocut_ocomp laws e.1 _ s).symm

/-- **The action of a placed state is its wires moving along the word** (Section 15): for a
bimodule state `s` of the marked letters, `act_U(placeAt e U pos s) = e (wchain_U (s ⊗ 1_U))`. -/
theorem act_placeAt_eq_wchain (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (e : W.Atom) (U : List (Fin V.pieces)) (pos : List ℕ)
    {s : R.OMap [] (W.wword ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty))}
    (hs : R.OBimod laws s) :
    W.act Ch U (W.placeAt proj pass Ch e U pos s) =
      ocut R e.1 (ocomp laws (W.wchain proj pass Ch U (maskOf U.length pos)) (otensor laws s (oid laws (U.map
          V.base)))) := by
  have hP := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
    (Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos))
  have pP : ∀ c, W.LetterPasses c ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit) :=
    fun c => letterPasses_phys hW readingGens_laws c (·.elim) _
  -- the placement cut at `e` is the cut of the uncut placement
  have hA := placeAt_eq_ocut (Ch := Ch) hW e U pos s
  refine (congrArg (W.act Ch U) hA).trans ((act_ocut hW hC U e.2.1.1 _).trans (congrArg (ocut R e.1) ?_))
  -- the placement after the state is the wires of the state moving along the word
  have hgc : R.OBimod laws (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit)) := obimod_ocast _ _ hP
  have pgc : ∀ c, W.LetterPasses c (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit)) :=
    fun c => letterPasses_of_heq rfl (by simp) (heq_ocast _ _ _).symm (pP c)
  have happ := wactW_append hW hC hrb hR hri snake [] [] U
    ((maskW (V.gensWith proj pass) U (maskOf U.length pos)).map Ch.ty) [] (z₁ := s) ⟨hs.1, hs.2.2⟩ hgc hgc
    (rpassWord_letterPasses hW hR hrb hgc pgc [])
  apply eq_of_heq
  -- the action as the opened action without wires
  have hact : HEq (W.act Ch U (ocomp laws ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys
      R.unit) s)) (W.wactW Ch [] ([] ++ U) [] (ocast R rfl (by simp [wword])
        (ocomp laws (otensor laws (oid laws (W.wword (([] : List (Fin V.pieces)).map Ch.ty)))
          (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
            ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit))) s))) := by
    refine HEq.symm ((heq_wactW_nilB hW hC [] ([] ++ U) [] rfl
      (y := ocomp laws ((Diag.placeDR (V.gensWith proj pass) Ch.ty U (maskOf U.length pos)).phys R.unit) s)
        ?_).trans ?_)
    · exact (heq_ocast _ _ _).trans (heq_ocomp rfl (by simp [wword]) (by simp [wword])
        ((PhaseWire.heq_otensor_oid_left rfl _ (leftLinear_ocast _ _ hP.1)).trans (heq_ocast _ _ _)) HEq.rfl)
    · unfold act
      exact (heq_ocast _ _ _).symm
  refine hact.trans ((heq_of_eq happ).trans ?_)
  refine (heq_ocast _ _ _).trans ?_
  refine heq_ocomp (by simp [wword]) (by simp [wword]) (by simp [wword]) ?_ ?_
  · refine (PhaseWire.heq_otensor_oid_left rfl _ (obimod_wactW hW hC _ _ _ (obimod_ocast _ _ hgc)).1).trans ?_
    unfold wchain
    refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_of_eq (congrArg (W.wactW Ch _ U []) (eq_of_heq ((heq_ocast _ _ _).trans
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))))
  · refine (heq_ocast _ _ _).trans ?_
    exact heq_otensor rfl (by simp [wword]) rfl rfl (heq_wactW_nil (W := W) (Ch := Ch) [] _ hs) HEq.rfl

variable (W Ch) in
/-- **The step of the wires at a marked letter**: the first wire delivered to the letter, the others leaving. -/
def wstepT (a : Fin V.pieces) (Mw : List W.T) :
    R.OMap (W.wword (Ch.ty a :: Mw) ++ [V.base a]) ([V.base a] ++ W.wword Mw) :=
  W.wactW Ch (Ch.ty a :: Mw) [a] Mw (ocast R (u' := W.wword (Ch.ty a :: Mw))
    (v' := W.wword ([a].map Ch.ty) ++ W.wword Mw) (by simp [wword]) rfl
    (otensor laws ((Diag.id (G := readingGens Ch.ty V.spin V.parity)
      [a]).phys R.unit) (oid laws (W.wword Mw))))

variable (W Ch) in
/-- **The step of the wires at an unmarked letter**: the wires passing the letter beside the unit of its algebra. -/
def wstepF (a : Fin V.pieces) (Mw : List W.T) : R.OMap (W.wword Mw ++ [V.base a]) ([V.base a] ++ W.wword Mw) :=
  W.wactW Ch Mw [a] Mw (otensor laws ((Diag.unit (G := readingGens Ch.ty V.spin
    V.parity) a).phys R.unit) (oid laws (W.wword Mw)))

/-- **The wires at a marked first letter** (Section 15): the step delivering the first wire, then the wires of
the rest along the rest of the word. -/
theorem wchain_cons_true (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (a : Fin V.pieces) (U : List (Fin V.pieces)) (m : List Bool) :
    W.wchain proj pass Ch (a :: U) (true :: m) = ocast R (by simp [maskW]) rfl
      (ocomp laws (otensor laws (oid laws [V.base a]) (W.wchain proj pass Ch U m))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (W.wstepT Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty))
            (oid laws (U.map V.base))))) := by
  have hPU := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.placeDR (V.gensWith proj pass) Ch.ty U m)
  have pPU : ∀ c, W.LetterPasses c ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit) :=
    fun c => letterPasses_phys hW readingGens_laws c (·.elim) _
  have hI := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
    (Diag.id (G := readingGens Ch.ty V.spin V.parity) [a])
  have hgc : R.OBimod laws (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)) := obimod_ocast _ _ hPU
  have pgc : ∀ c, W.LetterPasses c (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)) :=
    fun c => letterPasses_of_heq rfl (by simp) (heq_ocast _ _ _).symm (pPU c)
  have hz : R.OBimod laws (ocast R (u' := W.wword (Ch.ty a :: (maskW (V.gensWith proj pass) U m).map Ch.ty))
      (v' := W.wword ([a].map Ch.ty) ++ W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)) (by simp [wword]) rfl
      (otensor laws ((Diag.id (G := readingGens Ch.ty V.spin V.parity)
        [a]).phys R.unit) (oid laws (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))))) :=
    obimod_ocast _ _ (obimod_otensor hI (obimod_oid laws _))
  have happ := wactW_append hW hC hrb hR hri snake (Ch.ty a :: (maskW (V.gensWith proj pass) U m).map Ch.ty) [a] U
    ((maskW (V.gensWith proj pass) U m).map Ch.ty) [] ⟨hz.1, hz.2.2⟩ hgc hgc
    (rpassWord_letterPasses hW hR hrb hgc pgc [a])
  -- the placement at `a :: U` is the placement at `U` after the identity at `a`
  have hsplit : HEq ((Diag.placeDR (V.gensWith proj pass) Ch.ty (a :: U) (true :: m)).phys R.unit)
      (ocomp laws (otensor laws (oid laws (W.wword ([a].map Ch.ty)))
        (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
          ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)))
        (ocast R (u' := W.wword (Ch.ty a :: (maskW (V.gensWith proj pass) U m).map Ch.ty))
          (v' := W.wword ([a].map Ch.ty) ++ W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))
          (by simp [wword]) rfl
          (otensor laws ((Diag.id (G := readingGens Ch.ty V.spin V.parity)
            [a]).phys R.unit) (oid laws (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)))))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocomp (by simp [wword]) rfl (by simp [wword])
      (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)) (heq_ocast _ _ _)).symm
    rw [otensor_ocomp_obimod laws _ _ _ _ hI hPU, ocomp_oid_left laws _ hI.1, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  refine HEq.trans ?_ ((heq_of_eq happ).trans ?_)
  · exact heq_of_eq (congrArg (W.wactW Ch _ (a :: U) []) (eq_of_heq ((heq_ocast _ _ _).trans
      (hsplit.trans (heq_ocast _ _ _).symm))))
  · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    refine heq_ocomp (by simp) (by simp) (by simp [wword]) ?_ ?_
    · refine heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl ?_
      unfold wchain
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_of_eq (congrArg (W.wactW Ch _ U []) (eq_of_heq ((heq_ocast _ _ _).trans
        ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))))
    · unfold wstepT
      exact HEq.rfl

/-- **The wires at an unmarked first letter** (Section 15): the step passing the letter, then the wires along
the rest of the word. -/
theorem wchain_cons_false (hW : W.Laws) (hC : Ch.Laws) (hR : W.ReaderLaws rd)
    (hrb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake)
    (a : Fin V.pieces) (U : List (Fin V.pieces)) (m : List Bool) :
    W.wchain proj pass Ch (a :: U) (false :: m) = ocast R (by simp [maskW]) rfl
      (ocomp laws (otensor laws (oid laws [V.base a]) (W.wchain proj pass Ch U m))
        (ocast R rfl (List.append_assoc _ _ _)
          (otensor laws (W.wstepF Ch a ((maskW (V.gensWith proj pass) U m).map Ch.ty))
            (oid laws (U.map V.base))))) := by
  have hPU := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.placeDR (V.gensWith proj pass) Ch.ty U m)
  have pPU : ∀ c, W.LetterPasses c ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit) :=
    fun c => letterPasses_phys hW readingGens_laws c (·.elim) _
  have hI := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
    (Diag.unit (G := readingGens Ch.ty V.spin V.parity) a)
  have hgc : R.OBimod laws (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)) := obimod_ocast _ _ hPU
  have pgc : ∀ c, W.LetterPasses c (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
      ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)) :=
    fun c => letterPasses_of_heq rfl (by simp) (heq_ocast _ _ _).symm (pPU c)
  have hz : R.OBimod laws (otensor laws ((Diag.unit (G := readingGens Ch.ty V.spin
      V.parity) a).phys R.unit)
      (oid laws (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty)))) :=
    obimod_otensor hI (obimod_oid laws _)
  have happ := wactW_append hW hC hrb hR hri snake ((maskW (V.gensWith proj pass) U m).map Ch.ty) [a] U
    ((maskW (V.gensWith proj pass) U m).map Ch.ty) [] ⟨hz.1, hz.2.2⟩ hgc hgc
    (rpassWord_letterPasses hW hR hrb hgc pgc [a])
  -- the placement at `a :: U` is the placement at `U` after the unit at `a`
  have hsplit : HEq ((Diag.placeDR (V.gensWith proj pass) Ch.ty (a :: U) (false :: m)).phys R.unit)
      (ocomp laws (otensor laws (oid laws (W.wword ([a].map Ch.ty)))
        (ocast R rfl (by simp : W.wword (U.map Ch.ty) = W.wword (U.map Ch.ty ++ []))
          ((Diag.placeDR (V.gensWith proj pass) Ch.ty U m).phys R.unit)))
        (otensor laws ((Diag.unit (G := readingGens Ch.ty V.spin V.parity)
          a).phys R.unit) (oid laws (W.wword ((maskW (V.gensWith proj pass) U m).map Ch.ty))))) := by
    refine (heq_ocast _ _ _).trans ?_
    refine HEq.trans ?_ (heq_ocomp rfl rfl (by simp [wword])
      (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _)) HEq.rfl).symm
    rw [otensor_ocomp_obimod laws _ _ _ _ hI hPU, ocomp_oid_left laws _ hI.1, ocomp_oid_right]
  apply eq_of_heq
  refine (heq_ocast _ _ _).trans ?_
  refine HEq.trans ?_ ((heq_of_eq happ).trans ?_)
  · exact heq_of_eq (congrArg (W.wactW Ch _ (a :: U) []) (eq_of_heq ((heq_ocast _ _ _).trans
      (hsplit.trans (heq_ocast _ _ _).symm))))
  · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    refine heq_ocomp (by simp) (by simp) (by simp [wword]) ?_ ?_
    · refine heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl ?_
      unfold wchain
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact heq_of_eq (congrArg (W.wactW Ch _ U []) (eq_of_heq ((heq_ocast _ _ _).trans
        ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))))
    · unfold wstepF
      exact HEq.rfl

end Chain

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
