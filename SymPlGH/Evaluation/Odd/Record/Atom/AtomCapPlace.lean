module

public import SymPlGH.Evaluation.Odd.Record.QueryPerimeter
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole

/-!
# The placement at a middle word

See Section 15.

The placement diagram at the mask of a middle word `M` of `Lw ++ M ++ Rw` (`padMask`), read at the unit, is the units
on `Lw` and `Rw` around the neutral projection of `M` (`heq_placeDR_padMask`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open HullProduct

namespace RecordDatum

namespace WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

/-- **The mask of a middle word**: false on the `l` letters before, true on the `m` letters of the word, false on the
`r` letters after. -/
def padMask (l m r : ℕ) : List Bool := List.replicate l false ++ List.replicate m true ++ List.replicate r false

section Placement

variable (G' : VGens R) (ty : Fin G'.pieces → W.T)

/-- Masking a word by the all-false mask gives the empty word. -/
theorem maskW_replicate_false : ∀ Rw : List (Fin G'.pieces), maskW G' Rw (List.replicate Rw.length false) = []
  | [] => rfl
  | _ :: Rw => maskW_replicate_false Rw

/-- The letters kept by the mask of a middle word are the middle word. -/
theorem maskW_padMask : ∀ (Lw M Rw : List (Fin G'.pieces)),
    maskW G' (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length) = M
  | _ :: Lw, M, Rw => maskW_padMask Lw M Rw
  | [], a :: M, Rw => congrArg (a :: ·) (maskW_padMask [] M Rw)
  | [], [], Rw => maskW_replicate_false G' Rw

/-- **The placement of units at every letter is the unit of the word.** -/
theorem heq_placeDR_falses (hW : W.Laws) : ∀ Rw : List (Fin G'.pieces),
    HEq ((Diag.placeDR G' ty Rw (List.replicate Rw.length false)).phys R.unit) (W.unitWord (Rw.map ty))
  | [] => heq_of_eq (ocut_unit laws _)
  | a :: Rw => by
    show HEq (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) a).phys R.unit)
      ((Diag.placeDR G' ty Rw (List.replicate Rw.length false)).phys R.unit))) _
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (W.heq_unitWord_cons (ty a) (Rw.map ty)).symm)
    refine heq_otensor (by simp [wword]) (by simp [wword]) (by rw [maskW_replicate_false]; rfl) rfl ?_
      (heq_placeDR_falses hW Rw)
    show HEq (ocut R R.unit (ocast R rfl (wword_single _).symm (W.unit (ty a)))) _
    rw [ocut_unit laws]
    exact heq_ocast _ _ _

/-- **The placement at the mask of a middle word**: the units on the outer words around the neutral projection of the
middle word, at the unit. -/
theorem heq_placeDR_padMask (hW : W.Laws) : ∀ (Lw M Rw : List (Fin G'.pieces)),
    HEq ((Diag.placeDR G' ty (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length)).phys R.unit)
      (otensor laws (otensor laws (W.unitWord (Lw.map ty)) (W.projWord (M.map ty))) (W.unitWord (Rw.map ty)))
  | c :: Lw, M, Rw => by
    show HEq (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) c).phys R.unit)
      ((Diag.placeDR G' ty (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length)).phys R.unit))) _
    refine (heq_ocast _ _ _).trans ?_
    have hu : HEq ((Diag.unit (G := readingGens ty G'.spin G'.parity) c).phys R.unit) (W.unit (ty c)) := by
      show HEq (ocut R R.unit (ocast R rfl (wword_single _).symm (W.unit (ty c)))) _
      rw [ocut_unit laws]
      exact heq_ocast _ _ _
    refine (heq_otensor (by simp [wword]) (by simp [wword])
      (by rw [maskW_padMask]; simp only [List.nil_append, List.append_nil])
      (by simp [wword]) hu
      (heq_placeDR_padMask hW Lw M Rw)).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl ?_ HEq.rfl
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine heq_otensor (by simp) (by simp [wword]) rfl rfl ?_ HEq.rfl
    exact (W.heq_unitWord_cons (ty c) (Lw.map ty)).symm
  | [], a :: M, Rw => by
    show HEq (ocast R _ _ (otensor laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit)
      ((Diag.placeDR G' ty ([] ++ M ++ Rw) (padMask 0 M.length Rw.length)).phys R.unit))) _
    refine (heq_ocast _ _ _).trans ?_
    have hp : HEq ((Diag.id (G := readingGens ty G'.spin G'.parity) [a]).phys R.unit) (W.proj (ty a)) := by
      show HEq (ocut R R.unit (W.projWord ([a].map ty))) _
      rw [ocut_unit laws]
      show HEq (ocast R _ _ (otensor laws (W.proj (ty a)) (oid laws []))) _
      refine (heq_ocast _ _ _).trans ?_
      rw [otensor_oid_nil laws _ (hW.obimod_proj (ty a)).1]
      exact heq_ocast _ _ _
    have ih := heq_placeDR_padMask hW [] M Rw
    have h0 : ∀ {u v : List (Fin R.letters)} (f : R.OMap u v), R.LeftLinear f →
        HEq (otensor laws (W.unitWord (([] : List (Fin G'.pieces)).map ty)) f) f := fun f hf =>
      heq_of_eq (oid_nil_otensor laws f hf)
    refine (heq_otensor (by simp [wword]) (by simp [wword])
      (by rw [maskW_padMask]; simp only [List.nil_append, List.append_nil])
      (by simp [wword]) hp
      ih).trans ?_
    refine (heq_otensor_assoc _ _ _).symm.trans ?_
    refine heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl ?_ HEq.rfl
    refine (heq_otensor (by simp) (by simp) (by simp [wword]) (by simp [wword]) HEq.rfl
      (h0 _ (W.obimod_projWord hW _).1)).trans ?_
    refine HEq.trans ?_ (h0 _ (W.obimod_projWord hW _).1).symm
    exact (heq_ocast _ _ _).symm
  | [], [], Rw => by
    refine (heq_placeDR_falses G' ty hW Rw).trans ?_
    refine HEq.trans ?_ (heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl
      (heq_of_eq (oid_nil_otensor laws (W.projWord []) (W.obimod_projWord hW []).1)).symm HEq.rfl)
    exact (heq_of_eq (oid_nil_otensor laws _ (obimod_unitWord hW _).1)).symm

/-- **A neutral state placed at the mask of a middle word** is the state between the units of the outer words: the
placement diagram at the unit applied to `s` is `u_L ⊗ s ⊗ u_R`, for `s` fixed by the neutral projection. -/
theorem heq_placeDR_padMask_ocomp (hW : W.Laws) (Lw M Rw : List (Fin G'.pieces))
    {s : R.OMap [] (W.wword ((maskW G' (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length)).map ty))}
    {s₀ : R.OMap [] (W.wword (M.map ty))} (hss : HEq s s₀) (hs₀ : R.OBimod laws s₀)
    (hQ : ocomp laws (W.projWord (M.map ty)) s₀ = s₀) :
    HEq (ocomp laws ((Diag.placeDR G' ty (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length)).phys R.unit) s)
      (W.placeMid (Lw.map ty) (M.map ty) (Rw.map ty) s₀) := by
  have hM : W.wword ((maskW G' (Lw ++ M ++ Rw) (padMask Lw.length M.length Rw.length)).map ty) =
      W.wword (M.map ty) := by
    rw [maskW_padMask]
  have hs' : HEq s (otensor laws (otensor laws (oid laws []) s₀) (oid laws [])) := by
    refine hss.trans ?_
    rw [otensor_oid_nil laws _ (leftLinear_otensor laws _ _), oid_nil_otensor laws _ hs₀.1]
    exact (heq_ocast _ _ _).symm
  refine (heq_ocomp rfl (by rw [hM]; simp) (by simp [wword]) (heq_placeDR_padMask G' ty hW Lw M Rw) hs').trans ?_
  rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_otensor (obimod_oid laws []) hs₀) (obimod_unitWord hW _),
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) (W.obimod_projWord hW _), hQ, ocomp_oid_right,
    ocomp_oid_right]
  exact (heq_ocast _ _ _).symm

/-- Masking a word with a block inserted in the middle under an all-false mask is masking the word without the block.
-/
theorem maskW_insert : ∀ (Lw : List (Fin G'.pieces)) (mL : List Bool), mL.length = Lw.length →
    ∀ (B Rw : List (Fin G'.pieces)) (mR : List Bool),
      maskW G' (Lw ++ B ++ Rw) (mL ++ List.replicate B.length false ++ mR) = maskW G' Lw mL ++ maskW G' Rw mR
  | [], [], _, [], _, _ => rfl
  | [], [], _, _ :: B, Rw, mR => maskW_insert [] [] rfl B Rw mR
  | _ :: Lw, true :: mL, h, B, Rw, mR => congrArg (_ :: ·) (maskW_insert Lw mL (Nat.succ.inj h) B Rw mR)
  | _ :: Lw, false :: mL, h, B, Rw, mR => maskW_insert Lw mL (Nat.succ.inj h) B Rw mR

/-- Masking a concatenated word by a concatenated mask is the concatenation of the masked words. -/
theorem maskW_append_eq : ∀ (Lw : List (Fin G'.pieces)) (mL : List Bool), mL.length = Lw.length →
    ∀ (Rw : List (Fin G'.pieces)) (mR : List Bool),
      maskW G' (Lw ++ Rw) (mL ++ mR) = maskW G' Lw mL ++ maskW G' Rw mR
  | [], [], _, _, _ => rfl
  | _ :: Lw, true :: mL, h, Rw, mR => congrArg (_ :: ·) (maskW_append_eq Lw mL (Nat.succ.inj h) Rw mR)
  | _ :: Lw, false :: mL, h, Rw, mR => maskW_append_eq Lw mL (Nat.succ.inj h) Rw mR

/-- **The unit inserted between two words of whole letters**: `1_L ⊗ u_B ⊗ 1_R`. -/
abbrev insUnit (Lw B Rw : List (Fin G'.pieces)) :
    R.OMap (W.wword (Lw.map ty) ++ [] ++ W.wword (Rw.map ty))
      (W.wword (Lw.map ty) ++ W.wword (B.map ty) ++ W.wword (Rw.map ty)) :=
  otensor laws (otensor laws (oid laws (W.wword (Lw.map ty))) (W.unitWord (B.map ty))) (oid laws (W.wword (Rw.map ty)))

/-- The placed unit at a word headed by `c` with mask head `false` is the unit of `c` tensored with the placed unit at
the tail. -/
theorem heq_placeDR_cons_false (c : Fin G'.pieces) (U : List (Fin G'.pieces)) (m : List Bool) :
    HEq ((Diag.placeDR G' ty (c :: U) (false :: m)).phys R.unit)
      (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) c).phys R.unit)
        ((Diag.placeDR G' ty U m).phys R.unit)) :=
  heq_ocast _ _ _

/-- The placed unit at a word headed by `c` with mask head `true` is the identity of `c` tensored with the placed unit
at the tail. -/
theorem heq_placeDR_cons_true (c : Fin G'.pieces) (U : List (Fin G'.pieces)) (m : List Bool) :
    HEq ((Diag.placeDR G' ty (c :: U) (true :: m)).phys R.unit)
      (otensor laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [c]).phys R.unit)
        ((Diag.placeDR G' ty U m).phys R.unit)) :=
  heq_ocast _ _ _

/-- `heq_placeDR_insert` with no word before. -/
theorem heq_placeDR_insert_nil (hW : W.Laws) (Rw : List (Fin G'.pieces)) (mR : List Bool) :
    ∀ B : List (Fin G'.pieces),
    HEq ((Diag.placeDR G' ty ([] ++ B ++ Rw) ([] ++ List.replicate B.length false ++ mR)).phys R.unit)
      (ocomp laws (insUnit G' ty [] B Rw)
        (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty ([] ++ Rw) ([] ++ mR)).phys R.unit))) := by
  intro B
  induction B with
  | nil =>
      show HEq ((Diag.placeDR G' ty Rw mR).phys R.unit) (ocomp laws (insUnit G' ty [] [] Rw)
        (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty Rw mR).phys R.unit)))
      have hP := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.placeDR G' ty Rw mR)
      have hI : HEq (insUnit G' ty [] [] Rw) (oid laws (W.wword (Rw.map ty))) := by
        show HEq (otensor laws (otensor laws (oid laws []) (oid laws [])) (oid laws (W.wword (Rw.map ty)))) _
        rw [otensor_oid_oid, otensor_oid_oid]
        exact heq_oid (by simp)
      have key := heq_ocomp (laws := laws) rfl (by simp [wword]) (by simp [wword]) hI
        (heq_ocast rfl (by simp [wword]) ((Diag.placeDR G' ty Rw mR).phys R.unit))
      rw [ocomp_oid_left laws _ hP.1] at key
      exact key.symm
  | cons b B ihB =>
      show HEq (ocast R _ _ (otensor laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) b).phys R.unit)
        ((Diag.placeDR G' ty ([] ++ B ++ Rw) ([] ++ List.replicate B.length false ++ mR)).phys R.unit)))
        (ocomp laws (insUnit G' ty [] (b :: B) Rw)
          (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty Rw mR).phys R.unit)))
      refine (heq_ocast _ _ _).trans ?_
      have hu : HEq ((Diag.unit (G := readingGens ty G'.spin G'.parity) b).phys R.unit) (W.unit (ty b)) := by
        show HEq (ocut R R.unit (ocast R rfl (wword_single _).symm (W.unit (ty b)))) _
        rw [ocut_unit laws]
        exact heq_ocast _ _ _
      have hP := obimod_phys hW readingGens_laws (R.isCentral_unit laws) (Diag.placeDR G' ty ([] ++ Rw) ([] ++ mR))
      have hIB : R.OBimod laws (insUnit G' ty [] B Rw) :=
        obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW _)) (obimod_oid laws _)
      refine (heq_otensor (by simp [wword]) (by simp [wword])
        (by rw [maskW_insert G' [] [] rfl]; simp [wword, maskW]) (by simp [wword]) hu
        (ihB)).trans ?_
      -- `u_b ⊗ (I P) = (u_b ⊗ I) (1 ⊗ P)`
      have hslide : otensor laws (W.unit (ty b)) (ocomp laws (insUnit G' ty [] B Rw)
          (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty ([] ++ Rw) ([] ++ mR)).phys R.unit))) =
          ocomp laws (otensor laws (W.unit (ty b)) (insUnit G' ty [] B Rw))
            (otensor laws (oid laws [])
              (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty ([] ++ Rw) ([] ++ mR)).phys R.unit))) := by
        rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws []) hIB, ocomp_oid_right]
      rw [hslide]
      refine heq_ocomp rfl (by simp [wword]) (by simp [wword]) ?_ ?_
      · show HEq (otensor laws (W.unit (ty b)) (otensor laws (otensor laws (oid laws []) (W.unitWord (B.map ty)))
          (oid laws (W.wword (Rw.map ty))))) (otensor laws (otensor laws (oid laws [])
            (W.unitWord ((b :: B).map ty))) (oid laws (W.wword (Rw.map ty))))
        refine (heq_otensor_assoc _ _ _).symm.trans ?_
        refine heq_otensor (by simp) (by simp [wword]) rfl rfl ?_ HEq.rfl
        refine (heq_otensor (by simp) (by simp) rfl rfl HEq.rfl
          (heq_of_eq (oid_nil_otensor laws _ (obimod_unitWord hW _).1))).trans ?_
        refine HEq.trans ?_ (heq_of_eq (oid_nil_otensor laws _ (obimod_unitWord hW _).1)).symm
        exact (W.heq_unitWord_cons (ty b) (B.map ty)).symm
      · rw [oid_nil_otensor laws _ (leftLinear_ocast _ _ hP.1)]
        exact (heq_ocast _ _ _).trans (heq_ocast _ _ _).symm

/-- **The placement with units at an inserted word** is the unit inserted after the placement on the word without
it. -/
theorem heq_placeDR_insert (hW : W.Laws) (Lw : List (Fin G'.pieces)) : ∀ (mL : List Bool), mL.length = Lw.length →
    ∀ (B Rw : List (Fin G'.pieces)) (mR : List Bool),
    HEq ((Diag.placeDR G' ty (Lw ++ B ++ Rw) (mL ++ List.replicate B.length false ++ mR)).phys R.unit)
      (ocomp laws (insUnit G' ty Lw B Rw)
        (ocast R rfl (by simp [wword]) ((Diag.placeDR G' ty (Lw ++ Rw) (mL ++ mR)).phys R.unit))) := by
  induction Lw with
  | nil =>
    intro mL hL B Rw mR
    obtain rfl : mL = [] := List.eq_nil_of_length_eq_zero hL
    exact heq_placeDR_insert_nil G' ty hW Rw mR B
  | cons c Lw ihL =>
    intro mL hL B Rw mR
    cases mL with
    | nil => exact absurd hL (by simp)
    | cons x mL =>
    have hL' : mL.length = Lw.length := Nat.succ.inj hL
    have ih := ihL mL hL' B Rw mR
    have hXY : W.wword ((maskW G' (Lw ++ B ++ Rw) (mL ++ List.replicate B.length false ++ mR)).map
        (readingGens ty G'.spin G'.parity).ty) =
        W.wword ((maskW G' (Lw ++ Rw) (mL ++ mR)).map (readingGens ty G'.spin G'.parity).ty) := by
      rw [maskW_insert G' Lw mL hL', maskW_append_eq G' Lw mL hL']
    have hIB : R.OBimod laws (insUnit G' ty Lw B Rw) :=
      obimod_otensor (obimod_otensor (obimod_oid laws _) (obimod_unitWord hW _)) (obimod_oid laws _)
    have hI : HEq (otensor laws (oid laws (W.wword ([c].map ty))) (insUnit G' ty Lw B Rw))
        (insUnit G' ty (c :: Lw) B Rw) := by
      show HEq (otensor laws (oid laws (W.wword ([c].map ty))) (otensor laws (otensor laws
        (oid laws (W.wword (Lw.map ty))) (W.unitWord (B.map ty))) (oid laws (W.wword (Rw.map ty)))))
        (otensor laws (otensor laws (oid laws (W.wword ((c :: Lw).map ty))) (W.unitWord (B.map ty)))
          (oid laws (W.wword (Rw.map ty))))
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      refine heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl ?_ HEq.rfl
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      refine heq_otensor (by simp [wword]) (by simp [wword]) rfl rfl ?_ HEq.rfl
      rw [otensor_oid_oid]
      exact heq_oid (by simp [wword])
    cases x
    · have h1 := heq_placeDR_cons_false G' ty c (Lw ++ B ++ Rw) (mL ++ List.replicate B.length false ++ mR)
      have h2 := heq_placeDR_cons_false G' ty c (Lw ++ Rw) (mL ++ mR)
      have hDc := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
        (Diag.unit (G := readingGens ty G'.spin G'.parity) c)
      refine (h1.trans (heq_otensor rfl rfl hXY (by simp [wword]) (HEq.refl _) ih)).trans ?_
      rw [← ocomp_oid_left laws ((Diag.unit (G := readingGens ty G'.spin G'.parity) c).phys R.unit) hDc.1,
        ← otensor_ocomp_obimod laws _ _ _ _ hDc hIB]
      refine heq_ocomp (by simp [wword, maskW]) (by simp [wword]) (by simp [wword]) hI ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact (heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl (heq_ocast _ _ _)).trans h2.symm
    · have h1 := heq_placeDR_cons_true G' ty c (Lw ++ B ++ Rw) (mL ++ List.replicate B.length false ++ mR)
      have h2 := heq_placeDR_cons_true G' ty c (Lw ++ Rw) (mL ++ mR)
      have hDc := obimod_phys hW readingGens_laws (R.isCentral_unit laws)
        (Diag.id (G := readingGens ty G'.spin G'.parity) [c])
      refine (h1.trans (heq_otensor rfl rfl hXY (by simp [wword]) (HEq.refl _) ih)).trans ?_
      rw [← ocomp_oid_left laws ((Diag.id (G := readingGens ty G'.spin G'.parity) [c]).phys R.unit) hDc.1,
        ← otensor_ocomp_obimod laws _ _ _ _ hDc hIB]
      refine heq_ocomp (by simp [wword, maskW]) (by simp [wword]) (by simp [wword]) hI ?_
      refine HEq.trans ?_ (heq_ocast _ _ _).symm
      exact (heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl (heq_ocast _ _ _)).trans h2.symm

end Placement

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
