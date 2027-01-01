module

public import SymPlGH.Evaluation.Odd.Record.PassageCap
public import SymPlGH.Evaluation.Odd.Record.WordAlgebra
public import SymPlGH.Evaluation.Odd.Record.MoveLeftPassage

/-!
# The product of the neutral algebra of a word, uncut

Lemma 15.24 (the endomorphism algebra of a word is the ordered graded product of
the letter algebras by the supplied crossings), Lemma 15.17 (the neutral maps and the symmetry
by cabling).

The structural maps of the verification category at a component `e` are the cuts by `e` of uncut neutral
maps built by the same recursion: `moveLeft0` (the letter algebra `H_a` carried left past a word) and
`wordMul0` (the product of `H_U`). Their values are neutral (`moveLeft0_mem`, `wordMul0_mem`), and the cut
values are the values of `NMor.moveLeft`, `NMor.wordMul` (`moveLeft_cut`, `wordMul_cut`): the cut by `e` stands
at the left end, since the cut of a compressed first factor passes to the left end of a tensor product
(`cut_otensor`).

The neutral symmetry is the passage of a letter algebra past a letter and its dual on the neutral range
(`symm0_val`), from the law `pass_projSlot` of the supplied passages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace VerificationData

open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- **The tensor product of two cut maps is the cut tensor product**, for a compressed bimodule first
factor. -/
theorem cut_otensor {U W : List (Fin V.pieces)} {u' v' : List (Fin R.letters)}
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)) (g : R.OMap u' v')
    (hf : compress laws V.proj f = f) (hfb : R.OBimod laws f) :
    otensor laws (ocut R V.comp f) (ocut R V.comp g) = ocut R V.comp (otensor laws f g) := by
  rw [otensor_ocut_left laws V.comp_central, V.otensor_ocut_compressed f g hf hfb, V.ocut_comp_comp]

/-- **The composite of two cut maps is the cut composite.** -/
theorem cut_ocomp {u v w : List (Fin R.letters)} (g : R.OMap v w) (f : R.OMap u v) (hgb : R.OBimod laws g) :
    ocomp laws (ocut R V.comp g) (ocut R V.comp f) = ocut R V.comp (ocomp laws g f) := by
  rw [ocomp_ocut_right laws V.comp_central _ _ (obimod_ocut V.comp_central hgb).1
    (obimod_ocut V.comp_central hgb).2.1, ← ocut_ocomp, V.ocut_comp_comp]

/-- The neutral symmetry of two letter algebras. -/
abbrev symm0 (a c : Fin V.pieces) : R.OMap (R.jflat V.base [a, c]) (R.jflat V.base [c, a]) :=
  compress laws V.proj (RecordDatum.symm laws V.pass a c)

/-- The neutral product of a letter algebra. -/
abbrev mul0 (a : Fin V.pieces) : R.OMap (R.jflat V.base [a, a]) (R.jflat V.base [a]) :=
  compress laws V.proj (letterMul laws a)

/-- **The letter algebra `H_a` carried left past a word `U`**, uncut: the neutral symmetries, cabled. -/
def moveLeft0 (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), R.OMap (R.jflat V.base (U ++ a :: W)) (R.jflat V.base (a :: (U ++ W)))
  | [], W => projWord laws V.proj (a :: W)
  | b :: U, W =>
      ocomp laws
        (ocast R (jflat_append V.base [b, a] (U ++ W)).symm (jflat_append V.base [a, b] (U ++ W)).symm
          (otensor laws (V.symm0 b a) (projWord laws V.proj (U ++ W))))
        (ocast R (jflat_append V.base [b] (U ++ a :: W)).symm (jflat_append V.base [b] (a :: (U ++ W))).symm
          (otensor laws (projWord laws V.proj [b]) (moveLeft0 a U W)))

/-- **The product of the neutral algebra of a word**, uncut. -/
def wordMul0 : ∀ U : List (Fin V.pieces), R.OMap (R.jflat V.base (U ++ U)) (R.jflat V.base U)
  | [] => projWord laws V.proj []
  | a :: U =>
      ocomp laws
        (ocast R (jflat_append V.base [a, a] (U ++ U)).symm (jflat_append V.base [a] U).symm
          (otensor laws (V.mul0 a) (wordMul0 U)))
        (ocast R (jflat_append V.base [a] (U ++ a :: U)).symm (jflat_append V.base [a] (a :: (U ++ U))).symm
          (otensor laws (projWord laws V.proj [a]) (V.moveLeft0 a U U)))

/-- Moving the piece `a` to the left across `U` is a neutral map. -/
theorem moveLeft0_mem (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), V.moveLeft0 a U W ∈ V.neutral (U ++ a :: W) (a :: (U ++ W))
  | [], W => V.neutral_id (a :: W)
  | b :: U, W => V.neutral_comp _ _
      (V.neutral_tensor _ _ (V.neutral_id [b]) (moveLeft0_mem a U W))
      (V.neutral_tensor _ _ (V.neutral_symm b a) (V.neutral_id (U ++ W)))

/-- The uncut product of the neutral algebra of a word is a neutral map. -/
theorem wordMul0_mem : ∀ U : List (Fin V.pieces), V.wordMul0 U ∈ V.neutral (U ++ U) U
  | [] => V.neutral_id []
  | a :: U => V.neutral_comp _ _
      (V.neutral_tensor _ _ (V.neutral_id [a]) (V.moveLeft0_mem a U U))
      (V.neutral_tensor _ _ (V.neutral_mul a) (wordMul0_mem U))

/-- The tensor product of two cut neutral maps, cast to the joined words, is the cut of the neutral tensor
product. -/
theorem cut_otensor_cast {U W U' W' : List (Fin V.pieces)}
    (f : R.OMap (R.jflat V.base U) (R.jflat V.base W)) (g : R.OMap (R.jflat V.base U') (R.jflat V.base W'))
    (hf : f ∈ V.neutral U W) :
    ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm
        (otensor laws (ocut R V.comp f) (ocut R V.comp g)) =
      ocut R V.comp (ocast R (jflat_append V.base U U').symm (jflat_append V.base W W').symm (otensor laws f g)) := by
  rw [V.cut_otensor f g (V.neutral_proj f hf) (V.obimod_neutral hf), ocut_ocast]

/-- **The cut value of `NMor.moveLeft` is the cut of the neutral `moveLeft0`.** -/
theorem moveLeft_cut (a : Fin V.pieces) :
    ∀ U W : List (Fin V.pieces), (NMor.moveLeft V a U W).1 = ocut R V.comp (V.moveLeft0 a U W)
  | [], _ => rfl
  | b :: U, W => by
    have ih := moveLeft_cut a U W
    simp only [NMor.moveLeft, NMor.comp, NMor.tensor, NMor.id, NMor.symm]
    rw [ih, V.cut_otensor_cast _ _ (V.neutral_symm b a), V.cut_otensor_cast _ _ (V.neutral_id [b])]
    exact V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_tensor _ _ (V.neutral_symm b a) (V.neutral_id (U ++ W))))

/-- **The cut value of `NMor.wordMul` is the cut of the neutral `wordMul0`.** -/
theorem wordMul_cut : ∀ U : List (Fin V.pieces), (NMor.wordMul V U).1 = ocut R V.comp (V.wordMul0 U)
  | [] => rfl
  | a :: U => by
    have ih := wordMul_cut U
    simp only [NMor.wordMul, NMor.comp, NMor.tensor, NMor.id, NMor.mul]
    rw [ih, V.moveLeft_cut a U U, V.cut_otensor_cast _ _ (V.neutral_mul a), V.cut_otensor_cast _ _ (V.neutral_id [a])]
    exact V.cut_ocomp _ _ (V.obimod_neutral (V.neutral_tensor _ _ (V.neutral_mul a) (V.wordMul0_mem U)))

/-- A neutral map is fixed by the neutral projections of its words. -/
theorem projWord_ocomp_neutral {U W : List (Fin V.pieces)} {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hf : f ∈ V.neutral U W) : ocomp laws (projWord laws V.proj W) f = f := by
  have h := V.neutral_proj f hf
  conv_lhs => rw [← h]
  unfold compress
  rw [ocomp_assoc, V.projWord_idem']
  exact h

/-- A neutral map absorbs the word projection on the right. -/
theorem ocomp_projWord_neutral {U W : List (Fin V.pieces)} {f : R.OMap (R.jflat V.base U) (R.jflat V.base W)}
    (hf : f ∈ V.neutral U W) : ocomp laws f (projWord laws V.proj U) = f := by
  have h := V.neutral_proj f hf
  conv_lhs => rw [← h]
  unfold compress
  rw [← ocomp_assoc, ← ocomp_assoc, V.projWord_idem']
  exact h

/-- The word projection is a bimodule map. -/
theorem obimod_projWord0 (U : List (Fin V.pieces)) : R.OBimod laws (projWord laws V.proj U) :=
  obimod_projWord laws V.proj V.obimod_proj U

/-- The word projections of equal words are heterogeneously equal. -/
theorem heq_projWord_of_eq {U U' : List (Fin V.pieces)} (h : U = U') :
    HEq (projWord laws V.proj U) (projWord laws V.proj U') := by
  subst h
  rfl

/-- The word projection of a concatenation is the tensor product of the word projections. -/
theorem heq_projWord_append (U W : List (Fin V.pieces)) :
    HEq (projWord laws V.proj (U ++ W)) (otensor laws (projWord laws V.proj U) (projWord laws V.proj W)) := by
  rw [projWord_append laws V.proj V.obimod_proj U W]
  exact heq_ocast _ _ _

/-- **The neutral symmetry is the passage on the neutral range** (Section 15): `Q symm Q = passTwo ∘ Q`, from
the law `pass_projSlot` of the supplied passages. -/
theorem symm0_val (c a : Fin V.pieces) :
    HEq (V.symm0 c a)
      (ocomp laws (passTwo laws V.pass (V.base a) [c])
        (ocast R (u' := (R.jflat V.base [c] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [c] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [c, a]))) := by
  have hca : HEq (projWord laws V.proj [c, a]) (otensor laws (V.proj c) (V.proj a)) :=
    (V.heq_projWord_cons c [a]).trans (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
      (heq_of_eq (V.projWord_single a)))
  have hac : HEq (projWord laws V.proj [a, c]) (otensor laws (V.proj a) (V.proj c)) :=
    (V.heq_projWord_cons a [c]).trans (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl
      (heq_of_eq (V.projWord_single c)))
  have hS : HEq (RecordDatum.symm laws V.pass c a) (passLetter laws V.pass a [c]) :=
    (V.symm_heq c a).trans (V.passLetter_heq a [c]).symm
  have hT : HEq (passTwo laws V.pass (V.base a) [c]) (passLetter laws V.pass a [c]) := (V.passLetter_heq a [c]).symm
  have hidem : ocomp laws (otensor laws (V.proj a) (V.proj c)) (otensor laws (V.proj a) (V.proj c)) =
      otensor laws (V.proj a) (V.proj c) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (V.obimod_proj a) (V.obimod_proj c), V.proj_idem, V.proj_idem]
  have key : ocomp laws (otensor laws (V.proj a) (V.proj c))
      (ocomp laws (passLetter laws V.pass a [c]) (otensor laws (V.proj c) (V.proj a))) =
      ocomp laws (passLetter laws V.pass a [c]) (otensor laws (V.proj c) (V.proj a)) := by
    have e := V.pass_projSlot c a
    exact (congrArg (fun t => ocomp laws (otensor laws (V.proj a) (V.proj c)) t) e).trans
      ((ocomp_assoc laws _ _ _).trans ((congrArg (fun t => ocomp laws t (passLetter laws V.pass a [c])) hidem).trans
        e.symm))
  unfold symm0 compress
  refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) hac
    (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) hS hca)).trans ((heq_of_eq key).trans ?_)
  exact (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) hT ((heq_ocast _ _ _).trans hca)).symm

/-- The induction step of `moveLeft0_val`, for the values of the symmetry and of the shorter move. -/
theorem moveLeft0_step (a b : Fin V.pieces) (U W : List (Fin V.pieces))
    (Zs : R.OMap (R.jflat V.base [b, a]) (R.jflat V.base [a, b]))
    (hZ : HEq Zs (ocomp laws (passTwo laws V.pass (V.base a) [b])
        (ocast R (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [b, a]))))
    (M : R.OMap (R.jflat V.base (U ++ a :: W)) (R.jflat V.base (a :: (U ++ W))))
    (hM : M ∈ V.neutral (U ++ a :: W) (a :: (U ++ W)))
    (ih : HEq M (ocomp laws (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base W)))
        (ocast R (u' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (v' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (by simp [jflat]) (by simp [jflat]) (projWord laws V.proj (U ++ a :: W))))) :
    HEq (ocomp laws (ocast R (jflat_append V.base [b, a] (U ++ W)).symm (jflat_append V.base [a, b] (U ++ W)).symm
          (otensor laws Zs (projWord laws V.proj (U ++ W))))
        (ocast R (jflat_append V.base [b] (U ++ a :: W)).symm (jflat_append V.base [b] (a :: (U ++ W))).symm
          (otensor laws (projWord laws V.proj [b]) M)))
      (ocomp laws (otensor laws (passTwo laws V.pass (V.base a) (b :: U)) (oid laws (R.jflat V.base W)))
        (ocast R (u' := ((R.jflat V.base (b :: U) ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (v' := ((R.jflat V.base (b :: U) ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (by simp [jflat]) (by simp [jflat]) (projWord laws V.proj ((b :: U) ++ a :: W)))) := by
  have hEba := obimod_ocast (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
    (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
    (obimod_projWord laws V.proj V.obimod_proj [b, a])
  have hMb := V.obimod_neutral hM
  have hPU := obimod_otensor (obimod_passTwo V.pass V.obimod_pass (V.base a) U) (obimod_oid laws (R.jflat V.base W))
  -- the symmetry factor
  have A2 : HEq (otensor laws Zs (projWord laws V.proj (U ++ W)))
      (ocomp laws (otensor laws (passTwo laws V.pass (V.base a) [b]) (oid laws (R.jflat V.base (U ++ W))))
        (otensor laws (ocast R (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [b, a])) (projWord laws V.proj (U ++ W)))) :=
    (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl hZ HEq.rfl).trans
      (heq_of_eq (otensor_ocomp_split _ _ _ hEba (obimod_projWord laws V.proj V.obimod_proj _).1))
  -- the middle neutral identity is absorbed
  have k1 : HEq (otensor laws (ocast R (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [b, a])) (projWord laws V.proj (U ++ W)))
      (otensor laws (projWord laws V.proj [b]) (projWord laws V.proj (a :: (U ++ W)))) :=
    (heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
      ((V.heq_projWord_append [b, a] (U ++ W)).symm.trans (V.heq_projWord_append [b] (a :: (U ++ W))))
  have A3 : HEq (ocomp laws (otensor laws (ocast R (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [b, a])) (projWord laws V.proj (U ++ W)))
        (ocast R rfl (by simp [jflat]) (otensor laws (projWord laws V.proj [b]) M)))
      (otensor laws (projWord laws V.proj [b]) M) := by
    refine (heq_ocomp rfl (by simp [jflat]) (by simp [jflat]) k1 (heq_ocast _ _ _)).trans ?_
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_projWord laws V.proj V.obimod_proj [b]) (obimod_projWord laws V.proj V.obimod_proj _), V.projWord_idem',
      V.projWord_ocomp_neutral hM]
  have hc : R.jflat V.base [b] ++ R.jflat V.base (a :: (U ++ W)) =
      ((R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base (U ++ W) := by
    simp [jflat]
  have A3' : ocomp laws (otensor laws (ocast R (u' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)])
          (v' := (R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) (by simp [jflat]) (by simp [jflat])
          (projWord laws V.proj [b, a])) (projWord laws V.proj (U ++ W)))
        (ocast R rfl hc (otensor laws (projWord laws V.proj [b]) M)) =
      ocast R rfl hc (otensor laws (projWord laws V.proj [b]) M) :=
    eq_of_heq (A3.trans (heq_ocast _ _ _).symm)
  refine HEq.trans (b := ocomp laws (otensor laws (passTwo laws V.pass (V.base a) [b])
      (oid laws (R.jflat V.base (U ++ W)))) (ocast R rfl hc (otensor laws (projWord laws V.proj [b]) M))) ?_ ?_
  · refine (heq_ocomp (by simp [jflat]) (by simp [jflat]) (by simp [jflat]) ((heq_ocast _ _ _).trans A2)
      ((heq_ocast _ _ _).trans (heq_ocast (R := R) rfl hc _).symm)).trans ?_
    rw [← ocomp_assoc, A3']
  -- the shorter move
  have hc' : R.jflat V.base [b] ++ (([V.base a] ++ ([R.dual (V.base a)] ++ R.jflat V.base U)) ++ R.jflat V.base W) =
      ((R.jflat V.base [b] ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base (U ++ W) := by
    simp [jflat]
  have F1 : HEq (ocast R rfl hc (otensor laws (projWord laws V.proj [b]) M))
      (ocast R rfl hc' (ocomp laws (otensor laws (oid laws (R.jflat V.base [b]))
          (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base W))))
        (otensor laws (projWord laws V.proj [b]) (ocast R (u' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++
            R.jflat V.base W)
          (v' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (by simp [jflat]) (by simp [jflat]) (projWord laws V.proj (U ++ a :: W)))))) := by
    refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
    refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl ih).trans ?_
    exact heq_of_eq (otensor_ocomp_split' _ _ _ (obimod_projWord laws V.proj V.obimod_proj [b]) hPU)
  refine (heq_ocomp (by simp [jflat]) rfl rfl HEq.rfl F1).trans ?_
  refine (heq_ocomp_ocast_assoc _ _ _ _).trans ?_
  refine heq_ocomp ?hu ?hv ?hw ?hg ?hf
  case hu => simp [jflat]
  case hv => simp [jflat]
  case hw => simp [jflat]
  case hg =>
    refine HEq.trans ?_ (V.passTwo_cons_oid (V.base a) b U W)
    refine heq_ocomp rfl ?_ ?_ (heq_otensor rfl rfl (jflat_append V.base U W)
      (jflat_append V.base U W) HEq.rfl (heq_oid (jflat_append V.base U W)))
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)
    all_goals simp [jflat]
  case hf =>
    refine (heq_otensor rfl rfl (by simp [jflat]) (by simp [jflat]) HEq.rfl (heq_ocast _ _ _)).trans ?_
    exact (V.heq_projWord_append [b] (U ++ a :: W)).symm.trans (heq_ocast _ _ _).symm

/-- **The neutral letter algebra `H_a` carried left past a word `U`** is the physical passage of `U` past
`Y_a Y_a^v`, on the uncut neutral range (Section 15). -/
theorem moveLeft0_val (a : Fin V.pieces) : ∀ U W : List (Fin V.pieces),
    HEq (V.moveLeft0 a U W)
      (ocomp laws (otensor laws (passTwo laws V.pass (V.base a) U) (oid laws (R.jflat V.base W)))
        (ocast R (u' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (v' := ((R.jflat V.base U ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)
          (by simp [jflat]) (by simp [jflat]) (projWord laws V.proj (U ++ a :: W))))
  | [], W => by
    have hg : HEq (otensor laws (passTwo laws V.pass (V.base a) ([] : List (Fin V.pieces)))
        (oid laws (R.jflat V.base W)))
        (oid laws (((R.jflat V.base [] ++ [V.base a]) ++ [R.dual (V.base a)]) ++ R.jflat V.base W)) :=
      ((heq_otensor (by simp [jflat]) (by simp [jflat]) rfl rfl (V.passTwo_nil _) HEq.rfl).trans
        (heq_of_eq (otensor_oid_oid laws _ _))).trans (heq_oid (by simp [jflat]))
    refine HEq.symm ((heq_ocomp rfl rfl (by simp [jflat]) hg HEq.rfl).trans ?_)
    rw [ocomp_oid_left laws _ (leftLinear_ocast _ _ (obimod_projWord laws V.proj V.obimod_proj _).1)]
    exact heq_ocast _ _ _
  | b :: U, W => V.moveLeft0_step a b U W _ (V.symm0_val b a) _ (V.moveLeft0_mem a U W) (moveLeft0_val a U W)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
