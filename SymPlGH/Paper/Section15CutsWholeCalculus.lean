module

public import SymPlGH.Paper.Section15CutsWholeBend
public import SymPlGH.Paper.Section15CutsCalculusDescent
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLetterPasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeActionLinear
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeDiagNeutral
public import SymPlGH.Evaluation.Odd.Record.PhaseActionWhole
public import SymPlGH.Evaluation.Odd.Record.Atom.AtomSetup
public import SymPlGH.Evaluation.Odd.Record.LetterAtoms
public import SymPlGH.Paper.Section15LinkedCuts

/-!
# Section 15.4: the calculus at a cut over the whole lifts

Over the whole lifts, the calculus at a central projection `e` (a scalar of the whole lifts) consists of the cuts by
`e` of the neutral maps passed by every letter (`cutMaps`). It contains the cut structure maps of the whole letters
and is closed under composition, tensor product and adjoint. Its maps of the empty word are the cuts by `e` of the
central elements passing every letter (`closed_cutMaps`). Bending the last letter
of the source through the cup of its whole type keeps the calculus (`bendW_mem`) and is injective on it
(`bendW_injective`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}

variable (W) in
/-- **The neutral maps passed by every letter.** -/
def letterNeutral (U V : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword V)) where
  carrier := {f | LinkedCuts.CalculusMap W f}
  add_mem' hf hg := LinkedCuts.calculusMap_add hf hg
  zero_mem' := LinkedCuts.calculusMap_zero
  smul_mem' k _ hf := LinkedCuts.calculusMap_smul k hf

variable (W) in
/-- **The calculus at `e` over the whole lifts**: the cuts by `e` of the neutral maps passed by every letter. -/
def cutMaps (e : R.Reg → L.K) (U V : List W.T) : Submodule L.K (R.OMap (W.wword U) (W.wword V)) :=
  (letterNeutral W U V).map (ocutLin e (W.wword U) (W.wword V))

theorem mem_cutMaps {e : R.Reg → L.K} {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} :
    g ∈ cutMaps W e U V ↔ ∃ f, (W.NeutralMap f ∧ ∀ c, W.LetterPasses c f) ∧ ocut R e f = g := Iff.rfl

theorem cutMaps_of_heq {e : R.Reg → L.K} {U₁ V₁ U₂ V₂ : List W.T} (h1 : U₁ = U₂) (h2 : V₁ = V₂)
    {g₁ : R.OMap (W.wword U₁) (W.wword V₁)} {g₂ : R.OMap (W.wword U₂) (W.wword V₂)} (h : HEq g₁ g₂)
    (hg : g₁ ∈ cutMaps W e U₁ V₁) : g₂ ∈ cutMaps W e U₂ V₂ := by
  subst h1 h2
  cases eq_of_heq h
  exact hg

/-! ### The whole bend -/

variable (W) in
/-- **The bend of the last whole type of the source to the end of the target**, on words of whole types. -/
def bendW (t : W.T) (V V' : List W.T) (g : R.OMap (W.wword (V ++ [t])) (W.wword V')) :
    R.OMap (W.wword V) (W.wword (V' ++ [t])) :=
  ocast R rfl (wword_append_single V' t) (bendT W t (W.wword V) (W.wword V')
    (ocast R (wword_append_single V t).symm rfl g))

theorem bendW_zero (t : W.T) (V V' : List W.T) :
    bendW W t V V' (0 : R.OMap (W.wword (V ++ [t])) (W.wword V')) = 0 := by
  have hc : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v'),
      ocast R hu hv (0 : R.OMap u v) = 0 := by
    intro u v u' v' hu hv; subst hu; subst hv; rfl
  unfold bendW bendT
  rw [hc, otensor_zero_left, ocomp_zero_left, hc]

theorem bendW_ocut (t : W.T) (V V' : List W.T) {z : R.Reg → L.K} (hz : R.IsCentral z)
    (g : R.OMap (W.wword (V ++ [t])) (W.wword V')) :
    bendW W t V V' (ocut R z g) = ocut R z (bendW W t V V' g) := by
  unfold bendW bendT
  rw [← ocut_ocast_eq, otensor_ocut_left laws hz, ← ocut_ocomp, ocut_ocast_eq]

/-! ### Central elements passing every letter -/

/-- **A closed map passed by a letter**: the central element passes the letter. -/
theorem letterScalar_of_letterPasses {x : R.Reg → L.K} (hxc : R.IsCentral x) (c : Fin R.letters)
    (h : W.LetterPasses (V := []) (V' := []) c (ocut R x (oid laws []))) :
    ocut R x (oid laws [c]) = rcut laws x (oid laws [c]) := by
  unfold LetterPasses at h
  have h' : ocomp laws (oid laws [c]) (otensor laws (ocut R x (oid laws [])) (oid laws [c]) : R.OMap [c] [c]) =
      ocomp laws (otensor laws (oid laws [c]) (ocut R x (oid laws [])) : R.OMap [c] [c]) (oid laws [c]) := h
  have e2 : ocomp laws (oid laws [c]) (otensor laws (ocut R x (oid laws [])) (oid laws [c]) : R.OMap [c] [c]) =
      (otensor laws (ocut R x (oid laws [])) (oid laws [c]) : R.OMap [c] [c]) :=
    ocomp_oid_left laws _ (leftLinear_otensor laws _ _)
  rw [ocomp_oid_right, e2] at h'
  have e1 : ocut R x (oid laws [c]) = (otensor laws (ocut R x (oid laws [])) (oid laws [c]) : R.OMap [c] [c]) := by
    rw [otensor_ocut_left laws hxc]
    exact congrArg (ocut R x) (oid_nil_otensor laws _ (leftLinear_oid laws [c])).symm
  rw [e1, h']
  rfl

/-- **The closed maps of the calculus**: a map of the empty word in the calculus at `e` is the cut by `e` of a central
element passing every letter. -/
theorem closed_cutMaps (hW : W.Laws) {e : R.Reg → L.K} {g : R.OMap (W.wword []) (W.wword [])}
    (hg : g ∈ cutMaps W e [] []) :
    ∃ x, R.LetterCentral laws x ∧ g = ocut R (R.prod e x) (oid laws []) := by
  obtain ⟨f, ⟨hfn, hfl⟩, rfl⟩ := hg
  obtain ⟨x, hxS, hfx⟩ := scalar_of_neutral_nil hW (f := (f : R.OMap [] [])) hfn
  refine ⟨x, ⟨hxS.1, fun c _ => letterScalar_of_letterPasses hxS.1 c (hfx ▸ hfl c)⟩, ?_⟩
  change ocut R e f = _
  rw [hfx]
  exact ocut_ocut laws e x (oid laws [])

section Bend

variable (hW : W.Laws)
include hW

theorem heq_projWord_append_single (V : List W.T) (t : W.T) :
    HEq (W.projWord (V ++ [t])) (otensor laws (W.projWord V) (W.proj t)) :=
  (heq_projWord_append hW V [t]).trans (heq_otensor rfl rfl (wword_single t) (wword_single t) HEq.rfl
    (heq_projWord_single hW t))

/-- A neutral map on `V t`, read on `V ++ t`, absorbs `π_V ⊗ P` and `π_V ⊗ 1`. -/
theorem ocomp_proj_bendSource (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : W.NeutralMap g) :
    ocomp laws (ocast R (wword_append_single V t).symm rfl g) (otensor laws (W.projWord V) (W.proj t)) =
      ocast R (wword_append_single V t).symm rfl g := by
  have h := ocomp_projWord_of_neutral hW hg
  apply eq_of_heq
  refine (heq_ocomp (wword_append_single V t) (wword_append_single V t) rfl (heq_ocast _ _ _)
    (heq_projWord_append_single hW V t).symm).trans ?_
  rw [h]
  exact (heq_ocast _ _ _).symm

theorem ocomp_projOid_bendSource (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : W.NeutralMap g) :
    ocomp laws (ocast R (wword_append_single V t).symm rfl g) (otensor laws (W.projWord V) (oid laws (W.word t))) =
      ocast R (wword_append_single V t).symm rfl g := by
  have hπ := obimod_projWord hW V
  have hP := hW.obimod_proj t
  conv_lhs => rw [← ocomp_proj_bendSource hW t V V' hg]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ hπ hP, projWord_idem hW V,
    ocomp_oid_right, ocomp_proj_bendSource hW t V V' hg]

theorem ocomp_oidProj_bendSource (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : W.NeutralMap g) :
    ocomp laws (ocast R (wword_append_single V t).symm rfl g) (otensor laws (oid laws (W.wword V)) (W.proj t)) =
      ocast R (wword_append_single V t).symm rfl g := by
  have hP := hW.obimod_proj t
  conv_lhs => rw [← ocomp_proj_bendSource hW t V V' hg]
  rw [← ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hP, hW.proj_idem, ocomp_oid_right,
    ocomp_proj_bendSource hW t V V' hg]

/-- **The whole bend is injective on the neutral maps.** -/
theorem bendW_injective (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : W.NeutralMap g) (h0 : bendW W t V V' g = 0) : g = 0 := by
  have hc : ∀ {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (X : R.OMap u v),
      ocast R hu hv X = 0 → X = 0 := by
    intro u v u' v' hu hv X hX; subst hu; subst hv; exact hX
  have h1 := bendT_injective t hW (W.wword V) (W.wword V') _ (obimod_ocast _ _ hg.1)
    (ocomp_oidProj_bendSource hW t V V' hg) (hc _ _ _ h0)
  exact hc _ _ _ h1

/-- The cup of a whole type as a map of words of whole types. -/
abbrev cupWW (t : W.T) : R.OMap (W.wword []) (W.wword [t, t]) :=
  ocomp laws (oadj laws (ocast R (wword_pair t t).symm (wword_single t).symm (W.mul t)))
    (ocast R rfl (wword_single t).symm (W.unit t))

omit hW in
theorem heq_cupWW (t : W.T) : HEq (cupWW (W := W) t) (W.cupW t) :=
  heq_ocomp rfl (wword_single t) (wword_pair t t) (heq_oadj (wword_pair t t) (wword_single t) (heq_ocast _ _ _))
    (heq_ocast _ _ _)

theorem cupWW_letterNeutral (t : W.T) : cupWW (W := W) t ∈ letterNeutral W [] [t, t] := by
  have hm := neutralMap_mul hW t
  refine ⟨neutralMap_ocomp hW (neutralMap_unit hW t) (neutralMap_oadj hW hm), fun c => ?_⟩
  exact letterPasses_ocomp c (obimod_ocast _ _ (hW.obimod_unit t)) (obimod_oadj laws hm.1)
    (letterPasses_unit hW c t)
    (letterPasses_oadj hW c hm.1 (projWord_ocomp_of_neutral hW hm) (ocomp_projWord_of_neutral hW hm)
      (letterPasses_mul hW c t))

/-- **The whole bend in whole words**: `(g ⊗ π_t)(π_V ⊗ w)`. -/
theorem bendW_eq (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : W.NeutralMap g) :
    bendW W t V V' g = ocomp laws
      (ocast R (W.wword_append (V ++ [t]) [t]).symm (W.wword_append V' [t]).symm
        (otensor laws g (W.projWord [t])))
      (ocast R (by simp [wword]) (by simp [wword])
        (ocast R (W.wword_append V []).symm (W.wword_append V [t, t]).symm
          (otensor laws (W.projWord V) (cupWW t)))) := by
  have hb := bendT_eq_of_proj t hW (W.wword V) (W.wword V') _ (obimod_ocast _ _ hg.1) (W.projWord V)
    (obimod_projWord hW V) (ocomp_projOid_bendSource hW t V V' hg)
  apply eq_of_heq
  unfold bendW
  refine (heq_ocast _ _ _).trans ?_
  rw [hb]
  refine heq_ocomp rfl (by simp [wword]) (wword_append_single V' t) ?_ ?_
  · refine HEq.trans ?_ (heq_ocast _ _ _).symm
    exact heq_otensor (wword_append_single V t) rfl (wword_single t).symm (wword_single t).symm (heq_ocast _ _ _)
      (heq_projWord_single hW t).symm
  · refine (heq_ocast _ _ _).trans (HEq.trans ?_ ((heq_ocast _ _ _).trans (heq_ocast _ _ _)).symm)
    exact heq_otensor rfl rfl rfl (by simp [wword]) HEq.rfl (heq_cupWW t).symm

/-- **The whole bend keeps the neutral maps passed by every letter.** -/
theorem bendW_letterNeutral (t : W.T) (V V' : List W.T) {g : R.OMap (W.wword (V ++ [t])) (W.wword V')}
    (hg : g ∈ letterNeutral W (V ++ [t]) V') : bendW W t V V' g ∈ letterNeutral W V (V' ++ [t]) := by
  have hc := cupWW_letterNeutral hW t
  have hπ := neutralMap_projWord hW V
  have hπt := neutralMap_projWord hW [t]
  have hX0 := neutralMap_otensor hW hπ hc.1
  have hX : W.NeutralMap (U := V) (U' := (V ++ [t]) ++ [t]) (ocast R (by simp [wword]) (by simp [wword])
      (ocast R (W.wword_append V []).symm (W.wword_append V [t, t]).symm
        (otensor laws (W.projWord V) (cupWW t)))) :=
    neutralMap_of_heq (List.append_nil V) (by simp) (heq_ocast _ _ _).symm hX0
  have hF := neutralMap_otensor hW hg.1 hπt
  rw [bendW_eq hW t V V' hg.1]
  refine ⟨neutralMap_ocomp hW hX hF, fun c => ?_⟩
  have pX0 := letterPasses_otensor hW c (obimod_projWord hW V) hc.1.1 (letterPasses_projWord hW c V) (hc.2 c)
  have pX : W.LetterPasses (V := V) (V' := (V ++ [t]) ++ [t]) c (ocast R (by simp [wword]) (by simp [wword])
      (ocast R (W.wword_append V []).symm (W.wword_append V [t, t]).symm
        (otensor laws (W.projWord V) (cupWW t)))) :=
    letterPasses_of_heq (List.append_nil V) (by simp) (heq_ocast _ _ _).symm pX0
  exact letterPasses_ocomp c hX.1 hF.1 pX
    (letterPasses_otensor hW c hg.1.1 (obimod_projWord hW [t]) (hg.2 c) (letterPasses_projWord hW c [t]))

end Bend

/-! ### The calculus at `e` as a calculus at a cut of the neutral side -/

section Calculus

variable (hW : W.Laws) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e) (hes : R.star e = e)
include hW he hee

omit hW he hee in
theorem cutMaps_of_letterNeutral {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    (hf : f ∈ letterNeutral W U V) : ocut R e f ∈ cutMaps W e U V := ⟨f, hf, rfl⟩

omit hW he in
theorem cutMaps_cut {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : g ∈ cutMaps W e U V) :
    ocut R e g = g := by
  obtain ⟨f, -, rfl⟩ := hg
  change ocut R e (ocut R e f) = ocut R e f
  rw [ocut_ocut laws, hee]

omit hee in
theorem cutMaps_neutral {U V : List W.T} {g : R.OMap (W.wword U) (W.wword V)} (hg : g ∈ cutMaps W e U V) :
    W.NeutralMap g := by
  obtain ⟨f, hf, rfl⟩ := hg
  exact neutralMap_ocut hW he hf.1

theorem cutMaps_ocomp {U V X : List W.T} {f : R.OMap (W.wword U) (W.wword V)} {g : R.OMap (W.wword V) (W.wword X)}
    (hf : f ∈ cutMaps W e U V) (hg : g ∈ cutMaps W e V X) : ocomp laws g f ∈ cutMaps W e U X := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  have hb := obimod_ocut he.1 hg₀.1.1
  refine ⟨ocomp laws g₀ f₀, ⟨neutralMap_ocomp hW hf₀.1 hg₀.1,
    fun c => letterPasses_ocomp c hf₀.1.1 hg₀.1.1 (hf₀.2 c) (hg₀.2 c)⟩, ?_⟩
  change ocut R e (ocomp laws g₀ f₀) = ocomp laws (ocut R e g₀) (ocut R e f₀)
  rw [ocomp_ocut_right laws he.1 _ _ hb.1 hb.2.1, ocut_ocomp laws e (ocut R e g₀) f₀, ocut_ocut laws, hee,
    ocut_ocomp laws]

theorem cutMaps_otensor {U V U' V' : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    {g : R.OMap (W.wword U') (W.wword V')} (hf : f ∈ cutMaps W e U V) (hg : g ∈ cutMaps W e U' V') :
    ocast R (W.wword_append U U').symm (W.wword_append V V').symm (otensor laws f g) ∈
      cutMaps W e (U ++ U') (V ++ V') := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  refine ⟨ocast R (W.wword_append U U').symm (W.wword_append V V').symm (otensor laws f₀ g₀),
    ⟨neutralMap_otensor hW hf₀.1 hg₀.1, fun c => letterPasses_otensor hW c hf₀.1.1 hg₀.1.1 (hf₀.2 c) (hg₀.2 c)⟩, ?_⟩
  change ocut R e (ocast R _ _ (otensor laws f₀ g₀)) = ocast R _ _ (otensor laws (ocut R e f₀) (ocut R e g₀))
  rw [ocut_ocast_eq, otensor_ocut_left laws he.1,
    otensor_ocut_right_of_proj hW he hf₀.1.1 (ocomp_projWord_of_neutral hW hf₀.1) _ hg₀.1.1.1, ocut_ocut laws, hee]

omit hee in
theorem cutMaps_oadj (hes : R.star e = e) {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)}
    (hf : f ∈ cutMaps W e U V) : oadj laws f ∈ cutMaps W e V U := by
  obtain ⟨f₀, hf₀, rfl⟩ := hf
  refine ⟨oadj laws f₀, ⟨neutralMap_oadj hW hf₀.1, fun c => letterPasses_oadj hW c hf₀.1.1
    (projWord_ocomp_of_neutral hW hf₀.1) (ocomp_projWord_of_neutral hW hf₀.1) (hf₀.2 c)⟩, ?_⟩
  change ocut R e (oadj laws f₀) = oadj laws (ocut R e f₀)
  rw [oadj_ocut laws he.1 f₀ hf₀.1.1.2.1, hes]

end Calculus

/-! ### The calculus at `e` on the neutral side of the whole lifts -/

section Pieces

variable (hW : W.Laws) (S : VerShared R laws) {rd₀ : R.PieceReaders S.base} (Ch : W.LocalCharts rd₀)
  (c₀ : R.Reg → L.K) {e : R.Reg → L.K} (he : W.Scalar e) (hee : R.prod e e = e) (hes : R.star e = e)
  (hsc : ∀ x, R.LetterCentral laws x → ∃ k : L.K, R.prod e x = k • e)

theorem ocast_eq_zero_of {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {X : R.OMap u v}
    (h : ocast R hu hv X = 0) : X = 0 := by
  subst hu; subst hv; exact h

theorem ocast_zero_eq {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') :
    ocast R hu hv (0 : R.OMap u v) = 0 := by
  subst hu; subst hv; rfl

theorem wword_map_append_single (V : List (Fin S.pieces)) (b : Fin S.pieces) :
    W.wword ((V ++ [b]).map Ch.ty) = W.wword (V.map Ch.ty ++ [Ch.ty b]) := by simp

/-- The bend of the last piece of the source through the cup of its whole type. -/
def pieceBend (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces))
    (g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))) :
    R.OMap (W.wword (V.map Ch.ty)) (W.wword ((V' ++ [b]).map Ch.ty)) :=
  ocast R rfl (wword_map_append_single S Ch V' b).symm
    (bendW W (Ch.ty b) (V.map Ch.ty) (V'.map Ch.ty) (ocast R (wword_map_append_single S Ch V b) rfl g))

theorem pieceBend_zero (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces)) :
    pieceBend S Ch V b V' 0 = 0 := by
  unfold pieceBend
  rw [ocast_zero_eq, bendW_zero, ocast_zero_eq]

theorem pieceBend_ocut (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces)) {z : R.Reg → L.K}
    (hz : R.IsCentral z) (g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))) :
    pieceBend S Ch V b V' (ocut R z g) = ocut R z (pieceBend S Ch V b V' g) := by
  unfold pieceBend
  rw [ocut_ocast_eq, ← bendW_ocut _ _ _ hz, ocut_ocast_eq]

include hW he in
theorem pieceBend_mem (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces))
    {g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))}
    (hg : g ∈ cutMaps W e ((V ++ [b]).map Ch.ty) (V'.map Ch.ty)) :
    pieceBend S Ch V b V' g ∈ cutMaps W e (V.map Ch.ty) ((V' ++ [b]).map Ch.ty) := by
  have hg' : ocast R (wword_map_append_single S Ch V b) rfl g ∈
      cutMaps W e (V.map Ch.ty ++ [Ch.ty b]) (V'.map Ch.ty) :=
    cutMaps_of_heq (by simp) rfl (heq_ocast _ _ _).symm hg
  obtain ⟨f, hf, hfg⟩ := hg'
  unfold pieceBend
  rw [← hfg]
  change ocast R rfl _ (bendW W (Ch.ty b) (V.map Ch.ty) (V'.map Ch.ty) (ocut R e f)) ∈ _
  rw [bendW_ocut _ _ _ he.1]
  exact cutMaps_of_heq rfl (by simp) (heq_ocast _ _ _).symm
    (cutMaps_of_letterNeutral (bendW_letterNeutral hW (Ch.ty b) (V.map Ch.ty) (V'.map Ch.ty) hf))

include hW he in
theorem pieceBend_injective (V : List (Fin S.pieces)) (b : Fin S.pieces) (V' : List (Fin S.pieces))
    {g : R.OMap (W.wword ((V ++ [b]).map Ch.ty)) (W.wword (V'.map Ch.ty))}
    (hg : g ∈ cutMaps W e ((V ++ [b]).map Ch.ty) (V'.map Ch.ty)) (h0 : pieceBend S Ch V b V' g = 0) : g = 0 := by
  have hn : W.NeutralMap (ocast R (wword_map_append_single S Ch V b) rfl g) :=
    neutralMap_of_heq (by simp) rfl (heq_ocast _ _ _).symm (cutMaps_neutral hW he hg)
  unfold pieceBend at h0
  exact ocast_eq_zero_of _ _ (bendW_injective hW (Ch.ty b) _ _ hn (ocast_eq_zero_of _ _ h0))

include hW he in
theorem cutMaps_proj {U V : List W.T} {f : R.OMap (W.wword U) (W.wword V)} (hf : f ∈ cutMaps W e U V) :
    ocomp laws (W.projWord V) (ocomp laws f (W.projWord U)) = f := by
  have hn := cutMaps_neutral hW he hf
  rw [ocomp_projWord_of_neutral hW hn, projWord_ocomp_of_neutral hW hn]

include hW he hee hes hsc in
/-- **The calculus at a scalar `e` of the whole lifts**, on the neutral side of the whole lifts: the cuts by `e` of the
neutral maps passed by every letter, when every central element passing every letter is a number on `e`. -/
def wholeCutCalculus : CutCalculus (phaseAction S Ch c₀) e where
  maps U V := cutMaps W e (U.map Ch.ty) (V.map Ch.ty)
  cut f hf := cutMaps_cut hee hf
  proj f hf := cutMaps_proj hW he hf
  bimodule f hf := (cutMaps_neutral hW he hf).1
  id_mem U := cutMaps_of_letterNeutral ⟨neutralMap_projWord hW _, fun c => letterPasses_projWord hW c _⟩
  mul_mem a := cutMaps_of_letterNeutral ⟨neutralMap_mul hW (Ch.ty a), fun c => letterPasses_mul hW c (Ch.ty a)⟩
  unit_mem a := cutMaps_of_letterNeutral ⟨neutralMap_unit hW (Ch.ty a), fun c => letterPasses_unit hW c (Ch.ty a)⟩
  symm_mem a c := cutMaps_of_letterNeutral ⟨neutralMap_cross hW (Ch.ty a) (Ch.ty c),
    fun d => letterPasses_cross hW d (Ch.ty a) (Ch.ty c)⟩
  comp_mem f g hf hg := cutMaps_ocomp hW he hee hf hg
  tensor_mem {U V U' V'} f g hf hg :=
    cutMaps_of_heq (List.map_append ..).symm (List.map_append ..).symm
      ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm) (cutMaps_otensor hW he hee hf hg)
  adj_mem f hf := cutMaps_oadj hW he hes hf
  scalar g hg := by
    obtain ⟨x, hxL, hgx⟩ := closed_cutMaps hW hg
    obtain ⟨k, hk⟩ := hsc x hxL
    refine ⟨k, ?_⟩
    rw [hgx, hk, ocut_smul_left]
    rfl
  projWord_nil := rfl
  bend V b V' g := pieceBend S Ch V b V' g
  bend_zero V b V' := pieceBend_zero S Ch V b V'
  bend_mem {V b V'} g hg := pieceBend_mem hW S Ch he V b V' hg
  bend_injective {V b V'} g hg h0 := pieceBend_injective hW S Ch he V b V' hg h0
  bend_ocut {V b V'} z hz g := pieceBend_ocut S Ch V b V' hz g

end Pieces

end SymPlGH.Paper.Section15Steps
