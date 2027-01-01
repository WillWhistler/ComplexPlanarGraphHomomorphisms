module

public import SymPlGH.Evaluation.Odd.Record.RouteMonoAt

/-!
# The exchange of a projected monomial at a member

See Section 23.

At a member `C` of the phase calculation over an abstract action, on words of read pieces, with the cut of the member
passing the ranges of the letter algebras (`PhaseComp.CompPasses`):

* `PhaseComp.RouteAt.swapN_append_heq`: the exchange at the position `|P|` of `P ++ R` is the identity of `P` tensored
  with the exchange at the first position of `R`.
* `PhaseComp.RouteAt.swapN_sTen`: **the exchange acts on a tensor product `y_P ⊗ (y_{ac} ⊗ y_Q)` by the symmetry of the
  pair on `y_{ac}`**, under the cut of the member; `PhaseComp.RouteAt.exch_ltenM`: on the tensor of a monomial.
* `PhaseComp.UnitCross`: the units of read letters cross a letter element under the symmetry of the pair.
* `PhaseComp.RouteAt.exchPair_cut`: **the bounded exchange of a pair of letters in context**, by the exchange tables of
  the letter elements and the crossing of the units.
* `PhaseComp.swapL_monoL`: **the exchange of a projected monomial is the bounded exchange** (Section 23): the exchange
  sends the projected monomial `μ` of the chain of the prefixes of a word to the combination of the projected
  monomials of the terms of `CChain.exch` in the chain of the prefixes of the exchanged word.
* `PhaseComp.unitOK_of`: the unit relation of the chain of a word from the unit law of its corners.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix siteKron)
open RecordDatum
open scoped BigOperators Kronecker
open CombExt (pfx clsPfx length_pfx getElem_pfx clsPfx_refines)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V}

variable (C : PhaseComp A) in
/-- **The units of the letters cross a letter element under the symmetry of the pair**
(Lemma 15.24): `s_{α γ} (u_α ⊗ y) = e (y ⊗ u_α)` and `s_{α γ} (y ⊗ u_γ) = e (u_γ ⊗ y)` for open-end
elements `y` of a letter,
on read letters. -/
structure UnitCross : Prop where
  left : ∀ (α γ : Fin V.pieces) (y : A.St [γ]), C.Live α → C.Live γ → A.IsOE [γ] y →
    ocomp laws (NMor.symm C α γ).1 (A.sTen (NMor.unitWord C [α]).1 y) =
      ocut R C.comp (A.sTen y (NMor.unitWord C [α]).1)
  right : ∀ (α γ : Fin V.pieces) (y : A.St [α]), C.Live α → C.Live γ → A.IsOE [α] y →
    ocomp laws (NMor.symm C α γ).1 (A.sTen y (NMor.unitWord C [γ]).1) =
      ocut R C.comp (A.sTen (NMor.unitWord C [γ]).1 y)

namespace RouteAt

variable {C : PhaseComp A}

/-! ## Identities of actual maps -/

/-- Heterogeneously equal neutral maps have heterogeneously equal underlying maps. -/
theorem heq_val {U U' K K' : List (Fin V.pieces)} (hU : U = U') (hK : K = K') {f : C.NMor U K}
    {g : C.NMor U' K'} (h : HEq f g) : HEq f.1 g.1 := by
  subst hU hK
  cases h
  rfl

/-- Composition respects heterogeneous equality. -/
theorem heq_comp {U U' W W' X X' : List (Fin V.pieces)} (hU : U = U') (hW : W = W') (hX : X = X')
    {g : C.NMor W X} {g' : C.NMor W' X'} {f : C.NMor U W} {f' : C.NMor U' W'} (hg : HEq g g') (hf : HEq f f') :
    HEq (g.comp f) (g'.comp f') := by
  subst hU hW hX
  rw [eq_of_heq hg, eq_of_heq hf]

/-- The tensor product respects heterogeneous equality. -/
theorem heq_tensor {U U' W W' P P' Q Q' : List (Fin V.pieces)} (hU : U = U') (hW : W = W') (hP : P = P')
    (hQ : Q = Q') {f : C.NMor U W} {f' : C.NMor U' W'} {g : C.NMor P Q} {g' : C.NMor P' Q'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f.tensor g) (f'.tensor g') := by
  subst hU hW hP hQ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- Composition of neutral maps is associative. -/
theorem comp_assoc {U W X Y : List (Fin V.pieces)} (h : C.NMor X Y) (g : C.NMor W X) (f : C.NMor U W) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Subtype.ext (ocomp_assoc laws h.1 g.1 f.1).symm

/-- The identity of a live word is a left unit for composition. -/
theorem id_comp {U W : List (Fin V.pieces)} (hW : C.LiveWord W) (f : C.NMor U W) : (NMor.id C W).comp f = f :=
  NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id W hW, Matrix.one_mul])

/-- The identity of a live word is a right unit for composition. -/
theorem comp_id {U W : List (Fin V.pieces)} (hU : C.LiveWord U) (f : C.NMor U W) : f.comp (NMor.id C U) = f :=
  NMor.ω_injective (by rw [NMor.ω_comp, NMor.ω_id U hU, Matrix.mul_one])

/-- The tensor product of identities of a live concatenation is the identity. -/
theorem id_tensor_id (U W : List (Fin V.pieces)) (h : C.LiveWord (U ++ W)) :
    (NMor.id C U).tensor (NMor.id C W) = NMor.id C (U ++ W) :=
  NMor.ω_injective (by
    rw [NMor.ω_tensor, NMor.ω_id U fun p hp => h p (List.mem_append_left _ hp),
      NMor.ω_id W fun p hp => h p (List.mem_append_right _ hp), NMor.ω_id (U ++ W) h]
    unfold siteKron
    rw [Matrix.one_kronecker_one, Matrix.submatrix_one_equiv])

/-- Tensoring with the identity of a live word commutes with composition. -/
theorem id_tensor_comp (P : List (Fin V.pieces)) (hP : C.LiveWord P) {U W X : List (Fin V.pieces)}
    (g : C.NMor W X) (f : C.NMor U W) :
    (NMor.id C P).tensor (g.comp f) = ((NMor.id C P).tensor g).comp ((NMor.id C P).tensor f) := by
  apply NMor.ω_injective
  simp only [NMor.ω_comp, NMor.ω_tensor]
  rw [NMor.ω_id P hP]
  unfold siteKron
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- The identity of the empty word on the left of an actual map is neutral. -/
theorem id_nil_tensor (hA : A.Laws) {X Y : List (Fin V.pieces)} (f : C.NMor X Y) :
    HEq ((NMor.id C []).tensor f).1 f.1 := by
  have hb := C.actual_bimodule f.1 f.2
  have hc : ocut R C.comp f.1 = f.1 := C.actual_cut _ _ f.1 f.2
  show HEq (ocast R (A.nw_append [] X).symm (A.nw_append [] Y).symm
    (otensor laws (ocut R C.comp (A.projWord [])) f.1)) f.1
  rw [otensor_ocut_left laws C.comp_central, hA.projWord_nil, otensor_ocast_left, oid_nil_otensor laws f.1 hb.1,
    ocut_ocast, hc, ocast_ocast]
  exact heq_ocast _ _ _

/-- The tensor product of neutral maps is associative up to heterogeneous equality. -/
theorem tensor_assoc {U₁ W₁ U₂ W₂ U₃ W₃ : List (Fin V.pieces)} (f : C.NMor U₁ W₁) (g : C.NMor U₂ W₂)
    (h : C.NMor U₃ W₃) : HEq ((f.tensor g).tensor h).1 (f.tensor (g.tensor h)).1 := by
  show HEq (ocast R (A.nw_append (U₁ ++ U₂) U₃).symm (A.nw_append (W₁ ++ W₂) W₃).symm
      (otensor laws (ocast R (A.nw_append U₁ U₂).symm (A.nw_append W₁ W₂).symm (otensor laws f.1 g.1)) h.1))
    (ocast R (A.nw_append U₁ (U₂ ++ U₃)).symm (A.nw_append W₁ (W₂ ++ W₃)).symm
      (otensor laws f.1 (ocast R (A.nw_append U₂ U₃).symm (A.nw_append W₂ W₃).symm (otensor laws g.1 h.1))))
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  refine (heq_otensor (A.nw_append U₁ U₂) (A.nw_append W₁ W₂) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
  refine (heq_otensor_assoc f.1 g.1 h.1).trans ?_
  exact heq_otensor rfl rfl (A.nw_append U₂ U₃).symm (A.nw_append W₂ W₃).symm HEq.rfl (heq_ocast _ _ _).symm

/-- Swapping at the length of `P` in `P ++ R'` is swapping at zero in `R'`. -/
theorem swapAt_append_length {α : Type} : ∀ (P R' : List α),
    CombExt.swapAt (P ++ R') P.length = P ++ CombExt.swapAt R' 0
  | [], _ => rfl
  | b :: P, R' => congrArg (b :: ·) (swapAt_append_length P R')

/-- The swap at zero is the first swap. -/
theorem swapN_zero (w : List (Fin V.pieces)) : C.swapN w 0 = C.swapN0 w := by
  cases w <;> rfl

/-- The swaps of equal words at equal positions are heterogeneously equal. -/
theorem swapN_heq_of_eq {w w' : List (Fin V.pieces)} (hw : w = w') {i i' : ℕ} (hi : i = i') :
    HEq (C.swapN w i) (C.swapN w' i') := by
  subst hw hi
  rfl

/-- **The exchange at the position `|P|` of `P ++ R` is the identity of `P` tensored with the exchange at the first
position of `R`**, on a word of read pieces. -/
theorem swapN_append_heq (hA : A.Laws) : ∀ (P R' : List (Fin V.pieces)), C.LiveWord (P ++ R') →
    HEq (C.swapN (P ++ R') P.length).1 ((NMor.id C P).tensor (C.swapN0 R')).1
  | [], R', _ => by
    show HEq (C.swapN R' 0).1 _
    rw [swapN_zero]
    exact (id_nil_tensor hA (C.swapN0 R')).symm
  | b :: P, R', hlive => by
    have hP : C.LiveWord (P ++ R') := fun p hp => hlive p (List.mem_cons_of_mem _ hp)
    have ih := swapN_append_heq hA P R' hP
    have hbP : C.LiveWord ([b] ++ P) := fun p hp => by
      rcases List.mem_append.mp hp with h | h
      · exact hlive p (by simp only [List.mem_singleton] at h; subst h; exact List.mem_cons_self)
      · exact hlive p (List.mem_cons_of_mem _ (List.mem_append_left _ h))
    show HEq ((NMor.id C [b]).tensor (C.swapN (P ++ R') P.length)).1 ((NMor.id C (b :: P)).tensor (C.swapN0 R')).1
    have e1 : HEq ((NMor.id C [b]).tensor (C.swapN (P ++ R') P.length)).1
        ((NMor.id C [b]).tensor ((NMor.id C P).tensor (C.swapN0 R'))).1 := by
      show HEq (ocast R (A.nw_append [b] (P ++ R')).symm (A.nw_append [b] _).symm
          (otensor laws (NMor.id C [b]).1 (C.swapN (P ++ R') P.length).1))
        (ocast R (A.nw_append [b] (P ++ R')).symm (A.nw_append [b] _).symm
          (otensor laws (NMor.id C [b]).1 ((NMor.id C P).tensor (C.swapN0 R')).1))
      refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor rfl rfl rfl (congrArg A.nw (swapAt_append_length P R')) HEq.rfl ih
    have e3 : HEq (((NMor.id C [b]).tensor (NMor.id C P)).tensor (C.swapN0 R')).1
        ((NMor.id C (b :: P)).tensor (C.swapN0 R')).1 :=
      heq_of_eq (congrArg (fun F => (NMor.tensor F (C.swapN0 R')).1) (id_tensor_id [b] P hbP))
    exact e1.trans ((tensor_assoc _ _ _).symm.trans e3)

/-! ## The exchange on tensor products -/

/-- **A tensor product of actual maps on a tensor product of elements**, the left element right-linear. -/
theorem nmor_tensor_sTen {K₁ K₂ W₁ W₂ : List (Fin V.pieces)} (F : C.NMor K₁ W₁) (G : C.NMor K₂ W₂) {x : A.St K₁}
    (hx : R.OLin laws x) (y : A.St K₂) :
    ocomp laws (F.tensor G).1 (A.sTen x y) = A.sTen (ocomp laws F.1 x) (ocomp laws G.1 y) := by
  have hGb := C.actual_bimodule _ G.2
  show ocomp laws (ocast R (A.nw_append K₁ K₂).symm (A.nw_append W₁ W₂).symm (otensor laws F.1 G.1))
      (ocast R (by rw [A.nw_nil]; rfl) (A.nw_append K₁ K₂).symm (otensor laws x y)) =
    ocast R (by rw [A.nw_nil]; rfl) (A.nw_append W₁ W₂).symm (otensor laws (ocomp laws F.1 x) (ocomp laws G.1 y))
  rw [← ocast_ocomp, otensor_ocomp laws _ _ _ _ hx hGb.2.1]

/-- The identity of a word on an open-end element is the cut by the member. -/
theorem id_ocomp_isOE {K : List (Fin V.pieces)} {x : A.St K} (hx : A.IsOE K x) :
    ocomp laws (NMor.id C K).1 x = ocut R C.comp x := by
  show ocomp laws (ocut R C.comp (A.projWord K)) x = _
  rw [← ocut_ocomp, hx.2.2]

/-- **The exchange acts on a tensor product by the symmetry of the pair on its middle factor** (Lemma 15.24, the
bounded exchange on the sibling space), under the cut of the member, on a word of read pieces. -/
theorem swapN_sTen (hA : A.Laws) (hpass : C.CompPasses) {P Q : List (Fin V.pieces)} {α γ : Fin V.pieces}
    (hlive : C.LiveWord (P ++ α :: γ :: Q)) {yP : A.St P} (hP : A.IsOE P yP) {yac : A.St [α, γ]}
    (hac : A.IsOE [α, γ] yac) {yQ : A.St Q} (hQ : A.IsOE Q yQ) :
    HEq (ocomp laws (C.swapN (P ++ α :: γ :: Q) P.length).1 (A.sTen yP (A.sTen yac yQ)))
      (ocut R C.comp (A.sTen yP (A.sTen (ocomp laws (NMor.symm C α γ).1 yac) yQ))) := by
  have hdec := swapN_append_heq hA P (α :: γ :: Q) hlive
  have e1 : HEq (ocomp laws (C.swapN (P ++ α :: γ :: Q) P.length).1 (A.sTen yP (A.sTen yac yQ)))
      (ocomp laws ((NMor.id C P).tensor ((NMor.symm C α γ).tensor (NMor.id C Q))).1
        (A.sTen yP (A.sTen yac yQ))) :=
    heq_ocomp rfl rfl (congrArg A.nw (swapAt_append_length P (α :: γ :: Q))) hdec HEq.rfl
  refine e1.trans (heq_of_eq ?_)
  rw [nmor_tensor_sTen _ _ hP.2.1, nmor_tensor_sTen _ _ hac.2.1, id_ocomp_isOE hP, id_ocomp_isOE hQ,
    sTen_ocut_right hA hpass (isOE_nmor_ocomp hA (NMor.symm C α γ) hac), sTen_ocut_left,
    sTen_ocut_right hA hpass hP, ocut_ocut_comp]

/-! ## The context of a pair -/

variable (C) in
/-- The context of a pair: `Z ↦ e (y_P ⊗ (Z ⊗ y_Q))`, linear. -/
def ctxMap {P K Q : List (Fin V.pieces)} (yP : A.St P) (yQ : A.St Q) : A.St K →ₗ[L.K] A.St (P ++ (K ++ Q)) where
  toFun Z := ocut R C.comp (A.sTen yP (A.sTen Z yQ))
  map_add' Z Z' := by rw [PhaseAction.sTen_add_left, PhaseAction.sTen_add_right, ocut_add]
  map_smul' c Z := by rw [PhaseAction.sTen_smul_left, PhaseAction.sTen_smul_right, ocut_smul]; rfl

/-- The context map inserts `Z` between `yP` and `yQ` and cuts. -/
theorem ctxMap_apply {P K Q : List (Fin V.pieces)} (yP : A.St P) (yQ : A.St Q) (Z : A.St K) :
    ctxMap C yP yQ Z = ocut R C.comp (A.sTen yP (A.sTen Z yQ)) := rfl

/-- The context of a pair ignores the cut of the pair. -/
theorem ctxMap_ocut (hA : A.Laws) (hpass : C.CompPasses) {P K Q : List (Fin V.pieces)} {yP : A.St P}
    (hP : A.IsOE P yP) (yQ : A.St Q) (Z : A.St K) : ctxMap C yP yQ (ocut R C.comp Z) = ctxMap C yP yQ Z := by
  rw [ctxMap_apply, ctxMap_apply, sTen_ocut_left, sTen_ocut_right hA hpass hP, ocut_ocut_comp]

variable {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}

/-- **The exchange of the letters at the positions `j, j + 1` of the tensor product of a monomial** (Section 15): the
exchanged pair is acted on by the symmetry, the prefix and the window after the pair are unchanged, under the cut. -/
theorem exch_ltenM (hA : A.Laws) (hpass : C.CompPasses) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (a : ℕ → Fin V.pieces)
    (μ : List (Option ℕ)) {E₀ : A.St (pfx a 0)} (hE₀ : A.IsOE (pfx a 0) E₀) (j m : ℕ)
    (hw : pfx a (j + (m + 2)) = pfx a j ++ a j :: a (j + 1) :: CombExt.sfx a (j + 2) m)
    (hlive : C.LiveWord (pfx a j ++ a j :: a (j + 1) :: CombExt.sfx a (j + 2) m)) :
    HEq (ocomp laws (C.swapN (pfx a j ++ a j :: a (j + 1) :: CombExt.sfx a (j + 2) m) (pfx a j).length).1
        (A.castW hw (A.ltenM xs ue a μ E₀ (j + (m + 2)))))
      (ctxMap C (A.ltenM xs ue a μ E₀ j) (A.rtenS xs ue a μ (j + 2) m)
        (ocomp laws (NMor.symm C (a j) (a (j + 1))).1
          (A.sTen (A.mLetter xs ue (a j) (μ.getD j none)) (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none))))) := by
  have hsplit : A.castW hw (A.ltenM xs ue a μ E₀ (j + (m + 2))) =
      A.sTen (A.ltenM xs ue a μ E₀ j)
        (A.sTen (A.sTen (A.mLetter xs ue (a j) (μ.getD j none)) (A.mLetter xs ue (a (j + 1)) (μ.getD (j + 1) none)))
          (A.rtenS xs ue a μ (j + 2) m)) := by
    apply eq_of_heq
    refine (A.castW_heq hw _).trans ?_
    exact (PhaseAction.ltenM_split hA hxs a μ hE₀ j (m + 2)).trans
      (A.heq_sTen rfl (CombExt.sfx_two a j m) HEq.rfl (PhaseAction.rtenS_two hA hxs a μ j m))
  rw [hsplit]
  exact swapN_sTen hA hpass hlive (PhaseAction.isOE_ltenM hA hxs a μ hE₀ j)
    (PhaseAction.isOE_sTen hA (PhaseAction.isOE_mLetter hxs _ _) (PhaseAction.isOE_mLetter hxs _ _))
    (PhaseAction.isOE_rtenS hA hxs a μ (j + 2) m)

/-! ## The exchange of a pair of letters -/

/-- Setting positions `j` and `j + 1` and reading at `j` gives the first value. -/
theorem getD_set_set_left (μ : List (Option ℕ)) (j : ℕ) (hj : j + 1 < μ.length) (v w : Option ℕ) :
    ((μ.set j v).set (j + 1) w).getD j none = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega), List.getElem?_set_self (by omega)]
  rfl

/-- Setting positions `j` and `j + 1` and reading at `j + 1` gives the second value. -/
theorem getD_set_set_right (μ : List (Option ℕ)) (j : ℕ) (hj : j + 1 < μ.length) (v w : Option ℕ) :
    ((μ.set j v).set (j + 1) w).getD (j + 1) none = w := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by simpa using hj)]
  rfl

/-- **The bounded exchange of a pair of letters in context** (Lemma 15.24, the exchange tables): under the cut, the
symmetry of the letter elements of the positions `j, j + 1` of a monomial is the combination of the exchanged monomials
of `CChain.exch`: by the exchange tables `E` when both letters are members, by the crossing of the unit otherwise. -/
theorem exchPair_cut (hA : A.Laws) (hpass : C.CompPasses) (hxs : ∀ b g, A.IsOE [b] (xs b g)) (hUC : C.UnitCross)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (E : ℕ → ℕ → ℕ → ℕ → L.K) (α γ : Fin V.pieces) (hα : C.Live α) (hγ : C.Live γ)
    (hE : ∀ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' => E g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    {P Q : List (Fin V.pieces)} {yP : A.St P} (hP : A.IsOE P yP) (yQ : A.St Q)
    (μ : List (Option ℕ)) (hμ : CChain.ValidMono d μ) (j : ℕ) (hj : j + 1 < μ.length) :
    ctxMap C yP yQ (ocomp laws (NMor.symm C α γ).1
        (A.sTen (A.mLetter xs ue α (μ.getD j none)) (A.mLetter xs ue γ (μ.getD (j + 1) none)))) =
      ((CChain.exch d E j μ).map fun x => x.1 • ctxMap C yP yQ
        (A.sTen (A.mLetter xs ue γ (x.2.getD j none)) (A.mLetter xs ue α (x.2.getD (j + 1) none)))).sum := by
  cases h1 : μ.getD j none with
  | none =>
    simp only [CChain.exch, h1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
      getD_set_set_left μ j hj, getD_set_set_right μ j hj]
    rw [hU α, hUC.left α γ _ hα hγ (PhaseAction.isOE_mLetter hxs γ _), ctxMap_ocut hA hpass hP]
  | some g =>
    cases h2 : μ.getD (j + 1) none with
    | none =>
      simp only [CChain.exch, h1, h2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_smul,
        getD_set_set_left μ j hj, getD_set_set_right μ j hj]
      rw [hU γ, hUC.right α γ _ hα hγ (PhaseAction.isOE_mLetter hxs α (some g)), ctxMap_ocut hA hpass hP]
    | some h =>
      have hg : g < d := hμ g (CChain.mem_of_getD_eq_some h1)
      have hh : h < d := hμ h (CChain.mem_of_getD_eq_some h2)
      simp only [CChain.exch, h1, h2]
      show ctxMap C yP yQ (ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h))) = _
      rw [hE g h hg hh, map_list_sum, List.map_flatMap, List.map_flatMap]
      simp only [List.map_map, Function.comp_def, map_smul, getD_set_set_left μ j hj, getD_set_set_right μ j hj]
      rfl

end RouteAt

end PhaseComp

/-! ## Congruence of the tensors of monomials -/

namespace PhaseAction

variable {V : VerShared R laws} {A : PhaseAction V}
  {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}

/-- The moved letters of equal pieces are heterogeneously equal. -/
theorem mLetter_heq {b b' : Fin V.pieces} (h : b = b') (y : Option ℕ) :
    HEq (A.mLetter xs ue b y) (A.mLetter xs ue b' y) := by
  subst h
  rfl

/-- The left tensors of agreeing data are heterogeneously equal. -/
theorem ltenM_congr {a a' : ℕ → Fin V.pieces} {μ μ' : List (Option ℕ)} {E₀ E₀' : A.St []} (hE : E₀ = E₀') :
    ∀ k, (∀ i < k, a i = a' i) → (∀ i < k, μ.getD i none = μ'.getD i none) →
      HEq (A.ltenM xs ue a μ E₀ k) (A.ltenM xs ue a' μ' E₀' k)
  | 0, _, _ => by
    subst hE
    rfl
  | k + 1, ha, hμ => by
    show HEq (A.sTen (A.ltenM xs ue a μ E₀ k) (A.mLetter xs ue (a k) (μ.getD k none)))
      (A.sTen (A.ltenM xs ue a' μ' E₀' k) (A.mLetter xs ue (a' k) (μ'.getD k none)))
    rw [hμ k (Nat.lt_succ_self k)]
    exact A.heq_sTen (CombExt.pfx_congr k fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (congrArg (fun b => [b]) (ha k (Nat.lt_succ_self k)))
      (ltenM_congr hE k (fun i hi => ha i (Nat.lt_succ_of_lt hi)) fun i hi => hμ i (Nat.lt_succ_of_lt hi))
      (mLetter_heq (ha k (Nat.lt_succ_self k)) _)

/-- The right tensors of agreeing data are heterogeneously equal. -/
theorem rtenS_congr {a a' : ℕ → Fin V.pieces} {μ μ' : List (Option ℕ)} (j : ℕ) :
    ∀ m, (∀ i < m, a (j + i) = a' (j + i)) → (∀ i < m, μ.getD (j + i) none = μ'.getD (j + i) none) →
      HEq (A.rtenS xs ue a μ j m) (A.rtenS xs ue a' μ' j m)
  | 0, _, _ => HEq.rfl
  | m + 1, ha, hμ => by
    show HEq (A.sTen (A.rtenS xs ue a μ j m) (A.mLetter xs ue (a (j + m)) (μ.getD (j + m) none)))
      (A.sTen (A.rtenS xs ue a' μ' j m) (A.mLetter xs ue (a' (j + m)) (μ'.getD (j + m) none)))
    rw [hμ m (Nat.lt_succ_self m)]
    exact A.heq_sTen (CombExt.sfx_congr j m fun i hi => ha i (Nat.lt_succ_of_lt hi))
      (congrArg (fun b => [b]) (ha m (Nat.lt_succ_self m)))
      (rtenS_congr j m (fun i hi => ha i (Nat.lt_succ_of_lt hi)) fun i hi => hμ i (Nat.lt_succ_of_lt hi))
      (mLetter_heq (ha m (Nat.lt_succ_self m)) _)

end PhaseAction

/-! ## The exchange of a projected monomial -/

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}
  {xs : (b : Fin V.pieces) → ℕ → A.St [b]} {ue : Fin V.pieces → List L.K}

/-- Casting a cut state is the cut of the cast state. -/
theorem castW_ocut {K K' : List (Fin V.pieces)} (h : K = K') (y : A.St K) :
    A.castW h (ocut R C.comp y) = ocut R C.comp (A.castW h y) := by
  subst h
  rfl

/-- **The exchange of a projected monomial is the bounded exchange** (Section 15): the exchange at the positions
`J, J + 1` of a word of read pieces sends the projected monomial `μ` of the chain of its prefixes to the combination
of the projected monomials of the terms of `CChain.exch` in the chain of the prefixes of the exchanged word, by the
exchange tables of the pair of letters; the corner of the word is carried to the corner of the exchanged word. -/
theorem swapL_monoL (hA : A.Laws) (hpass : C.CompPasses) (hUC : C.UnitCross) {a a' : ℕ → Fin V.pieces}
    {Dc : ∀ k, A.St (pfx a k)} {Dc' : ∀ k, A.St (pfx a' k)} (Λ : C.AbsorbLaw a Dc xs)
    (Λ' : C.AbsorbLaw a' Dc' xs) (hD₀ : Dc 0 = (NMor.id C []).1) (hD₀' : Dc' 0 = (NMor.id C []).1)
    {N J : ℕ} (hJ : J + 1 < N) (h : CombExt.swapAt (pfx a N) J = pfx a' N) (hlive : C.LiveWord (pfx a N))
    (hDN : A.IsOE (pfx a N) (Dc N)) (hDN' : A.IsOE (pfx a' N) (Dc' N))
    (hDsw : C.swapL (pfx a N) J h (Dc N) = Dc' N)
    (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (Etab : Fin V.pieces → Fin V.pieces → ℕ → ℕ → ℕ → ℕ → L.K)
    (hE : ∀ α γ g h, g < d → h < d → ocomp laws (NMor.symm C α γ).1 (A.sTen (xs α g) (xs γ h)) =
      ((List.range d).flatMap fun h' => (List.range d).map fun g' =>
        Etab α γ g h h' g' • A.sTen (xs γ h') (xs α g')).sum)
    (μ : List (Option ℕ)) (hμ : CChain.ValidMono d μ) (hlen : μ.length = N) :
    C.swapL (pfx a N) J h (CChain.monoL (C.elemT a Dc xs) (elemOne a Dc) (V.ueAt ue a) μ N) =
      ((CChain.exch d (Etab (a J) (a (J + 1))) J μ).map fun x =>
        x.1 • CChain.monoL (C.elemT a' Dc' xs) (elemOne a' Dc') (V.ueAt ue a') x.2 N).sum := by
  obtain ⟨m, rfl⟩ : ∃ m, N = J + (m + 2) := ⟨N - J - 2, by omega⟩
  have hxs := Λ.isOE_xs
  have hE₀ : A.IsOE (pfx a 0) (Dc 0) := by
    rw [hD₀]
    exact isOE_nmor hA (NMor.id C [])
  have hE₀' : A.IsOE (pfx a' 0) (Dc' 0) := by
    rw [hD₀']
    exact isOE_nmor hA (NMor.id C [])
  have hw : pfx a (J + (m + 2)) = pfx a J ++ a J :: a (J + 1) :: CombExt.sfx a (J + 2) m := CombExt.pfx_pair a J m
  have hw' : pfx a J ++ a (J + 1) :: a J :: CombExt.sfx a (J + 2) m = pfx a' (J + (m + 2)) := by
    have h0 := CombExt.swapAt_append (pfx a J) (a J) (a (J + 1)) (CombExt.sfx a (J + 2) m)
    rw [length_pfx] at h0
    rw [← h, hw, h0]
  obtain ⟨hP, hR⟩ := List.append_inj (hw'.trans (CombExt.pfx_pair a' J m)) (by rw [length_pfx, length_pfx])
  simp only [List.cons.injEq] at hR
  obtain ⟨h1, h2, hS⟩ := hR
  have hmono : CChain.monoL (C.elemT a Dc xs) (elemOne a Dc) (V.ueAt ue a) μ (J + (m + 2)) =
      C.cornerL (Dc (J + (m + 2))) (A.ltenM xs ue a μ (Dc 0) (J + (m + 2))) :=
    monoL_eq_proj hA Λ hE₀ μ (J + m + 1)
  have hmono' : ∀ μ', CChain.monoL (C.elemT a' Dc' xs) (elemOne a' Dc') (V.ueAt ue a') μ'
      (J + (m + 2)) = C.cornerL (Dc' (J + (m + 2))) (A.ltenM xs ue a' μ' (Dc' 0) (J + (m + 2))) := fun μ' =>
    monoL_eq_proj hA Λ' hE₀' μ' (J + m + 1)
  have hlive' : C.LiveWord (pfx a J ++ a J :: a (J + 1) :: CombExt.sfx a (J + 2) m) := hw ▸ hlive
  have hJ' : J = (pfx a J).length := (length_pfx a J).symm
  have hsw : C.swapL (pfx a (J + (m + 2))) J h (A.ltenM xs ue a μ (Dc 0) (J + (m + 2))) =
      A.castW hw' (RouteAt.ctxMap C (A.ltenM xs ue a μ (Dc 0) J) (A.rtenS xs ue a μ (J + 2) m)
        (ocomp laws (NMor.symm C (a J) (a (J + 1))).1
          (A.sTen (A.mLetter xs ue (a J) (μ.getD J none)) (A.mLetter xs ue (a (J + 1)) (μ.getD (J + 1) none))))) := by
    apply eq_of_heq
    rw [swapL_apply]
    refine (A.castW_heq _ _).trans (HEq.trans ?_ (A.castW_heq _ _).symm)
    refine HEq.trans ?_ (RouteAt.exch_ltenM hA hpass hxs a μ hE₀ J m hw hlive')
    exact heq_ocomp rfl (congrArg A.nw hw) (congrArg A.nw (congrArg₂ CombExt.swapAt hw hJ'))
      (RouteAt.heq_val hw (congrArg₂ CombExt.swapAt hw hJ') (RouteAt.swapN_heq_of_eq hw hJ'))
      (A.castW_heq hw _).symm
  rw [hmono, swapL_cornerL hA _ _ hlive h hDN (PhaseAction.isOE_ltenM hA hxs a μ hE₀ _), hDsw, hsw,
    RouteAt.exchPair_cut hA hpass hxs hUC hU (Etab (a J) (a (J + 1))) (a J) (a (J + 1))
      (hlive' (a J) (List.mem_append_right _ List.mem_cons_self))
      (hlive' (a (J + 1)) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      (hE (a J) (a (J + 1)))
      (PhaseAction.isOE_ltenM hA hxs a μ hE₀ J) _ μ hμ J (by omega),
    map_list_sum, map_list_sum, List.map_map, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨v, v', hx2⟩ := CChain.exch_mem_set d _ J μ hx
  have hlow : ∀ i < J, x.2.getD i none = μ.getD i none := fun i hi => by
    rw [hx2, CChain.getD_set_set_ne μ (by omega) (by omega)]
  have hhigh : ∀ i < m, x.2.getD (J + 2 + i) none = μ.getD (J + 2 + i) none := fun i hi => by
    rw [hx2, CChain.getD_set_set_ne μ (by omega) (by omega)]
  have hel : A.castW hw' (A.sTen (A.ltenM xs ue a μ (Dc 0) J)
      (A.sTen (A.sTen (A.mLetter xs ue (a (J + 1)) (x.2.getD J none)) (A.mLetter xs ue (a J) (x.2.getD (J + 1) none)))
        (A.rtenS xs ue a μ (J + 2) m))) = A.ltenM xs ue a' x.2 (Dc' 0) (J + (m + 2)) := by
    apply eq_of_heq
    refine (A.castW_heq _ _).trans ?_
    refine HEq.trans ?_ (PhaseAction.ltenM_split hA hxs a' x.2 hE₀' J (m + 2)).symm
    refine HEq.trans ?_ (A.heq_sTen rfl (CombExt.sfx_two a' J m).symm HEq.rfl
      (PhaseAction.rtenS_two hA hxs a' x.2 J m).symm)
    refine A.heq_sTen hP (by rw [h1, h2, hS]; try rfl) ?_ ?_
    · exact PhaseAction.ltenM_congr (by rw [hD₀, hD₀']) J (CombExt.eq_of_pfx_eq J hP) fun i hi => (hlow i hi).symm
    · refine A.heq_sTen (by rw [h1, h2]) hS ?_ ?_
      · exact A.heq_sTen (congrArg (fun b => [b]) h1) (congrArg (fun b => [b]) h2) (PhaseAction.mLetter_heq h1 _)
          (PhaseAction.mLetter_heq h2 _)
      · exact PhaseAction.rtenS_congr (J + 2) m (CombExt.eq_of_sfx_eq (J + 2) m hS) fun i hi => (hhigh i hi).symm
  simp only [Function.comp_apply, map_smul]
  rw [hmono' x.2, RouteAt.ctxMap_apply, castW_ocut, cornerL_ocut hA hpass _ hDN', hel]

/-! ## The unit relations of the chain of a word -/

/-- **The unit relation of the chain of a word** from the unit law of its corners: when the corner of each prefix
extended by a letter absorbs the corner of the prefix tensored with the unit of the letter,
`D_{k+1} (D_k ⊗ u) D_{k+1} = D_{k+1}`, the identity of the level `k + 1` is the projected tensor of the identity of the
level `k` with the unit of the letter expanded over its members. -/
theorem unitOK_of (hU : ∀ b, A.mLetter xs ue b none = (NMor.unitWord C [b]).1) {d : ℕ}
    (hue : ∀ b, (ue b).length = d) {a : ℕ → Fin V.pieces} {Dc : ∀ k, A.St (pfx a k)} (k : ℕ)
    (hcu : C.cornerL (Dc (k + 1)) (A.sTen (Dc k) (NMor.unitWord C [a k]).1) = Dc (k + 1)) :
    CChain.UnitOK d (C.elemT a Dc xs) (elemOne a Dc) (V.ueAt ue a) k := by
  refine ⟨hue (a k), ?_⟩
  have h := Tu_eq_cornerL (C := C) (xs := xs) (ue := ue) (Dc := Dc) k none (Dc k)
  rw [hU, hcu] at h
  rw [← hue (a k)]
  exact h.symm

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
