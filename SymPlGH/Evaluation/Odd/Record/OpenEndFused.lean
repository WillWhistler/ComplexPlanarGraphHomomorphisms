module

public import SymPlGH.Evaluation.Odd.Record.OpenEndSplit
public import SymPlGH.Evaluation.Odd.Record.OpenEndAt
public import SymPlGH.Evaluation.Odd.Record.PhaseActionAtoms
public import SymPlGH.Evaluation.Odd.Record.PhaseWireCut

/-!
# The open-end laws of the opened action at the whole lifts

Lemma 15.24 (the elements at a cut, the passage coefficients, the return to columns; the action chart is
faithful).

The opened action of moving wires at the whole lifts (`WholeLifts.phaseWire`) satisfies the open-end laws at every
member of the family of the atoms (`WholeLifts.phaseWire_openEndLaws`):

* the action of an element is the action of the whole lifts (`WholeLifts.phaseWire_actO`), right-linear on open-end
  elements (OE1);
* the product of the neutral algebra of a word at an atom is the word product, cut by the atom on the right
  (`WholeLifts.atomFamily_sMul_left`, `WholeLifts.atomFamily_sMul_right`), so products with an actual state act by
  composition (OE2, OE2′);
* the restricted passage is the passage through the readers on the range of the moving word
  (`WholeLifts.phaseWire_rpass`), which passes the action of a neutral state of the receiving word (OE4);
* the split of the action of `y ⊗ g` through the passage coefficients and the frames (OE3), from the cut law of the
  opened action at the whole lifts (`WholeLifts.wactW_append`);
* the action is faithful on the open-end elements cut by an atom on a word whose readers it keeps (OE5).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum.WholeLifts

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {V : VerShared R laws} {rd₀ : R.PieceReaders V.base} {Ch : W.LocalCharts rd₀} {h : R.Reg → L.K}

/-- **The action of an element of a word is the action of the whole lifts**: without wires the opened action is the
action of the states through the chart of the path. -/
theorem phaseWire_actO (hW : W.Laws) (hC : Ch.Laws) (K : List (Fin V.pieces)) (x : (phaseAction V Ch h).St K) :
    (phaseWire V Ch h).actO K x = W.act Ch K x := by
  apply eq_of_heq
  unfold PhaseWire.actO
  refine (heq_ocast _ _ _).trans ?_
  exact heq_wactW_act hW hC K ((heq_ocast _ _ _).trans (heq_ocast _ _ _))

/-- **The restricted passage at the whole lifts** is the passage of the moving word through the readers of the
receiving word, on the range of the moving word (Lemma 15.24). -/
theorem phaseWire_rpass (hW : W.Laws) (hC : Ch.Laws) (hrb : ∀ a, R.OBimod laws (rd₀ a)) (snake : R.Snake)
    (ν μ : List (Fin V.pieces)) :
    (phaseWire V Ch h).rpass ν μ = ocomp laws (W.rpassWord rd₀ ν (μ.map Ch.ty))
      (otensor laws (W.projWord (μ.map Ch.ty)) (oid laws (ν.map V.base))) := by
  rw [← wactW_unitWord_proj hW hC hrb snake ν (μ.map Ch.ty)]
  show W.wactW Ch (μ.map Ch.ty) ν (μ.map Ch.ty) _ = _
  congr 1
  apply eq_of_heq
  exact (heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm)

/-- **The product at an atom with an actual state on the left is the word product.** -/
theorem atomFamily_sMul_left (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (i : AtomsBelow W h)
    (K : List (Fin V.pieces)) (D : ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).NMor [] K)
    (z : (phaseAction V Ch h).St K) :
    ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).sMul K D.1 z = W.stateMul (K.map Ch.ty) D.1 z := by
  unfold PhaseComp.sMul
  rw [show (PhaseComp.NMor.wordMul ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i) K).1 = _ from
    wordMul_atomMember V Ch h hW hsplit i.1 i.2 (ρ i) (hρ i) K]
  exact phys_wordMul_state hW K D.2

/-- **The product at an atom with an actual state on the right is the word product cut by the atom.** -/
theorem atomFamily_sMul_right (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (i : AtomsBelow W h)
    (K : List (Fin V.pieces)) (z : (phaseAction V Ch h).St K)
    (D : ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).NMor [] K) :
    ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).sMul K z D.1 =
      ocut R i.1.1 (W.stateMul (K.map Ch.ty) z D.1) := by
  have e2 : HEq ((Diag.wordMul (G := readingGens Ch.ty V.spin V.parity) K).phys i.1.1)
      (ocut R i.1.1 (W.mulWord (K.map Ch.ty))) := by
    rw [phys_cut hW readingGens_laws i.1.2.1 i.1.2.2.2.1 i.1.2.2.1]
    exact heq_ocut i.1.1 (W.wword_map_append_ty Ch.ty K K) rfl
      (heq_phys_wordMul (G := readingGens Ch.ty V.spin V.parity) hW K)
  unfold PhaseComp.sMul
  rw [show (PhaseComp.NMor.wordMul ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i) K).1 = _ from
    wordMul_atomMember V Ch h hW hsplit i.1 i.2 (ρ i) (hρ i) K,
    show ocut R i.1.1 (W.stateMul (K.map Ch.ty) z D.1) =
      ocomp laws (ocut R i.1.1 (W.mulWord (K.map Ch.ty))) (otensor laws z D.1) from
      ocut_ocomp laws i.1.1 (W.mulWord (K.map Ch.ty)) (otensor laws z D.1)]
  exact eq_of_heq (heq_ocomp rfl (W.wword_map_append_ty Ch.ty K K) rfl e2 (heq_ocast _ _ _))

/-- A state beside a projected state passes the identity beside the projection. -/
theorem otensor_proj_ocomp_state (hW : W.Laws) {A B : List W.T} {y : R.OMap [] (W.wword A)}
    {g : R.OMap [] (W.wword B)} (hyl : R.LeftLinear y) (hy : R.OLin laws y) (hgπ : ocomp laws (W.projWord B) g = g) :
    ocomp laws (otensor laws (oid laws (W.wword A)) (W.projWord B)) (otensor laws y g) = otensor laws y g := by
  rw [otensor_ocomp laws _ _ _ _ hy (obimod_projWord hW B).2.1, ocomp_oid_left laws _ hyl, hgπ]

/-- **An atom below `h` cuts to zero the readers of a word along which its path dies**, when a reader that an atom
below `h` keeps reaches an atom from it and the atoms below `h` are closed under the paths of the readers. -/
theorem ocut_readerWord_of_trm_none_below {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
    (hrb : ∀ a, R.OBimod laws (rd a)) (hclose : ClosedBelow W rd h)
    (hreach : ∀ (a : Fin p) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none) :
    ∀ (e : W.Atom), R.prod e.1 h = e.1 → ∀ U : List (Fin p), W.trm rd e U = none →
      ocut R e.1 (readerWord laws rd U) = 0
  | e, _, [], he => by simp [trm_nil] at he
  | e, heh, a :: U, he => by
    rw [trm_cons, Option.bind_eq_none_iff] at he
    show ocut R e.1 (otensor laws (rd a) (readerWord laws rd U)) = 0
    rw [← otensor_ocut_left laws e.2.1.1]
    cases hr : W.reach rd a e with
    | none =>
      have h0 : ocut R e.1 (rd a) = 0 := by
        by_contra hne
        exact hreach a e heh hne hr
      rw [h0, otensor_zero_left]
    | some k =>
      have hk := he k hr
      have htk : W.trm rd e [a] = some k := by simp [trm_cons, hr, trm_nil]
      have hs := (W.reach_some hr).2
      rw [hs, otensor_rcut_left laws k.2.1.1 _ _ (obimod_readerWord_of laws hrb U).1,
        ocut_readerWord_of_trm_none_below hrb hclose hreach k (hclose htk heh) U hk, otensor_zero_right]

section Laws

variable (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ h)
  (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
include hW hC


/-- (OE1) **The action of an open-end element is right-linear.** -/
theorem phaseWire_olin_actO (K : List (Fin V.pieces)) (x : (phaseAction V Ch h).St K)
    (hx : (phaseAction V Ch h).IsOE K x) : R.OLin laws ((phaseWire V Ch h).actO K x) := by
  rw [phaseWire_actO hW hC]
  exact olin_act hW hC K hx.2.1

/-- (OE2) **A product with an actual state of an atom on the left acts by composition.** -/
theorem phaseWire_actO_mul_left (i : AtomsBelow W h) (K : List (Fin V.pieces))
    (D : ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).NMor [] K) (z : (phaseAction V Ch h).St K)
    (hz : (phaseAction V Ch h).IsOE K z) :
    ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp
        ((phaseWire V Ch h).actO K (((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).sMul K D.1 z)) =
      ocomp laws ((phaseAction V Ch h).act K D.1) ((phaseWire V Ch h).actO K z) := by
  have hD : W.NeutralAt i.1 (U := []) D.1 := D.2
  rw [phaseWire_actO hW hC, phaseWire_actO hW hC, atomFamily_sMul_left hW hsplit hclose ρ hρ i K D z,
    act_stateMul_of_olin hW hC K hD.1.1.2.2 hz.2.1]
  show ocut R i.1.1 (ocomp laws (W.act Ch K D.1) (W.act Ch K z)) = ocomp laws (W.act Ch K D.1) (W.act Ch K z)
  rw [ocut_ocomp, act_ocut_atom hW hC i.1 K hD.2]

/-- (OE2′) **A product with an actual state of an atom on the right acts by composition**, cut by the atom. -/
theorem phaseWire_actO_mul_right (i : AtomsBelow W h) (K : List (Fin V.pieces))
    (D : ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).NMor [] K) (z : (phaseAction V Ch h).St K)
    (hz : (phaseAction V Ch h).IsOE K z) :
    ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp
        ((phaseWire V Ch h).actO K (((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).sMul K z D.1)) =
      ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp
        (ocomp laws ((phaseWire V Ch h).actO K z) ((phaseAction V Ch h).act K D.1)) := by
  have hD : W.NeutralAt i.1 (U := []) D.1 := D.2
  rw [phaseWire_actO hW hC, phaseWire_actO hW hC, atomFamily_sMul_right hW hsplit hclose ρ hρ i K z D]
  show ocut R i.1.1 (W.act Ch K (ocut R i.1.1 (W.stateMul (K.map Ch.ty) z D.1))) =
    ocut R i.1.1 (ocomp laws (W.act Ch K z) (W.act Ch K D.1))
  rw [act_ocut hW hC K i.1.2.1.1, ocut_ocut laws, i.1.2.2.2.1, act_stateMul_of_olin hW hC K hz.2.1 hD.1.1.2.2]

/-- (OE4) **The moving word passes the action of an actual state of an atom of the receiving word.** -/
theorem phaseWire_rpass_receiver (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (snake : R.Snake) (i : AtomsBelow W h)
    (ν μ : List (Fin V.pieces)) (D : ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).NMor [] ν) :
    ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp
        (ocomp laws (otensor laws ((phaseAction V Ch h).act ν D.1)
            (oid laws ((phaseAction V Ch h).nw μ)))
          ((phaseWire V Ch h).rpass ν μ)) =
      ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp
        (ocomp laws ((phaseWire V Ch h).rpass ν μ)
          (otensor laws (oid laws ((phaseAction V Ch h).nw μ))
            ((phaseAction V Ch h).act ν D.1))) := by
  have hD : W.NeutralAt i.1 (U := []) D.1 := D.2
  rw [phaseWire_rpass hW hC hrb snake]
  exact congrArg (ocut R i.1.1) (rpassWord_proj_act hW hC hrb hR hri snake ν hD.1 (μ.map Ch.ty))

/-- (OE5) **The action is faithful on the open-end elements cut by an atom**, on a word whose readers the atom keeps
(Lemma 15.24). -/
theorem phaseWire_faithful (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (snake : R.Snake)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd₀ a) ≠ 0 →
      W.reach rd₀ a e ≠ none)
    (i : AtomsBelow W h) (U : List (Fin V.pieces)) (y : (phaseAction V Ch h).St U)
    (hy : (phaseAction V Ch h).IsOE U y)
    (hye : ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp y = y)
    (hΘ : ocut R ((atomFamily V Ch h hW hsplit hclose ρ hρ).F i).comp (readerWord laws rd₀ U) ≠ 0)
    (hX : ∀ X : Matrix (R.Reg × WordIdx R.letterDim (U.map V.base)) (R.Reg × Unit) L.K, R.RightLinVec laws X →
      (phaseWire V Ch h).sAct U y * X = 0) : y = 0 := by
  have h0 : W.act Ch U y = 0 := by
    refine eq_zero_of_mul_rightLinVec (laws := laws) (leftLinear_act U y) fun X hX' => ?_
    have := hX X hX'
    rwa [PhaseWire.sAct, phaseWire_actO hW hC] at this
  cases htr : W.trm rd₀ i.1 U with
  | none => exact absurd (ocut_readerWord_of_trm_none_below hrb hclose hreach i.1 i.2 U htr) hΘ
  | some k => exact eq_zero_of_act_eq_zero hW hC hrb snake hri hlsupp U htr hy.2.1 hy.2.2 hye h0

omit hC in
/-- The passage through the readers of a path commutes with the range projection of the moving word. -/
theorem rpassWord_proj_natural (hrb : ∀ a, R.OBimod laws (rd₀ a)) (I : List (Fin V.pieces)) (B : List W.T) :
    ocomp laws (W.rpassWord rd₀ I B) (otensor laws (W.projWord B) (oid laws (I.map V.base))) =
      ocomp laws (otensor laws (oid laws (I.map V.base)) (W.projWord B)) (W.rpassWord rd₀ I B) := by
  have hπ := obimod_projWord hW B
  have hΘ := obimod_readerWord_of laws hrb I
  have c : ocomp laws (otensor laws (oid laws (I.map V.base)) (W.projWord B))
      (otensor laws (readerWord laws rd₀ I) (oid laws (W.wword B))) =
      ocomp laws (otensor laws (readerWord laws rd₀ I) (oid laws (W.wword B)))
        (otensor laws (oid laws (I.map V.base)) (W.projWord B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hπ, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
  rw [rpassWord_eq hW hrb, ← ocomp_assoc, passPhysWord_proj hW B (I.map V.base), ocomp_assoc, ← c, ← ocomp_assoc]

omit hC in
/-- **The transport square of the range projection of the moving word through the readers of a path.** -/
theorem rpassWord_spec_proj (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (I : List (Fin V.pieces)) (B : List W.T) :
    ocomp laws (W.rpassWord rd₀ I B) (otensor laws (W.projWord B) (readerWord laws rd₀ I)) =
      ocomp laws (otensor laws (readerWord laws rd₀ I) (W.projWord B)) (W.rpassWord rd₀ I B) := by
  have hπ := obimod_projWord hW B
  have hΘ := obimod_readerWord_of laws hrb I
  have e1 : otensor laws (W.projWord B) (readerWord laws rd₀ I) =
      ocomp laws (otensor laws (W.projWord B) (oid laws (I.map V.base)))
        (otensor laws (oid laws (W.wword B)) (readerWord laws rd₀ I)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hΘ.1]
  have e2 : otensor laws (readerWord laws rd₀ I) (W.projWord B) =
      ocomp laws (otensor laws (oid laws (I.map V.base)) (W.projWord B))
        (otensor laws (readerWord laws rd₀ I) (oid laws (W.wword B))) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hπ, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right]
  rw [e1, ocomp_assoc, rpassWord_proj_natural hW hrb I B, ← ocomp_assoc,
    rpassWord_readerWord hW hrb hri hR I B, e2, ← ocomp_assoc, readerWord_rpassWord hW hrb hri I B]

omit hC in
/-- The transport square of the range projection of the moving word, along an equality of the moving words. -/
theorem rpassWord_spec_proj_cast (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (I : List (Fin V.pieces)) {B B' : List W.T}
    (hB : B' = B) :
    ocomp laws (W.rpassWord rd₀ I B')
        (otensor laws (ocast R rfl (congrArg W.wword hB.symm) (W.projWord B)) (readerWord laws rd₀ I)) =
      ocomp laws (otensor laws (readerWord laws rd₀ I) (ocast R rfl (congrArg W.wword hB.symm) (W.projWord B)))
        (W.rpassWord rd₀ I B) := by
  subst hB
  exact rpassWord_spec_proj hW hR hrb hri I _

/-- (OE3) **The split** (Lemma 15.24, the passage coefficients): the action of `y ⊗ g` on `X₁ ⋆ x₂` is
`∑_t (act y N(Π_t X₁)) ⋆ (act g'_t x₂)`, from the cut law of the opened action at `Aw` and `b`. -/
theorem phaseWire_split (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (snake : R.Snake)
    (Aw : List (Fin V.pieces)) (b : Fin V.pieces) (y : (phaseAction V Ch h).St Aw)
    (g : (phaseAction V Ch h).St [b])
    (hy : (phaseAction V Ch h).IsOE Aw y) (hg : (phaseAction V Ch h).IsOE [b] g)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (Aw.map V.base)) (R.Reg × Unit) L.K) (hX₁ : R.RightLinVec laws X₁)
    (x₂ : R.OMap [] ([b].map V.base)) (hx₂ : R.LeftLinear x₂) :
    ocomp laws ((phaseWire V Ch h).actO (Aw ++ [b]) ((phaseAction V Ch h).sTen y g))
        (ocast R rfl List.map_append.symm
          (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (Aw.map V.base)) x₂)) =
      ∑ t, ocast R rfl List.map_append.symm
        (otensor laws (ocomp laws ((phaseWire V Ch h).actO Aw y)
            (leftExtend (R.regAlgebra laws)
              (renew laws (Aw.map V.base) ((phaseWire V Ch h).passCoeff Aw b g t * X₁)) :
              R.OMap [] (Aw.map V.base)))
          (ocomp laws ((phaseWire V Ch h).actO [b] ((phaseAction V Ch h).frameAt b t)) x₂)) := by
  have hRp := phaseWire_rpass (h := h) hW hC hrb snake Aw [b]
  have hπ := obimod_projWord hW ([b].map Ch.ty)
  have hrw := LocalCharts.obimod_rpassWord hW hrb Aw ([b].map Ch.ty)
  have hRb : R.OBimod laws (ocomp laws (W.rpassWord rd₀ Aw ([b].map Ch.ty))
      (otensor laws (W.projWord ([b].map Ch.ty)) (oid laws (Aw.map V.base)))) :=
    obimod_ocomp hrw (obimod_otensor hπ (obimod_oid laws _))
  have hst : R.OLin laws ((phaseAction V Ch h).stIn Aw g) := olin_ocast _ _ (olin_otensor hg.2.1 (olin_oid _))
  have hVl : R.LeftLinear
      (ocomp laws ((phaseWire V Ch h).rpass Aw [b]) ((phaseAction V Ch h).stIn Aw g)) := by
    rw [hRp]
    exact R.leftLinear_compNode laws hRb.1 _
  have hVr : R.OLin laws
      (ocomp laws ((phaseWire V Ch h).rpass Aw [b]) ((phaseAction V Ch h).stIn Aw g)) := by
    rw [hRp]
    exact olin_ocomp hRb.2.2 hst
  have hVπ : ocomp laws (otensor laws (oid laws (Aw.map V.base)) (W.projWord ([b].map Ch.ty)))
      (ocomp laws ((phaseWire V Ch h).rpass Aw [b]) ((phaseAction V Ch h).stIn Aw g)) =
      ocomp laws ((phaseWire V Ch h).rpass Aw [b]) ((phaseAction V Ch h).stIn Aw g) := by
    rw [hRp]
    exact rpass_stIn_range hW hrb Aw ([b].map Ch.ty) g
  -- the cut law at `Aw` and `b`, with the projection of the wires of `b`
  have hyπ : R.OBimod laws (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty ++ []))
      rfl (congrArg W.wword (List.append_nil _).symm) (W.projWord ([b].map Ch.ty))) := obimod_ocast _ _ hπ
  have key := wactW_append hW hC hrb hR hri snake [] Aw [b] ([b].map Ch.ty) [] (z₁ := otensor laws y g)
    ⟨leftLinear_otensor laws _ _, olin_otensor hy.2.1 hg.2.1⟩ hyπ hyπ
    (rpassWord_spec_proj_cast hW hR hrb hri Aw (List.append_nil _))
  have hcut : HEq (W.act Ch (Aw ++ [b]) ((phaseAction V Ch h).sTen y g))
      (ocomp laws (otensor laws (oid laws (Aw.map V.base)) (W.wactW Ch ([b].map Ch.ty) [b] []
          (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty) ++ W.wword []) rfl (by simp [wword])
            (W.projWord ([b].map Ch.ty)))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (ocomp laws (otensor laws (W.act Ch Aw y)
          (oid laws (W.wword ([b].map Ch.ty)))) (ocomp laws ((phaseWire V Ch h).rpass Aw [b])
            ((phaseAction V Ch h).stIn Aw g))) (oid laws ([b].map V.base))))) := by
    have hz : HEq (ocast R rfl (by simp [wword]) (ocomp laws (otensor laws (oid laws (W.wword (Aw.map Ch.ty)))
        (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty ++ [])) rfl
          (congrArg W.wword (List.append_nil _).symm) (W.projWord ([b].map Ch.ty)))) (otensor laws y g)) :
          R.OMap (W.wword []) (W.wword ((Aw ++ [b]).map Ch.ty) ++ W.wword []))
        ((phaseAction V Ch h).sTen y g) := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_ocomp rfl (by simp) (by simp) (heq_otensor rfl rfl rfl (by simp) HEq.rfl (heq_ocast _ _ _))
        HEq.rfl).trans ?_
      exact (heq_of_eq (otensor_proj_ocomp_state hW hy.1 hy.2.1 hg.2.2)).trans (heq_ocast _ _ _).symm
    have hΨ : HEq (W.wactW Ch [] Aw ([b].map Ch.ty) (otensor laws y g))
        (ocomp laws (otensor laws (W.act Ch Aw y) (oid laws (W.wword ([b].map Ch.ty))))
          (ocomp laws ((phaseWire V Ch h).rpass Aw [b]) ((phaseAction V Ch h).stIn Aw g))) := by
      refine (wactW_state_tensor_rpass hW hC hrb hR hri snake Aw ([b].map Ch.ty) hy.2.1 hg.1 hg.2.1 hg.2.2).trans ?_
      rw [hRp]
      unfold PhaseAction.stIn
      exact heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _).symm)
    have hw : ocast R rfl (by simp [wword]) (ocast R (u' := W.wword ([b].map Ch.ty))
        (v' := W.wword ([b].map Ch.ty ++ [])) rfl (congrArg W.wword (List.append_nil _).symm)
          (W.projWord ([b].map Ch.ty))) =
        (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty) ++ W.wword []) rfl (by simp [wword])
          (W.projWord ([b].map Ch.ty))) :=
      eq_of_heq ((heq_ocast _ _ _).trans ((heq_ocast _ _ _).trans (heq_ocast _ _ _).symm))
    refine (heq_wactW_act hW hC (Aw ++ [b]) hz).symm.trans ((heq_of_eq key).trans ((heq_ocast _ _ _).trans ?_))
    rw [hw]
    refine heq_ocomp (by simp [wword]) (by simp [wword]) rfl HEq.rfl ?_
    exact (heq_ocast _ _ _).trans ((heq_otensor (by simp [wword]) rfl rfl rfl hΨ HEq.rfl).trans (heq_ocast _ _ _).symm)
  simp only [phaseWire_actO hW hC]
  unfold PhaseWire.passCoeff
  exact act_split_of_cut hW hC Aw b hy.2.1 hVl hVr hVπ (fun t => (phaseAction V Ch h).frameAt b t)
    (fun _ => rfl) hcut X₁ hX₁ x₂ hx₂

end Laws

/-- **The open-end laws of the opened action at the whole lifts** (Lemma 15.24): at every member of the family of the
atoms below `h`, from the laws of the whole lifts, of the charts and of the readers of the charts, a live reader at an
atom reaching an atom, the left support of the chart of a reaching piece, and the readers of the charts of a word cut
by an atom below `h` being the readers of the word cut by it. -/
theorem phaseWire_openEndLaws (hW : W.Laws) (hsplit : W.Split) (hclose : ClosedBelow W rd₀ h)
    (ρ : ∀ i : AtomsBelow W h, W.AtomReading Ch.ty V.spin V.parity i.1) (hρ : ∀ i, (ρ i).Laws) (hC : Ch.Laws)
    (hR : W.ReaderLaws rd₀) (hrb : ∀ a, R.OBimod laws (rd₀ a))
    (hri : ∀ a, ocomp laws (rd₀ a) (rd₀ a) = rd₀ a) (snake : R.Snake)
    (hlsupp : ∀ (a : Fin V.pieces) (e : W.Atom), W.reach rd₀ a e ≠ none → R.prod e.1 (Ch.leftSupp a) = e.1)
    (hreach : ∀ (a : Fin V.pieces) (e : W.Atom), R.prod e.1 h = e.1 → ocut R e.1 (rd₀ a) ≠ 0 →
      W.reach rd₀ a e ≠ none)
    (hΘ : ∀ (e : W.Atom), R.prod e.1 h = e.1 → ∀ U : List (Fin V.pieces),
      ocut R e.1 (readerWord laws rd₀ U) = ocut R e.1 (readerWord laws V.reader U))
    (i : AtomsBelow W h) :
    (phaseWire V Ch h).OpenEndLaws (atomFamily V Ch h hW hsplit hclose ρ hρ) i where
  leftLinear_actO K x _ := by
    rw [phaseWire_actO hW hC]
    exact leftLinear_act K x
  olin_actO K x hx := phaseWire_olin_actO hW hC K x hx
  actO_mul_left K D z hz := phaseWire_actO_mul_left hW hsplit hclose ρ hρ hC i K D z hz
  actO_mul_right K D z hz := phaseWire_actO_mul_right hW hsplit hclose ρ hρ hC i K D z hz
  split Aw b y g hy hg _ X₁ hX₁ x₂ hx₂ :=
    congrArg (ocut R i.1.1) (phaseWire_split hW hC hR hrb hri snake Aw b y g hy hg X₁ hX₁ x₂ hx₂)
  rpass_receiver ν μ D _ := phaseWire_rpass_receiver hW hsplit hclose ρ hρ hC hR hrb hri snake i ν μ D
  faithful U y hy hye hΘ' hX :=
    phaseWire_faithful hW hsplit hclose ρ hρ hC hrb hri snake hlsupp hreach i U y hy hye
      (fun h0 => hΘ' ((hΘ i.1 i.2 U).symm.trans h0)) hX

end RecordDatum.WholeLifts

end SymPlGH.Evaluation.Odd.Record
