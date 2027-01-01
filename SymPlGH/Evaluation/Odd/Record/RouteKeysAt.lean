module

public import SymPlGH.Evaluation.Odd.Record.RouteLiftAt
public import SymPlGH.Evaluation.Odd.Record.RouteKeys

/-!
# The keys of the routing contents at the members of a family, split along a tree of intervals

See Section 15.

The keys of an interval of a tree of intervals at the member `i` of a family are read through the opened action on the
lifts of the canonical routings at `i` (`PhaseFamily.liftAt`):

* `PhaseWire.liftKeyAt Wa F i G t W s mi mo`: `rmKey G` of the opened action of the lift, the wires entering at the
  left end and leaving at the right end;
* `PhaseWire.tlLiftKeyAt Wa F i t W s y m`: `tlKey` of the left half of the state `z ∘ y`, for the lift `z` and a state
  `y` of the entering wires.

At a join `node l r` whose left word reaches `j` from `i`, the opened action of the lift is the action of the lift of
`l` at `i` followed by that of the lift of `r` at `j` (`wact_liftAt_node`, from the cut law with both maps cut by their
members, `wact_append_of_cut`), so both keys split into keys of the children at `i` and at `j` through the window of
the wires entering `r` (`liftKeyAt_split`, `tlLiftKeyAt_split`). The action of a bimodule state is the sum over the
diagonal cuts of the `R` line of its key with no leaving wires (`atUnit_act_eq_sum_tlKey`), so the action of a state
carried by a lift splits in the same way (`testKeyAt_split`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The keys with no leaving wires at the diagonal cuts sum to the map**, for wires equal to the empty word. -/
theorem RecordDatum.sum_tlKey_of_nil {u b : List (Fin R.letters)} (hb : b = []) (h' : u = u ++ b) (X : R.OMap u u)
    (w : WordIdx R.letterDim b) :
    ∑ t : R.Reg, tlKey laws u b (atUnit (R.regAlgebra laws) (ocast R rfl h' X)) (t, t, w) =
      atUnit (R.regAlgebra laws) X := by
  subst hb
  obtain ⟨⟩ := w
  rw [sum_tlKey_nil, atUnit_ocast_right]
  have key : ∀ i : WordIdx R.letterDim u, (appendEquiv R.letterDim u []).symm (i, ()) =
      cast (congrArg (WordIdx R.letterDim) h') i := by
    intro i
    apply (appendEquiv R.letterDim u []).injective
    rw [Equiv.apply_symm_apply, appendEquiv_nil_right, ← cast_nil_eq R.letterDim _ (List.append_nil _), cast_cast,
      cast_eq]
  have key2 : ∀ i : WordIdx R.letterDim u,
      appendEquiv R.letterDim u [] (cast (congrArg (WordIdx R.letterDim) h') i) = (i, ()) := by
    intro i
    rw [← key, Equiv.apply_symm_apply]
  ext ⟨r, i⟩ ⟨r', i'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r₀ _ hr => by simp [wireSlice, Ne.symm hr]) (by simp)]
  rw [← (appendEquiv R.letterDim u []).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun i₀ _ hi => by simp [wireSlice, Ne.symm hi]) (by simp)]
  simp [wireSlice, key, key2]

namespace PhaseWire

open VerificationData (cutSelL cutSelR)
open VerShared (splitKey splitKey_rmKey splitKey_tlKey splitKey_sum)

variable {V : VerShared R laws} {A : PhaseAction V}

variable (A) in
/-- The coordinate of the empty word of wires. -/
def wireNil : WordIdx R.letterDim (A.nw []) := cast (congrArg (WordIdx R.letterDim) A.nw_nil.symm) ()

variable (Wa : PhaseWire A) (F : PhaseFamily A)

/-- **The left half of a state factored through the wires `W`**: `T_U → T_U H_W`. -/
def cutLeft (U W : List (Fin V.pieces)) (y : R.OMap (A.nw []) (A.nw (U ++ W))) :
    R.OMap (U.map V.base) (U.map V.base ++ A.nw W) :=
  ocast R (nw_nil_append_map U) rfl (Wa.wact [] U W y)

/-- **The key of a routing content with entering and leaving wires** at an interval of a tree of intervals at the
member `i`: `rmKey G` of the opened action of the lift of the routing at `i`, read at the entering cut `mi` and at the
leaving cut `mo`. -/
def liftKeyAt (i : F.ι) (G : Matrix R.Reg R.Reg L.K) (t : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) (mi : R.Reg × R.Reg × WordIdx R.letterDim (A.nw (V.srcWord t Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  rmKey laws G (A.nw (V.srcWord t Wout s)) (t.word.map V.base) (A.nw Wout)
    (atUnit (R.regAlgebra laws) (Wa.wact (V.srcWord t Wout s) t.word Wout (F.liftAt i t Wout s))) mi mo

/-- **The key of a state carried by a routing content with leaving wires** at the member `i`: `tlKey` of the left
half of `z ∘ y`, for the lift `z` of the routing of the interval at `i` and a state `y` of its entering wires. -/
def tlLiftKeyAt (i : F.ι) (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap (A.nw []) (A.nw (V.srcWord t Wout s))) (m : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout)) :
    Matrix (R.Reg × WordIdx R.letterDim (t.word.map V.base)) (R.Reg × WordIdx R.letterDim (t.word.map V.base)) L.K :=
  tlKey laws (t.word.map V.base) (A.nw Wout)
    (atUnit (R.regAlgebra laws) (Wa.cutLeft t.word Wout (ocomp laws (F.liftAt i t Wout s) y))) m

variable {Wa F}

/-! ## The opened action at a join -/

/-- **The cut law for maps cut by their members** (Section 15): along a word `I₁` reaching `j` from
`i`, for a bimodule map `z₁` cut by `i` and an actual map `g` at `j`, the opened action of `(1 ⊗ τ g) z₁` on `I₁ I₂`
is the action of `z₁` on `I₁` followed by the action of `g` on `I₂`. -/
theorem wact_append_of_cut (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    {I₁ : List (Fin V.pieces)} (htr : F.trm i I₁ = some j) {W₁ W I₂ W₂ : List (Fin V.pieces)}
    (z₁ : R.OMap (A.nw W₁) (A.nw (I₁ ++ W))) (hz₁ : R.OBimod laws z₁) (hcz : ocut R (F.F i).comp z₁ = z₁)
    (g : R.OMap (A.nw W) (A.nw (I₂ ++ W₂))) (hg : g ∈ (F.F j).actual W (I₂ ++ W₂)) :
    Wa.wact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (idTensor A I₁ (F.tau I₁ W (I₂ ++ W₂) g)) z₁)) =
      ocast R (by simp) (by simp) (ocomp laws (otensor laws (oid laws (I₁.map V.base)) (Wa.wact W I₂ W₂ g))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (Wa.wact W₁ I₁ W z₁) (oid laws (I₂.map V.base))))) := by
  have hcut := hC.wact_append i I₁ j htr W₁ W I₂ W₂ z₁ g hz₁ hg
  have hτ := hF.tau_mem i I₁ j htr W (I₂ ++ W₂) g hg
  have hT : R.OBimod laws (idTensor A I₁ (F.tau I₁ W (I₂ ++ W₂) g)) :=
    obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) ((F.F i).actual_bimodule _ hτ))
  have hX : R.OBimod laws (otensor laws (oid laws (I₁.map V.base)) (Wa.wact W I₂ W₂ g)) :=
    obimod_otensor (obimod_oid laws _) (hW.obimod_wact W I₂ W₂ g ((F.F j).actual_bimodule _ hg))
  have eL : ocut R (F.F i).comp (Wa.wact W₁ (I₁ ++ I₂) W₂ (ocast R rfl
        (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm) (ocomp laws (idTensor A I₁ (F.tau I₁ W (I₂ ++ W₂) g)) z₁))) =
      Wa.wact W₁ (I₁ ++ I₂) W₂ (ocast R rfl (congrArg A.nw (List.append_assoc I₁ I₂ W₂).symm)
        (ocomp laws (idTensor A I₁ (F.tau I₁ W (I₂ ++ W₂) g)) z₁)) := by
    rw [← hW.wact_ocut _ _ _ (F.F i).comp_central, ocut_ocast,
      ← ocomp_ocut_right laws (F.F i).comp_central _ _ hT.1 hT.2.1, hcz]
  rw [← eL, hcut, ocut_ocast, ← ocomp_ocut_right laws (F.F i).comp_central _ _ hX.1 hX.2.1, ocut_ocast,
    ← otensor_ocut_left laws (F.F i).comp_central, ← hW.wact_ocut W₁ I₁ W (F.F i).comp_central z₁, hcz]

/-- The lift at a join, its transport written along the member reached after the left word. -/
theorem liftAt_node_eq {i j : F.ι} (l r : ITree V.pieces) (htr : F.trm i l.word = some j)
    (Wout : List (Fin V.pieces)) (s : ℕ → Bool) :
    F.liftAt i (.node l r) Wout s = ocast R rfl (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (idTensor A l.word (F.tau l.word (V.srcWord r Wout (cutSelR l.word.length s)) (r.word ++ Wout)
          (F.liftAt j r Wout (cutSelR l.word.length s))))
        (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s))) := by
  show ocast R rfl _ (ocomp laws (idTensor A l.word (F.tauAt i l.word _ _
    (F.liftAt ((F.trm i l.word).getD i) r Wout _))) _) = _
  rw [PhaseFamily.tauAt_of_some htr, htr, Option.getD_some]
  rfl

/-- **The opened action of the lift at a join** (Section 15): along the left word `l` reaching `j` from
`i`, the action of the lift of `node l r` at `i` is the action of the lift of `l` at `i`, the wires entering `r`
leaving it, followed by the action of the lift of `r` at `j`. -/
theorem wact_liftAt_node (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (Wout : List (Fin V.pieces)) (s : ℕ → Bool) :
    HEq (Wa.wact (V.srcWord (.node l r) Wout s) (ITree.node l r).word Wout (F.liftAt i (.node l r) Wout s))
      (ocomp laws (otensor laws (oid laws (l.word.map V.base))
          (Wa.wact (V.srcWord r Wout (cutSelR l.word.length s)) r.word Wout
            (F.liftAt j r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (Wa.wact (V.srcWord l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) l.word
            (V.srcWord r Wout (cutSelR l.word.length s))
            (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))
          (oid laws (r.word.map V.base))))) := by
  have hl := PhaseFamily.liftAt_mem hA hF i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
  have e1 := congrArg (Wa.wact (V.srcWord (.node l r) Wout s) (ITree.node l r).word Wout)
    (liftAt_node_eq l r htr Wout s)
  have e2 := wact_append_of_cut hF hW hC htr _ ((F.F i).actual_bimodule _ hl) ((F.F i).actual_cut _ _ _ hl) _
    (PhaseFamily.liftAt_mem hA hF j r Wout (cutSelR l.word.length s))
  exact (heq_of_eq (e1.trans e2)).trans (heq_ocast _ _ _)

/-- **The opened action of a state carried by the lift at a join** (Section 15): for a bimodule state `y` of the
entering wires, the left half of `z ∘ y` is the left half of `z_l ∘ y` followed by the action of the lift of `r` at
the member reached after `l`. -/
theorem cutLeft_liftAt_node (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) Wout s))) (hy : R.OBimod laws y) :
    HEq (Wa.cutLeft (ITree.node l r).word Wout (ocomp laws (F.liftAt i (.node l r) Wout s) y))
      (ocomp laws (otensor laws (oid laws (l.word.map V.base))
          (Wa.wact (V.srcWord r Wout (cutSelR l.word.length s)) r.word Wout
            (F.liftAt j r Wout (cutSelR l.word.length s))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws
          (Wa.cutLeft l.word (V.srcWord r Wout (cutSelR l.word.length s))
            (ocomp laws (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y))
          (oid laws (r.word.map V.base))))) := by
  have hl := PhaseFamily.liftAt_mem hA hF i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
  have hz₁ : R.OBimod laws (ocomp laws (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s))
      (cutSelL l.word.length s)) y) := obimod_ocomp ((F.F i).actual_bimodule _ hl) hy
  have hcz : ocut R (F.F i).comp (ocomp laws (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s))
      (cutSelL l.word.length s)) y) = ocomp laws (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s))
      (cutSelL l.word.length s)) y :=
    (ocut_ocomp laws (F.F i).comp _ y).trans (congrArg (fun g => ocomp laws g y) ((F.F i).actual_cut _ _ _ hl))
  have hy1 : ocomp laws (F.liftAt i (.node l r) Wout s) y = ocast R rfl
      (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (idTensor A l.word (F.tau l.word (V.srcWord r Wout (cutSelR l.word.length s)) (r.word ++ Wout)
          (F.liftAt j r Wout (cutSelR l.word.length s))))
        (ocomp laws (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)) y)) :=
    (congrArg (fun z => ocomp laws z y) (liftAt_node_eq l r htr Wout s)).trans
      ((ocast_ocomp laws rfl rfl _ _ y).symm.trans (congrArg (ocast R rfl _) (ocomp_assoc laws _ _ y).symm))
  have e1 := congrArg (Wa.wact [] (ITree.node l r).word Wout) hy1
  have e2 := wact_append_of_cut hF hW hC htr _ hz₁ hcz _
    (PhaseFamily.liftAt_mem hA hF j r Wout (cutSelR l.word.length s))
  refine (heq_ocast _ _ _).trans ((heq_of_eq (e1.trans e2)).trans ((heq_ocast _ _ _).trans ?_))
  refine heq_ocomp (by rw [nw_nil_append_map]) rfl rfl HEq.rfl ?_
  refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
  exact heq_otensor (nw_nil_append_map l.word) rfl rfl rfl (heq_ocast _ _ _).symm HEq.rfl

/-! ## The splits of the keys at a join -/

/-- **The key of a routing content splits at a join** (Section 15): along the left word `l` reaching
`j` from `i`, on chain composites the key of `node l r` at `i` acts through the window `R × R × idx(W')` of the wires
`W'` entering `r` as `∑_n (liftKeyAt i G l mi n) ⋆ (liftKeyAt j 1 r n mo)`. -/
theorem liftKeyAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (G : Matrix R.Reg R.Reg L.K) (l r : ITree V.pieces) (htr : F.trm i l.word = some j)
    (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (mi : R.Reg × R.Reg × WordIdx R.letterDim (A.nw (V.srcWord (.node l r) Wout s)))
    (mo : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (Wa.liftKeyAt F i G (.node l r) Wout s mi mo) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (Wa.liftKeyAt F i G l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) mi n * X₁)
        (Wa.liftKeyAt F j 1 r Wout (cutSelR l.word.length s) n mo * X₂) :=
  (congrArg (· * R.chainComp X₁ X₂) (splitKey_rmKey G l.word r.word _ _
    (wact_liftAt_node hA hF hW hC l r htr Wout s) mi mo)).trans (rmKey_split G _ _ mi mo X₁ X₂)

/-- **The key of a carried state splits at a join** (Section 15): along the left word `l` reaching `j`
from `i`, for a bimodule state `y` of the entering wires, on chain composites through the window of the wires `W'`
entering `r`, `∑_n (tlLiftKeyAt i l y n) ⋆ (liftKeyAt j 1 r n m)`. -/
theorem tlLiftKeyAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (Wout : List (Fin V.pieces)) (s : ℕ → Bool)
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) Wout s))) (hy : R.OBimod laws y)
    (m : R.Reg × R.Reg × WordIdx R.letterDim (A.nw Wout))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (Wa.tlLiftKeyAt F i (.node l r) Wout s y m) * R.chainComp X₁ X₂ =
      ∑ n, R.chainComp
        (Wa.tlLiftKeyAt F i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (Wa.liftKeyAt F j 1 r Wout (cutSelR l.word.length s) n m * X₂) :=
  (congrArg (· * R.chainComp X₁ X₂) (splitKey_tlKey l.word r.word _ _
    (cutLeft_liftAt_node hA hF hW hC l r htr Wout s y hy) m)).trans (tlKey_split _ _ m X₁ X₂)

/-! ## The action of a state as keys with no leaving wires -/

/-- **The action of a bimodule state is the sum of its keys with no leaving wires at the diagonal cuts of the `R`
line.** -/
theorem atUnit_act_eq_sum_tlKey (hW : Wa.Laws) (U : List (Fin V.pieces)) (Y : R.OMap (A.nw []) (A.nw U))
    (hY : R.OBimod laws Y) :
    atUnit (R.regAlgebra laws) (A.act U Y) = ∑ t : R.Reg, tlKey laws (U.map V.base) (A.nw [])
      (atUnit (R.regAlgebra laws) (Wa.cutLeft U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y)))
        (t, t, wireNil A) := by
  have e : Wa.cutLeft U [] (ocast R rfl (congrArg A.nw (List.append_nil U).symm) Y) =
      ocast R rfl (map_append_nw_nil U) (A.act U Y) := by
    rw [cutLeft, hW.wact_act U Y hY, ocast_ocast]
  rw [e]
  exact (RecordDatum.sum_tlKey_of_nil A.nw_nil (map_append_nw_nil U) (A.act U Y) (wireNil A)).symm

/-- **The action of a state carried by the lift of a routing content with no leaving wires splits at a join**
(Section 15): along the left word `l` reaching `j` from `i`, for a bimodule state `y` of the
selected letters, the action of `z ∘ y` on chain composites is `∑_t ∑_n (tlLiftKeyAt i l y n) ⋆
(liftKeyAt j 1 r [] n (t, t))`. -/
theorem testKeyAt_split (hA : A.Laws) (hF : F.Laws) (hW : Wa.Laws) (hC : Wa.CutLaws F) {i j : F.ι}
    (l r : ITree V.pieces) (htr : F.trm i l.word = some j) (s : ℕ → Bool)
    (y : R.OMap (A.nw []) (A.nw (V.srcWord (.node l r) [] s))) (hy : R.OBimod laws y)
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (l.word.map V.base)) (R.Reg × Unit) L.K)
    (X₂ : Matrix (R.Reg × WordIdx R.letterDim (r.word.map V.base)) (R.Reg × Unit) L.K) :
    splitKey l.word r.word (atUnit (R.regAlgebra laws) (A.act (ITree.node l r).word
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
          (ocomp laws (F.liftAt i (.node l r) [] s) y)))) * R.chainComp X₁ X₂ =
      ∑ t : R.Reg, ∑ n, R.chainComp
        (Wa.tlLiftKeyAt F i l (V.srcWord r [] (cutSelR l.word.length s)) (cutSelL l.word.length s) y n * X₁)
        (Wa.liftKeyAt F j 1 r [] (cutSelR l.word.length s) n (t, t, wireNil A) * X₂) := by
  have hZ : R.OBimod laws (ocomp laws (F.liftAt i (.node l r) [] s) y) :=
    obimod_ocomp (PhaseFamily.obimod_liftAt hA hF i _ _ s) hy
  have e := atUnit_act_eq_sum_tlKey hW (ITree.node l r).word (ocast R rfl
    (congrArg A.nw (List.append_nil (ITree.node l r).word)) (ocomp laws (F.liftAt i (.node l r) [] s) y))
    (obimod_ocast _ _ hZ)
  have e' : ∀ t : R.Reg, tlKey laws ((ITree.node l r).word.map V.base) (A.nw [])
      (atUnit (R.regAlgebra laws) (Wa.cutLeft (ITree.node l r).word []
        (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word).symm)
          (ocast R rfl (congrArg A.nw (List.append_nil (ITree.node l r).word))
            (ocomp laws (F.liftAt i (.node l r) [] s) y))))) (t, t, wireNil A) =
      Wa.tlLiftKeyAt F i (.node l r) [] s y (t, t, wireNil A) := fun t => by
    rw [ocast_ocast, ocast_self]
    rfl
  refine (congrArg (fun K => splitKey l.word r.word K * R.chainComp X₁ X₂)
    (e.trans (Finset.sum_congr rfl fun t _ => e' t))).trans ?_
  refine (congrArg (· * R.chainComp X₁ X₂) (splitKey_sum l.word r.word Finset.univ
    fun t : R.Reg => Wa.tlLiftKeyAt F i (.node l r) [] s y (t, t, wireNil A))).trans ?_
  refine (Matrix.sum_mul Finset.univ (fun t : R.Reg => splitKey l.word r.word
    (Wa.tlLiftKeyAt F i (.node l r) [] s y (t, t, wireNil A))) (R.chainComp X₁ X₂)).trans ?_
  exact Finset.sum_congr rfl fun t _ => tlLiftKeyAt_split hA hF hW hC l r htr [] s y hy (t, t, wireNil A) X₁ X₂

end PhaseWire

end SymPlGH.Evaluation.Odd.Record
