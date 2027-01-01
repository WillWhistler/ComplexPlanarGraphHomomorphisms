module

public import SymPlGH.Evaluation.Odd.Record.OpenEndPass
public import SymPlGH.Evaluation.Odd.Record.PhaseWireFused
public import SymPlGH.Evaluation.Odd.Record.PassValues
public import SymPlGH.Evaluation.Odd.Record.Cut.CutPassExpands
public import SymPlGH.Evaluation.Odd.Record.PassageCap

/-!
# The split of the action of a state beside a moving state

Lemma 15.24 (a moving list of one letter splits the receiver and passes the letter across its children in
sequence, by the restricted passage followed by the child actions; the passage coefficients
`p(g_k ⊗_R v) = ∑_l Π_{lk}(v) ⊗_R g'_l`, the frame `g'_l` the projected unit-coordinate columns; the return to columns
`N(Y)(r) = Y(1) r`).

For a right-linear state `y` of a path `I` and a right-linear moving state `g` of the wires `B`:

* `RecordDatum.ocomp_leftExtend_expand`: a right-linear map `V : T → T H` on a right-linear column `X` is
  `∑_t N(V_t X) ⋆ ε_t`, `V_t` its rows at the coordinate `t` of `H` and `ε_t` the column with value `1 ⊗ e_t`.
* `WholeLifts.heq_wactW_act`: without wires the opened action is the action, on every map.
* `WholeLifts.wactW_state_proj`: the opened action of a state beside the range projection of the wires is the action of
  the state after the passage of the wires, `(act y ⊗ π_B) pass_B`; at the unit word it is the passage through the
  readers (`WholeLifts.wactW_unitWord_proj`).
* `WholeLifts.wactW_state_tensor`: the opened action of `y ⊗ g` with the wires `B` leaving is
  `(act y ⊗ π_B) pass_B (g ⊗ 1)`; `WholeLifts.wactW_state_tensor_rpass`: it is `(act y ⊗ 1) V` for the restricted
  passage `V = rpass_B (π_B ⊗ 1) (g ⊗ 1)`, whose output lies in the range of the wires (`WholeLifts.rpass_stIn_range`).
* `WholeLifts.act_split_of_cut`: **the split**: given the cut of the action of `y ⊗ g` on `I b` into the opened action
  on `I` with the wires of `b` leaving and the action of the wires on `b`, the action of `y ⊗ g` on `X₁ ⋆ x₂` is
  `∑_t (act y N(Π_t X₁)) ⋆ (act g'_t x₂)`, `Π_t` the passage coefficients and `g'_t = π_b ε_t` the frame.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The expansion of a right-linear column through a map into `T H`** in the unit coordinates of `H` (Lemma 15.24,
the passage coefficients): `V X = ∑_t N(V_t X) ⋆ ε_t`, `V_t` the rows of `V` at the coordinate `t` of `H`,
`ε_t` the right-linear column with value `1 ⊗ e_t`. -/
theorem ocomp_leftExtend_expand {T H : List (Fin R.letters)} {V : R.OMap T (T ++ H)} (hVl : R.LeftLinear V)
    (hV : R.OLin laws V) {X : Matrix (R.Reg × WordIdx R.letterDim T) (R.Reg × Unit) L.K}
    (hX : R.RightLinVec laws X) :
    ocomp laws V (leftExtend (R.regAlgebra laws) X : R.OMap [] T) =
      ∑ t : WordIdx R.letterDim H, otensor laws
        (leftExtend (R.regAlgebra laws) (renew laws T ((atUnit (R.regAlgebra laws) V).submatrix
          (fun q => (q.1, (appendEquiv R.letterDim T H).symm (q.2, t))) id * X)) : R.OMap [] T)
        (leftExtend (R.regAlgebra laws) (RightLinVec.extend laws (wordPassage (R.refPassage laws) H)
          (RightLinVec.unitVec t)) : R.OMap [] H) := by
  have hZ : R.RightLinVec laws (atUnit (R.regAlgebra laws) V * X) := RightLin.mul hV hX
  rw [ocomp_leftExtend_state V hVl X, RightLinVec.eq_sum_chainComp_unitVec laws _ hZ, Expr.leftExtend_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [chainComp_eq_atUnit (laws := laws), ← R.eq_leftExtend_atUnit laws (leftLinear_otensor laws _ _)]
  congr 2

namespace WholeLifts

variable {W : R.WholeLifts laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}
  {Ch : W.LocalCharts rd} (hW : W.Laws) (hC : Ch.Laws)
include hW hC

/-! ### The opened action without wires and beside the wires -/

/-- **Without wires the opened action is the action**, on every map. -/
theorem heq_wactW_act (I : List (Fin p))
    {z : R.OMap (W.wword []) (W.wword (I.map Ch.ty) ++ W.wword [])} {y : R.OMap [] (W.wword (I.map Ch.ty))}
    (hzy : HEq z y) : HEq (W.wactW Ch [] I [] z) (W.act Ch I y) := by
  refine (heq_wactW_nilB hW hC [] I [] rfl hzy).trans ?_
  unfold act
  exact (heq_ocast _ _ _).symm

/-- **The opened action of a state beside the range projection of the wires** (Section 15): the action of the
state after the passage of the wires, `(act y ⊗ π_B) pass_B`, for a right-linear state `y`. -/
theorem wactW_state_proj (I : List (Fin p)) (B : List W.T) {y : R.OMap [] (W.wword (I.map Ch.ty))}
    (hy : R.OLin laws y) :
    W.wactW Ch B I B (ocast R (List.nil_append _) rfl (otensor laws y (W.projWord B))) =
      ocomp laws (otensor laws (W.act Ch I y) (W.projWord B)) (W.passPhysWord B (I.map base)) := by
  have hP := obimod_pathChart hW hC I
  have hπ := obimod_projWord hW B
  have hpB := obimod_passPhysWord hW B (I.map base)
  have hnl : R.LeftLinear (ocomp laws (W.pathChart Ch I) y) := R.leftLinear_compNode laws hP.1 y
  have hnr : R.OLin laws (ocomp laws (W.pathChart Ch I) y) := olin_ocomp hP.2.2 hy
  -- the chart on the state beside the projection of the wires
  have e0 : HEq (ocomp laws (otensor laws (W.pathChart Ch I) (oid laws (W.wword B)))
        (ocast R (List.nil_append _) rfl (otensor laws y (W.projWord B))))
      (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.projWord B)) := by
    refine (heq_ocomp (by simp) rfl rfl HEq.rfl (heq_ocast _ _ _)).trans ?_
    rw [otensor_ocomp laws _ _ _ _ hy (obimod_oid laws _).2.1, ocomp_oid_left laws _ hπ.1]
  -- the passage of the wires beside the chart of the state
  have e1 : ocomp laws (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord B (I.map base)))
      (otensor laws (ocomp laws (W.pathChart Ch I) y) (otensor laws (W.projWord B) (oid laws (I.map base)))) =
      ocomp laws (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) (W.projWord B)))
        (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base))) := by
    rw [otensor_ocomp laws _ _ _ _ hnr hpB.2.1, ocomp_oid_left laws _ hnl, passPhysWord_proj hW B (I.map base),
      otensor_ocomp laws _ _ _ _ hnr (obimod_otensor (obimod_oid laws _) hπ).2.1, ocomp_oid_left laws _ hnl]
  -- the cap beside the projection of the wires
  have e2 : HEq (ocomp laws (otensor laws (oid laws (I.map base)) (otensor laws (capWord laws (I.map base))
        (oid laws (W.wword B))))
        (ocast R (u' := R.nflat base I ++ (I.map base ++ W.wword B))
          (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
          (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) (W.projWord B)))))
      (otensor laws (otensor laws (oid laws (I.map base)) (capWord laws (I.map base))) (W.projWord B)) := by
    have k : HEq (ocast R (u' := R.nflat base I ++ (I.map base ++ W.wword B))
          (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
          (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) (W.projWord B))))
        (otensor laws (oid laws (I.map base))
          (otensor laws (oid laws (R.revDual (I.map base) ++ I.map base)) (W.projWord B))) := by
      refine (heq_ocast _ _ _).trans ?_
      refine (heq_otensor (by simp) (by simp) rfl rfl
        (heq_of_eq (otensor_oid_oid laws (I.map base) (R.revDual (I.map base)))).symm HEq.rfl).trans ?_
      refine (heq_otensor_assoc _ _ _).trans ?_
      refine heq_otensor rfl rfl (by simp) (by simp) HEq.rfl ?_
      refine (heq_otensor_assoc _ _ _).symm.trans ?_
      rw [otensor_oid_oid]
    refine (heq_ocomp (by simp [nflat]) rfl rfl HEq.rfl k).trans ?_
    rw [← oid_otensor_ocomp _ _ (obimod_otensor (obimod_capWord laws _) (obimod_oid laws _)),
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
    exact (heq_otensor_assoc _ _ _).symm
  -- the action of the state beside the projection, after the passage of the wires
  have e3 : HEq (ocomp laws (otensor laws (W.act Ch I y) (W.projWord B)) (W.passPhysWord B (I.map base)))
      (ocomp laws (otensor laws (otensor laws (oid laws (I.map base)) (capWord laws (I.map base))) (W.projWord B))
        (ocast R (u' := [] ++ (W.wword B ++ I.map base))
          (v' := (I.map base ++ (R.revDual (I.map base) ++ I.map base)) ++ W.wword B) rfl (by simp [nflat])
          (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base))))) := by
    have hF : R.OLin laws (ocast R rfl (by simp [nflat] : R.nflat base I ++ I.map base =
        I.map base ++ (R.revDual (I.map base) ++ I.map base))
        (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base)))) :=
      olin_ocast _ _ (olin_otensor hnr (olin_oid _))
    have eA : HEq (otensor laws (W.act Ch I y) (W.projWord B))
        (ocomp laws (otensor laws (otensor laws (oid laws (I.map base)) (capWord laws (I.map base))) (W.projWord B))
          (otensor laws (ocast R rfl (by simp [nflat] : R.nflat base I ++ I.map base =
            I.map base ++ (R.revDual (I.map base) ++ I.map base))
            (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base)))) (oid laws (W.wword B)))) := by
      unfold act
      refine (heq_otensor rfl (by simp) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans ?_
      rw [otensor_ocomp laws _ _ _ _ hF hπ.2.1, ocomp_oid_right]
    have eB : HEq (ocomp laws (otensor laws (ocast R rfl (by simp [nflat] : R.nflat base I ++ I.map base =
          I.map base ++ (R.revDual (I.map base) ++ I.map base))
          (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base)))) (oid laws (W.wword B)))
          (W.passPhysWord B (I.map base)))
        (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base))) := by
      have k : HEq (otensor laws (ocast R rfl (by simp [nflat] : R.nflat base I ++ I.map base =
            I.map base ++ (R.revDual (I.map base) ++ I.map base))
            (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base)))) (oid laws (W.wword B)))
          (otensor laws (ocomp laws (W.pathChart Ch I) y) (oid laws (I.map base ++ W.wword B))) := by
        refine (heq_otensor rfl (by simp [nflat]) rfl rfl (heq_ocast _ _ _) HEq.rfl).trans
          ((heq_otensor_assoc _ _ _).trans ?_)
        rw [otensor_oid_oid]
      refine (heq_ocomp rfl (by simp) (by simp [nflat]) k HEq.rfl).trans ?_
      exact heq_state_ocomp _ _ hpB.1
    refine (heq_ocomp rfl (by simp) (by simp) eA HEq.rfl).trans ?_
    rw [← ocomp_assoc]
    exact heq_ocomp (by simp) rfl rfl HEq.rfl (eB.trans (heq_ocast (u' := [] ++ (W.wword B ++ I.map base))
      (v' := (I.map base ++ (R.revDual (I.map base) ++ I.map base)) ++ W.wword B) rfl (by simp [nflat])
      (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base)))).symm)
  apply eq_of_heq
  unfold wactW wcap
  -- the chart of the state, then the passage of the wires
  have h1 : HEq (ocomp laws (ocast R (u' := R.nflat base I ++ (W.wword B ++ I.map base))
        (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
        (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord B (I.map base))))
        (otensor laws (ocomp laws (W.pathChart Ch I) y) (otensor laws (W.projWord B) (oid laws (I.map base)))))
      (ocomp laws (ocast R (u' := R.nflat base I ++ (I.map base ++ W.wword B))
          (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
          (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) (W.projWord B))))
        (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base)))) := by
    refine (heq_ocomp rfl rfl (by simp [nflat]) (heq_ocast (u' := R.nflat base I ++ (W.wword B ++ I.map base))
      (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
      (otensor laws (oid laws (R.nflat base I)) (W.passPhysWord B (I.map base)))) HEq.rfl).trans ?_
    rw [e1]
    exact heq_ocomp rfl rfl (by simp [nflat]) (heq_ocast (u' := R.nflat base I ++ (I.map base ++ W.wword B))
      (v' := I.map base ++ ((R.revDual (I.map base) ++ I.map base) ++ W.wword B)) rfl (by simp [nflat])
      (otensor laws (oid laws (R.nflat base I)) (otensor laws (oid laws (I.map base)) (W.projWord B)))).symm HEq.rfl
  refine (heq_ocomp (by simp) (by simp) (by simp) (heq_ocast _ _ _)
    ((heq_otensor (by simp) rfl rfl rfl e0 HEq.rfl).trans (heq_otensor_assoc _ _ _))).trans ?_
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl h1).trans ?_
  rw [ocomp_assoc]
  refine HEq.trans ?_ e3.symm
  exact heq_ocomp rfl (by simp [nflat]) (by simp) e2 (heq_ocast (u' := [] ++ (W.wword B ++ I.map base))
    (v' := (I.map base ++ (R.revDual (I.map base) ++ I.map base)) ++ W.wword B) rfl (by simp [nflat])
    (otensor laws (ocomp laws (W.pathChart Ch I) y) (W.passPhysWord B (I.map base)))).symm

/-- **The restricted passage at the whole lifts**: the opened action of the unit word beside the range projection of the
wires is the passage of the wires through the readers of the path, on the range of the wires. -/
theorem wactW_unitWord_proj (hrb : ∀ a, R.OBimod laws (rd a)) (snake : R.Snake) (I : List (Fin p)) (B : List W.T) :
    W.wactW Ch B I B (ocast R (List.nil_append _) rfl (otensor laws (W.unitWord (I.map Ch.ty)) (W.projWord B))) =
      ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))) := by
  rw [wactW_state_proj hW hC I B (obimod_unitWord hW _).2.2, act_unitWord hW hC hrb snake I, rpassWord_eq hW hrb,
    ← ocomp_assoc, passPhysWord_proj hW B (I.map base), ocomp_assoc,
    otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
    ocomp_oid_left laws _ (obimod_projWord hW B).1]

/-! ### A state beside a moving state -/

/-- **The opened action of a state beside a moving state** (Section 15): with the wires `B` leaving, `y ⊗ g`
acts as `(act y ⊗ π_B) pass_B (g ⊗ 1)`. -/
theorem wactW_state_tensor (I : List (Fin p)) (B : List W.T) {y : R.OMap [] (W.wword (I.map Ch.ty))}
    {g : R.OMap [] (W.wword B)} (hy : R.OLin laws y) (hgl : R.LeftLinear g) (hg : R.OLin laws g)
    (hgπ : ocomp laws (W.projWord B) g = g) :
    W.wactW Ch [] I B (otensor laws y g) =
      ocomp laws (ocomp laws (otensor laws (W.act Ch I y) (W.projWord B)) (W.passPhysWord B (I.map base)))
        (otensor laws g (oid laws (I.map base))) := by
  have hπ := obimod_projWord hW B
  have e : otensor laws y g = ocomp laws (ocast R (List.nil_append _) rfl (otensor laws y (W.projWord B)))
      (ocast R (u' := W.wword []) rfl rfl g) := by
    apply eq_of_heq
    refine HEq.symm ((heq_ocomp rfl (by simp) rfl (heq_ocast (List.nil_append _) rfl _)
      ((heq_ocast rfl rfl g).trans (heq_of_eq (oid_nil_otensor laws g hgl)).symm)).trans ?_)
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) hπ.2.1, ocomp_oid_right, hgπ]
  have h2 := wactW_comp (Ch := Ch) [] B I B (h := ocast R (u' := W.wword []) (v' := W.wword B) rfl rfl g)
    (olin_ocast rfl rfl hg) (ocast R (List.nil_append _) rfl (otensor laws y (W.projWord B)))
  rw [e, h2, wactW_state_proj hW hC I B hy]
  rfl

/-- **The restricted passage of a moving state** (Section 15): the opened action of `y ⊗ g` with the wires `B`
leaving is `(act y ⊗ 1) V` for `V = rpass_B (π_B ⊗ 1) (g ⊗ 1)`, the action of `y` absorbing the readers of `I`. -/
theorem wactW_state_tensor_rpass (hrb : ∀ a, R.OBimod laws (rd a)) (hR : W.ReaderLaws rd)
    (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (snake : R.Snake) (I : List (Fin p)) (B : List W.T)
    {y : R.OMap [] (W.wword (I.map Ch.ty))} {g : R.OMap [] (W.wword B)} (hy : R.OLin laws y)
    (hgl : R.LeftLinear g) (hg : R.OLin laws g) (hgπ : ocomp laws (W.projWord B) g = g) :
    HEq (W.wactW Ch [] I B (otensor laws y g))
      (ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword B)))
        (ocomp laws (ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))))
          (otensor laws g (oid laws (I.map base))))) := by
  have hπ := obimod_projWord hW B
  have hΘ := obimod_readerWord_of laws hrb I
  have eG : ocomp laws (otensor laws (W.projWord B) (oid laws (I.map base))) (otensor laws g (oid laws (I.map base))) =
      otensor laws g (oid laws (I.map base)) := by
    rw [← tensor_post _ _ hg, hgπ]
  have eA : otensor laws (W.act Ch I y) (W.projWord B) =
      ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword B)))
        (otensor laws (oid laws (I.map base)) (W.projWord B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
  have k1 : ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord B))
      (ocomp laws (W.passPhysWord B (I.map base)) (otensor laws g (oid laws (I.map base)))) =
      ocomp laws (W.passPhysWord B (I.map base)) (otensor laws g (oid laws (I.map base))) := by
    rw [ocomp_assoc, ← passPhysWord_proj hW B (I.map base), ← ocomp_assoc, eG]
  have k2 : ∀ X : R.OMap ([] ++ I.map base) (I.map base ++ W.wword B),
      ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword B)))
        (ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B))) X) =
      ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword B))) X := by
    intro X
    rw [ocomp_assoc, ← tensor_post _ _ hΘ.2.2, act_readerWord_of_olin hW hC hrb hR hri snake I hy]
  refine (heq_of_eq (wactW_state_tensor hW hC I B hy hgl hg hgπ)).trans (heq_of_eq ?_)
  rw [rpassWord_eq hW hrb, eA]
  simp only [← ocomp_assoc]
  rw [eG, k1, k2]

omit hC in
/-- **The output of the restricted passage of a moving state lies in the range of the wires.** -/
theorem rpass_stIn_range (hrb : ∀ a, R.OBimod laws (rd a)) (I : List (Fin p)) (B : List W.T)
    (g : R.OMap [] (W.wword B)) :
    ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord B))
        (ocomp laws (ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))))
          (otensor laws g (oid laws (I.map base)))) =
      ocomp laws (ocomp laws (W.rpassWord rd I B) (otensor laws (W.projWord B) (oid laws (I.map base))))
        (otensor laws g (oid laws (I.map base))) := by
  have hπ := obimod_projWord hW B
  have hΘ := obimod_readerWord_of laws hrb I
  have c1 : ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord B))
      (otensor laws (readerWord laws rd I) (oid laws (W.wword B))) =
      ocomp laws (otensor laws (readerWord laws rd I) (oid laws (W.wword B)))
        (otensor laws (oid laws (I.map base)) (W.projWord B)) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ hΘ hπ, ocomp_oid_left laws _ hΘ.1, ocomp_oid_right,
      otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right,
      ocomp_oid_left laws _ hπ.1]
  have c2 : ocomp laws (otensor laws (W.projWord B) (oid laws (I.map base)))
      (otensor laws (W.projWord B) (oid laws (I.map base))) = otensor laws (W.projWord B) (oid laws (I.map base)) := by
    rw [← tensor_post _ _ hπ.2.2, projWord_idem hW]
  rw [rpassWord_eq hW hrb]
  simp only [← ocomp_assoc]
  rw [ocomp_assoc laws (otensor laws (oid laws (I.map base)) (W.projWord B)), c1, ← ocomp_assoc,
    ocomp_assoc laws (otensor laws (oid laws (I.map base)) (W.projWord B)) (W.passPhysWord B (I.map base)),
    ← passPhysWord_proj hW B (I.map base), ← ocomp_assoc, ocomp_assoc laws (otensor laws (W.projWord B) _), c2]

/-- **The action of the wires of a path after a projected state beside a column**: with the wires `I` entering a path
`I` and leaving none, `π_I` acts on `f ⋆ x` as the action of `f` on `x`. -/
theorem wactW_proj_ocomp (I : List (Fin p)) {f : R.OMap [] (W.wword (I.map Ch.ty))} (hf : R.OLin laws f)
    (hfπ : ocomp laws (W.projWord (I.map Ch.ty)) f = f) (x : R.OMap [] (I.map base))
    (hx : R.LeftLinear x) :
    HEq (ocomp laws (W.wactW Ch (I.map Ch.ty) I [] (ocast R (u' := W.wword (I.map Ch.ty))
          (v' := W.wword (I.map Ch.ty) ++ W.wword []) rfl (by simp [wword]) (W.projWord (I.map Ch.ty))))
        (otensor laws f x))
      (ocomp laws (W.act Ch I f) x) := by
  have e1 : otensor laws f x = ocomp laws (otensor laws f (oid laws (I.map base))) (otensor laws (oid laws []) x) := by
    rw [otensor_ocomp laws _ _ _ _ (olin_oid _) (leftComm_oid laws _), ocomp_oid_right, ocomp_oid_left laws _ hx]
  have h2 := wactW_comp (Ch := Ch) [] (I.map Ch.ty) I [] (h := ocast R (u' := W.wword []) (v' := W.wword (I.map Ch.ty))
    rfl rfl f) (olin_ocast rfl rfl hf) (ocast R (u' := W.wword (I.map Ch.ty))
      (v' := W.wword (I.map Ch.ty) ++ W.wword []) rfl (by simp [wword]) (W.projWord (I.map Ch.ty)))
  rw [e1, ocomp_assoc]
  have k : HEq (ocomp laws (W.wactW Ch (I.map Ch.ty) I [] (ocast R (u' := W.wword (I.map Ch.ty))
        (v' := W.wword (I.map Ch.ty) ++ W.wword []) rfl (by simp [wword]) (W.projWord (I.map Ch.ty))))
        (otensor laws f (oid laws (I.map base)))) (W.act Ch I f) := by
    refine (heq_of_eq h2).symm.trans ?_
    refine heq_wactW_act hW hC I ?_
    refine (heq_ocomp rfl (by simp [wword]) (by simp [wword]) (heq_ocast _ _ _) (heq_ocast _ _ _)).trans ?_
    exact heq_of_eq hfπ
  exact heq_ocomp (by simp) (by simp) (by simp [wword]) k (heq_of_eq (oid_nil_otensor laws x hx))

/-- **The split of the action of a state beside a moving state** (Lemma 15.24, the passage coefficients and the
return to columns): if the action of `z` on `I b` is the opened action of `y` on `I` with the wires of `b`
leaving through the restricted passage `V`, followed by the action of the wires on `b` (the cut law), then on a chain
composite `X₁ ⋆ x₂` with a right-linear first factor `z` acts as `∑_t (act y N(Π_t X₁)) ⋆ (act g'_t x₂)`, `Π_t` the
rows of `V` at the coordinate `t` of the wires and `g'_t = π_b ε_t` the frame. -/
theorem act_split_of_cut (I : List (Fin p)) (b : Fin p) {y : R.OMap [] (W.wword (I.map Ch.ty))} (hy : R.OLin laws y)
    {z : R.OMap [] (W.wword ((I ++ [b]).map Ch.ty))}
    {V : R.OMap (I.map base) (I.map base ++ W.wword ([b].map Ch.ty))} (hVl : R.LeftLinear V) (hV : R.OLin laws V)
    (hVπ : ocomp laws (otensor laws (oid laws (I.map base)) (W.projWord ([b].map Ch.ty))) V = V)
    (f : WordIdx R.letterDim (W.wword ([b].map Ch.ty)) → R.OMap [] (W.wword ([b].map Ch.ty)))
    (hf : ∀ t, f t = ocomp laws (W.projWord ([b].map Ch.ty)) (leftExtend (R.regAlgebra laws)
      (RightLinVec.extend laws (wordPassage (R.refPassage laws) (W.wword ([b].map Ch.ty))) (RightLinVec.unitVec t)) :
        R.OMap [] (W.wword ([b].map Ch.ty))))
    (hcut : HEq (W.act Ch (I ++ [b]) z)
      (ocomp laws (otensor laws (oid laws (I.map base)) (W.wactW Ch ([b].map Ch.ty) [b] []
          (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty) ++ W.wword []) rfl (by simp [wword])
            (W.projWord ([b].map Ch.ty)))))
        (ocast R rfl (List.append_assoc _ _ _) (otensor laws (ocomp laws (otensor laws (W.act Ch I y)
          (oid laws (W.wword ([b].map Ch.ty)))) V) (oid laws ([b].map base))))))
    (X₁ : Matrix (R.Reg × WordIdx R.letterDim (I.map base)) (R.Reg × Unit) L.K) (hX₁ : R.RightLinVec laws X₁)
    (x₂ : R.OMap [] ([b].map base)) (hx₂ : R.LeftLinear x₂) :
    ocomp laws (W.act Ch (I ++ [b]) z) (ocast R rfl List.map_append.symm
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base)) x₂)) =
      ∑ t, ocast R rfl List.map_append.symm (otensor laws (ocomp laws (W.act Ch I y)
          (leftExtend (R.regAlgebra laws) (renew laws (I.map base) ((atUnit (R.regAlgebra laws) V).submatrix
            (fun q => (q.1, (appendEquiv R.letterDim (I.map base) (W.wword ([b].map Ch.ty))).symm (q.2, t))) id *
              X₁)) : R.OMap [] (I.map base)))
        (ocomp laws (W.act Ch [b] (f t)) x₂)) := by
  have hπ := obimod_projWord hW ([b].map Ch.ty)
  have hA := olin_act hW hC I hy
  have hX : R.OLin laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base)) := olin_leftExtend_state hX₁
  have hN : ∀ t, R.LeftLinear (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
      ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
        (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base)) ∧
      R.OLin laws (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
      ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
        (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base)) :=
    fun t => ⟨leftLinear_leftExtend laws _, olin_leftExtend_state (rightLinVec_renew laws _ _)⟩
  have hfr : ∀ t, R.LeftLinear (f t) ∧ R.OLin laws (f t) ∧ ocomp laws (W.projWord ([b].map Ch.ty)) (f t) = f t := by
    intro t
    rw [hf t]
    exact ⟨R.leftLinear_compNode laws hπ.1 _, olin_ocomp hπ.2.2 (olin_leftExtend_state
      (RightLinVec.rightLin_extend laws _ _)), by rw [ocomp_assoc, projWord_idem hW]⟩
  have hwb := obimod_wactW hW hC ([b].map Ch.ty) [b] [] (obimod_ocast (u' := W.wword ([b].map Ch.ty))
    (v' := W.wword ([b].map Ch.ty) ++ W.wword []) rfl (by simp [wword]) hπ)
  -- the restricted passage on the column, in the frame
  have k6 : ocomp laws V (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base)) =
      ∑ t, otensor laws (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
        ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
          (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base)) (f t) := by
    conv_lhs => rw [← hVπ]
    rw [← ocomp_assoc, ocomp_leftExtend_expand hVl hV hX₁, ocomp_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [otensor_ocomp laws _ _ _ _ (hN t).2 hπ.2.1, ocomp_oid_left laws _ (hN t).1, ← hf t]
  -- the opened action of the state on the column
  have k3 : ocomp laws (ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword ([b].map Ch.ty)))) V)
      (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base)) =
      ∑ t, otensor laws (ocomp laws (W.act Ch I y) (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
        ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
          (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base))) (f t) := by
    rw [← ocomp_assoc, k6, ocomp_sum_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [otensor_ocomp laws _ _ _ _ (hN t).2 (leftComm_oid laws _), ocomp_oid_left laws _ (hfr t).1]
  -- the column beside the second column through the opened action
  have k2 : HEq (ocomp laws (ocast R rfl (List.append_assoc _ _ _) (otensor laws (ocomp laws (otensor laws
        (W.act Ch I y) (oid laws (W.wword ([b].map Ch.ty)))) V) (oid laws ([b].map base))))
        (otensor laws (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base)) x₂))
      (otensor laws (ocomp laws (ocomp laws (otensor laws (W.act Ch I y) (oid laws (W.wword ([b].map Ch.ty)))) V)
        (leftExtend (R.regAlgebra laws) X₁ : R.OMap [] (I.map base))) x₂) := by
    refine (heq_ocomp rfl rfl (by simp) (heq_ocast (u' := I.map base ++ [b].map base)
      (v' := I.map base ++ (W.wword ([b].map Ch.ty) ++ [b].map base)) rfl (List.append_assoc _ _ _) _)
      HEq.rfl).trans ?_
    rw [otensor_ocomp laws _ _ _ _ hX (leftComm_oid laws _), ocomp_oid_left laws _ hx₂]
  -- each summand
  have k4 : ∀ t, HEq (ocomp laws (otensor laws (oid laws (I.map base)) (W.wactW Ch ([b].map Ch.ty) [b] []
          (ocast R (u' := W.wword ([b].map Ch.ty)) (v' := W.wword ([b].map Ch.ty) ++ W.wword []) rfl (by simp [wword])
            (W.projWord ([b].map Ch.ty)))))
        (otensor laws (ocomp laws (W.act Ch I y) (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
          ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
            (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base)))
          (otensor laws (f t) x₂)))
      (otensor laws (ocomp laws (W.act Ch I y) (leftExtend (R.regAlgebra laws) (renew laws (I.map base)
          ((atUnit (R.regAlgebra laws) V).submatrix (fun q => (q.1, (appendEquiv R.letterDim (I.map base)
            (W.wword ([b].map Ch.ty))).symm (q.2, t))) id * X₁)) : R.OMap [] (I.map base)))
        (ocomp laws (W.act Ch [b] (f t)) x₂)) := by
    intro t
    rw [otensor_ocomp laws _ _ _ _ (olin_ocomp hA (hN t).2) hwb.2.1,
      ocomp_oid_left laws (ocomp laws (W.act Ch I y) _) (R.leftLinear_compNode laws (leftLinear_act I y) _)]
    exact heq_otensor rfl rfl (by simp) (by simp [wword]) HEq.rfl
      (wactW_proj_ocomp hW hC [b] (hfr t).2.1 (hfr t).2.2 x₂ hx₂)
  apply eq_of_heq
  refine (heq_ocomp rfl (by simp) (by simp [wword]) hcut (heq_ocast (u' := [] ++ [])
    (v' := (I ++ [b]).map base) rfl List.map_append.symm _)).trans ?_
  rw [← ocomp_assoc]
  refine (heq_ocomp rfl rfl rfl HEq.rfl (k2.trans (heq_ocast (u' := [] ++ [])
    (v' := I.map base ++ (W.wword ([b].map Ch.ty) ++ [b].map base)) rfl (List.append_assoc _ _ _) _).symm)).trans ?_
  rw [k3, otensor_sum_left, ocast_sum, ocomp_sum_right]
  refine (heq_sum rfl (by simp [wword]) _ fun t => ?_).trans
    (heq_sum rfl (by simp) _ fun t => (heq_ocast _ _ _).symm)
  refine (heq_ocomp rfl rfl rfl HEq.rfl ((heq_ocast (u' := [] ++ [])
    (v' := I.map base ++ (W.wword ([b].map Ch.ty) ++ [b].map base)) rfl (List.append_assoc _ _ _) _).trans
      (heq_otensor_assoc _ _ _))).trans (k4 t)

end WholeLifts

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
