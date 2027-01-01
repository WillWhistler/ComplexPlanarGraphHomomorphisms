module

public import SymPlGH.Evaluation.Odd.Record.Whole.WholeExteriorPasses
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeChartLaws
public import SymPlGH.Evaluation.Odd.Record.ReaderCorner
public import SymPlGH.Evaluation.Odd.Record.Whole.WholeLiftTrace

@[expose] public section

attribute [local simp] Function.swap

/-!
# The local charts of the pieces from the two exterior actions, and their cuts

Lemma 15.17 (the selected pieces and the product chart of the two exterior actions),
Lemma 15.16 (central cuts: a cut passes a range when the two actions agree on it; at a member of the
reading this holds on the initial neutral ranges), Lemma 15.17 (the powers rule, the positive traces and the dimension
count; the scalar field: its primitive idempotents are self-adjoint and separate the components of the linear
verification category from the coarser available supports), Lemma 15.17 (the readers of the
pieces).

For realized vacua with their laws and two exterior actions with their laws, the chart `P_a = (λ_a ⊗ 1)(1 ⊗ cup)` of
the action of the whole letter of each piece (`ExteriorActions.charts`) satisfies the laws of the local charts
(`ExteriorActions.charts_laws`): from the powers rule for its Gram, the reader Grams `b p_a` and `b q_a` with `p_a`,
`q_a` central idempotents and `p_a` below the incidence of the type, the right closures `b` of the block cuts on their
supports, and the idempotent self-adjoint bimodule readers. For bimodule actions whose left action absorbs the cut of
its block, the action is the scaled unscaled action `ℓ (1 ⊗ r̄)` on the range of the whole type
(`ExteriorActions.act_eq_proj`).

A central self-adjoint idempotent `c` cuts the readers to `a ↦ c Θ_a`, the two actions and the charts
(`ExteriorActions.cut`). The cut readers pass the vacua when the readers do and `c` passes the projection of every
vacuum (`RecordVacua.readers_cutReaders`). When the right action lands in the reader before the cut and the left
action of the cut actions absorbs the cut reader, the action of the cut actions is the cut of the action
(`ExteriorActions.cut_act`), and so is the chart (`ExteriorActions.cut_chart`). The charts of the cut actions satisfy
the laws of the local charts at the cut readers (`ExteriorActions.cut_charts_laws`) when `c` lies below the incidences
of the types and above the left supports of the cut readers.
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory
open PlanarCounting.Statement (ExactFieldPresentation)

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}


/-- **A cut on the right of a map it passes moves to the left**: `f ⊗ c g = c (f ⊗ g)` when `c f = f c`. -/
theorem otensor_ocut_of_eq_rcut {u v u' v' : List (Fin R.letters)} {c : R.Reg → L.K} (hc : R.IsCentral c)
    {f : R.OMap u v} (hf : ocut R c f = rcut laws c f) (g : R.OMap u' v') (hg : R.LeftLinear g) :
    otensor laws f (ocut R c g) = ocut R c (otensor laws f g) := by
  rw [← otensor_rcut_left laws hc f g hg, ← hf, otensor_ocut_left laws hc]

namespace RecordVacua

variable {X : RecordVacua laws} {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

section Passes

variable (hX : X.RecordLaws) (v : X.V) (b : Fin R.letters)
include hX

/-- The passage of a vacuum through a letter absorbs the projection of the vacuum on its source. -/
theorem pass_e_left : ocomp laws (X.pass v b) (otensor laws (X.e v) (oid laws [b])) = X.pass v b := by
  have he := obimod_otensor (X.obimod_e v) (obimod_oid laws [b])
  refine wordRd_injective laws (obimod_ocomp (X.obimod_pass v b) he) (X.obimod_pass v b) ?_
  rw [wordRd_ocomp laws he (X.obimod_pass v b), wordRd_otensor laws (X.obimod_e v) (obimod_oid laws _), wordRd_oid,
    MonoidalCategory.tensorHom_id]
  change (X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b = X.rP v b
  calc (X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b
      = (X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ ((X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b ≫
          ((⟨[b]⟩ : WordCat laws) ◁ X.rE v)) := by rw [hX.pass_supp]
    _ = ((X.rE v ≫ X.rE v) ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b ≫ ((⟨[b]⟩ : WordCat laws) ◁ X.rE v) := by
        rw [MonoidalCategory.comp_whiskerRight, Category.assoc]
    _ = X.rP v b := by rw [hX.e_idem, hX.pass_supp]

/-- The passage of a vacuum through a letter lands in the projection of the vacuum. -/
theorem pass_e_right : ocomp laws (otensor laws (oid laws [b]) (X.e v)) (X.pass v b) = X.pass v b := by
  have he := obimod_otensor (obimod_oid laws [b]) (X.obimod_e v)
  refine wordRd_injective laws (obimod_ocomp he (X.obimod_pass v b)) (X.obimod_pass v b) ?_
  rw [wordRd_ocomp laws (X.obimod_pass v b) he, wordRd_otensor laws (obimod_oid laws _) (X.obimod_e v), wordRd_oid,
    MonoidalCategory.id_tensorHom]
  change X.rP v b ≫ ((⟨[b]⟩ : WordCat laws) ◁ X.rE v) = X.rP v b
  calc X.rP v b ≫ ((⟨[b]⟩ : WordCat laws) ◁ X.rE v)
      = ((X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b ≫ ((⟨[b]⟩ : WordCat laws) ◁ X.rE v)) ≫
          ((⟨[b]⟩ : WordCat laws) ◁ X.rE v) := by rw [hX.pass_supp]
    _ = (X.rE v ▷ (⟨[b]⟩ : WordCat laws)) ≫ X.rP v b ≫ ((⟨[b]⟩ : WordCat laws) ◁ (X.rE v ≫ X.rE v)) := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = X.rP v b := by rw [hX.e_idem, hX.pass_supp]

/-- The passage of a vacuum, after a map beside the projection of the vacuum, is the passage after the map. -/
theorem pass_otensor_e {u : List (Fin R.letters)} (g : R.OMap u [b]) (hg : R.OBimod laws g) :
    ocomp laws (X.pass v b) (otensor laws (X.e v) g) =
      ocomp laws (X.pass v b) (otensor laws (oid laws (X.host v)) g) := by
  have e1 : otensor laws (X.e v) g =
      ocomp laws (otensor laws (X.e v) (oid laws [b])) (otensor laws (oid laws (X.host v)) g) := by
    rw [otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) (obimod_oid laws _), ocomp_oid_right laws,
      ocomp_oid_left laws g hg.1]
  rw [e1, ocomp_assoc, pass_e_left hX]

/-- The passage of a vacuum, before a map beside the vacuum, is the passage before the map compressed by the
projection of the vacuum. -/
theorem otensor_pass_e {u w : List (Fin R.letters)} (m : R.OMap [b] u) (Y : R.OMap (X.host v) w)
    (hY : R.OBimod laws Y) :
    ocomp laws (otensor laws m Y) (X.pass v b) = ocomp laws (otensor laws m (ocomp laws Y (X.e v))) (X.pass v b) := by
  conv_lhs => rw [← pass_e_right hX v b]
  rw [ocomp_assoc, otensor_ocomp_obimod laws _ _ _ _ (obimod_oid laws _) hY, ocomp_oid_right laws]

end Passes

/-- **The cut readers pass the vacua** (Section 15) when the readers do and the cut passes the projection of every
vacuum. -/
theorem readers_cutReaders (hX : X.RecordLaws) {c : R.Reg → L.K} (hc : R.IsCentral c)
    (hcV : ∀ v, ocut R c (X.e v) = rcut laws c (X.e v)) (hrd : X.Readers rd) (hrdb : ∀ a, R.OBimod laws (rd a)) :
    X.Readers (fun a => ocut R c (rd a)) where
  reader v a := by
    have hP := X.obimod_pass v (base a)
    change ocomp laws (X.pass v (base a)) (otensor laws (oid laws (X.host v)) (ocut R c (rd a))) =
      ocomp laws (otensor laws (ocut R c (rd a)) (oid laws (X.host v))) (X.pass v (base a))
    rw [← pass_otensor_e hX v _ _ (obimod_ocut hc (hrdb a)), otensor_ocut_of_eq_rcut hc (hcV v) _ (hrdb a).1,
      ocomp_ocut_right laws hc _ _ hP.1 hP.2.1, pass_otensor_e hX v _ _ (hrdb a), hrd.reader v a,
      otensor_ocut_left laws hc, ← ocut_ocomp]
  mate v a := by
    have hm := obimod_mateLetter (hrdb a)
    have hP := X.obimod_pass v (R.dual (base a))
    have hH := obimod_oid laws (X.host v)
    change ocomp laws (X.pass v (R.dual (base a)))
        (otensor laws (oid laws (X.host v)) (mateLetter laws (base a) (ocut R c (rd a)))) =
      ocomp laws (otensor laws (mateLetter laws (base a) (ocut R c (rd a))) (oid laws (X.host v)))
        (X.pass v (R.dual (base a)))
    have hcut : ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (ocut R c (oid laws (X.host v))))
          (X.pass v (R.dual (base a))) =
        ocomp laws (otensor laws (mateLetter laws (base a) (rd a)) (rcut laws c (oid laws (X.host v))))
          (X.pass v (R.dual (base a))) := by
      rw [otensor_pass_e hX v _ _ _ (obimod_ocut hc hH), otensor_pass_e hX v _ _ _ (obimod_rcut hc hH),
        ← ocut_ocomp, ocomp_oid_left laws _ (X.obimod_e v).1, ← rcut_ocomp hc _ _ (X.obimod_e v),
        ocomp_oid_left laws _ (X.obimod_e v).1, hcV v]
    rw [mateLetter_ocut hc (hrdb a), otensor_rcut_right,
      ocomp_rcut hc _ _ hP.1 (obimod_otensor hH hm), hrd.mate v a, rcut_ocomp hc _ _ hP,
      otensor_rcut_left laws hc _ _ hH.1, ← otensor_rcut_right, hcut]

namespace ExteriorActions

variable (E : X.ExteriorActions rd) in
/-- **The local charts of the pieces from the two exterior actions**: `P_a = (λ_a ⊗ 1)(1 ⊗ cup)`. -/
def charts : X.wholeLifts.LocalCharts rd := E.toLocalActions.charts

variable {E : X.ExteriorActions rd}

/-- The charts of exterior data have their types. -/
theorem charts_ty : E.charts.ty = E.ty := rfl

/-- **The laws of the local charts from the two exterior actions** (Section 15): the powers rule for the
Gram of each chart, the reader Grams `b p_a` and `b q_a` with `p_a` and `q_a` central idempotents and `p_a` below the
incidence of the type, the right closures `b` of the block cuts on their supports, and idempotent self-adjoint
bimodule readers. -/
theorem charts_laws (hX : X.RecordLaws) (hcc : X.CupCap) (hrd : X.Readers rd) (hrdb : ∀ a, R.OBimod laws (rd a))
    (hE : E.Laws) (hs : R.Snake) (hb : R.StandardBends) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (hpow : ∀ a, ∃ n m, n < m ∧ ∃ k : L.K, k ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (E.charts.chart a)) (E.charts.chart a)) ^ m =
        k • atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (E.charts.chart a)) (E.charts.chart a)) ^ n)
    {pa qa : Fin p → R.Reg → L.K} (hpc : ∀ a, R.IsCentral (pa a)) (hpp : ∀ a, R.prod (pa a) (pa a) = pa a)
    (hqq : ∀ a, R.prod (qa a) (qa a) = qa a) (hle : ∀ a, R.prod (pa a) (X.wholeLifts.inc (E.ty a)) = pa a)
    (hp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws rd a)) = (X.b (E.ty a).1 : L.K) • pa a)
    (hq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (oadj laws (pieceCap laws rd a))) =
      (X.b (E.ty a).1 : L.K) • qa a) :
    E.charts.Laws := by
  have : CharZero L.K := algebraRat.charZero L.K
  have hW := wholeLifts_laws_of hX hcc
  have hΛ := toLocalActions_laws hX hcc hrd hrdb hE
  have hβ : ∀ a, ((X.b (E.ty a).1 : ℕ) : L.K) ≠ 0 := fun a => Nat.cast_ne_zero.mpr (hX.b_pos _).ne'
  exact WholeLifts.LocalActions.charts_laws hW hrdb hΛ hs hb hri hra hpow
    (fun a => E.charts.trace_leftSupp_proj hs hb hrdb hri hra a (hβ a) rfl (hqq a) (hp a) (hq a)
      (X.trace_ocut_proj_of_le hs hb hQ (E.ty a) (hpc a) (hle a)))
    (fun a => E.charts.leftSupp_idem_of (hβ a) rfl (hp a) (hpp a))
    (fun a => E.charts.rightSupp_idem_of (hβ a) rfl (hq a) (hqq a))

/-! ### The action on the range of the whole type -/

variable (E) in
/-- The unscaled action of the whole letter, `ℓ (1 ⊗ r̄)`, as an opened map. -/
def lam (a : Fin p) : R.OMap ((X.host (E.ty a).1 ++ X.host (E.ty a).1) ++ [base a]) [base a] :=
  ocomp laws (E.lact a) (ocast R (List.append_assoc _ _ _).symm rfl
    (otensor laws (oid laws (X.host (E.ty a).1)) (E.tact a)))

section Lam

variable (hl : ∀ a, R.OBimod laws (E.lact a)) (hr : ∀ a, R.OBimod laws (E.ract a)) (a : Fin p)
include hl hr

/-- The chart map of every piece is a bimodule map. -/
theorem obimod_lam : R.OBimod laws (E.lam a) :=
  obimod_ocomp (hl a) (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _)
    (obimod_ocomp (hr a) (X.obimod_bpassR _ _ _))))

/-- The action is a bimodule map when the two actions are. -/
theorem obimod_act_of_actions : R.OBimod laws (E.act a) :=
  obimod_ocut (X.z_central _ _) (obimod_smul _ (obimod_lam hl hr a))

/-- The chart is a bimodule map when the two actions are. -/
theorem obimod_chart_of_actions : R.OBimod laws (E.charts.chart a) :=
  obimod_ocomp (obimod_otensor (obimod_act_of_actions hl hr a) (obimod_oid laws _))
    (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) (obimod_ocup laws _)))

/-- The unscaled action read on the opened words. -/
theorem wordRd_lam : wordRd laws (E.lam a) = E.rAct a := by
  have ht : R.OBimod laws (E.tact a) := obimod_ocomp (hr a) (X.obimod_bpassR _ _ _)
  rw [lam, wordRd_ocomp laws (obimod_ocast _ _ (obimod_otensor (obimod_oid laws _) ht)) (hl a), wordRd_ocast,
    wordRd_otensor laws (obimod_oid laws _) ht, wordRd_oid, eqToHom_word_assoc, eqToHom_refl, Category.comp_id,
    MonoidalCategory.id_tensorHom, Category.assoc]

variable (hX : X.RecordLaws)
  (hlQ : ∀ a, ocomp laws (E.lact a) (otensor laws (X.Q (E.ty a).1 (E.ty a).2.1) (oid laws [base a])) = E.lact a)
include hX hlQ

end Lam

/-! ### The cut actions -/

variable (E) in
/-- **The two exterior actions cut by `c`**: `c ℓ` and `c r`, on the cut readers. -/
abbrev cut (c : R.Reg → L.K) : X.ExteriorActions (fun a => ocut R c (rd a)) :=
  ⟨E.ty, fun a => ocut R c (E.lact a), fun a => ocut R c (E.ract a)⟩

section Cut

variable {c : R.Reg → L.K}

/-- Cutting exterior data keeps their types. -/
theorem cut_ty : (E.cut c).ty = E.ty := rfl

variable (hc : R.IsCentral c) (hcc : R.prod c c = c) (hrdb : ∀ a, R.OBimod laws (rd a))
  (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a) (hl : ∀ a, R.OBimod laws (E.lact a))
  (hr : ∀ a, R.OBimod laws (E.ract a)) (hrr : ∀ a, ocomp laws (rd a) (E.ract a) = E.ract a)
  (hE : (E.cut c).Laws) (a : Fin p)
include hc hcc hrdb hri hl hr hrr hE

/-- **The unscaled action of the cut actions is the cut of the unscaled action**: the cut of the right action is
absorbed by the left action of the cut actions through the cut reader. -/
theorem cut_lam : (E.cut c).lam a = ocut R c (E.lam a) := by
  have hlc : ∀ a, R.OBimod laws ((E.cut c).lact a) := fun a => obimod_ocut hc (hl a)
  have hrc : ∀ a, R.OBimod laws ((E.cut c).ract a) := fun a => obimod_ocut hc (hr a)
  have h0 : R.OBimod laws (ocut R c (rd a)) := obimod_ocut hc (hrdb a)
  have hr0 : wordRd laws (ocut R c (rd a)) ≫ wordRd laws (ocut R c (rd a)) = wordRd laws (ocut R c (rd a)) := by
    rw [← wordRd_ocomp laws h0 h0, ← ocut_ocomp, ocomp_ocut_right laws hc _ _ (hrdb a).1 (hrdb a).2.1, hri a,
      ocut_ocut laws c c, hcc]
  have hRc : wordRd laws (ocut R c (E.ract a)) = wordRd laws (E.ract a) ≫ wordRd laws (ocut R c (rd a)) := by
    conv_lhs => rw [← hrr a]
    rw [ocut_ocomp, wordRd_ocomp laws (hr a) h0]
  have hT : wordRd laws ((E.cut c).tact a) = wordRd laws (E.tact a) ≫ wordRd laws (ocut R c (rd a)) := by
    change wordRd laws (ocomp laws (ocut R c (E.ract a)) (X.bpassR (E.ty a).1 (E.ty a).2.2.1 (base a))) = _
    rw [wordRd_ocomp laws (X.obimod_bpassR _ _ _) (obimod_ocut hc (hr a)), hRc, tact,
      wordRd_ocomp laws (X.obimod_bpassR _ _ _) (hr a), Category.assoc]
  have hRL : (X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ wordRd laws (ocut R c (rd a))) ≫ wordRd laws (ocut R c (E.lact a)) =
      wordRd laws (ocut R c (E.lact a)) := hE.reader_lact a
  have hA : (X.rH (E.ty a).1 ◁ wordRd laws (ocut R c (rd a))) ≫ wordRd laws (ocut R c (E.lact a)) =
      wordRd laws (ocut R c (E.lact a)) := by
    calc (X.rH (E.ty a).1 ◁ wordRd laws (ocut R c (rd a))) ≫ wordRd laws (ocut R c (E.lact a))
        = (X.rH (E.ty a).1 ◁ wordRd laws (ocut R c (rd a))) ≫
            (X.rQ (E.ty a).1 (E.ty a).2.1 ⊗ₘ wordRd laws (ocut R c (rd a))) ≫
              wordRd laws (ocut R c (E.lact a)) := by rw [hRL]
      _ = ((𝟙 _ ≫ X.rQ (E.ty a).1 (E.ty a).2.1) ⊗ₘ
            (wordRd laws (ocut R c (rd a)) ≫ wordRd laws (ocut R c (rd a)))) ≫
              wordRd laws (ocut R c (E.lact a)) := by
          rw [← MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
      _ = wordRd laws (ocut R c (E.lact a)) := by rw [Category.id_comp, hr0, hRL]
  refine wordRd_injective laws (obimod_lam hlc hrc a) (obimod_ocut hc (obimod_lam hl hr a)) ?_
  rw [wordRd_lam hlc hrc a, wordRd_ocut laws hc (obimod_lam hl hr a), wordRd_lam hl hr a]
  change (α_ _ _ _).hom ≫ (X.rH (E.ty a).1 ◁ wordRd laws ((E.cut c).tact a)) ≫ wordRd laws (ocut R c (E.lact a)) = _
  rw [hT, MonoidalCategory.whiskerLeft_comp, Category.assoc, hA, wordRd_ocut laws hc (hl a)]
  simp only [rAct, Chains.unitLeft_natural, Category.assoc]

/-- **The action of the cut actions is the cut of the action**: `λ_a = c λ′_a`. -/
theorem cut_act : (E.cut c).act a = ocut R c (E.act a) := by
  change ocut R (X.z (E.ty a).1 (E.ty a).2.2.2) (X.sqrtb (E.ty a).1 • (E.cut c).lam a) =
    ocut R c (ocut R (X.z (E.ty a).1 (E.ty a).2.2.2) (X.sqrtb (E.ty a).1 • E.lam a))
  rw [cut_lam hc hcc hrdb hri hl hr hrr hE a, ← ocut_smul, ocut_ocut laws (X.z (E.ty a).1 (E.ty a).2.2.2) c,
    ocut_ocut laws c (X.z (E.ty a).1 (E.ty a).2.2.2), prod_comm_of_central hc]

/-- **The chart of the cut actions is the cut of the chart**: `P_a = c P′_a`. -/
theorem cut_chart : (E.cut c).charts.chart a = ocut R c (E.charts.chart a) := by
  change ocomp laws (otensor laws ((E.cut c).act a) (oid laws [R.dual (base a)])) _ =
    ocut R c (ocomp laws (otensor laws (E.act a) (oid laws [R.dual (base a)])) _)
  rw [cut_act hc hcc hrdb hri hl hr hrr hE a, otensor_ocut_left laws hc]
  exact (ocut_ocomp laws c _ _).symm

end Cut

/-- **The laws of the local charts of the cut actions at the cut readers** (Section 15): for a central
self-adjoint idempotent `c` below the incidences of the types, from the bimodule idempotent self-adjoint readers and the
bimodule actions before the cut, the right action landing in the reader, the passage of the vacua through the cut
readers, the laws of the cut actions, the powers rule for the cut charts, and the Grams `b p_a` and `b q_a` of the cut
readers with `p_a` and `q_a` central idempotents and `p_a` below `c`. -/
theorem cut_charts_laws (hX : X.RecordLaws) (hcc : X.CupCap) {c : R.Reg → L.K} (hc : R.IsCentral c)
    (hcs : R.star c = c) (hcc' : R.prod c c = c) (hinc : ∀ a, R.prod c (X.wholeLifts.inc (E.ty a)) = c)
    (hrdb : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a) (hl : ∀ a, R.OBimod laws (E.lact a)) (hr : ∀ a, R.OBimod laws (E.ract a))
    (hrr : ∀ a, ocomp laws (rd a) (E.ract a) = E.ract a) (hrd : X.Readers (fun a => ocut R c (rd a)))
    (hE : (E.cut c).Laws) (hs : R.Snake) (hb : R.StandardBends)
    (hQ : ∀ v i, bendTrace laws (X.host v) (X.Q v i) = (X.b v : L.K) • ocut R (X.s v i) (oid laws []))
    (hpow : ∀ a, ∃ n m, n < m ∧ ∃ k : L.K, k ≠ 0 ∧
      atUnit (R.regAlgebra laws) (ocomp laws (oadj laws (ocut R c (E.charts.chart a)))
          (ocut R c (E.charts.chart a))) ^ m =
        k • atUnit (R.regAlgebra laws)
          (ocomp laws (oadj laws (ocut R c (E.charts.chart a))) (ocut R c (E.charts.chart a))) ^ n)
    {pa qa : Fin p → R.Reg → L.K} (hpc : ∀ a, R.IsCentral (pa a)) (hpp : ∀ a, R.prod (pa a) (pa a) = pa a)
    (hqq : ∀ a, R.prod (qa a) (qa a) = qa a) (hpb : ∀ a, R.prod c (pa a) = pa a)
    (hp : ∀ a, R.gramValue (atUnit (R.regAlgebra laws) (pieceCup laws (fun a => ocut R c (rd a)) a)) =
      (X.b (E.ty a).1 : L.K) • pa a)
    (hq : ∀ a, R.gramValue (atUnit (R.regAlgebra laws)
        (oadj laws (pieceCap laws (fun a => ocut R c (rd a)) a))) =
      (X.b (E.ty a).1 : L.K) • qa a) :
    (E.cut c).charts.Laws := by
  have hrdb' : ∀ a, R.OBimod laws (ocut R c (rd a)) := fun a => obimod_ocut hc (hrdb a)
  have hri' : ∀ a, ocomp laws (ocut R c (rd a)) (ocut R c (rd a)) = ocut R c (rd a) := fun a => by
    rw [← ocut_ocomp, ocomp_ocut_right laws hc _ _ (hrdb a).1 (hrdb a).2.1, hri a, ocut_ocut laws c c, hcc']
  have hra' : ∀ a, oadj laws (ocut R c (rd a)) = ocut R c (rd a) := fun a => by
    rw [oadj_ocut laws hc _ (hrdb a).2.1, hra a, hcs]
  refine charts_laws hX hcc hrd hrdb' hE hs hb hri' hra' hQ (fun a => ?_) hpc hpp hqq (fun a => ?_) hp hq
  · rw [cut_chart hc hcc' hrdb hri hl hr hrr hE a]
    exact hpow a
  · calc R.prod (pa a) (X.wholeLifts.inc (E.ty a)) = R.prod (R.prod (pa a) c) (X.wholeLifts.inc (E.ty a)) := by
          rw [← prod_comm_of_central hc, hpb]
      _ = R.prod (pa a) (R.prod c (X.wholeLifts.inc (E.ty a))) := R.prod_assoc laws _ _ _
      _ = pa a := by rw [hinc, ← prod_comm_of_central hc, hpb]

end ExteriorActions

end RecordVacua

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
