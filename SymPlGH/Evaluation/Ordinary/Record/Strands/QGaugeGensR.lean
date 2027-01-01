module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGens
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation
public import SymPlGH.Evaluation.Ordinary.Record.Cut.Notation

/-!
# The letter operators of the odd generators in a signed matrix-unit gauge of type Q

See Lemma 17.27.

On `A` the sector of a matrix part of the bit coordinates of a gauge is the sector `gaugeSgA` of its tag
(`CutGaugeQ.qSecA`, `qSecA_sp`), zero on the other letters (`qSecA_eq_zero`). In a coherent matrix-unit gauge of
type Q whose right multiplication `rA` on `A` toggles with the sign of the sector of the tag (`rightQA`, the field of
`CutGaugeQR`), the left and right multiplications by the odd generator, conjugated by the gauge and assembled on the
gauged fibre, keep the live coordinates and restrict there to the odd generators of type Q at the sector
`qSecQ + qSecA`, with the sign carried by the right generator on `A` and on the dual of the typed `X` and by the left
generator on the typed `X` (`CutGaugeQ.liveGensR`, `CutGaugeQR.liveGensR`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ}
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA rA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

open scoped Notation.PG Notation.K₀_CQ

variable (ρ σ')

open Classical in
/-- **The representative of bit zero of a matrix part** of the bit coordinates of the gauge, as a coordinate of the
fibre at its labels. -/
def qRepTot (hσ : Function.Injective σ') (x : Fin T.letters) (i : Fin ((CQ).dim₀ x)) :
    TotW P.fibre (.letter (someL σ' x)) :=
  (totEquiv P.fibre (someL σ') x).symm (togRep (Φ := PG) (live := hQ.LiveKG ρ σ')
    (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun y u => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) y u.1)
    (fun y hy u => hQ.togK_togK hlA2 hlX2 hσ y hy u) (fun y hy u => hQ.bitK_togK hlA2 hlX2 hσ y hy u)
    (fun y _ u => hQ.lab_togK hlA2 hlX2 hσ y u) x i)

open Classical in
/-- **The sector on `A` of a matrix part** of the bit coordinates of the gauge: the sector `gaugeSgA` of the tag of
its representative of bit zero on `A` (Lemma 17.27, type Q: the twist `ε` of the tag), zero on the other letters. -/
def qSecA (hσ : Function.Injective σ') (x : Fin T.letters) (i : Fin ((CQ).dim₀ x)) : Fin 2 :=
  if hx : x = ρ.letter .even then by
    subst hx
    exact gaugeSgA ρ P σ' LB V famA (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).1.1 (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).1.2
      (famA _ _ (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).2)
  else 0

open Classical in
/-- The sector on `A` vanishes off `A`. -/
theorem qSecA_eq_zero (hσ : Function.Injective σ') (x : Fin T.letters) (i : Fin ((CQ).dim₀ x))
    (hx : x ≠ ρ.letter .even) : hQ.qSecA ρ σ' hlA2 hlX2 hσ x i = 0 := by
  classical
  unfold qSecA
  exact dite_eq_right hx

open Classical in
/-- The sector of a matrix part at the strand letter. -/
theorem qSecA_A (hσ : Function.Injective σ') (i : Fin ((CQ).dim₀ (ρ.letter .even))) :
    hQ.qSecA ρ σ' hlA2 hlX2 hσ (ρ.letter .even) i =
      gaugeSgA ρ P σ' LB V famA (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).1.1 (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).1.2
        (famA _ _ (hQ.qRepTot ρ σ' hlA2 hlX2 hσ _ i).2) := by
  classical
  unfold qSecA
  rw [dite_eq_left rfl]

variable {ρ σ'}

open Classical in
/-- **The sector on `A` of the matrix part of a live coordinate** is the sector of its tag. -/
theorem qSecA_sp (hσ : Function.Injective σ')
    (t : Fin ((liveCoords K₀ (hQ.LiveKG ρ σ')).dim (ρ.letter .even))) (p : J₀ × J₀)
    (c : R.Idx (.letter LA) p.1 p.2)
    (hval : (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter .even) t).1 = totEquiv PG (someL σ') _ ⟨p, c⟩) :
    hQ.qSecA ρ σ' hlA2 hlX2 hσ (ρ.letter .even) ((CQ).sp _ t).1 =
      gaugeSgA ρ P σ' LB V famA p.1 p.2 (famA p.1 p.2 c) := by
  rw [qSecA_A]
  unfold qRepTot
  erw [togRep_sp]
  rcases togLetterSplit_rep K₀ (hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
      (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
      (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
      (ρ.letter .even) (liveEnum K₀ (hQ.LiveKG ρ σ') _ t) with h | ⟨-, h⟩ <;> rw [h]
  · rw [hval, dec_tot hQ]
  · rw [togK_tot hQ hlA2 hlX2 hσ _ _ p c hval, dec_tot hQ]
    simp only [togY, mergeEnd_A]
    rw [(hQ.togA_spec hlA2 p.1 p.2 c).1]

section Live

open Classical

variable (hrQA : ∀ l m, V LA l m * rA l m * (V LA l m)ᴴ = Matrix.of fun c' c =>
    if famA l m c' = famA l m c ∧ multA l m c' = multA l m c + 1 ∧ rowA l m c' = rowA l m c ∧
      colA l m c' = colA l m c then (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB V famA l m (famA l m c)).val else 0)

include hQ hrQA in
/-- **The right odd generator on `A` in the gauge toggles to the partner with the sign of the sector of the tag.** -/
theorem rightQA_apply (l m : J₀) (c' c : R.Idx (.letter LA) l m) :
    (V LA l m * rA l m * (V LA l m)ᴴ) c' c =
      if c = hQ.togA hlA2 l m c' then (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB V famA l m (famA l m c')).val else 0 := by
  rw [hrQA l m, of_apply]
  obtain ⟨f1, m1, r1, c1⟩ := hQ.togA_spec hlA2 l m c'
  by_cases e : c = hQ.togA hlA2 l m c'
  · subst e
    rw [ite_eq_left ⟨f1.symm, by rw [m1, fin2_add_one_add_one], r1.symm, c1.symm⟩, ite_eq_left rfl, f1]
  · rw [ite_eq_right e, ite_eq_right]
    rintro ⟨hf, hm, hr, hc⟩
    refine e (hQ.injA l m _ _ (hf.symm.trans f1.symm) ?_ (hr.symm.trans r1.symm) (hc.symm.trans c1.symm))
    rw [m1, hm, fin2_add_one_add_one]

variable (hσ : Function.Injective σ')
  (H : Bool → ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (Hp : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (hHAL : ∀ l m, H false LA l m = lA l m) (hHAR : ∀ l m, H true LA l m = rA l m)
  (hHX : ∀ b l m, H false (letterX ρ σ' b) l m = lX b l m ∧ H true (letterX ρ σ' b) l m = rX b l m)
  (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, H Q y l m = 1)
  (hpA : ∀ l m, Hp LA l m = GrA l m) (hpX : ∀ b l m, Hp (letterX ρ σ' b) l m = GrX b l m)
  (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, Hp y l m = 1)
  (sec : ∀ x, Fin ((CQ).dim₀ x) → Fin 2) (rS : Fin T.letters → Bool)
  (hsec : ∀ x i, sec x i = hQ.qSecQ ρ σ' hlA2 hlX2 hσ x i + hQ.qSecA ρ σ' hlA2 hlX2 hσ x i)
  (hrSA : rS (ρ.letter .even) = true) (hrSX : ∀ b, rS (ρ.letter (.odd b)) = b)

include hHX hσ in
/-- **A nonzero entry of the generators in the gauge joins live coordinates.** -/
theorem live_of_gauge_neR (Q : Bool) (x : Fin T.letters) (p : J₀ × J₀) (c k : R.Idx (.letter (someL σ' x)) p.1 p.2)
    (h : (V (someL σ' x) p.1 p.2 * H Q (someL σ' x) p.1 p.2 * (V (someL σ' x) p.1 p.2)ᴴ) c k ≠ 0) :
    hQ.LiveKG ρ σ' x (totEquiv PG (someL σ') x ⟨p, k⟩) ∧ hQ.LiveKG ρ σ' x (totEquiv PG (someL σ') x ⟨p, c⟩) := by
  rw [liveKG_tot, liveKG_tot]
  by_cases hX : ∃ b, x = ρ.letter (.odd b)
  · obtain ⟨b, rfl⟩ := hX
    simp only [liveY, mergeAX_X ρ σ' _ _ _ hσ]
    rw [gaugeX_eq hQ H hHX, of_apply] at h
    split_ifs at h with hh
    · exact ⟨hh.1, hh.2.1⟩
    · exact absurd rfl h
  · exact ⟨liveY_of_not_X hσ x hX _ _ _, liveY_of_not_X hσ x hX _ _ _⟩

include hrQA hHAL hHAR hHX hHo hsec hrSA hrSX in
open Classical in
/-- **The generators in the gauge restrict on the live coordinates to the odd generators of type Q at the sector
`qSecQ + qSecA`**: the toggle of the bit, with the sign of the sector on the right generator of `A` and of the dual of
the typed `X` and on the left generator of the typed `X`. -/
theorem gaugeGens_liveR (Q : Bool) (x : Fin T.letters) (t t' : Fin ((liveCoords K₀ (hQ.LiveKG ρ σ')).dim x)) :
    hQ.gaugeGens ρ σ' H Q x (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1 (liveEnum K₀ (hQ.LiveKG ρ σ') x t').1 =
      qOp (CQ) sec rS Q x t t' := by
  have hk := letterKr_tog_apply K₀ (hQ.LiveKG ρ σ') (qK (ρ := ρ) (σ' := σ')) (hQ.togK hlA2 hlX2 hσ)
    (fun x t => bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t.1)
    (fun x hx t => hQ.togK_togK hlA2 hlX2 hσ x hx t) (fun x hx t => hQ.bitK_togK hlA2 hlX2 hσ x hx t)
    (fun x _ t => hQ.lab_togK hlA2 hlX2 hσ x t) (qd (CQ) sec rS Q) x t t'
  refine Eq.trans ?_ hk.symm
  obtain ⟨⟨p, c⟩, hpc⟩ := (totEquiv PG (someL σ') x).surjective (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1
  have hval := hpc.symm
  rw [hval]
  have hnz : ∀ i, x ≠ ρ.letter .even → ¬ QIsX ρ x → qd (CQ) sec rS Q x i = 1 := fun i hA hX => by
    unfold qd
    rw [hsec, hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ x i hX, hQ.qSecA_eq_zero ρ σ' hlA2 hlX2 hσ x i hA]
    split_ifs <;> simp [sgnOf]
  by_cases hq : qK (ρ := ρ) (σ' := σ') x
  · have htg := hQ.togK_tot hlA2 hlX2 hσ x (liveEnum K₀ (hQ.LiveKG ρ σ') x t) p c hval
    have hcond : ∀ f : R.Idx (.letter (someL σ' x)) p.1 p.2,
        hQ.togY σ' hlA2 hlX2 (someL σ' x) p.1 p.2 c = f →
        ((liveEnum K₀ (hQ.LiveKG ρ σ') x t').1 = totEquiv PG (someL σ') x ⟨p, f⟩ ↔
          (qK (ρ := ρ) (σ' := σ') x ∧ liveEnum K₀ (hQ.LiveKG ρ σ') x t' =
            hQ.togK hlA2 hlX2 hσ x (liveEnum K₀ (hQ.LiveKG ρ σ') x t)) ∨
          (¬ qK (ρ := ρ) (σ' := σ') x ∧ t' = t)) := fun f hf => by
      rw [← hf, ← htg]
      simp only [hq, true_and, not_true_eq_false, false_and, or_false]
      exact Subtype.ext_iff.symm
    rcases hq with h | h | h
    · obtain rfl : x = ρ.letter .even := hσ (Option.some.inj h)
      have hXA : ¬ QIsX ρ (ρ.letter .even) := fun ⟨o, ho⟩ => letter_odd_ne_even ρ o ho.symm
      have hfA : hQ.togY σ' hlA2 hlX2 LA p.1 p.2 c = hQ.togA hlA2 p.1 p.2 c := by
        simp only [togY, mergeEnd_A]
      cases Q
      · rw [gaugeGens, letterBlocksOp_apply_tog _ _ p (hQ.togA hlA2 p.1 p.2) (fun _ => 1) c (fun k => by
          show (V LA p.1 p.2 * H false LA p.1 p.2 * (V LA p.1 p.2)ᴴ) c k = _
          rw [hHAL]
          exact hQ.leftQA_apply hlA2 p.1 p.2 c k)]
        refine ite_congr' (hcond _ hfA) ?_ rfl
        unfold qd
        rw [hrSA, ite_eq_right Bool.false_ne_true]
      · rw [gaugeGens, letterBlocksOp_apply_tog _ _ p (hQ.togA hlA2 p.1 p.2)
          (fun c => (-1 : ℂ) ^ (gaugeSgA ρ P σ' LB V famA p.1 p.2 (famA p.1 p.2 c)).val) c (fun k => by
          show (V LA p.1 p.2 * H true LA p.1 p.2 * (V LA p.1 p.2)ᴴ) c k = _
          rw [hHAR]
          exact hQ.rightQA_apply hlA2 hrQA p.1 p.2 c k)]
        refine ite_congr' (hcond _ hfA) ?_ rfl
        unfold qd
        rw [hrSA, ite_eq_left rfl, hsec, hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ _ _ hXA, zero_add,
          hQ.qSecA_sp hlA2 hlX2 hσ t p c hval, sgnOf_eq_neg_one_pow]
    all_goals
      obtain ⟨b, rfl⟩ : ∃ b, x = ρ.letter (.odd b) := ⟨_, hσ (Option.some.inj h)⟩
      have hcl : liveX b p.1 p.2 c = true := by
        have h2 := (liveEnum K₀ (hQ.LiveKG ρ σ') (ρ.letter (.odd b)) t).2
        rw [hval, liveKG_tot] at h2
        simpa only [liveY, mergeAX_X ρ σ' _ _ _ hσ] using h2
      rw [gaugeGens, letterBlocksOp_apply_tog _ _ p (hQ.togX hlX2 b p.1 p.2)
        (fun c => qSign Mq Q b (multX b p.1 p.2 c)) c
        (fun k => by
          show (V (letterX ρ σ' b) p.1 p.2 * H Q (letterX ρ σ' b) p.1 p.2 * (V (letterX ρ σ' b) p.1 p.2)ᴴ) c k = _
          rw [gaugeX_eq hQ H hHX, of_apply]
          exact hQ.togX_apply hlX2 _ (qSign_tog Q b) b p.1 p.2 c k hcl)]
      refine ite_congr' (hcond _ ?_) ?_ rfl
      · simp only [togY, mergeEnd_X ρ σ' _ _ hσ]
      · unfold qd
        rw [hrSX, hsec, hQ.qSecA_eq_zero ρ σ' hlA2 hlX2 hσ _ _ (letter_odd_ne_even ρ b), add_zero,
          hQ.qSecQ_sp hlA2 hlX2 hσ b t p c hval hcl, qSign, sgnOf_eq_neg_one_pow]
  · have hX : ¬ QIsX ρ x := fun ⟨o, ho⟩ => hq (by
      subst ho
      exact (isQY_letter_iff hσ (.odd o)).mpr (by cases o <;> simp))
    have hA : x ≠ ρ.letter .even := fun ho => hq (by
      subst ho
      exact (isQY_letter_iff hσ .even).mpr (Or.inl rfl))
    rw [gaugeGens, letterBlocksOp_apply_tog _ _ p id (fun _ => 1) c (fun k => by
      show (V (someL σ' x) p.1 p.2 * H Q (someL σ' x) p.1 p.2 * (V (someL σ' x) p.1 p.2)ᴴ) c k = _
      rw [hHo Q _ hq, Matrix.mul_one, (hQ.unitary _ _ _).2, Matrix.one_apply]
      exact ite_congr' eq_comm rfl rfl)]
    refine ite_congr' ?_ (hnz _ hA hX).symm rfl
    rw [show totEquiv PG (someL σ') x ⟨p, id c⟩ = (liveEnum K₀ (hQ.LiveKG ρ σ') x t).1 from hpc]
    simp only [hq, false_and, false_or, not_false_eq_true, true_and]
    rw [← Subtype.ext_iff]
    exact (liveEnum K₀ (hQ.LiveKG ρ σ') x).injective.eq_iff

include hrQA hHAL hHAR hHX hHo hpA hpX hpo hsec hrSA hrSX in
open Classical in
/-- **The generators and the grading in a signed gauge keep the live coordinates and restrict there to the odd
generators and the parity of type Q at the sector `qSecQ + qSecA`** (the hypothesis `LiveGens` of the port laws on the
live coordinates at `sec_T`; Lemma 17.27, type Q, `r` toggling with the sign
`(-1)^σ`): the right generator on `A` toggles with the sign of the sector of the tag (`hrQA`), the generator `rS`
carrying the sign is the right one on `A` (`hrSA`) and on the dual of the typed `X` and the left one on the typed `X`
(`hrSX`). -/
theorem liveGensR :
    LiveGens K₀ (hQ.gaugeGens ρ σ' H) (hQ.gaugePar ρ σ' Hp) (hQ.LiveKG ρ σ') (CQ) sec rS where
  col Q x t s h := by
    obtain ⟨p, c, k, hc, rfl, hne⟩ := letterBlocksOp_ne_zero _ h
    exact exists_liveEmb K₀ _ (hQ.live_of_gauge_neR hσ H hHX Q x p c k hne).1
  row Q x t s h := by
    obtain ⟨p, c, k, rfl, hk, hne⟩ := letterBlocksOp_ne_zero _ h
    exact exists_liveEmb K₀ _ (hQ.live_of_gauge_neR hσ H hHX Q x p c k hne).2
  zrow x t s h := by
    obtain ⟨p, c, k, rfl, hk, hne⟩ := letterBlocksOp_ne_zero _ h
    obtain rfl := hQ.gaugePar_diag Hp hσ hpA hpX hpo x p c k hne
    exact ⟨t, hk⟩
  gen Q x t t' := hQ.gaugeGens_liveR hlA2 hlX2 hrQA hσ H hHAL hHAR hHX hHo sec rS hsec hrSA hrSX Q x t t'
  par x t t' := hQ.gaugePar_live hlA2 hlX2 Hp hσ hpA hpX hpo x t t'

end Live

end CutGaugeQ

namespace CutGaugeQR

variable (hR : CutGaugeQR ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA
    GrA lX rX GrX Mq rA)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  (hσ : Function.Injective σ')
  (H : Bool → ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (Hp : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)

open scoped Notation.HQ_2

set_option hygiene false in
local notation "PGR" => (P.gauge (FibreGauge.ofLetters R V (HQ).unitary)).fibre

open Classical in
/-- **The letter operators of a signed matrix-unit gauge of type Q restrict on the live coordinates to the odd
generators at the sector `sec_T = qSecQ + qSecA`** (`CutGaugeQ.liveGensR` with the right multiplication `rightQA` of
the gauge): `H` is `lA`, `rA` on `A` (left, right), `lX`, `rX` on the typed `X` and its dual and the identity
elsewhere, `Hp` the gradings, and the generator `rS` carrying the sign is `true` on `A` and `b` on
`ρ.letter (.odd b)`. -/
theorem liveGensR (hHAL : ∀ l m, H false LA l m = lA l m) (hHAR : ∀ l m, H true LA l m = rA l m)
    (hHX : ∀ b l m, H false (letterX ρ σ' b) l m = lX b l m ∧ H true (letterX ρ σ' b) l m = rX b l m)
    (hHo : ∀ Q y, ¬ CutGaugeQ.IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, H Q y l m = 1)
    (hpA : ∀ l m, Hp LA l m = GrA l m) (hpX : ∀ b l m, Hp (letterX ρ σ' b) l m = GrX b l m)
    (hpo : ∀ y, ¬ CutGaugeQ.IsQY (ρ := ρ) (σ' := σ') y → ∀ l m, Hp y l m = 1)
    (rS : Fin T.letters → Bool) (hrSA : rS (ρ.letter .even) = true) (hrSX : ∀ b, rS (ρ.letter (.odd b)) = b) :
    LiveGens (fullCoords PGR (someL σ')) ((HQ).gaugeGens ρ σ' H) ((HQ).gaugePar ρ σ' Hp) ((HQ).LiveKG ρ σ')
      ((HQ).qCoordsQ ρ σ' hlA2 hlX2 hσ)
      (fun x i => (HQ).qSecQ ρ σ' hlA2 hlX2 hσ x i + (HQ).qSecA ρ σ' hlA2 hlX2 hσ x i) rS :=
  (HQ).liveGensR hlA2 hlX2 hR.rightQA hσ H Hp hHAL hHAR hHX hHo hpA hpX hpo _ rS (fun _ _ => rfl) hrSA hrSX

end CutGaugeQR

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
