module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesGauge
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSupport
public import SymPlGH.Evaluation.Ordinary.Record.Strands.SupportFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTablesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelPadding
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sign of the signed pure cup of `A` at the cut read off the strand coordinates

See Lemma 17.27.

A strand coordinate with a bit on every strand that is the coordinate of a grade and a tuple of type Q has that bit on
every strand of the tuple and the grade and the bit-free entries on its strands (`trCoord_qCrd_qBitEmb`). At the cut
the bit of the tuple of type Q of a coordinate of `A` is its multiplicity number and its first strand encodes its left
label, its tag and its row (`tupF_A_bit`, `tupF_A_zero`). So the sector of the tag of a supported coordinate of `A` is
read off the bit-free strand coordinate (`εSCut`), and the weight of the signed pure cup at the cut is
`(-1)^{ε c}` there (`CutGaugeQ.hwS_cut`, the hypothesis `hwS` of the signed relaxed cups).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

variable {G : Type} {k sd m μ : ℕ} (crd : G × Fin k ↪ Fin sd)

/-- **A strand coordinate of type Q with one bit on every strand** has that bit on every strand of the tuple and the
grade with the bit-free entries on its strands. -/
theorem trCoord_qCrd_qBitEmb (hμ : μ ≤ 2) (g : G) (ι : Fin m → Fin (k * 2)) (vb : Fin (sd ^ m) × Fin μ)
    (h : trCoord (qCrd crd) g ι = qBitEmb (sd := sd) (s := m) hμ vb) (j : Fin m) :
    (finProdFinEquiv.symm (ι j)).2.val = vb.2.val ∧
      finFunctionFinEquiv.symm vb.1 j = crd (g, (finProdFinEquiv.symm (ι j)).1) := by
  have hq : ∀ p : G × Fin (k * 2), qCrd crd p =
      finProdFinEquiv (crd (p.1, (finProdFinEquiv.symm p.2).1), (finProdFinEquiv.symm p.2).2) := fun _ => rfl
  have e := congrArg (fun c => finProdFinEquiv.symm (finFunctionFinEquiv.symm c j)) h
  simp only [trCoord, qBitEmb, hq, Equiv.symm_apply_apply] at e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  exact ⟨congrArg Fin.val e2, e1.symm⟩

end Ribbon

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
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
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
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

open scoped Notation.GG_strands

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K)

open scoped Notation.QTup Notation.BitY Notation.PG

variable {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)

variable (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
  (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open scoped Notation.QT_strands

variable {sd : ℕ} [NeZero sd] (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd)

open Classical in
/-- **The sector of `A` read off a bit-free strand coordinate** at a pair of labels: the sector `gaugeSgA` of the tag
its first strand encodes, zero off `A` and off the codes of `A`. -/
def εSCut : ∀ y (_ _ : J₀), Fin (sd ^ sOf ρ y) → Fin 2 := fun y m l u =>
  if h : y = ρ.letter .even ∧ ∃ (g : Gq) (a : J₀ × G' × Fin B),
      finFunctionFinEquiv.symm u ⟨0, sOf_pos ρ y⟩ = crd (g, qEncA σ' P G' Blk B K y a) then
    gaugeSgA ρ P σ' LB V famA m l (Classical.choose (Classical.choose_spec h.2)).2.1
  else 0

open Classical in
/-- **The tuple of type Q of a coordinate is its tuple with its bit on every strand.** -/
theorem tupF_qTuples (x : Fin T.letters) (t : Fin (pdim PG (someL σ') x)) (j : Fin (sOf ρ x)) :
    finProdFinEquiv.symm ((QT).tupF x t j) =
      (tupT PG (someL σ') (sOf ρ) QTup x t j, bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) x t) := by
  unfold qTuples
  exact Equiv.symm_apply_apply _ _

/-- **The first strand of a coordinate of `A`** encodes its left label, its tag and its row. -/
theorem tupT_A_zero (m l : J₀) (i : R.Idx (.letter LA) m l) (j : Fin (sOf ρ (ρ.letter .even))) (hj : j.val = 0) :
    tupT PG (someL σ') (sOf ρ) QTup _ (totEquiv PG (someL σ') (ρ.letter .even) ⟨(m, l), i⟩) j =
      qEncA σ' P G' Blk B K (ρ.letter .even) (m, famA m l i, rowA m l i) := by
  rw [tupT_tot, cutTupM_even_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m l i j hj]
  simp only [cutFam_A, mergeAX_A]

/-- No line letter is the strand letter. -/
theorem letter_line_ne_even (r : Fin N) (o : Bool) : ρ.letter (.line r o) ≠ ρ.letter .even := fun h => by
  have := ρ.letter_injective h
  cases this

/-- The sign `(-1) ^ (a b)` for bits `a` and `b`. -/
theorem neg_one_pow_fin2 {K' : Type} [Ring K'] (a b : Fin 2) :
    (-1 : K') ^ (a.val * b.val) = if a = 1 ∧ b.val = 1 then -1 else 1 := by
  fin_cases a <;> fin_cases b <;> simp

open Classical in
include hQ in
/-- **The weight of the signed pure cup at the cut is the sign `(-1)^{ε c}` on the supported coordinates** (the
hypothesis `hwS` of the signed relaxed cups, with `εS := εSCut`): at a supported strand coordinate of the letter leg,
the weight `tupWQ` of the sign of the cup `cupSgnQ` is `-1` exactly when the sector read off the bit-free strand
coordinate and the bit are one. -/
theorem hwS_cut {Dq : ℕ} {Pr : SymPlGH.Statement.Presentation Dq}
    {dQ : Fin T.letters → ℕ} (spS : ∀ x, Fin (dQ x) ≃ Fin (sd ^ sOf ρ x) × Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).μx x))
    (spQ : ∀ x (_ _ : J₀), Gq → (Fin (sOf ρ x) → Fin (qCodeN σ' P G' Blk B K * 2)) → Prop)
    (hspQ : ∀ x l l' g ι, spQ x l l' g ι →
      ∃ i : (PG).Idx (.letter (someL σ' x)) l l', (QT).grQ x l l' i = g ∧ (QT).tupQ x l l' i = ι)
    (x : CompiledLetter N) (l m : J₀) (d : Fin (dQ (ρ.letter (CompiledLetter.dualL x))))
    (e : Fin (dQ (ρ.letter x))) (hS : grSuppOn (qCrd crd) (sOf ρ) spQ (ρ.letter x) m l (qBitEmbK (QT).hμ spS _ e)) :
    (QT).tupWQ ρ crd (hQ.cupSgnQ ρ σ' (K' := Pr.K)) x l m (padWordEmb (qBitEmbK (QT).hμ spS) _ (d, e, ())) =
      if εSCut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd (ρ.letter x) m l (spS _ e).1 = 1 ∧
        (spS _ e).2.val = 1 then -1 else 1 := by
  obtain ⟨g, ι, hsp, htr⟩ := hS
  obtain ⟨i, hg, hι⟩ := hspQ _ _ _ _ _ hsp
  obtain ⟨t, ht⟩ : ∃ t, t = totEquiv PG (someL σ') (ρ.letter x) ⟨(m, l), i⟩ := ⟨_, rfl⟩
  have htc : tupCoord PG (someL σ') (qCrd crd) (sOf ρ) (QT).grQ (QT).tupQ _ t = qBitEmbK (QT).hμ spS _ e := by
    rw [← htr, ← hg, ← hι, ht]
    unfold tupCoord
    rw [Equiv.symm_apply_apply]
  have hl : coordLabels PG (someL σ') _ t = (m, l) := by
    rw [ht, coordLabels_totEquiv]
  have hw : (QT).tupWQ ρ crd (hQ.cupSgnQ ρ σ' (K' := Pr.K)) x l m
      (padWordEmb (qBitEmbK (QT).hμ spS) _ (d, e, ())) = hQ.cupSgnQ ρ σ' x t := by
    show tupW ρ PG σ' (sOf ρ) (qCrd crd) (QT).grQ (QT).tupQ _ x l m
      (qBitEmbK (QT).hμ spS _ d, (qBitEmbK (QT).hμ spS _ e, ())) = _
    rw [← htc]
    exact tupW_tupCoord ρ PG σ' (sOf ρ) (qCrd crd) (QT).grQ (QT).tupQ _ (QT).injQ (QT).pos x l m _ t hl
  rw [hw]
  have hj := trCoord_qCrd_qBitEmb crd ((QT).hμ _) g ι (spS _ e) htr ⟨0, sOf_pos ρ _⟩
  have hιt : ι = (QT).tupF _ t := by rw [← hι, ht]; rfl
  rw [hιt, tupF_qTuples] at hj
  cases x with
  | even =>
    have hb : bitK (P := P) (multA := multA) (multX := multX) (Mq := Mq) _ t = multA m l i := by
      rw [ht, hQ.bitK_totG ρ σ' (ρ.letter .even) m l i, bitY_A]
    have h0 := hQ.tupT_A_zero ρ σ' g₀ m₀ rest m l i ⟨0, sOf_pos ρ _⟩ rfl
    rw [← ht] at h0
    simp only [hb, h0] at hj
    obtain ⟨hbit, hdig⟩ := hj
    have hcond : ρ.letter .even = ρ.letter .even ∧ ∃ (g' : Gq) (a : J₀ × G' × Fin B),
        finFunctionFinEquiv.symm (spS _ e).1 ⟨0, sOf_pos ρ _⟩ = crd (g', qEncA σ' P G' Blk B K _ a) :=
      ⟨rfl, g, _, hdig⟩
    have hsec : εSCut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd (ρ.letter .even) m l (spS _ e).1 =
        gaugeSgA ρ P σ' LB V famA m l (famA m l i) := by
      unfold εSCut
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      have hs := Classical.choose_spec (Classical.choose_spec hcond.2)
      have e2 := crd.injective (hs.symm.trans hdig)
      simp only [Prod.mk.injEq] at e2
      have e3 := (qEncA σ' P G' Blk B K (ρ.letter .even)).injective e2.2
      rw [e3]
    rw [ht, hQ.cupSgnQ_even ρ σ' m l i, hsec, ← hbit]
    exact neg_one_pow_fin2 _ _
  | odd o =>
    have hne : ¬ (ρ.letter (.odd o) = ρ.letter .even ∧ ∃ (g' : Gq) (a : J₀ × G' × Fin B),
        finFunctionFinEquiv.symm (spS _ e).1 ⟨0, sOf_pos ρ _⟩
          = crd (g', qEncA σ' P G' Blk B K (ρ.letter (.odd o)) a)) :=
      fun h => letter_odd_ne_even ρ o h.1
    simp only [εSCut, hne, ↓reduceDIte]
    rfl
  | line r o =>
    have hne : ¬ (ρ.letter (.line r o) = ρ.letter .even ∧ ∃ (g' : Gq) (a : J₀ × G' × Fin B),
        finFunctionFinEquiv.symm (spS _ e).1 ⟨0, sOf_pos ρ _⟩
          = crd (g', qEncA σ' P G' Blk B K (ρ.letter (.line r o)) a)) :=
      fun h => letter_line_ne_even ρ r o h.1
    simp only [εSCut, hne, ↓reduceDIte]
    rfl

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
