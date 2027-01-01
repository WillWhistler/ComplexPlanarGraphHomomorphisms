module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCupSecCut
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QGaugeGensR
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector of `A` read off a strand coordinate is that of the matrix parts its frame reaches

See Lemma 17.27.

A strand coordinate that the frame of the bit coordinates of a gauge at the cut reaches from a matrix part of `A` is the
coordinate of its grade and tuple, whose first strand encodes the left label, the tag and the row of a live coordinate
of the matrix part. So the sector `εSCut` read off the strand coordinate is the sector `qSecA` of the matrix part
(`εSCut_frame`), and it vanishes off `A` (`εSCut_ne`).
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
/-- **The sector read off a strand coordinate vanishes off `A`.** -/
theorem εSCut_ne (y : Fin T.letters) (l m : J₀) (u : Fin (sd ^ sOf ρ y)) (hy : y ≠ ρ.letter .even) :
    εSCut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd y l m u = 0 := by
  unfold εSCut
  split_ifs with h
  · exact absurd h.1 hy
  · rfl

open Classical in
/-- **The sector of `A` read off a strand coordinate reached by the frame of a matrix part is the sector of the matrix
part** (the hypothesis `hWS` with `εS := εSCut` and `secA := qSecA`). -/
theorem εSCut_frame (x : Fin T.letters) (l l' : J₀) (c : Fin (sd ^ sOf ρ x))
    (t : Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ x)) (h : (QT).W₀ crd x l l' c t ≠ 0)
    (hx : x = ρ.letter .even) :
    εSCut (P := P) (LB := LB) (V := V) (famA := famA) ρ σ' crd x l l' c = hQ.qSecA ρ σ' hlA2 hlX2 hσ x t := by
  subst hx
  have hc : (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).lab₀ _ t = (l, l') ∧ c = trCoord crd ((QT).gr₀ _ t) ((QT).tup₀ _ t) := by
    have h' := h
    unfold QTuplesF.W₀ tupFrame₀ at h'
    split_ifs at h' with hh
    · exact hh
    · exact absurd rfl h'
  set t' := ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).sp _).symm (t, ⟨0, (QT).hμpos _⟩) with ht'
  have hsp : ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).sp _ t').1 = t := by rw [ht', Equiv.apply_symm_apply]
  obtain ⟨⟨⟨p1, p2⟩, ci⟩, hp⟩ := (totEquiv PG (someL σ') (ρ.letter .even)).surjective
    (liveEnum (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ') (ρ.letter .even) t').1
  have hsec := hQ.qSecA_sp hlA2 hlX2 hσ t' (p1, p2) ci hp.symm
  rw [hsp] at hsec
  rw [hsec]
  have hpl : (p1, p2) = (l, l') := by
    have e := (hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).hlab _ t'
    rw [hsp, hc.1] at e
    rw [← coordLabels_totEquiv PG (someL σ') (ρ.letter .even) p1 p2 ci, hp]
    exact e
  have htup := congrFun ((QT).htup (ρ.letter .even) t') ⟨0, sOf_pos ρ _⟩
  rw [hsp] at htup
  have htF := (hQ.tupF_qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet _
    (liveEmb (fullCoords PG (someL σ')) (hQ.LiveKG ρ σ') (ρ.letter .even) t') ⟨0, sOf_pos ρ _⟩)
  rw [htup, Equiv.symm_apply_apply] at htF
  have hA0 := hQ.tupT_A_zero ρ σ' g₀ m₀ rest p1 p2 ci ⟨0, sOf_pos ρ _⟩ rfl
  unfold liveEmb at htF
  rw [← hp, hA0] at htF
  have h0 : (QT).tup₀ _ t ⟨0, sOf_pos ρ _⟩ =
      qEncA σ' P G' Blk B K (ρ.letter .even) (p1, famA p1 p2 ci, rowA p1 p2 ci) := (Prod.mk.inj htF).1
  have hfs : finFunctionFinEquiv.symm c ⟨0, sOf_pos ρ _⟩ =
      crd ((QT).gr₀ _ t, qEncA σ' P G' Blk B K (ρ.letter .even) (p1, famA p1 p2 ci, rowA p1 p2 ci)) := by
    rw [hc.2, trCoord, Equiv.symm_apply_apply, h0]
  unfold εSCut
  split_ifs with hh
  · have hspec := Classical.choose_spec (Classical.choose_spec hh.2)
    have ha := (qEncA σ' P G' Blk B K _).injective (Prod.mk.inj (crd.injective (hfs.symm.trans hspec))).2
    rw [← ha]
    cases hpl
    rfl
  · exact absurd ⟨rfl, _, _, hfs⟩ hh


end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
