module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsGaugeLaws
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sector of a matrix part of type Q is read from its tuple

See Lemma 17.27.

On a live coordinate of the typed `X` or its dual the multiplicity strand of its tuple carries the sector part of its
multiplicity number, so two live coordinates with one tuple have one sector when the sector part keeps the sector
(`sec_of_qTup`, `secY_of_tupT`), and the sector of a matrix part of the bit coordinates of a gauge depends only on its
tuple (`qSecQ_eq_of_tup`). The sector is read strand-locally: the sector of the code on the multiplicity strand
(`qSecCode`, `qSecStrand`), which on the strand coordinate of a matrix part is its sector (`qSecCode_tupT`,
`qSecStrand_frame`, the hypothesis `hW` of `entrySec_qM₀TableK`).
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


open Classical in
/-- **The sector of a code of type Q**: the sector of the multiplicity number of a key of the multiplicity strand of
the typed `X` carrying the sector part of a live coordinate, `0` on the other codes. -/
def qSecCode (code : Fin (qCodeN σ' P G' Blk B K)) : Fin 2 :=
  if h : ∃ a, qEncX σ' P G' Blk B K a = code then
    (if hk : (h.choose.2.2.2 : ℕ) < K then Mq.sec ⟨h.choose.2.2.2, hk⟩ else 0)
  else 0

/-- The sector code of an encoded odd index. -/
theorem qSecCode_qEncX (a : J₀ × J₀ × (Blk × Blk)) (r : Fin K) :
    qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq)
      (qEncX σ' P G' Blk B K (a.1, a.2.1, a.2.2, Fin.castAdd K r)) = Mq.sec r := by
  classical
  have h : ∃ a', qEncX σ' P G' Blk B K a' = qEncX σ' P G' Blk B K (a.1, a.2.1, a.2.2, Fin.castAdd K r) := ⟨_, rfl⟩
  unfold qSecCode
  rw [dite_eq_left_of_eq_true (eq_true h)]
  have e := (qEncX σ' P G' Blk B K).injective h.choose_spec
  have hk : (h.choose.2.2.2 : ℕ) < K := by rw [e]; exact r.isLt
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  congr 1
  apply Fin.ext
  show (h.choose.2.2.2 : ℕ) = r
  rw [e]
  rfl

/-- The strand `j` of a strand coordinate, if there is one. -/
def strandAt {sd m : ℕ} (c : Fin (sd ^ m)) (j : ℕ) : Option (Fin sd) :=
  if hj : j < m then some (finFunctionFinEquiv.symm c ⟨j, hj⟩) else none

open Classical in
/-- **The sector of a strand coordinate read on its multiplicity strand** (strand-local): on the typed `X` and its dual
the sector of the code on the multiplicity strand, `0` elsewhere. -/
def qSecStrand {Gq : Type} {sd : ℕ} (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (x : Fin T.letters)
    (c : Fin (sd ^ sOf ρ x)) : Fin 2 :=
  if h : ∃ b, x = ρ.letter (.odd b) then
    (match strandAt c (multIdx h.choose) with
      | some v => if hv : ∃ p, crd p = v then
          qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) hv.choose.2 else 0
      | none => 0)
  else 0

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K)

open scoped Notation.QTup

open scoped Notation.PG

/-- **The code on the multiplicity strand of a live coordinate has its sector.** -/
theorem qSecCode_tupT (hσ : Function.Injective σ') (hsecRest : ∀ k, Mq.sec (rest k) = Mq.sec k) (b : Bool)
    (r : Fin (pdim PG (someL σ') (ρ.letter (.odd b)))) (hl : hQ.LiveKG ρ σ' _ r)
    (j : Fin (sOf ρ (ρ.letter (.odd b)))) (hj : j.val = multIdx b) :
    qSecCode (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq)
        (tupT PG (someL σ') (sOf ρ) QTup _ r j) =
      secY ρ σ' (multX := multX) (Mq := Mq) (someL σ' (ρ.letter (.odd b)))
        ((totEquiv P.fibre (someL σ') _).symm r).1.1 ((totEquiv P.fibre (someL σ') _).symm r).1.2
        ((totEquiv P.fibre (someL σ') _).symm r).2 := by
  obtain ⟨⟨⟨l, m⟩, c⟩, rfl⟩ := (totEquiv PG (someL σ') (ρ.letter (.odd b))).surjective r
  have ht : (totEquiv P.fibre (someL σ') (ρ.letter (.odd b))).symm
      (totEquiv PG (someL σ') (ρ.letter (.odd b)) ⟨(l, m), c⟩) = ⟨(l, m), c⟩ :=
    (totEquiv P.fibre (someL σ') _).symm_apply_apply ⟨(l, m), c⟩
  simp only [LiveKG, LiveK, decK] at hl
  rw [ht] at hl
  simp only [liveY, mergeAX_X ρ σ' _ _ _ hσ] at hl
  rw [tupT_tot, cutTupM_odd_mult ρ P (FibreGauge.ofLetters R V hQ.unitary) σ' (Gy := fun _ => G')
      (cutFam ρ σ' famA fun _ _ _ _ => g₀) (qIdxOf P) (qEncO σ' P G' Blk B K) (mergeAX ρ σ' rowA rowX 0)
      (mergeAX ρ σ' colA colX 0) (mergeAX ρ σ' (fun l m c => blkOf (famA l m c)) blkX (blkOf g₀))
      (multQ ρ σ' (liveX := liveX) (multX := multX) m₀ rest) (qEncA σ' P G' Blk B K) (qEncE σ' P G' Blk B K)
      (qEncX σ' P G' Blk B K) (cutIota ρ σ' ιg) b l m c j hj]
  have e1 := multQ_X ρ σ' (liveX := liveX) (multX := multX) m₀ rest hσ b l m c
  simp only [hl, ↓reduceIte] at e1
  rw [e1, qSecCode_qEncX (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) (_, _, _)
    (rest (multX b l m c)), hsecRest, ht]
  simp only [secY, mergeAX_X ρ σ' _ _ _ hσ]

variable {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  (hσ : Function.Injective σ') (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k')
  (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open Classical in
/-- **The frames of the matrix parts relate the strand-local sector to the sector of the matrix part** (the hypothesis
`hW` of `entrySec_qM₀TableK`), when the sector part of a multiplicity number keeps its sector. -/
theorem qSecStrand_frame (hsecRest : ∀ k, Mq.sec (rest k) = Mq.sec k) {sd : ℕ}
    (crd : Gq × Fin (qCodeN σ' P G' Blk B K) ↪ Fin sd) (x : Fin T.letters) (l l' : J₀) (c : Fin (sd ^ sOf ρ x))
    (t : Fin ((hQ.qCoordsQ ρ σ' hlA2 hlX2 hσ).dim₀ x))
    (h : (hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).W₀ crd x l l' c t ≠ 0) :
    qSecStrand (ρ := ρ) (σ' := σ') (P := P) (G' := G') (Blk := Blk) (B := B) (Mq := Mq) crd x c =
      hQ.qSecQ ρ σ' hlA2 hlX2 hσ x t := by
  have hc : c = trCoord crd ((hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).gr₀ x t)
      ((hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).tup₀ x t) := by
    have h' := h
    unfold QTuplesF.W₀ tupFrame₀ at h'
    split_ifs at h' with hh
    · exact hh.2
    · exact absurd rfl h'
  by_cases hx : ∃ b, x = ρ.letter (.odd b)
  · obtain ⟨b, hb⟩ := id hx
    have hcb : hx.choose = b := CompiledLetter.odd.inj (ρ.letter_injective (hx.choose_spec.symm.trans hb))
    unfold qSecStrand
    rw [dite_eq_left_of_eq_true (eq_true hx), hcb]
    subst hb
    have hj : multIdx b < sOf ρ (ρ.letter (.odd b)) := by rw [sOf_odd ρ]; cases b <;> simp [multIdx]
    have hs : strandAt c (multIdx b) = some (crd
        ((hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).gr₀ _ t,
          (hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).tup₀ _ t
            ⟨multIdx b, hj⟩)) := by
      unfold strandAt
      rw [dite_eq_left_of_eq_true (eq_true hj), hc]
      simp [trCoord]
    rw [hs]
    dsimp only
    have hex : ∃ p, crd p = crd
        ((hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).gr₀ _ t,
          (hQ.qTuples ρ σ' g₀ m₀ rest gr hlA2 hlX2 hσ hrest hrest_tog hline hgrA hgrX hdet).tup₀ _ t
            ⟨multIdx b, hj⟩) := ⟨_, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    rw [crd.injective hex.choose_spec]
    unfold qSecQ
    exact hQ.qSecCode_tupT ρ σ' g₀ m₀ rest hσ hsecRest b _ (by unfold togRep; exact Subtype.property _) _ rfl
  · unfold qSecStrand
    rw [dite_eq_right_of_eq_false (eq_false hx)]
    exact (hQ.qSecQ_eq_zero ρ σ' hlA2 hlX2 hσ x t hx).symm

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
