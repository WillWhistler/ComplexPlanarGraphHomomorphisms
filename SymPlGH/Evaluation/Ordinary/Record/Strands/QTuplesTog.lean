module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QTuplesLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCoordsLive
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# Grades and index tuples of type Q of a toggle

See Lemma 17.27.

On the bit coordinates of a toggle (`qCoordsOfTog`) a live coordinate is its representative of bit zero and its bit.
Every coordinate of the fibre gets the grade `grF`, the code tuple `cd` with the bit `bitF` on every strand; when the
grades and the codes are kept by the toggle, the bits are those of the toggle (zero off the letters of type Q), and the
labels, the grade, the codes and the bit determine a coordinate, the matrix parts carry the grade and the codes of
their representatives (`QTuplesF.ofTog`). Every tuple then carries one bit on all its strands (`QTuplesF.ofTog_bits`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Decision.Spaces Word CodeLegs
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary LabelProp Strand Ribbon
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

section Tog

variable {J₀ : Type} {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]
  (q : Fin n → Prop) [DecidablePred q] (tog : ∀ x, {t // live x t} → {t // live x t})
  (bit : ∀ x, {t // live x t} → Fin 2) (htog : ∀ x, q x → ∀ t, tog x (tog x t) = t)
  (hbit : ∀ x, q x → ∀ t, bit x (tog x t) = bit x t + 1)

/-- **The representative of the matrix part of a live coordinate** is the coordinate or, on a letter of type Q, its
toggle. -/
theorem togLetterSplit_rep (x : Fin n) (u : {t // live x t}) :
    (togLetterSplit K live q tog bit htog hbit x u).1.1 = u ∨
      (q x ∧ (togLetterSplit K live q tog bit htog hbit x u).1.1 = tog x u) := by
  unfold togLetterSplit
  split_ifs with h
  · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.subtypeEquivRight_apply_coe]
    rcases togSplit_fst_eq (tog x) (bit x) (htog x h) (hbit x h) u with e | e
    · exact Or.inl (Subtype.ext (congrArg Subtype.val e))
    · exact Or.inr ⟨h, Subtype.ext (congrArg Subtype.val e)⟩
  · exact Or.inl rfl

/-- **The bit of a live coordinate** is its bit on a letter of type Q and zero on the others. -/
theorem togLetterSplit_bit (x : Fin n) (u : {t // live x t}) :
    ((togLetterSplit K live q tog bit htog hbit x u).2).val = if q x then (bit x u).val else 0 := by
  by_cases h : q x
  · rw [ite_eq_left h]
    simp only [togLetterSplit, dite_eq_left h, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd, finCongr_apply,
      Fin.val_cast, togSplit, Equiv.coe_fn_mk]
  · rw [ite_eq_right h]
    have hlt := ((togLetterSplit K live q tog bit htog hbit x u).2).isLt
    simp only [togMu, ite_eq_right h] at hlt
    omega

end Tog

section Tuples

variable {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {Φ : LabelledSuperFibre F J₀ line neutral evenSort reader} {n : ℕ} {σ' : Fin n → ι}
  {live : ∀ x, Fin (pdim Φ (someL σ') x) → Prop} [∀ x, DecidablePred (live x)]
  (q : Fin n → Prop) [DecidablePred q]
  (tog : ∀ x, {t // live x t} → {t // live x t}) (bit : ∀ x, {t // live x t} → Fin 2)
  (htog : ∀ x, q x → ∀ t, tog x (tog x t) = t) (hbit : ∀ x, q x → ∀ t, bit x (tog x t) = bit x t + 1)
  (htlab : ∀ x, q x → ∀ t, (fullCoords Φ (someL σ')).lab x (tog x t).1 = (fullCoords Φ (someL σ')).lab x t.1)

open scoped Ribbon.Notation.K₀_2

set_option hygiene false in
local notation "CT" => qCoordsOfTog K₀ live q tog bit htog hbit htlab

variable {G : Type} {k : ℕ} {s : Fin n → ℕ}
  (grF : ∀ x, Fin (pdim Φ (someL σ') x) → G) (cd : ∀ x, Fin (pdim Φ (someL σ') x) → Fin (s x) → Fin k)
  (bitF : ∀ x, Fin (pdim Φ (someL σ') x) → Fin 2)

/-- The representative of bit zero of a matrix part of the bit coordinates of a toggle. -/
def togRep (x : Fin n) (i : Fin ((CT).dim₀ x)) : Fin (pdim Φ (someL σ') x) :=
  ((Fintype.equivFin (togMat K₀ live q bit x)).symm i).1.1

/-- The toggle representative of a split coordinate. -/
theorem togRep_sp (x : Fin n) (t : Fin ((liveCoords K₀ live).dim x)) :
    togRep q tog bit htog hbit htlab x ((CT).sp x t).1 =
      ((togLetterSplit K₀ live q tog bit htog hbit x (liveEnum K₀ live x t)).1.1 : {t // live x t}).1 := by
  unfold togRep
  show (((Fintype.equivFin (togMat K₀ live q bit x)).symm (Fintype.equivFin (togMat K₀ live q bit x)
    (togLetterSplit K₀ live q tog bit htog hbit x (liveEnum K₀ live x t)).1)).1.1 : Fin _) = _
  rw [Equiv.symm_apply_apply]

/-- The bit of a split coordinate. -/
theorem togSp_snd (x : Fin n) (t : Fin ((liveCoords K₀ live).dim x)) :
    (((CT).sp x t).2).val = if q x then (bit x (liveEnum K₀ live x t)).val else 0 :=
  togLetterSplit_bit K₀ live q tog bit htog hbit x (liveEnum K₀ live x t)

/-- Every letter has at most two bit values. -/
theorem togMu_le (x : Fin n) : (CT).μx x ≤ 2 := by
  show togMu q x ≤ 2
  unfold togMu
  split <;> omega

/-- Every letter has at least one bit value. -/
theorem togMu_pos (x : Fin n) : 0 < (CT).μx x := by
  show 0 < togMu q x
  unfold togMu
  split <;> omega

/-- **The grades and index tuples of type Q of a toggle** (Lemma 17.27): every coordinate of the fibre with its
grade `grF` and its codes `cd`, with its bit `bitF` on every strand; the matrix parts with the grade and the codes of
their representatives. The grades and codes are kept by the toggle (`hgtog`, `hctog`), the bits are those of the
toggle on the live coordinates (`hbitF`) and zero off the letters of type Q (`hbit0`), the labels, grade, codes and bit
determine a coordinate (`hinj`), and a grade at a left label determines the right label (`hdet`). -/
def QTuplesF.ofTog (hpos : ∀ x, 0 < s x)
    (hgtog : ∀ x, q x → ∀ u : {t // live x t}, grF x (tog x u).1 = grF x u.1)
    (hctog : ∀ x, q x → ∀ u : {t // live x t}, cd x (tog x u).1 = cd x u.1)
    (hbitF : ∀ x (u : {t // live x t}), q x → bitF x u.1 = bit x u)
    (hbit0 : ∀ x, ¬ q x → ∀ t, bitF x t = 0)
    (hinj : ∀ x t t', coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' → grF x t = grF x t' →
      cd x t = cd x t' → bitF x t = bitF x t' → t = t')
    (hdet : ∀ x t t', (coordLabels Φ (someL σ') x t).1 = (coordLabels Φ (someL σ') x t').1 → grF x t = grF x t' →
      (coordLabels Φ (someL σ') x t).2 = (coordLabels Φ (someL σ') x t').2) :
    QTuplesF (CT) G k s where
  gr₀ x i := grF x (togRep q tog bit htog hbit htlab x i)
  tup₀ x i := cd x (togRep q tog bit htog hbit htlab x i)
  grF := grF
  tupF x t j := finProdFinEquiv (cd x t j, bitF x t)
  pos := hpos
  hμ := togMu_le q tog bit htog hbit htlab
  hμpos := togMu_pos q tog bit htog hbit htlab
  hgr x t := by
    show grF x (liveEnum K₀ live x t).1 = grF x (togRep q tog bit htog hbit htlab x ((CT).sp x t).1)
    rw [togRep_sp]
    rcases togLetterSplit_rep K₀ live q tog bit htog hbit x (liveEnum K₀ live x t) with e | ⟨hq, e⟩
    · rw [e]
    · rw [e, hgtog x hq]
  htup x t := by
    funext j
    have hc : cd x (liveEnum K₀ live x t).1 = cd x (togRep q tog bit htog hbit htlab x ((CT).sp x t).1) := by
      rw [togRep_sp]
      rcases togLetterSplit_rep K₀ live q tog bit htog hbit x (liveEnum K₀ live x t) with e | ⟨hq, e⟩
      · rw [e]
      · rw [e, hctog x hq]
    have hb : bitF x (liveEnum K₀ live x t).1 = qBit (togMu_le q tog bit htog hbit htlab x) ((CT).sp x t).2 := by
      apply Fin.ext
      show (bitF x (liveEnum K₀ live x t).1).val = (((CT).sp x t).2).val
      rw [togSp_snd]
      by_cases hq : q x
      · rw [ite_eq_left hq, hbitF x _ hq]
      · rw [ite_eq_right hq, hbit0 x hq, Fin.val_zero]
    show finProdFinEquiv (cd x (liveEnum K₀ live x t).1 j, bitF x (liveEnum K₀ live x t).1) =
      finProdFinEquiv (cd x (togRep q tog bit htog hbit htlab x ((CT).sp x t).1) j,
        qBit (togMu_le q tog bit htog hbit htlab x) ((CT).sp x t).2)
    rw [hc, hb]
  inj x t t' hl hg ht := by
    have hcd : cd x t = cd x t' := funext fun j => by
      have e := congrArg finProdFinEquiv.symm (congrFun ht j)
      simp only [Equiv.symm_apply_apply] at e
      exact (Prod.mk.inj e).1
    have hbt : bitF x t = bitF x t' := by
      have e := congrArg finProdFinEquiv.symm (congrFun ht ⟨0, hpos x⟩)
      simp only [Equiv.symm_apply_apply] at e
      exact (Prod.mk.inj e).2
    exact hinj x t t' hl hg hcd hbt
  det := hdet

/-- **Every tuple of type Q of a toggle carries one bit on all its strands** (the hypothesis `hbits` of the
coordinates of type Q at the cut). -/
theorem QTuplesF.ofTog_bits (hpos : ∀ x, 0 < s x)
    (hgtog : ∀ x, q x → ∀ u : {t // live x t}, grF x (tog x u).1 = grF x u.1)
    (hctog : ∀ x, q x → ∀ u : {t // live x t}, cd x (tog x u).1 = cd x u.1)
    (hbitF : ∀ x (u : {t // live x t}), q x → bitF x u.1 = bit x u)
    (hbit0 : ∀ x, ¬ q x → ∀ t, bitF x t = 0)
    (hinj : ∀ x t t', coordLabels Φ (someL σ') x t = coordLabels Φ (someL σ') x t' → grF x t = grF x t' →
      cd x t = cd x t' → bitF x t = bitF x t' → t = t')
    (hdet : ∀ x t t', (coordLabels Φ (someL σ') x t).1 = (coordLabels Φ (someL σ') x t').1 → grF x t = grF x t' →
      (coordLabels Φ (someL σ') x t).2 = (coordLabels Φ (someL σ') x t').2) (x : Fin n)
    (t : Fin (pdim Φ (someL σ') x)) :
    ∃ (ιm : Fin (s x) → Fin k) (b : Fin ((CT).μx x)),
      (QTuplesF.ofTog q tog bit htog hbit htlab grF cd bitF hpos hgtog hctog hbitF hbit0 hinj hdet).tupF x t =
        fun j => finProdFinEquiv (ιm j, qBit ((QTuplesF.ofTog q tog bit htog hbit htlab grF cd bitF hpos hgtog hctog
          hbitF hbit0 hinj hdet).hμ x) b) := by
  by_cases hq : q x
  · have hlt : (bitF x t).val < (CT).μx x := by
      show (bitF x t).val < togMu q x
      rw [togMu, ite_eq_left hq]
      exact (bitF x t).isLt
    exact ⟨cd x t, ⟨(bitF x t).val, hlt⟩, rfl⟩
  · refine ⟨cd x t, ⟨0, togMu_pos q tog bit htog hbit htlab x⟩, ?_⟩
    funext j
    show finProdFinEquiv (cd x t j, bitF x t) = _
    rw [hbit0 x hq t]
    rfl

end Tuples

end SymPlGH.Evaluation.Ordinary.TypedRecord
