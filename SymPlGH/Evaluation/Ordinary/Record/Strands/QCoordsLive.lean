module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.KronCoords
public import Mathlib.Data.Fin.Basic

/-!
# Bit coordinates on the live coordinates

On each eigenspace an even basis is chosen with its image under $l$ as the odd basis, and in coordinates
$(\sigma,c,u)$, $l$ toggles $c$; the coordinates restrict to the read projections (Lemma 17.27).

A fixed-point-free involution `tog` of a finite set toggling a bit splits the set into the elements of bit zero and the
bit (`togSplit`). Bit coordinates on the live coordinates of a coordinate structure come from a split of the live
coordinates of every letter into a matrix part and a bit whose labels are those of the matrix part
(`qCoordsOfSplit`); on the letters of type Q the split is the toggle split, on the others the bit is trivial
(`qCoordsOfTog`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Evaluation.Odd.Record

section Tog

variable {T : Type} (tog : T → T) (bit : T → Fin 2) (htog : ∀ t, tog (tog t) = t) (hbit : ∀ t, bit (tog t) = bit t + 1)

/-- A nonzero element of `Fin 2` is `1`. -/
theorem fin2_ne_zero {b : Fin 2} (h : b ≠ 0) : b = 1 :=
  by fin_cases b <;> simp_all

include hbit in
/-- Toggling a coordinate with nonzero bit gives bit zero. -/
theorem bit_tog_zero {t : T} (h : bit t ≠ 0) : bit (tog t) = 0 := by
  rw [hbit, fin2_ne_zero h]
  rfl

/-- **The toggle split**: an element is its representative of bit zero and its bit. -/
def togSplit : T ≃ {t // bit t = 0} × Fin 2 where
  toFun t := (if h : bit t = 0 then ⟨t, h⟩ else ⟨tog t, bit_tog_zero tog bit hbit h⟩, bit t)
  invFun s := if s.2 = 0 then s.1.1 else tog s.1.1
  left_inv t := by
    by_cases h : bit t = 0
    · simp [h]
    · simp [h, htog]
  right_inv := by
    rintro ⟨⟨t, ht⟩, b⟩
    by_cases hb : b = 0
    · subst hb
      simp [ht]
    · have hb1 := fin2_ne_zero hb
      subst hb1
      have h1 : bit (tog t) = 1 := by rw [hbit, ht]; rfl
      simp [h1, htog]

/-- The split of a live coordinate is the coordinate or its toggle. -/
theorem togSplit_fst_eq (t : T) : ((togSplit tog bit htog hbit t).1 : T) = t ∨
    ((togSplit tog bit htog hbit t).1 : T) = tog t := by
  simp only [togSplit, Equiv.coe_fn_mk]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end Tog

variable {J₀ : Type} {n : ℕ} (K : KronCoords n J₀) (live : ∀ x, Fin (K.dim x) → Prop) [∀ x, DecidablePred (live x)]

/-- **Bit coordinates on the live coordinates from a split of every letter** into a matrix part and a bit, the labels
of a live coordinate being those of its matrix part. -/
def qCoordsOfSplit {M : Fin n → Type} [∀ x, Fintype (M x)] (μ : Fin n → ℕ)
    (E : ∀ x, {t // live x t} ≃ M x × Fin (μ x)) (labM : ∀ x, M x → J₀ × J₀)
    (hlabM : ∀ x t, K.lab x t.1 = labM x (E x t).1) : QCoordsK (liveCoords K live) where
  dim₀ x := Fintype.card (M x)
  μx := μ
  sp x := (liveEnum K live x).trans ((E x).trans (Equiv.prodCongr (Fintype.equivFin (M x)) (Equiv.refl _)))
  lab₀ x i := labM x ((Fintype.equivFin (M x)).symm i)
  hlab x t := (hlabM x (liveEnum K live x t)).trans
    (congrArg (labM x) ((Fintype.equivFin (M x)).symm_apply_apply _).symm)

variable (q : Fin n → Prop) [DecidablePred q] (tog : ∀ x, {t // live x t} → {t // live x t})
  (bit : ∀ x, {t // live x t} → Fin 2) (htog : ∀ x, q x → ∀ t, tog x (tog x t) = t)
  (hbit : ∀ x, q x → ∀ t, bit x (tog x t) = bit x t + 1)

/-- The matrix parts of the live coordinates of a letter: those of bit zero on a letter of type Q, all others. -/
abbrev togMat (x : Fin n) : Type := {t : {t // live x t} // q x → bit x t = 0}

/-- The number of bits of a letter: two on the letters of type Q, one on the others. -/
abbrev togMu (x : Fin n) : ℕ := if q x then 2 else 1

/-- **The split of the live coordinates of a letter**: the toggle split on a letter of type Q, the trivial bit on the
others. -/
def togLetterSplit (x : Fin n) : {t // live x t} ≃ togMat K live q bit x × Fin (togMu q x) :=
  if h : q x then
    (togSplit (tog x) (bit x) (htog x h) (hbit x h)).trans
      (Equiv.prodCongr (Equiv.subtypeEquivRight fun t => ⟨fun hb _ => hb, fun f => f h⟩)
        (finCongr (by rw [togMu, ite_eq_left h])))
  else
    (Equiv.prodUnique {t // live x t} (Fin 1)).symm.trans
      (Equiv.prodCongr (Equiv.subtypeUnivEquiv fun _ hq => absurd hq h).symm (finCongr (by rw [togMu, ite_eq_right h])))

/-- The first component of the toggled letter split. -/
theorem togLetterSplit_fst (htlab : ∀ x, q x → ∀ t, K.lab x (tog x t).1 = K.lab x t.1) (x : Fin n)
    (t : {t // live x t}) : K.lab x (togLetterSplit K live q tog bit htog hbit x t).1.1.1 = K.lab x t.1 := by
  unfold togLetterSplit
  split_ifs with h
  · simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Equiv.subtypeEquivRight_apply_coe]
    rcases togSplit_fst_eq (tog x) (bit x) (htog x h) (hbit x h) t with e | e
    · rw [e]
    · rw [e, htlab x h]
  · rfl

/-- **The bit coordinates of a toggle** on the live coordinates: on a letter of type Q a coordinate is its
representative of bit zero and its bit, on the others the coordinate and the trivial bit (Lemma 17.27). -/
def qCoordsOfTog (htlab : ∀ x, q x → ∀ t, K.lab x (tog x t).1 = K.lab x t.1) : QCoordsK (liveCoords K live) :=
  qCoordsOfSplit K live (togMu q) (togLetterSplit K live q tog bit htog hbit) (fun x m => K.lab x m.1.1)
    (fun x t => (togLetterSplit_fst K live q tog bit htog hbit htlab x t).symm)

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
