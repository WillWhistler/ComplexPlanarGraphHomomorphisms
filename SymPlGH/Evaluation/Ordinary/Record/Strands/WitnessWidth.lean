module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.WitnessValues
public import SymPlGH.Evaluation.Ordinary.Record.StrandWidth

@[expose] public section

attribute [local simp] Function.swap

/-!
# The comparison templates on a block of legs

See Lemmas 12.7 and 17.26: the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the outer words gives
positive matrices in blocks indexed by the two ends; the comparison template of a state on a block of `w` adjacent
legs (the strands of a letter and of its dual) has the first copy reading the first tuple and the second copy the
second tuple (`compareTW`). Read
at two tuples it is the comparison program on the block (`refMoves_compareW`), it is homogeneous with
the state (`homogAll_compareW`), and its strand value is `tr(M_w M_z)` of the reduced operators on the
block (`templateValue_compareW`).
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix PlanarCounting.Statement

section Templates

variable {m R D : ℕ} [NeZero R] [NeZero D]
  (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R)
  (S : List (RefEntry m R))

variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (tab : Fin R → Config D → Fin m × ZMod 2)

end Templates

section Homog

variable {m : ℕ} (L : ExactFieldPresentation) {d : ℕ} [NeZero d] (par : Fin d → ZMod 2)
  (T : Fin m → Matrix (Fin d) (Fin d) L.K) {R D : ℕ} [NeZero R] [NeZero D]
  (tab : Fin R → Config D → Fin m × ZMod 2) (idLetter : Fin m) (adjLetter conjLetter : Fin m → Fin m)
  (adjTab conjTab : Fin R → Fin R)

/-- The comparison program on a block of legs is in range. -/
theorem compareProg_rangeW (σ : L.K →+* L.K) (Sz Sw : List (Move L.K d)) {W i w : ℕ} (hz : InRange Sz 0)
    (hzW : widthOut Sz 0 = W) (hw : InRange Sw 0) (hwW : widthOut Sw 0 = W) (hi : i + w ≤ W) (hw0 : 0 < w) :
    InRange (compareProgW σ Sz Sw i w) 0 ∧ widthOut (compareProgW σ Sz Sw i w) 0 = 0 := by
  have hW1 : 1 ≤ widthOut Sw 0 := by omega
  obtain ⟨hr1, hr1W⟩ := rotate_range Sw hw hW1 i
  obtain ⟨hr2, hr2W⟩ := rotate_range Sw hw hW1 (i + w)
  rw [hwW] at hr1W hr2W
  obtain ⟨hm2, hm2W⟩ := inRange_mirror σ (rotate (i + w) Sw) hr2
  rw [hr2W] at hm2 hm2W
  obtain ⟨hI, hIW⟩ := inRange_map_shift (rotate i Sw) 0 i (W - i) hr1
  rw [show i + 0 + (W - i) = W by omega] at hI hIW
  rw [hr1W, show i + W + (W - i) = W + W by omega] at hIW
  obtain ⟨hC, hCW⟩ := inRange_map_shift (mirror σ (rotate (i + w) Sw)) W (i + w) (W - i - w) hm2
  rw [show i + w + W + (W - i - w) = W + W by omega] at hC hCW
  rw [hm2W, show i + w + 0 + (W - i - w) = W by omega] at hCW
  obtain ⟨hmz, hmzW⟩ := inRange_mirror σ Sz hz
  rw [hzW] at hmz hmzW
  have hP : InRange (Sz ++ (rotate i Sw).map (shiftMove i) ++ (mirror σ (rotate (i + w) Sw)).map (shiftMove (i + w))) 0 := by
    refine inRange_append _ _ _ (inRange_append _ _ _ hz (by rw [hzW]; exact hI)) ?_
    rw [widthOut_append, hzW, hIW]; exact hC
  have hPW : widthOut (Sz ++ (rotate i Sw).map (shiftMove i) ++ (mirror σ (rotate (i + w) Sw)).map (shiftMove (i + w))) 0 = W := by
    simp only [widthOut_append, hzW, hIW, hCW]
  refine ⟨inRange_append _ _ _ hP (by rw [hPW]; exact hmz), ?_⟩
  rw [compareProgW, widthOut_append, hPW, hmzW]

end Homog

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
