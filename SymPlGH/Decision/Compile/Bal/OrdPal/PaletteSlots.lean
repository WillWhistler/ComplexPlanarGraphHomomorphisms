module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PaletteStates
public import SymPlGH.Decision.Compile.Bal.OrdPal.LiftClasses

/-!
# The encoded literal palette lies in the generated maps

Section 43 (each literal carrier has a column array `j_c` in the corresponding model object, with
`J_{XY} = P_{XY}(J_X ⊗ J_Y)`, and for sharpness the specified palette is realized at the given
code; the parity palette of this lift is exactly the synchronized replica, and all adjoints and bends are native).

A literal letter of sort `s` is encoded by the chart of its sort at the class of its colour, divided by the gauge
on the odd sort (`litEnc`): the permutation onto the classes on `A`, the presenting isometry `j` after the
relabelling and the inverse gauge on `X`. A literal word is encoded letter by letter along the right-nested word
(`litEncW`). The chart reading of a class state is the literal reading of the class state at the relabelled
colours with the gauge factor of the odd positions (`chart_mul_eq_lsum`). Every literal slot of the palette is the
gauge factor times the primitive state of the palette of the tuple lift at the tuple classes (`palState_list`), so
its encoding (`palSlotEnc`) is the host of that primitive state in the class chart, and it lies in every closed
family containing the hosts of the generators and the weights (`palSlotEnc_mem`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity SymPlGH.Decision.Diagram
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open scoped BigOperators Kronecker

section Encoding

variable {n : ℕ} (T : TriangleData n) (φ : Fin n → ℂ) {Col : Type} [Fintype Col] [DecidableEq Col]
  (E : Col ≃ Fin n) (Γ : Col → ℂ)

/-- **The encoding of a literal letter of a sort** (Section 43, the column arrays `j_c`): the chart of the sort
at the class of the colour, divided by the gauge on the odd sort. -/
def litEnc (s : Bool) (h : Index (cdim n) (hostWord (.letter s))) (y : Col) : ℂ :=
  chart T φ (.letter s) h (E y) * (if s then (Γ y)⁻¹ else 1)

/-- **The encoding of a literal word** (`J_{XY} = J_X ⊗ J_Y`): the product of the encodings of its letters along
the right-nested word. -/
def litEncW : (ss : List Bool) → Index (cdim n) (hostWord (wR ss)) → List Col → ℂ
  | [], _, [] => 1
  | s :: ss, h, y :: ys => litEnc T φ E Γ s h.1 y * litEncW ss h.2 ys
  | _, _, _ => 0

variable [ColNum Col] [Nonempty Col]

/-- A constant factor comes out of the list sum. -/
theorem lsum_const_mul (k : ℕ) (a : ℂ) (f : List Col → ℂ) : lsum k (fun ys => a * f ys) = a * lsum k f := by
  simp only [lsum, Finset.mul_sum]

/-- The list sum only depends on the function at lists of length `k`. -/
theorem lsum_congr_len {k : ℕ} {f g : List Col → ℂ} (h : ∀ ys, ys.length = k → f ys = g ys) :
    lsum k f = lsum k g := by
  unfold lsum
  exact Finset.sum_congr rfl fun j _ => h _ (length_dec k j)

/-- **The chart reading of a class state is its literal reading** at the relabelled colours with the gauge factor
of the odd positions: the gauge cancels against the inverse gauge of the encoding. -/
theorem chart_mul_eq_lsum (hΓ : ∀ y, Γ y ≠ 0) :
    ∀ (ss : List Bool) (σ : List (Fin n) → ℂ) (h : Index (cdim n) (hostWord (wR ss))),
      ∑ z : Index (cdim n) (classWord (wR ss)), chart T φ (wR ss) h z * σ (toListR ss z) =
        lsum ss.length fun ys => litEncW T φ E Γ ss h ys * (gaugeL Γ ss ys * σ (ys.map E))
  | [], σ, h => by
    rw [List.length_nil, lsum_zero]
    simp [chart, toListR, litEncW, gaugeL]
  | s :: ss, σ, ⟨h0, h'⟩ => by
    have hc : ∀ y : Col, (if s then (Γ y)⁻¹ else 1) * (if s then Γ y else 1) = 1 := fun y => by
      cases s
      · simp
      · simp [hΓ y]
    have lhs : ∀ z0, (∑ z', (chart T φ (.letter s) ⊗ₖ chart T φ (wR ss)) (h0, h') (z0, z') *
        σ (toListR (s :: ss) (z0, z'))) = chart T φ (.letter s) h0 z0 *
          lsum ss.length fun ys => litEncW T φ E Γ ss h' ys * (gaugeL Γ ss ys * σ (z0 :: ys.map E)) := by
      intro z0
      have ih := chart_mul_eq_lsum hΓ ss (fun l => σ (z0 :: l)) h'
      rw [← ih, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z' _ => ?_
      simp only [kroneckerMap_apply, toListR]
      ring
    have rhs : ∀ y : Col, (lsum ss.length fun ys => litEncW T φ E Γ (s :: ss) (h0, h') (y :: ys) *
        (gaugeL Γ (s :: ss) (y :: ys) * σ ((y :: ys).map E))) = chart T φ (.letter s) h0 (E y) *
          lsum ss.length fun ys => litEncW T φ E Γ ss h' ys * (gaugeL Γ ss ys * σ (E y :: ys.map E)) := by
      intro y
      rw [← lsum_const_mul]
      refine lsum_congr_len fun ys _ => ?_
      simp only [litEncW, litEnc, gaugeL, List.map_cons]
      linear_combination (chart T φ (.letter s) h0 (E y) * litEncW T φ E Γ ss h' ys * gaugeL Γ ss ys *
        σ (E y :: ys.map E)) * hc y
    rw [show chart T φ (wR (s :: ss)) = chart T φ (.letter s) ⊗ₖ chart T φ (wR ss) from rfl,
      Fintype.sum_prod_type, List.length_cons, lsum_succ, Finset.sum_congr rfl fun z0 _ => lhs z0,
      Finset.sum_congr rfl fun y _ => rhs y]
    exact (E.sum_comp fun z0 => chart T φ (.letter s) h0 z0 *
      lsum ss.length fun ys => litEncW T φ E Γ ss h' ys * (gaugeL Γ ss ys * σ (z0 :: ys.map E))).symm

end Encoding

/-- If the generator numbered `j` is the weight `k`, then `j = k + 8`. -/
theorem genOf_eq_wt {j k : ℕ} (h : genOf j = .wt k) : j = k + 8 := by
  unfold genOf at h
  split_ifs at h
  cases h
  omega

/-- The sorts of the word of the palette slot `i`. -/
abbrev palSS (i : ℕ) : List Bool :=
  ((genOf (i / 2)).srcA (decide (i % 2 = 1))).reverse ++ (genOf (i / 2)).tgtA (decide (i % 2 = 1))

/-- The sort list of palette slot `i` has length `lenI i`. -/
theorem length_palSS (i : ℕ) : (palSS i).length = lenI i := by
  rw [lenI_eq, List.length_append, List.length_reverse]

section Slots

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hdiag : ∀ a, Lf.core a a = 1)

/-- The scalar of the moments of the palette of the tuple lift: the inverse phase of the first representative to the
sum of the digit exponents. -/
local notation "κo" => (Lf.rowPhase (repF hr (Nat.pos_of_neZero (nCls c))))⁻¹ ^ ∑ t : Fin (ordDegAt pf c), ordExpAt pf c t
/-- The product gauge at the digit exponents. -/
local notation "γo" => repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t

/-- The tuple classes as an equivalence: a tuple of code classes to the class of the tuple lift. -/
def tupleClassEquiv {d q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dc : Fin Lr.order ≃ (Fin d → Fin Lf.order)) : (Fin d → Fin (nCls c)) ≃ Fin Lr.order :=
  (Equiv.piCongrRight fun _ => codeClassEquiv Lf hL hr hc he).trans dc.symm

include hdiag in
/-- **A literal slot of the palette at a colour list** (for Theorem 43.9): the gauge factor at the
odd positions of its word
times the primitive state of the palette of the tuple lift at the tuple classes. -/
theorem palState_listAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin (ordDegAt pf c) → Fin q)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t) (i : ℕ)
    (ys : List (Fin (ordDegAt pf c) → Fin (nCls c))) (hys : ys.length = lenI i) :
    NumC.val (envOf L) (Shape.lnum (palStateAt pf c i).2.2 (idx ys) 0) =
      gaugeL (γo) (palSS i) ys *
        sigmaA (PalData.ofLift Lr (κo))
          (genOf (i / 2)) (decide (i % 2 = 1)) (ys.map (tupleClass Lf hL hr hc he Lr dc)) [] := by
  have hb : idx ys < Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI i := by
    have h := idx_lt (C := Fin (ordDegAt pf c) → Fin (nCls c)) ys
    rwa [hys] at h
  have hidx : idx ys < (palStateAt pf c i).1 := by
    rw [card_rep, ← pow_mul] at hb
    simpa [palStateAt] using hb
  have hj : (0 : ℕ) < (palStateAt pf c i).2.1 := by simp [palStateAt]
  have hdec : dec (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) (idx ys) = ys := by
    have h := dec_idx (C := Fin (ordDegAt pf c) → Fin (nCls c)) ys
    rwa [hys] at h
  rw [palState_tupleLiftAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore i _ 0 hidx hj]
  simp only [flat, hb, pow_zero, zero_lt_one, and_self, ↓reduceIte, hdec]

/-- **The encoded literal slot** `J_W t_i` of the palette (Section 43): the literal slot `i`, a column on colour
lists, read through the encodings of the letters of its word, with the tuple classes and the product gauge. -/
def palSlotEncAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order)) (T : TriangleData Lr.order) (φ : Fin Lr.order → ℂ)
    (i : ℕ) : Word.Mat (cdim Lr.order) .empty (hostWord (wR (palSS i))) :=
  fun h _ => lsum (lenI i) fun ys =>
    litEncW T φ (tupleClassEquiv Lf hL hr hc he Lr dc) (γo) (palSS i) h ys *
      NumC.val (envOf L) (Shape.lnum (palStateAt pf c i).2.2 (idx ys) 0)

/-- `palSlotEncAt` at the period of the procedure. -/
abbrev palSlotEnc := @palSlotEncAt codePeriod

include hdiag in
/-- **An encoded literal slot of the palette is the host of the primitive state** of the palette of the tuple lift at
the tuple classes (`chart_mul_eq_lsum`, `palState_list`). -/
theorem palSlotEnc_eq_hostOfAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin (ordDegAt pf c) → Fin q)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    (T : TriangleData Lr.order) (φ : Fin Lr.order → ℂ) (i : ℕ) :
    palSlotEncAt pf Lf hL hr hc he Lr dc T φ i = hostOf T φ (palClassState (PalData.ofLift Lr (κo))
      (genOf (i / 2)) (decide (i % 2 = 1))) := by
  ext h u
  have hR : hostOf T φ (palClassState (PalData.ofLift Lr (κo)) (genOf (i / 2)) (decide (i % 2 = 1))) h u =
      ∑ z, chart T φ (wR (palSS i)) h z *
        sigmaA (PalData.ofLift Lr (κo)) (genOf (i / 2)) (decide (i % 2 = 1)) (toListR (palSS i) z) [] := by
    simp [hostOf, chart, Matrix.mul_apply, palClassState]
  rw [hR, chart_mul_eq_lsum T φ (tupleClassEquiv Lf hL hr hc he Lr dc) (γo)
    (repGauge_ne_zero Lf hr _) (palSS i)
    (fun l => sigmaA (PalData.ofLift Lr (κo)) (genOf (i / 2)) (decide (i % 2 = 1)) l []) h, length_palSS]
  refine lsum_congr_len fun ys hys => ?_
  rw [palState_listAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore i ys hys]
  rfl

include hdiag in
/-- **Every encoded literal slot of the palette lies in the family** (for Theorem 43.9): for a closed family
of maps on the class letter of the tuple lift containing the hosts of the generators (`PalHosts`) and the
weights of the moments, every encoded palette slot is a map of the family. -/
theorem palSlotEnc_memAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dq : Fin q' ≃ (Fin (ordDegAt pf c) → Fin q)) (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    {T : TriangleData Lr.order} (hT : T.H = Lr.core) {φ : Fin Lr.order → ℂ} {S : ClosedMaps (cdim Lr.order)}
    (H : PalHosts T φ S)
    (hodd : ∀ k < ordLAt pf c, par k = true →
      oddIso T φ * clsState (fun C => liftMoment Lr C k) ∈ S.S .empty (.tensor (.letter ()) (.letter ())))
    (heven : ∀ k < ordLAt pf c, par k = false → clsState (fun C => liftMoment Lr C k) ∈ S.S .empty (.letter ()))
    (i : ℕ) (hi : i < 2 * (ordLAt pf c + 8)) :
    palSlotEncAt pf Lf hL hr hc he Lr dc T φ i ∈ S.S .empty (hostWord (wR (palSS i))) := by
  have hw : ∀ k, genOf (i / 2) = .wt k → HostIn T φ S (v := .empty) (w := .letter (par k))
      (clsState ((PalData.ofLift Lr (κo)).w k)) := by
    intro k hk
    have hkl : k < ordLAt pf c := by
      have := genOf_eq_wt hk
      omega
    have e : clsState ((PalData.ofLift Lr (κo)).w k) = (κo) ^ k •
          clsState (fun C => liftMoment Lr C k) := by
      ext C u
      simp [clsState, PalData.ofLift]
    rw [e]
    refine HostIn.smul _ ?_
    cases hp : par k
    · exact hostIn_clsState_even _ (heven k hkl hp)
    · exact hostIn_clsState_odd _ (hodd k hkl hp)
  have hgen := hostIn_palClassState H
    (PalData.ofLift Lr (κo)) hT.symm
    (fun _ => rfl) (genOf (i / 2)) (decide (i % 2 = 1)) hw
  rw [palSlotEnc_eq_hostOfAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore T φ i]
  exact hgen

end Slots

end SymPlGH.Decision.Compile.Bal.OrdPal
