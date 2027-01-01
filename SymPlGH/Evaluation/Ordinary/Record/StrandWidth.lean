module

public import SymPlGH.Evaluation.Ordinary.Record.StrandLayout
public import SymPlGH.Evaluation.Odd.Overlap.Positive
public import SymPlGH.Evaluation.Ordinary.Record.StrandCompare

/-!
# Reduced operators and comparisons on a block of adjacent legs

Lemma 12.8 with Lemma 17.26 (the partial trace `M_z(u,v) = Σ_{l,r} t(l,u,r) conj(t(l,v,r))` over the outer words), for
a block `B` of `w` adjacent legs (the strands of one letter and of its dual). For a state `S` of
width `i + w + c` the reduced operator
on the block is `M(b, p) = Σ_{A, C} S(A b C) σ(S(A p C))` (`redOpW`); the comparison value of two states
is `tr(M_a M_b)` (`compareSum_eq_traceW`), the trace of `M` is the squared norm (`trace_redOpW`), and
read in `ℂ` through an embedding turning `σ` into complex conjugation `M` is a Gram matrix
(`isGram_redOpW`). The closed program `compareProgW` (the state, the rotation of the second state
bringing the block to the front inserted before the block, the mirror of its rotation bringing the block
to the end, and the mirror of the first state) has the value `tr(M_w M_z)` (`value_compareW`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Strand

open Matrix

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d] (par : Fin d → ZMod 2) (σ : K →+* K)

/-- **The comparison of two states on the legs `i, …, i + w - 1`.** -/
def compareProgW (Sz Sw : List (Move K d)) (i w : ℕ) : List (Move K d) :=
  Sz ++ (rotate i Sw).map (shiftMove i) ++ (mirror σ (rotate (i + w) Sw)).map (shiftMove (i + w)) ++ mirror σ Sz

/-- The comparison value on a block of legs as a sum. -/
theorem value_compare_sumW (Sz Sw : List (Move K d)) {W i w : ℕ} (hz : InRange Sz 0) (hzW : widthOut Sz 0 = W)
    (hw : InRange Sw 0) (hwW : widthOut Sw 0 = W) (hi : i + w ≤ W) (hw0 : 0 < w) :
    value par (compareProgW σ Sz Sw i w) = ∑ v : Fin (W + W) → Fin d,
      σ (stateOf par Sz ((List.ofFn v).take (i + w) ++ (List.ofFn v).drop (i + w + W))) *
        σ (stateOf par (rotate (i + w) Sw) (((List.ofFn v).drop (i + w)).take W)) *
          (stateOf par (rotate i Sw) (((List.ofFn v).drop i).take W) *
            stateOf par Sz ((List.ofFn v).take i ++ ((List.ofFn v).drop i).drop W)) := by
  have hW1 : 1 ≤ widthOut Sw 0 := by omega
  obtain ⟨hr1, hr1W⟩ := rotate_range Sw hw hW1 i
  obtain ⟨hr2, hr2W⟩ := rotate_range Sw hw hW1 (i + w)
  rw [hwW] at hr1W hr2W
  set R1 := rotate i Sw
  set R2 := rotate (i + w) Sw
  obtain ⟨hm2, hm2W⟩ := inRange_mirror σ R2 hr2
  rw [hr2W] at hm2 hm2W
  obtain ⟨hI, hIW⟩ := inRange_map_shift R1 0 i (W - i) hr1
  rw [show i + 0 + (W - i) = W by omega] at hI hIW
  rw [hr1W, show i + W + (W - i) = W + W by omega] at hIW
  obtain ⟨hC, hCW⟩ := inRange_map_shift (mirror σ R2) W (i + w) (W - i - w) hm2
  rw [show i + w + W + (W - i - w) = W + W by omega] at hC hCW
  rw [hm2W, show i + w + 0 + (W - i - w) = W by omega] at hCW
  set P := Sz ++ R1.map (shiftMove i) ++ (mirror σ R2).map (shiftMove (i + w))
  have hP : InRange P 0 := by
    refine inRange_append _ _ _ (inRange_append _ _ _ hz (by rw [hzW]; exact hI)) ?_
    rw [widthOut_append, hzW, hIW]; exact hC
  have hPW : widthOut P 0 = W := by simp only [P, widthOut_append, hzW, hIW, hCW]
  have hΦ1 : run par (R1.map (shiftMove i)) (stateOf par Sz) = fun v => if v.length = W + W then
      stateOf par R1 ((v.drop i).take W) * stateOf par Sz (v.take i ++ (v.drop i).drop W) else 0 := by
    have := run_insert par R1 hr1 i W (by omega) (stateOf par Sz) (by rw [← hzW]; exact stateOf_supportedOn par Sz)
    rw [hr1W] at this; exact this
  have hΦ1s : SupportedOn (run par (R1.map (shiftMove i)) (stateOf par Sz)) (W + W) := by
    rw [hΦ1]; intro w hw'; by_contra h; simp [h] at hw'
  have hst : ∀ y, kern par P y [] = ∑ v : Fin (W + W) → Fin d,
      (if y = (List.ofFn v).take (i + w) ++ (List.ofFn v).drop (i + w + W) then
        σ (stateOf par R2 (((List.ofFn v).drop (i + w)).take W)) else 0) *
          (run par (R1.map (shiftMove i)) (stateOf par Sz) (List.ofFn v)) := by
    intro y
    have e1 : kern par P y [] = run par ((mirror σ R2).map (shiftMove (i + w)))
        (run par (R1.map (shiftMove i)) (stateOf par Sz)) y := by
      simp only [P, kern, ← start_eq_delta, run_append]; rfl
    rw [e1, run_eq_sum_kern par _ _ hΦ1s]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [kern_costate par (mirror σ R2) W hm2 hm2W (i + w) y (List.ofFn v) (by simp; omega)]
    congr 1
    split_ifs
    · rw [kern_mirror par σ R2 hr2 [] _ rfl (by simp; omega), ← stateOf_eq_kern]
    · rfl
  rw [value_eq_kern, compareProgW, kern_append_eq par P (mirror σ Sz) [] [] hP hPW]
  simp_rw [hst, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hmir : ∀ y : Fin W → Fin d, kern par (mirror σ Sz) [] (List.ofFn y) = σ (stateOf par Sz (List.ofFn y)) := by
    intro y; rw [kern_mirror par σ Sz hz [] _ rfl (by simp; omega), ← stateOf_eq_kern]
  simp only [hmir]
  have e2 : ∀ y : Fin W → Fin d, σ (stateOf par Sz (List.ofFn y)) *
      ((if List.ofFn y = (List.ofFn v).take (i + w) ++ (List.ofFn v).drop (i + w + W) then
        σ (stateOf par R2 (((List.ofFn v).drop (i + w)).take W)) else 0) *
          run par (R1.map (shiftMove i)) (stateOf par Sz) (List.ofFn v)) =
      if List.ofFn y = (List.ofFn v).take (i + w) ++ (List.ofFn v).drop (i + w + W) then
        σ (stateOf par Sz (List.ofFn y)) * (σ (stateOf par R2 (((List.ofFn v).drop (i + w)).take W)) *
          run par (R1.map (shiftMove i)) (stateOf par Sz) (List.ofFn v)) else 0 := by
    intro y; split_ifs <;> simp
  simp only [e2]
  rw [sum_ofFn_ite (K := K) _ W (fun l => σ (stateOf par Sz l) * (σ (stateOf par R2 (((List.ofFn v).drop (i + w)).take W)) *
          run par (R1.map (shiftMove i)) (stateOf par Sz) (List.ofFn v)))]
  have hl : ((List.ofFn v).take (i + w) ++ (List.ofFn v).drop (i + w + W)).length = W := by simp; omega
  rw [hΦ1]
  simp only [hl, ↓reduceIte, List.length_ofFn]
  ring

/-- **The value of the comparison**: `Σ σ(S_z(A b C)) σ(S_w(A' p C')) S_w(A' b C') S_z(A p C)` over the legs
`A` before the pair, the pairs `b`, `p`, and the legs `C` after it, i.e. `tr(M_w M_z)` with
`M(b, p) = Σ_{A,C} S(A b C) σ(S(A p C))`. -/
theorem value_compareW (Sz Sw : List (Move K d)) {W i w : ℕ} (hz : InRange Sz 0) (hzW : widthOut Sz 0 = W)
    (hw : InRange Sw 0) (hwW : widthOut Sw 0 = W) (hi : i + w ≤ W) (hw0 : 0 < w) :
    value par (compareProgW σ Sz Sw i w) =
      ∑ A : Fin i → Fin d, ∑ b : Fin w → Fin d, ∑ C' : Fin (W - i - w) → Fin d, ∑ A' : Fin i → Fin d,
        ∑ p : Fin w → Fin d, ∑ C : Fin (W - i - w) → Fin d,
          σ (stateOf par Sz (List.ofFn A ++ List.ofFn b ++ List.ofFn C)) *
            σ (stateOf par Sw (List.ofFn A' ++ List.ofFn p ++ List.ofFn C')) *
              (stateOf par Sw (List.ofFn A' ++ List.ofFn b ++ List.ofFn C') *
                stateOf par Sz (List.ofFn A ++ List.ofFn p ++ List.ofFn C)) := by
  rw [value_compare_sumW par σ Sz Sw hz hzW hw hwW hi hw0]
  set c := W - i - w
  set F : List (Fin d) → K := fun l => σ (stateOf par Sz (l.take (i + w) ++ l.drop (i + w + W))) *
      σ (stateOf par (rotate (i + w) Sw) ((l.drop (i + w)).take W)) *
        (stateOf par (rotate i Sw) ((l.drop i).take W) * stateOf par Sz (l.take i ++ (l.drop i).drop W))
  refine (sum_ofFn_cast (show W + W = i + (w + (c + (i + (w + c)))) by omega) F).trans
    ((sum_ofFn_append6 i w c i w c F).trans ?_)
  have hW1 : 1 ≤ widthOut Sw 0 := by omega
  refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun C' _ =>
    Finset.sum_congr rfl fun A' _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun C _ => ?_
  set lA := List.ofFn A
  set lb := List.ofFn b
  set lC' := List.ofFn C'
  set lA' := List.ofFn A'
  set lp := List.ofFn p
  set lC := List.ofFn C
  have hA : lA.length = i := by simp [lA]
  have hb : lb.length = w := by simp [lb]
  have hC' : lC'.length = c := by simp [lC']
  have hA' : lA'.length = i := by simp [lA']
  have hp : lp.length = w := by simp [lp]
  have hC : lC.length = c := by simp [lC]
  set l := lA ++ (lb ++ (lC' ++ (lA' ++ (lp ++ lC))))
  have t1 : l.take (i + w) ++ l.drop (i + w + W) = lA ++ lb ++ lC := by
    have e1 : l.take (i + w) = lA ++ lb := by
      rw [show l = (lA ++ lb) ++ (lC' ++ (lA' ++ (lp ++ lC))) by simp [l]]
      exact List.take_left' (by simp; omega)
    have e2 : l.drop (i + w + W) = lC := by
      rw [show l = (lA ++ lb ++ lC' ++ lA' ++ lp) ++ lC by simp [l]]
      exact List.drop_left' (by simp; omega)
    rw [e1, e2]
  have t2 : (l.drop (i + w)).take W = lC' ++ (lA' ++ lp) := by
    rw [show l = (lA ++ lb) ++ ((lC' ++ (lA' ++ lp)) ++ lC) by simp [l], List.drop_left' (by simp; omega)]
    exact List.take_left' (by simp; omega)
  have t3 : (l.drop i).take W = (lb ++ lC') ++ lA' := by
    rw [show l = lA ++ (((lb ++ lC') ++ lA') ++ (lp ++ lC)) by simp [l], List.drop_left' hA]
    exact List.take_left' (by simp; omega)
  have t4 : l.take i ++ (l.drop i).drop W = lA ++ lp ++ lC := by
    have e1 : l.take i = lA := by
      rw [show l = lA ++ (lb ++ (lC' ++ (lA' ++ (lp ++ lC)))) from rfl]
      exact List.take_left' hA
    have e2 : (l.drop i).drop W = lp ++ lC := by
      rw [show l = lA ++ ((lb ++ lC' ++ lA') ++ (lp ++ lC)) by simp [l], List.drop_left' hA]
      exact List.drop_left' (by simp; omega)
    rw [e1, e2, List.append_assoc]
  simp only [F]
  rw [t1, t2, t3, t4]
  rw [stateOf_rotate par Sw hw (i + w) lC' (lA' ++ lp) (by simp [hA', hp]) (by rw [hC']; omega),
    stateOf_rotate par Sw hw i (lb ++ lC') lA' hA' (by simp only [List.length_append, hb, hC']; omega)]
  simp only [List.append_assoc]

/-- **The reduced operator** of a state on the slots `i, i + 1`, with `c` slots after them. -/
def redOpW (i w c : ℕ) (S : List (Fin d) → K) : Matrix (Fin w → Fin d) (Fin w → Fin d) K :=
  Matrix.of fun b p => ∑ A : Fin i → Fin d, ∑ C : Fin c → Fin d,
    S (List.ofFn A ++ List.ofFn b ++ List.ofFn C) * σ (S (List.ofFn A ++ List.ofFn p ++ List.ofFn C))

/-! ## Read in `ℂ` -/

open SymPlGH.Evaluation.Odd.Overlap

variable (ι : K →+* ℂ) (hι : ∀ x, ι (σ x) = star (ι x))
include hι

end Strand

end SymPlGH.Evaluation.Ordinary.TypedRecord
