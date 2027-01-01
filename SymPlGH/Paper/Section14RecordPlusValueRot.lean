module

public import SymPlGH.Paper.Section14RecordPlusValueOps2

/-!
# The rotation of a map through a box (Section 14.10, the maps of the system)

The value of the rotation `rotMap` of the interface is, on the indices of its strings, the composite of the cup of
`Q`, the map `G` beside the identity, the map `J` between identities, and the pairing of `Q^∨` (`rotOut_eqOn`), when
`G` goes from `U Q` to `Q J₀` and `J` from `J₀` to `Q^∨ R`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

/-- **The value of a rotation** of the map `G` through the map `J` at `k` letters `Q`, as the interface writes it. -/
def NVal.rotOut (k : ℕ) (G J : NVal) (Q : Word) : NVal :=
  ⟨G.src.take (G.src.length - k), J.tgt.drop k ++ WordNode.dualWord Q, fun o b' =>
    sumOver d Q fun z => sumOver d J.src fun u =>
      G.f (z ++ u) (b' ++ (o.drop (J.tgt.drop k).length).reverse) * J.f (z.reverse ++ o.take (J.tgt.drop k).length) u⟩

theorem take_app {a l : List ℕ} {n m : ℕ} (h : a.length = n) : (a ++ l).take (n + m) = a ++ l.take m := by
  subst h; simp [List.take_append]

theorem drop_app {a l : List ℕ} {n m : ℕ} (h : a.length = n) : (a ++ l).drop (n + m) = l.drop m := by
  subst h; simp [List.drop_append]

theorem delta_intro {W : Word} {y : List ℕ} (hy : Valid d W y) (F : List ℕ → ℂ) :
    F y = sumOver d W fun m => (if y = m then 1 else 0) * F m :=
  (sumOver_delta_l d W y hy F).symm

/-- **The rotation is the snake of cups, maps and pairings.** -/
theorem rotOut_eqOn (G J : NVal) (U Q J₀ R : Word) (hGs : G.src = U ++ Q) (hGt : G.tgt = Q ++ J₀)
    (hJs : J.src = J₀) (hJt : J.tgt = WordNode.dualWord Q ++ R) :
    NVal.EqOn d (NVal.rotOut d Q.length G J Q)
      (NVal.comp d (NVal.tensor (NVal.idOn U) (NVal.cupOf Q))
        (NVal.comp d (NVal.tensor G (NVal.idOn (WordNode.dualWord Q)))
          (NVal.comp d (NVal.tensor (NVal.idOn Q) (NVal.tensor J (NVal.idOn (WordNode.dualWord Q))))
            (NVal.tensor (NVal.capOf (WordNode.dualWord Q)) (NVal.idOn (R ++ WordNode.dualWord Q)))))) := by
  obtain ⟨gs, gt, gf⟩ := G
  obtain ⟨js, jt, jf⟩ := J
  dsimp only at hGs hGt hJs hJt
  subst hGs hGt hJt
  subst js
  have hQ : (WordNode.dualWord Q).length = Q.length := length_dualWord Q
  refine ⟨?_, ?_, ?_⟩
  · show (U ++ Q).take ((U ++ Q).length - Q.length) = U ++ []
    simp
  · show (WordNode.dualWord Q ++ R).drop Q.length ++ WordNode.dualWord Q = [] ++ (R ++ WordNode.dualWord Q)
    rw [← hQ, List.drop_left]; rfl
  intro o b ho hb
  change Valid d ((WordNode.dualWord Q ++ R).drop Q.length ++ WordNode.dualWord Q) o at ho
  change Valid d ((U ++ Q).take ((U ++ Q).length - Q.length)) b at hb
  try rw [← hQ, List.drop_left, hQ] at ho
  try rw [show (U ++ Q).length - Q.length = U.length by simp, List.take_left] at hb
  obtain ⟨rr, y, rfl, hrr, hy⟩ := valid_split d ho
  replace hrr : Valid d R rr := by
    have e : (WordNode.dualWord Q ++ R).drop Q.length = R := by rw [← hQ, List.drop_left]
    first | exact hrr | rwa [e] at hrr
  have lrr := valid_length hrr
  have ly := valid_length hy
  rw [hQ] at ly
  have hyr : Valid d Q y.reverse := by
    have := valid_dualWord_reverse hy; rwa [dualWord_dualWord] at this
  -- the left side
  show (sumOver d Q fun z => sumOver d J₀ fun u =>
      gf (z ++ u) (b ++ ((rr ++ y).drop ((WordNode.dualWord Q ++ R).drop Q.length).length).reverse) *
        jf (z.reverse ++ (rr ++ y).take ((WordNode.dualWord Q ++ R).drop Q.length).length) u) = _
  have lR : ((WordNode.dualWord Q ++ R).drop Q.length).length = rr.length := by
    simp [lrr, hQ]
  rw [lR, List.drop_left, List.take_left]
  -- the right side
  rw [NVal.comp_f_plus d (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf])]
  show _ = sumOver d (U ++ (Q ++ WordNode.dualWord Q)) _
  simp only [sumOver_app]
  rw [delta_intro d hb (fun u1 => sumOver d Q fun z => sumOver d J₀ fun u =>
    gf (z ++ u) (u1 ++ y.reverse) * jf (z.reverse ++ rr) u)]
  refine sumOver_congr d U fun u1 hu1 => ?_
  have lu1 := valid_length hu1
  rw [delta_intro d hyr (fun q1 => (if b = u1 then (1 : ℂ) else 0) * sumOver d Q fun z => sumOver d J₀ fun u =>
    gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr) u)]
  refine sumOver_congr d Q fun q1 hq1 => ?_
  have lq1 := valid_length hq1
  rw [delta_intro d (valid_dualWord_reverse hq1) (fun q2 => (if y.reverse = q1 then (1 : ℂ) else 0) *
    ((if b = u1 then (1 : ℂ) else 0) * sumOver d Q fun z => sumOver d J₀ fun u =>
      gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr) u))]
  refine sumOver_congr d _ fun q2 hq2 => ?_
  have lq2 := valid_length hq2
  rw [hQ] at lq2
  rw [NVal.comp_f_plus d (by simp [NVal.comp, NVal.tensor, NVal.idOn]), sumOver_mul_right']
  show _ = sumOver d ((Q ++ J₀) ++ WordNode.dualWord Q) _
  simp only [sumOver_app]
  conv_lhs => simp only [← sumOver_mul_left]
  refine sumOver_congr d Q fun z hz => sumOver_congr d J₀ fun u hu => ?_
  have lz := valid_length hz
  rw [delta_intro d hq2 (fun y2 => (if q1.reverse = q2 then (1 : ℂ) else 0) * ((if y.reverse = q1 then (1 : ℂ) else 0) *
    ((if b = u1 then (1 : ℂ) else 0) * (gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr) u))))]
  refine sumOver_congr d _ fun y2 hy2 => ?_
  have ly2 := valid_length hy2
  rw [hQ] at ly2
  rw [NVal.comp_f_plus d (by simp [NVal.comp, NVal.tensor, NVal.idOn, NVal.capOf, dualWord_dualWord]), sumOver_mul_right',
    sumOver_mul_right']
  show _ = sumOver d (Q ++ ((WordNode.dualWord Q ++ R) ++ WordNode.dualWord Q)) _
  simp only [sumOver_app]
  rw [delta_intro d hz (fun z' => (if q2 = y2 then (1 : ℂ) else 0) * ((if q1.reverse = q2 then (1 : ℂ) else 0) *
    ((if y.reverse = q1 then (1 : ℂ) else 0) * ((if b = u1 then (1 : ℂ) else 0) *
      (gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr) u)))))]
  refine sumOver_congr d Q fun z' hz' => ?_
  have lz' := valid_length hz'
  rw [delta_intro d (valid_dualWord_reverse hz) (fun p => (if z = z' then (1 : ℂ) else 0) *
    ((if q2 = y2 then (1 : ℂ) else 0) * ((if q1.reverse = q2 then (1 : ℂ) else 0) *
    ((if y.reverse = q1 then (1 : ℂ) else 0) * ((if b = u1 then (1 : ℂ) else 0) *
      (gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr) u))))))]
  refine sumOver_congr d _ fun p hp => ?_
  have lp := valid_length hp
  rw [hQ] at lp
  rw [delta_intro d hrr (fun rr' => (if z.reverse = p then (1 : ℂ) else 0) * ((if z = z' then (1 : ℂ) else 0) *
    ((if q2 = y2 then (1 : ℂ) else 0) * ((if q1.reverse = q2 then (1 : ℂ) else 0) *
    ((if y.reverse = q1 then (1 : ℂ) else 0) * ((if b = u1 then (1 : ℂ) else 0) *
      (gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr') u)))))))]
  refine sumOver_congr d R fun rr' hrr' => ?_
  have lrr' := valid_length hrr'
  rw [delta_intro d hy2 (fun y3 => (if rr = rr' then (1 : ℂ) else 0) * ((if z.reverse = p then (1 : ℂ) else 0) *
    ((if z = z' then (1 : ℂ) else 0) *
    ((if q2 = y2 then (1 : ℂ) else 0) * ((if q1.reverse = q2 then (1 : ℂ) else 0) *
    ((if y.reverse = q1 then (1 : ℂ) else 0) * ((if b = u1 then (1 : ℂ) else 0) *
      (gf (z ++ u) (u1 ++ q1) * jf (z.reverse ++ rr') u))))))))]
  refine sumOver_congr d _ fun y3 hy3 => ?_
  have ly3 := valid_length hy3
  rw [hQ] at ly3
  simp only [NVal.tensor_f, NVal.idOn, NVal.capOf, NVal.cupOf, List.length_nil, List.take_zero, List.drop_zero,
    List.length_append, hQ, length_dualWord, dualWord_dualWord, true_and]
  have lu := valid_length hu
  have lb := valid_length hb
  simp only [List.append_assoc]
  simp only [take_app lz', drop_app lz', List.take_left' lp, List.drop_left' lp, List.take_left' lz',
    List.drop_left' lz', take_app lp, drop_app lp, List.take_left' lrr', List.drop_left' lrr', take_app lz,
    drop_app lz, List.take_left' lu, List.drop_left' lu, List.take_left' lz, List.drop_left' lz, take_app lu1,
    drop_app lu1, List.take_left' lq1, List.drop_left' lq1, List.take_left' lu1, List.drop_left' lu1]
  rw [← lb, List.take_length, List.drop_length]
  have key : rr ++ y = rr' ++ y3 ↔ rr = rr' ∧ y = y3 :=
    ⟨fun h => List.append_inj h (by rw [lrr, lrr']), fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  simp only [key, true_and]
  by_cases e1 : b = u1
  swap
  · have e1' : ¬ u1 = b := fun h => e1 h.symm
    simp [e1, e1']
  subst e1
  by_cases e2 : q2 = y2
  swap
  · have e2' : ¬ y2 = q2 := fun h => e2 h.symm
    simp [e2, e2']
  subst e2
  by_cases e3 : z = z'
  swap
  · have e3' : ¬ z' = z := fun h => e3 h.symm
    simp [e3, e3']
  subst e3
  by_cases e4 : z.reverse = p
  swap
  · have e4' : ¬ p = z.reverse := fun h => e4 h.symm
    simp [e4, e4']
  subst e4
  by_cases e5 : rr = rr'
  swap
  · simp [e5]
  subst e5
  by_cases e6 : q2 = y3
  swap
  · have e6' : ¬ y3 = q2 := fun h => e6 h.symm
    simp [e6, e6']
  subst e6
  by_cases e7 : q1.reverse = q2
  swap
  · have e7' : ¬ q2 = q1.reverse := fun h => e7 h.symm
    simp [e7, e7']
  subst e7
  by_cases e8 : y.reverse = q1
  · subst e8; simp [mul_comm]
  · have e8' : ¬ y = q1.reverse := fun h => e8 (by rw [h, List.reverse_reverse])
    simp [e8, e8']

end SymPlGH.Paper.Section14Record
