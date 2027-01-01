module

public import SymPlGH.Paper.Section14CompositeBeta

/-!
# The value of the disc of the map of a rotated form: the composites (Section 14.10, Lemma 14.43)

Equations between values of composites used for the disc of the map of a rotated form.

* A map after a value, beside an identity, is the sum over the wires between them (`seq_f`, `seq0_f`).
* The cup of `X` beside the port followed by a map `F` from the port and `X` is `F` with the string `X` bent round
  (`rotBendV`, `rotBendV_f`); a wrap (C2) is of this form (`wrapV_eqOn`); a wrap by `X` round a wrap by `Y` is the wrap by
  `X Y`, the crossings with `X` followed by those with `Y` (`rotBendV_nest_eqOn`); a map before the cup slides into the
  bent map (`rotBendV_slide_eqOn`).
* Two maps on disjoint wires commute (`square_eqOn`).
* The crossings of two pairs of colour wires with a string satisfy the law of a concatenation when those of each pair
  do (`pairCross_append`).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Paper.Section14Composite

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record
open scoped BigOperators

section Entries

variable (d : ℕ → ℕ)

/-- **A value followed by a map beside an identity**: the sum over the wires `A` between them. -/
theorem seq0_f (E F : NVal) (X A : Word) (hEt : E.tgt = X ++ A) (hFs : F.src = A) {x b i : List ℕ}
    (vx : Valid d X x) :
    (NVal.comp d E (NVal.tensor (NVal.idOn X) F)).f (x ++ b) i =
      sumOver d A (fun a => E.f (x ++ a) i * F.f b a) := by
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, hEt, hFs])]
  rw [hEt, sumOver_app]
  have lx := valid_length vx
  have step : ∀ m1, Valid d X m1 → (sumOver d A fun a =>
      (NVal.tensor (NVal.idOn X) F).f (x ++ b) (m1 ++ a) * E.f (m1 ++ a) i) =
      (if x = m1 then 1 else 0) * sumOver d A (fun a => E.f (m1 ++ a) i * F.f b a) := by
    intro m1 vm
    have lm := valid_length vm
    rw [← sumOver_mul_left]
    refine sumOver_congr d A fun a _ => ?_
    simp only [NVal.tensor_f, NVal.idOn]
    rw [List.take_left' lx, List.drop_left' lx, List.take_left' lm, List.drop_left' lm]
    by_cases h : x = m1 <;> simp [h]; ring
  rw [sumOver_congr d X step, sumOver_delta_l d X x vx]

/-- **A value beside an identity followed by a map beside an identity**: the sum over the wires `A` between them. -/
theorem seq_f (E F : NVal) (X A Y : Word) (hEt : E.tgt = X ++ A) (hFs : F.src = A ++ Y) {x b i y : List ℕ}
    (vx : Valid d X x) (hi : i.length = E.src.length) (vy : Valid d Y y) :
    (NVal.comp d (NVal.tensor E (NVal.idOn Y)) (NVal.tensor (NVal.idOn X) F)).f (x ++ b) (i ++ y) =
      sumOver d A (fun a => E.f (x ++ a) i * F.f b (a ++ y)) := by
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, hEt, hFs])]
  have e : (NVal.tensor E (NVal.idOn Y)).tgt = X ++ (A ++ Y) := by simp [NVal.tensor, NVal.idOn, hEt]
  rw [e, sumOver_app]
  have lx := valid_length vx
  have ly := valid_length vy
  have step : ∀ m1, Valid d X m1 → (sumOver d (A ++ Y) fun m =>
      (NVal.tensor (NVal.idOn X) F).f (x ++ b) (m1 ++ m) * (NVal.tensor E (NVal.idOn Y)).f (m1 ++ m) (i ++ y)) =
      (if x = m1 then 1 else 0) * sumOver d A (fun a => E.f (m1 ++ a) i * F.f b (a ++ y)) := by
    intro m1 vm
    have lm := valid_length vm
    rw [sumOver_app, ← sumOver_mul_left]
    refine sumOver_congr d A fun a va => ?_
    have la := valid_length va
    have inner : ∀ z, Valid d Y z → (NVal.tensor (NVal.idOn X) F).f (x ++ b) (m1 ++ (a ++ z)) *
        (NVal.tensor E (NVal.idOn Y)).f (m1 ++ (a ++ z)) (i ++ y) =
        (if x = m1 then 1 else 0) * (E.f (m1 ++ a) i * F.f b (a ++ y)) * (if z = y then 1 else 0) := by
      intro z vz
      have lz := valid_length vz
      have l1 : (m1 ++ a).length = (E.tgt).length := by simp [hEt, lm, la]
      simp only [NVal.tensor_f, NVal.idOn]
      rw [List.take_left' lx, List.drop_left' lx, List.take_left' lm, List.drop_left' lm,
        ← List.append_assoc m1 a z, List.take_left' l1, List.drop_left' l1, List.take_left' hi, List.drop_left' hi]
      by_cases h1 : x = m1 <;> by_cases h2 : z = y <;> simp [h1, h2]
      ring
    rw [sumOver_congr d Y inner, sumOver_delta_r d Y y vy]
  rw [sumOver_congr d X step, sumOver_delta_l d X x vx]

/-- **A map with the string `X` bent round**: the cup of `X` beside the port, then the map beside `X^∨`. -/
def rotBendV (p X : Word) (F : NVal) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn p) (NVal.cupOf X)) (NVal.tensor F (NVal.idOn (WordNode.dualWord X)))

theorem rotBendV_src (p X : Word) (F : NVal) : (rotBendV d p X F).src = p := by simp [rotBendV, NVal.comp, NVal.tensor, NVal.idOn, NVal.cupOf]

theorem rotBendV_tgt (p X : Word) (F : NVal) : (rotBendV d p X F).tgt = F.tgt ++ WordNode.dualWord X := by
  simp [rotBendV, NVal.comp, NVal.tensor, NVal.idOn]

/-- **The entries of a bent map**: those of the map, with the indices of `X^∨` reversed onto `X`. -/
theorem rotBendV_f (p X : Word) (F : NVal) (hFs : F.src = p ++ X) {q r i : List ℕ} (hq : q.length = F.tgt.length)
    (vr : Valid d (WordNode.dualWord X) r) (vi : Valid d p i) :
    (rotBendV d p X F).f (q ++ r) i = F.f q (i ++ r.reverse) := by
  unfold rotBendV
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hFs])]
  have e : (NVal.tensor (NVal.idOn p) (NVal.cupOf X)).tgt = (p ++ X) ++ WordNode.dualWord X := by
    simp [NVal.tensor, NVal.idOn, NVal.cupOf]
  rw [e, sumOver_app, sumOver_app]
  have li := valid_length vi
  have lr := valid_length vr
  have hX : (WordNode.dualWord X).length = X.length := length_dualWord X
  have vrr : Valid d X r.reverse := by
    have := valid_dualWord_reverse vr
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  have step : ∀ m1, Valid d p m1 → (sumOver d X fun m2 => sumOver d (WordNode.dualWord X) fun m3 =>
      (NVal.tensor F (NVal.idOn (WordNode.dualWord X))).f (q ++ r) (m1 ++ m2 ++ m3) *
        (NVal.tensor (NVal.idOn p) (NVal.cupOf X)).f (m1 ++ m2 ++ m3) i) =
      (if i = m1 then 1 else 0) * F.f q (m1 ++ r.reverse) := by
    intro m1 vm
    have lm := valid_length vm
    have step2 : ∀ m2, Valid d X m2 → (sumOver d (WordNode.dualWord X) fun m3 =>
        (NVal.tensor F (NVal.idOn (WordNode.dualWord X))).f (q ++ r) (m1 ++ m2 ++ m3) *
          (NVal.tensor (NVal.idOn p) (NVal.cupOf X)).f (m1 ++ m2 ++ m3) i) =
        (if r.reverse = m2 then 1 else 0) * ((if i = m1 then 1 else 0) * F.f q (m1 ++ m2)) := by
      intro m2 vm2
      have lm2 := valid_length vm2
      have inner : ∀ m3, Valid d (WordNode.dualWord X) m3 →
          (NVal.tensor F (NVal.idOn (WordNode.dualWord X))).f (q ++ r) (m1 ++ m2 ++ m3) *
            (NVal.tensor (NVal.idOn p) (NVal.cupOf X)).f (m1 ++ m2 ++ m3) i =
          (if r.reverse = m2 then 1 else 0) * ((if i = m1 then 1 else 0) * F.f q (m1 ++ m2)) *
            (if m3 = r then 1 else 0) := by
        intro m3 vm3
        have lm3 := valid_length vm3
        have l12 : (m1 ++ m2).length = F.src.length := by simp [hFs, lm, lm2]
        simp only [NVal.tensor_f, NVal.idOn, NVal.cupOf]
        rw [List.take_left' hq, List.drop_left' hq, List.take_left' l12, List.drop_left' l12,
          List.append_assoc, List.take_left' lm, List.drop_left' lm]
        rw [List.take_of_length_le (show i.length ≤ p.length by omega),
          List.drop_of_length_le (show i.length ≤ p.length by omega)]
        rw [List.take_left' lm2, List.drop_left' lm2]
        by_cases h1 : m3 = r
        · rw [h1]
          have e2 : (r = m2.reverse) ↔ (r.reverse = m2) :=
            ⟨fun h => by rw [h, List.reverse_reverse], fun h => by rw [← h, List.reverse_reverse]⟩
          by_cases h2 : r.reverse = m2 <;> by_cases h3 : i = m1 <;> simp [h2, h3, e2, eq_comm]
          all_goals intro h; exact absurd h.symm h3
        · simp [h1]
          intro _ _ h; exact absurd h.symm h1
      rw [sumOver_congr d _ inner, sumOver_delta_r d _ r vr]
    rw [sumOver_congr d X step2, sumOver_delta_l d X _ vrr]
  rw [sumOver_congr d p step, sumOver_delta_l d p i vi]

/-- **A map beside an identity followed by a value beside an identity**, the other way round: the sum over the wires
`A` between them. -/
theorem seq'_f (E F : NVal) (X A Y : Word) (hEs : E.src = X ++ A) (hFt : F.tgt = A ++ Y) {e y x b : List ℕ}
    (he : e.length = E.tgt.length) (vy : Valid d Y y) (vx : Valid d X x) :
    (NVal.comp d (NVal.tensor (NVal.idOn X) F) (NVal.tensor E (NVal.idOn Y))).f (e ++ y) (x ++ b) =
      sumOver d A (fun a => E.f e (x ++ a) * F.f (a ++ y) b) := by
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, hEs, hFt])]
  have e0 : (NVal.tensor (NVal.idOn X) F).tgt = X ++ (A ++ Y) := by simp [NVal.tensor, NVal.idOn, hFt]
  rw [e0, sumOver_app]
  have lx := valid_length vx
  have ly := valid_length vy
  have step : ∀ m1, Valid d X m1 → (sumOver d (A ++ Y) fun m =>
      (NVal.tensor E (NVal.idOn Y)).f (e ++ y) (m1 ++ m) * (NVal.tensor (NVal.idOn X) F).f (m1 ++ m) (x ++ b)) =
      (if x = m1 then 1 else 0) * sumOver d A (fun a => E.f e (m1 ++ a) * F.f (a ++ y) b) := by
    intro m1 vm
    have lm := valid_length vm
    rw [sumOver_app, ← sumOver_mul_left]
    refine sumOver_congr d A fun a va => ?_
    have la := valid_length va
    have inner : ∀ z, Valid d Y z → (NVal.tensor E (NVal.idOn Y)).f (e ++ y) (m1 ++ (a ++ z)) *
        (NVal.tensor (NVal.idOn X) F).f (m1 ++ (a ++ z)) (x ++ b) =
        (if x = m1 then 1 else 0) * (E.f e (m1 ++ a) * F.f (a ++ y) b) * (if z = y then 1 else 0) := by
      intro z vz
      have l1 : (m1 ++ a).length = (E.src).length := by simp [hEs, lm, la]
      simp only [NVal.tensor_f, NVal.idOn]
      rw [List.take_left' he, List.drop_left' he, ← List.append_assoc m1 a z, List.take_left' l1,
        List.drop_left' l1, List.append_assoc, List.take_left' lm, List.drop_left' lm, List.take_left' lx,
        List.drop_left' lx]
      by_cases h1 : x = m1
      · subst h1
        by_cases h2 : z = y
        · subst h2; simp
        · have h2' : ¬ y = z := fun h => h2 h.symm
          simp [h2, h2']
      · have h1' : ¬ m1 = x := fun h => h1 h.symm
        simp [h1, h1']
    rw [sumOver_congr d Y inner, sumOver_delta_r d Y y vy]
  rw [sumOver_congr d X step, sumOver_delta_l d X x vx]

/-- **A wrap (C2) is a bent map**: the crossings, then the disc inside beside `X`, with `X` bent round. -/
theorem wrapV_eqOn (p X : Word) (C χ T : NVal) (hC : NVal.EqOn d C (NVal.cupOf X)) (hχs : χ.src = p ++ X)
    (hχt : χ.tgt = X ++ T.src) :
    NVal.EqOn d (NVal.comp d (NVal.tensor (NVal.idOn p) C) (NVal.comp d (NVal.tensor χ (NVal.idOn (WordNode.dualWord X)))
        (NVal.tensor (NVal.idOn X) (NVal.tensor T (NVal.idOn (WordNode.dualWord X))))))
      (rotBendV d p X (NVal.comp d χ (NVal.tensor (NVal.idOn X) T))) := by
  unfold rotBendV
  refine NVal.EqOn.comp (NVal.EqOn.tensor (NVal.EqOn.refl _) hC) ?_ ?_
  · rw [← NVal.tensor_assoc_eq]
    exact (tensor_comp_idOn_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hχt])).symm
  · have := hC.2.1
    simp only [NVal.cupOf] at this
    simp [NVal.tensor, NVal.idOn, NVal.comp, this, hχs]

/-- **A wrap by `X` round a wrap by `Y` is the wrap by `X Y`**: the crossings with `X`, then those with `Y`. -/
theorem rotBendV_nest_eqOn (p X Y : Word) (χ F : NVal) (hχs : χ.src = p ++ X) (hχt : χ.tgt = X ++ p)
    (hFs : F.src = p ++ Y) :
    NVal.EqOn d (rotBendV d p X (NVal.comp d χ (NVal.tensor (NVal.idOn X) (rotBendV d p Y F))))
      (rotBendV d p (X ++ Y) (NVal.comp d (NVal.tensor χ (NVal.idOn Y)) (NVal.tensor (NVal.idOn X) F))) := by
  have hdXY : WordNode.dualWord (X ++ Y) = WordNode.dualWord Y ++ WordNode.dualWord X := WordNode.dualWord_append X Y
  refine ⟨by simp [rotBendV_src], by simp [rotBendV_tgt, NVal.comp, NVal.tensor, NVal.idOn, hdXY], fun o i ho hi => ?_⟩
  rw [rotBendV_src] at hi
  have ho' : Valid d (X ++ ((F.tgt ++ WordNode.dualWord Y) ++ WordNode.dualWord X)) o := by
    simpa [rotBendV_tgt, NVal.comp, NVal.tensor, NVal.idOn] using ho
  obtain ⟨x, o1, rfl, vx, vo1⟩ := valid_split d ho'
  obtain ⟨o2, r1, rfl, vo2, vr1⟩ := valid_split d vo1
  obtain ⟨q, r2, rfl, vq, vr2⟩ := valid_split d vo2
  have lq := valid_length vq
  have vrr1 : Valid d X r1.reverse := by
    have := valid_dualWord_reverse vr1
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  have vrr2 : Valid d Y r2.reverse := by
    have := valid_dualWord_reverse vr2
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  have hil : (i ++ r1.reverse).length = χ.src.length := by
    rw [hχs]; simp [valid_length hi, valid_length vrr1]
  -- the nested side
  have e1 : (rotBendV d p X (NVal.comp d χ (NVal.tensor (NVal.idOn X) (rotBendV d p Y F)))).f
      (x ++ (q ++ r2) ++ r1) i = sumOver d p (fun a => χ.f (x ++ a) (i ++ r1.reverse) * F.f q (a ++ r2.reverse)) := by
    rw [rotBendV_f d p X _ (by simp [NVal.comp, hχs]) (by simp [NVal.comp, NVal.tensor, NVal.idOn, rotBendV_tgt,
      valid_length vx, lq, valid_length vr2]) vr1 hi]
    rw [seq0_f d χ _ X p hχt (rotBendV_src d p Y F) vx]
    refine sumOver_congr d p fun a va => ?_
    rw [rotBendV_f d p Y F hFs lq vr2 va]
  -- the single side
  have vr21 : Valid d (WordNode.dualWord Y ++ WordNode.dualWord X) (r2 ++ r1) :=
    valid_append_iff.mpr ⟨_, _, rfl, vr2, vr1⟩
  have e2 : (rotBendV d p (X ++ Y) (NVal.comp d (NVal.tensor χ (NVal.idOn Y)) (NVal.tensor (NVal.idOn X) F))).f
      (x ++ q ++ (r2 ++ r1)) i = sumOver d p (fun a => χ.f (x ++ a) (i ++ r1.reverse) * F.f q (a ++ r2.reverse)) := by
    rw [rotBendV_f d p (X ++ Y) _ (by simp [NVal.comp, NVal.tensor, NVal.idOn, hχs])
      (by simp [NVal.comp, NVal.tensor, NVal.idOn, valid_length vx, lq]) (by rw [hdXY]; exact vr21) hi]
    rw [List.reverse_append, ← List.append_assoc]
    exact seq_f d χ F X p Y hχt hFs vx hil vrr2
  have o1 : x ++ (q ++ r2 ++ r1) = x ++ (q ++ r2) ++ r1 := by simp
  have o2 : x ++ (q ++ r2 ++ r1) = x ++ q ++ (r2 ++ r1) := by simp
  conv_lhs => rw [o1]
  conv_rhs => rw [o2]
  rw [e1, e2]

/-- **A map before the cup slides into the bent map.** -/
theorem rotBendV_slide_eqOn (U p X : Word) (I F : NVal) (hIs : I.src = U) (hIt : I.tgt = p) (hFs : F.src = p ++ X) :
    NVal.EqOn d (NVal.comp d I (rotBendV d p X F)) (rotBendV d U X (NVal.comp d (NVal.tensor I (NVal.idOn X)) F)) := by
  refine ⟨by simp [NVal.comp, rotBendV_src, hIs], by simp [NVal.comp, rotBendV_tgt], fun o i ho hi => ?_⟩
  have ho' : Valid d (F.tgt ++ WordNode.dualWord X) o := by simpa [NVal.comp, rotBendV_tgt] using ho
  have hi' : Valid d U i := by simpa [NVal.comp, hIs] using hi
  obtain ⟨q, r, rfl, vq, vr⟩ := valid_split d ho'
  have lq := valid_length vq
  have vrr : Valid d X r.reverse := by
    have := valid_dualWord_reverse vr
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  rw [rotBendV_f d U X _ (by simp [NVal.comp, NVal.tensor, NVal.idOn, hIs]) (by simp [NVal.comp, lq]) vr hi']
  rw [NVal.comp_f_plus d (by rw [rotBendV_src, hIt]), NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, hIt, hFs])]
  rw [hIt]
  have e : (NVal.tensor I (NVal.idOn X)).tgt = p ++ X := by simp [NVal.tensor, NVal.idOn, hIt]
  rw [e, sumOver_app]
  refine sumOver_congr d p fun m vm => ?_
  rw [rotBendV_f d p X F hFs lq vr vm]
  have lm := valid_length vm
  have li := valid_length hi'
  have inner : ∀ z, Valid d X z → F.f q (m ++ z) * (NVal.tensor I (NVal.idOn X)).f (m ++ z) (i ++ r.reverse) =
      F.f q (m ++ r.reverse) * I.f m i * (if z = r.reverse then 1 else 0) := by
    intro z vz
    simp only [NVal.tensor_f, NVal.idOn]
    rw [hIt, hIs, List.take_left' lm, List.drop_left' lm, List.take_left' li, List.drop_left' li]
    by_cases h : z = r.reverse
    · subst h; simp
    · simp [h]
  rw [sumOver_congr d X inner, sumOver_delta_r d X _ vrr]

/-- **Two maps on disjoint wires commute.** -/
theorem square_eqOn (u v : NVal) :
    NVal.EqOn d (NVal.comp d (NVal.tensor (NVal.idOn u.src) v) (NVal.tensor u (NVal.idOn v.tgt)))
      (NVal.comp d (NVal.tensor u (NVal.idOn v.src)) (NVal.tensor (NVal.idOn u.tgt) v)) := by
  refine (NVal.interchange_eqOn _ _ _ _ rfl rfl).trans ?_
  refine (NVal.EqOn.tensor (comp_idOn_left u) (comp_idOn_right v)).trans ?_
  refine NVal.EqOn.symm ((NVal.interchange_eqOn _ _ _ _ rfl rfl).trans ?_)
  exact NVal.EqOn.tensor (comp_idOn_right u) (comp_idOn_left v)

theorem sum4_swap_rot (A B C E : Word) (F : List ℕ → List ℕ → List ℕ → List ℕ → ℂ) :
    (sumOver d A fun a => sumOver d B fun b => sumOver d C fun c => sumOver d E fun e => F a b c e) =
      sumOver d C fun c => sumOver d E fun e => sumOver d A fun a => sumOver d B fun b => F a b c e := by
  calc _ = sumOver d A (fun a => sumOver d C fun c => sumOver d B fun b => sumOver d E fun e => F a b c e) :=
        sumOver_congr d A fun a _ => sumOver_comm d B C (fun b c => sumOver d E fun e => F a b c e)
    _ = sumOver d C (fun c => sumOver d A fun a => sumOver d B fun b => sumOver d E fun e => F a b c e) :=
        sumOver_comm d A C (fun a c => sumOver d B fun b => sumOver d E fun e => F a b c e)
    _ = sumOver d C (fun c => sumOver d A fun a => sumOver d E fun e => sumOver d B fun b => F a b c e) :=
        sumOver_congr d C fun c _ => sumOver_congr d A fun a _ => sumOver_comm d B E (fun b e => F a b c e)
    _ = _ := sumOver_congr d C fun c _ => sumOver_comm d A E (fun a e => sumOver d B fun b => F a b c e)

/-- **The crossings of two pairs of colour wires with a string**: the right pair `CR` after the left pair `CL`. -/
def pairCrossV (CR CL : Word) (f g : NVal) : NVal :=
  NVal.comp d (NVal.tensor (NVal.idOn CR) g) (NVal.tensor f (NVal.idOn CL))

theorem pairCrossV_src (CR CL : Word) (f g : NVal) : (pairCrossV d CR CL f g).src = CR ++ g.src := by
  simp [pairCrossV, NVal.comp, NVal.tensor, NVal.idOn]

theorem pairCrossV_tgt (CR CL : Word) (f g : NVal) : (pairCrossV d CR CL f g).tgt = f.tgt ++ CL := by
  simp [pairCrossV, NVal.comp, NVal.tensor, NVal.idOn]

/-- **The crossings of two pairs of colour wires satisfy the law of a concatenation** when those of each pair do. -/
theorem pairCross_append (CR CL X1 X2 : Word) (f1 f2 f12 g1 g2 g12 : NVal)
    (hf1s : f1.src = CR ++ X1) (hf1t : f1.tgt = X1 ++ CR) (hf2s : f2.src = CR ++ X2) (hf2t : f2.tgt = X2 ++ CR)
    (hg1s : g1.src = CL ++ X1) (hg1t : g1.tgt = X1 ++ CL) (hg2s : g2.src = CL ++ X2) (hg2t : g2.tgt = X2 ++ CL)
    (hf : NVal.EqOn d f12 (NVal.comp d (NVal.tensor f1 (NVal.idOn X2)) (NVal.tensor (NVal.idOn X1) f2)))
    (hg : NVal.EqOn d g12 (NVal.comp d (NVal.tensor g1 (NVal.idOn X2)) (NVal.tensor (NVal.idOn X1) g2))) :
    NVal.EqOn d (pairCrossV d CR CL f12 g12)
      (NVal.comp d (NVal.tensor (pairCrossV d CR CL f1 g1) (NVal.idOn X2))
        (NVal.tensor (NVal.idOn X1) (pairCrossV d CR CL f2 g2))) := by
  obtain ⟨hfs, hft, hff⟩ := hf
  obtain ⟨hgs, hgt, hgf⟩ := hg
  have f12s : f12.src = CR ++ (X1 ++ X2) := by rw [hfs]; simp [NVal.comp, NVal.tensor, NVal.idOn, hf1s]
  have f12t : f12.tgt = (X1 ++ X2) ++ CR := by rw [hft]; simp [NVal.comp, NVal.tensor, NVal.idOn, hf2t]
  have g12s : g12.src = CL ++ (X1 ++ X2) := by rw [hgs]; simp [NVal.comp, NVal.tensor, NVal.idOn, hg1s]
  have g12t : g12.tgt = (X1 ++ X2) ++ CL := by rw [hgt]; simp [NVal.comp, NVal.tensor, NVal.idOn, hg2t]
  refine ⟨by simp [pairCrossV_src, NVal.comp, NVal.tensor, NVal.idOn, g12s, hg1s],
    by simp [pairCrossV_tgt, NVal.comp, NVal.tensor, NVal.idOn, f12t, hf2t], fun o i ho hi => ?_⟩
  rw [pairCrossV_tgt, f12t] at ho
  rw [pairCrossV_src, g12s] at hi
  obtain ⟨x1, o1, rfl, vx1, vo1⟩ := valid_split d (show Valid d (X1 ++ (X2 ++ (CR ++ CL))) o by simpa using ho)
  obtain ⟨x2, o2, rfl, vx2, vo2⟩ := valid_split d vo1
  obtain ⟨cr, cl, rfl, vcr, vcl⟩ := valid_split d vo2
  obtain ⟨cr0, i1, rfl, vcr0, vi1⟩ := valid_split d hi
  obtain ⟨cl0, i2, rfl, vcl0, vi2⟩ := valid_split d vi1
  obtain ⟨y1, y2, rfl, vy1, vy2⟩ := valid_split d vi2
  -- the left side: the crossings with `X1 X2`
  have eL : (pairCrossV d CR CL f12 g12).f (x1 ++ (x2 ++ (cr ++ cl))) (cr0 ++ (cl0 ++ (y1 ++ y2))) =
      sumOver d X1 fun m1 => sumOver d X2 fun m2 => sumOver d CR fun c => sumOver d CL fun c' =>
        f1.f (x1 ++ c) (cr0 ++ m1) * f2.f (x2 ++ cr) (c ++ m2) *
          (g1.f (m1 ++ c') (cl0 ++ y1) * g2.f (m2 ++ cl) (c' ++ y2)) := by
    unfold pairCrossV
    rw [show x1 ++ (x2 ++ (cr ++ cl)) = (x1 ++ x2 ++ cr) ++ cl by simp]
    rw [seq'_f d f12 g12 CR (X1 ++ X2) CL f12s g12t (by simp [f12t, valid_length vx1, valid_length vx2,
      valid_length vcr]) vcl vcr0, sumOver_app]
    refine sumOver_congr d X1 fun m1 vm1 => sumOver_congr d X2 fun m2 vm2 => ?_
    have lm1 := valid_length vm1
    rw [hff _ _ (by rw [f12t]; exact valid_append_iff.mpr ⟨_, _, rfl, valid_append_iff.mpr ⟨_, _, rfl, vx1, vx2⟩, vcr⟩)
      (by rw [f12s]; exact valid_append_iff.mpr ⟨_, _, rfl, vcr0, valid_append_iff.mpr ⟨_, _, rfl, vm1, vm2⟩⟩)]
    rw [hgf _ _ (by rw [g12t]; exact valid_append_iff.mpr ⟨_, _, rfl, valid_append_iff.mpr ⟨_, _, rfl, vm1, vm2⟩, vcl⟩)
      (by rw [g12s]; exact valid_append_iff.mpr ⟨_, _, rfl, vcl0, valid_append_iff.mpr ⟨_, _, rfl, vy1, vy2⟩⟩)]
    rw [show x1 ++ x2 ++ cr = x1 ++ (x2 ++ cr) by simp, show cr0 ++ (m1 ++ m2) = (cr0 ++ m1) ++ m2 by simp,
      seq_f d f1 f2 X1 CR X2 hf1t hf2s vx1 (by simp [hf1s, valid_length vcr0, lm1]) vm2]
    rw [show m1 ++ m2 ++ cl = m1 ++ (m2 ++ cl) by simp, show cl0 ++ (y1 ++ y2) = (cl0 ++ y1) ++ y2 by simp,
      seq_f d g1 g2 X1 CL X2 hg1t hg2s vm1 (by simp [hg1s, valid_length vcl0, valid_length vy1]) vy2]
    rw [Section14Record.sumOver_mul_right' d]
    refine sumOver_congr d CR fun c _ => ?_
    rw [← sumOver_mul_left]
  -- the right side: the crossings with `X1`, then with `X2`
  have eR : (NVal.comp d (NVal.tensor (pairCrossV d CR CL f1 g1) (NVal.idOn X2))
        (NVal.tensor (NVal.idOn X1) (pairCrossV d CR CL f2 g2))).f (x1 ++ (x2 ++ (cr ++ cl)))
        (cr0 ++ (cl0 ++ (y1 ++ y2))) =
      sumOver d CR fun c => sumOver d CL fun c' => sumOver d X1 fun m1 => sumOver d X2 fun m2 =>
        f1.f (x1 ++ c) (cr0 ++ m1) * g1.f (m1 ++ c') (cl0 ++ y1) *
          (f2.f (x2 ++ cr) (c ++ m2) * g2.f (m2 ++ cl) (c' ++ y2)) := by
    rw [show cr0 ++ (cl0 ++ (y1 ++ y2)) = (cr0 ++ (cl0 ++ y1)) ++ y2 by simp]
    rw [seq_f d (pairCrossV d CR CL f1 g1) (pairCrossV d CR CL f2 g2) X1 (CR ++ CL) X2
      (by simp [pairCrossV_tgt, hf1t]) (by simp [pairCrossV_src, hg2s])
      vx1 (by simp [pairCrossV_src, hg1s, valid_length vcr0, valid_length vcl0, valid_length vy1]) vy2, sumOver_app]
    refine sumOver_congr d CR fun c vc => sumOver_congr d CL fun c' vc' => ?_
    unfold pairCrossV
    rw [show x1 ++ (c ++ c') = (x1 ++ c) ++ c' by simp,
      seq'_f d f1 g1 CR X1 CL hf1s hg1t (by simp [hf1t, valid_length vx1, valid_length vc]) vc' vcr0]
    rw [show c ++ c' ++ y2 = c ++ (c' ++ y2) by simp, show x2 ++ (cr ++ cl) = (x2 ++ cr) ++ cl by simp,
      seq'_f d f2 g2 CR X2 CL hf2s hg2t (by simp [hf2t, valid_length vx2, valid_length vcr]) vcl vc]
    rw [Section14Record.sumOver_mul_right' d]
    refine sumOver_congr d X1 fun m1 _ => ?_
    rw [← sumOver_mul_left]
  rw [eL, eR]
  -- reorder the four sums
  rw [sum4_swap_rot d X1 X2 CR CL]
  refine sumOver_congr d CR fun c _ => sumOver_congr d CL fun c' _ => sumOver_congr d X1 fun m1 _ =>
    sumOver_congr d X2 fun m2 _ => by ring

/-- **The law of a concatenation** for a family of crossings of the wires `C` with strings, on strings with the
property `old`. -/
def AppLaw (C : Word) (f : Word → NVal) (old : Word → Prop) : Prop :=
  (∀ Y, (f Y).src = C ++ Y ∧ (f Y).tgt = Y ++ C) ∧
    ∀ Y₁ Y₂, old Y₁ → old Y₂ →
      NVal.EqOn d (f (Y₁ ++ Y₂)) (NVal.comp d (NVal.tensor (f Y₁) (NVal.idOn Y₂)) (NVal.tensor (NVal.idOn Y₁) (f Y₂)))

theorem appLaw_pairCross {CR CL : Word} {f g : Word → NVal} {old : Word → Prop} (hf : AppLaw d CR f old)
    (hg : AppLaw d CL g old) : AppLaw d (CR ++ CL) (fun Y => pairCrossV d CR CL (f Y) (g Y)) old := by
  refine ⟨fun Y => ⟨by simp [pairCrossV_src, (hg.1 Y).1], by simp [pairCrossV_tgt, (hf.1 Y).2]⟩,
    fun Y₁ Y₂ h₁ h₂ => ?_⟩
  exact pairCross_append d CR CL Y₁ Y₂ (f Y₁) (f Y₂) (f (Y₁ ++ Y₂)) (g Y₁) (g Y₂) (g (Y₁ ++ Y₂))
    (hf.1 Y₁).1 (hf.1 Y₁).2 (hf.1 Y₂).1 (hf.1 Y₂).2 (hg.1 Y₁).1 (hg.1 Y₁).2 (hg.1 Y₂).1 (hg.1 Y₂).2
    (hf.2 Y₁ Y₂ h₁ h₂) (hg.2 Y₁ Y₂ h₁ h₂)

theorem appLaw_idOn (old : Word → Prop) : AppLaw d [] (fun Y => NVal.idOn Y) old := by
  refine ⟨fun Y => ⟨rfl, by simp [NVal.idOn]⟩, fun Y₁ Y₂ _ _ => ?_⟩
  show NVal.EqOn d (NVal.idOn (Y₁ ++ Y₂))
    (NVal.comp d (NVal.tensor (NVal.idOn Y₁) (NVal.idOn Y₂)) (NVal.tensor (NVal.idOn Y₁) (NVal.idOn Y₂)))
  refine NVal.EqOn.symm ((NVal.interchange_eqOn _ _ _ _ rfl rfl).trans ?_)
  refine (NVal.EqOn.tensor (comp_idOn_right' (NVal.idOn Y₁) rfl) (comp_idOn_left' (NVal.idOn Y₂) rfl)).trans ?_
  exact tensor_idOn_eqOn Y₁ Y₂

theorem rotBendV_congr {p X : Word} {F F' : NVal} (hFs : F.src = p ++ X) (h : NVal.EqOn d F F') :
    NVal.EqOn d (rotBendV d p X F) (rotBendV d p X F') := by
  unfold rotBendV
  exact NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor h (NVal.EqOn.refl _))
    (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, hFs])

/-- **The value of nested wraps**: the cup of the string of each `q`, the crossings `χ q`, the value inside, the first
outermost. -/
def wrapsV (p : Word) {ι : Type} (X : ι → Word) (χ cupv : ι → NVal) (T : NVal) : List ι → NVal
  | [] => T
  | q :: D => NVal.comp d (NVal.tensor (NVal.idOn p) (cupv q))
      (NVal.comp d (NVal.tensor (χ q) (NVal.idOn (WordNode.dualWord (X q))))
        (NVal.tensor (NVal.idOn (X q)) (NVal.tensor (wrapsV p X χ cupv T D) (NVal.idOn (WordNode.dualWord (X q))))))

theorem wrapsV_src (p : Word) {ι : Type} (X : ι → Word) (χ cupv : ι → NVal) (T : NVal) (hT : T.src = p) :
    ∀ D : List ι, (∀ q ∈ D, (cupv q).src = []) → (wrapsV d p X χ cupv T D).src = p
  | [], _ => hT
  | q :: _, hc => by simp [wrapsV, NVal.comp, NVal.tensor, NVal.idOn, hc q List.mem_cons_self]

theorem old_flatten {ι : Type} (X : ι → Word) (old : Word → Prop)
    (hold : ∀ D₁ D₂ : List ι, old (D₁.map X).flatten → old (D₂.map X).flatten → old ((D₁ ++ D₂).map X).flatten) :
    ∀ (q : ι) (D : List ι), (∀ q' ∈ q :: D, old (X q')) → old ((q :: D).map X).flatten
  | q, [], h1 => by simpa using h1 q List.mem_cons_self
  | q, q' :: D, h1 => by
      simpa using hold [q] (q' :: D) (by simpa using h1 q List.mem_cons_self)
        (old_flatten X old hold q' D fun r hr => h1 r (List.mem_cons_of_mem _ hr))

/-- **Nested wraps are one wrap** by the concatenation of the strings, its crossings those of the law. -/
theorem wrapsV_eqOn (p : Word) {ι : Type} (X : ι → Word) (χ cupv : ι → NVal) (T : NVal) (hT : T.src = p)
    (B : Word → NVal) (old : Word → Prop) (hB : AppLaw d p B old)
    (hold : ∀ D₁ D₂ : List ι, old (D₁.map X).flatten → old (D₂.map X).flatten → old ((D₁ ++ D₂).map X).flatten)
    : ∀ (q : ι) (D : List ι),
      (∀ q' ∈ q :: D, NVal.EqOn d (χ q') (B (X q')) ∧ old (X q') ∧ NVal.EqOn d (cupv q') (NVal.cupOf (X q'))) →
      NVal.EqOn d (wrapsV d p X χ cupv T (q :: D))
      (rotBendV d p ((q :: D).map X).flatten (NVal.comp d (B ((q :: D).map X).flatten)
        (NVal.tensor (NVal.idOn ((q :: D).map X).flatten) T)))
  | q, [], hq => by
      obtain ⟨hχ, -, hc⟩ := hq q List.mem_cons_self
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
      refine (wrapV_eqOn d p (X q) (cupv q) (χ q) T hc (hχ.1.trans (hB.1 _).1) (by rw [hχ.2.1, (hB.1 _).2, hT])).trans ?_
      exact rotBendV_congr d (by simp [NVal.comp, hχ.1, (hB.1 _).1])
        (NVal.EqOn.comp hχ (NVal.EqOn.refl _) (by simp [NVal.tensor, NVal.idOn, hχ.2.1, (hB.1 _).2, hT]))
  | q, q' :: D, hq => by
      obtain ⟨hχ, hoq, hc⟩ := hq q List.mem_cons_self
      have hq' : ∀ r ∈ q' :: D, NVal.EqOn d (χ r) (B (X r)) ∧ old (X r) ∧ NVal.EqOn d (cupv r) (NVal.cupOf (X r)) :=
        fun r hr => hq r (List.mem_cons_of_mem _ hr)
      have ih := wrapsV_eqOn p X χ cupv T hT B old hB hold q' D hq'
      set Xr := ((q' :: D).map X).flatten with hXr
      have hor : old Xr := old_flatten X old hold q' D fun r hr => (hq' r hr).2.1
      have eX : ((q :: q' :: D).map X).flatten = X q ++ Xr := by simp [hXr]
      rw [eX]
      have hχs : (χ q).src = p ++ X q := hχ.1.trans (hB.1 _).1
      have hχt : (χ q).tgt = X q ++ p := hχ.2.1.trans (hB.1 _).2
      have hWs := wrapsV_src d p X χ cupv T hT (q' :: D) (fun r hr => by rw [(hq' r hr).2.2.1]; rfl)
      have hBr := hB.1 Xr
      -- the outer wrap
      refine (wrapV_eqOn d p (X q) (cupv q) (χ q) _ hc hχs (by rw [hχt, hWs])).trans ?_
      refine (rotBendV_congr d (by simp [NVal.comp, hχs]) (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.tensor (NVal.EqOn.refl _) ih)
        (by simp [NVal.tensor, NVal.idOn, hχt, hWs]))).trans ?_
      refine (rotBendV_nest_eqOn d p (X q) Xr (χ q) _ hχs hχt
        (by simp [NVal.comp, NVal.tensor, hBr.1])).trans ?_
      refine rotBendV_congr d (by simp [NVal.comp, NVal.tensor, NVal.idOn, hχs]) ?_
      -- the crossings with `X q`, then with the rest, are those with the concatenation
      refine (NVal.EqOn.comp (NVal.EqOn.refl _) (idOn_tensor_comp_eqOn (X q) _ _
        (by simp [NVal.tensor, NVal.idOn, hBr.2, hT])) (by simp [NVal.tensor, NVal.idOn, NVal.comp, hχt, hBr.1])).trans ?_
      refine (NVal.comp_assoc_eqOn _ _ _ (by simp [NVal.tensor, NVal.idOn, hχt, hBr.1])
        (by simp [NVal.tensor, NVal.idOn, hBr.2, hT])).symm.trans ?_
      refine NVal.EqOn.comp ?_ ?_ (by simp [NVal.comp, NVal.tensor, NVal.idOn, hBr.2, hT])
      · refine (NVal.EqOn.comp (NVal.EqOn.tensor hχ (NVal.EqOn.refl _)) (NVal.EqOn.refl _)
          (by simp [NVal.tensor, NVal.idOn, hχt, hBr.1])).trans ?_
        exact (hB.2 _ _ hoq hor).symm
      · rw [← NVal.tensor_assoc_eq]
        exact NVal.EqOn.tensor (tensor_idOn_eqOn _ _) (NVal.EqOn.refl _)

/-- A map from `U` to `V` through the crossings `h` with `Y`: the inclusion `I` beside `Y`, the crossings, `Y` beside the
adjoint `A`. -/
def betaV (Y : Word) (I h A : NVal) : NVal :=
  NVal.comp d (NVal.tensor I (NVal.idOn Y)) (NVal.comp d h (NVal.tensor (NVal.idOn Y) A))

/-- **The inclusions of the two sides, the crossings and the adjoints are the two maps `β`**, the left one first: the
inclusion of the right side slides past the map of the left side, and the adjoint of the left side past the crossings
of the right side. -/
theorem layers_eqOn (IR IL AR AL f g : NVal) (UR UL CR CL VR VL Y : Word) (hIRs : IR.src = UR) (hIRt : IR.tgt = CR)
    (hILs : IL.src = UL) (hILt : IL.tgt = CL) (hARs : AR.src = CR) (hARt : AR.tgt = VR) (hALs : AL.src = CL)
    (hALt : AL.tgt = VL) (hfs : f.src = CR ++ Y) (hft : f.tgt = Y ++ CR) (hgs : g.src = CL ++ Y)
    (hgt : g.tgt = Y ++ CL) :
    NVal.EqOn d
      (NVal.comp d (NVal.tensor (NVal.comp d (NVal.tensor IR (NVal.idOn UL)) (NVal.tensor (NVal.idOn CR) IL))
          (NVal.idOn Y))
        (NVal.comp d (pairCrossV d CR CL f g)
          (NVal.tensor (NVal.idOn Y) (NVal.comp d (NVal.tensor (NVal.idOn CR) AL) (NVal.tensor AR (NVal.idOn VL))))))
      (NVal.comp d (NVal.tensor (NVal.idOn UR) (betaV d Y IL g AL)) (NVal.tensor (betaV d Y IR f AR) (NVal.idOn VL))) := by
  have bLs : (betaV d Y IL g AL).src = UL ++ Y := by simp [betaV, NVal.comp, NVal.tensor, NVal.idOn, hILs]
  have bLt : (betaV d Y IL g AL).tgt = Y ++ VL := by simp [betaV, NVal.comp, NVal.tensor, NVal.idOn, hALt]
  -- split the two layers and the two adjoints
  refine (NVal.EqOn.comp (tensor_comp_idOn_eqOn _ _ Y (by simp [NVal.tensor, NVal.idOn, hIRt, hILs]))
    (NVal.EqOn.comp (NVal.EqOn.refl _) (idOn_tensor_comp_eqOn Y _ _ (by simp [NVal.tensor, NVal.idOn, hARs, hALt]))
      (by simp [pairCrossV, NVal.comp, NVal.tensor, NVal.idOn, hft, hALs]))
    (by simp [pairCrossV, NVal.comp, NVal.tensor, NVal.idOn, hILt, hgs])).trans ?_
  -- the adjoint of the left side before the crossings of the right side
  have sqA := square_eqOn d f AL
  rw [hfs, hft, hALs, hALt] at sqA
  -- the chain: s1 s2 (s3 s4) (s5 s6)
  set s1 := NVal.tensor (NVal.tensor IR (NVal.idOn UL)) (NVal.idOn Y) with hs1
  set s2 := NVal.tensor (NVal.tensor (NVal.idOn CR) IL) (NVal.idOn Y) with hs2
  set s3 := NVal.tensor (NVal.idOn CR) g with hs3
  set s4 := NVal.tensor f (NVal.idOn CL) with hs4
  set s5 := NVal.tensor (NVal.idOn Y) (NVal.tensor (NVal.idOn CR) AL) with hs5
  set s6 := NVal.tensor (NVal.idOn Y) (NVal.tensor AR (NVal.idOn VL)) with hs6
  have t1 : s1.tgt = s2.src := by simp [hs1, hs2, NVal.tensor, NVal.idOn, hIRt, hILs]
  have t2 : s2.tgt = s3.src := by simp [hs2, hs3, NVal.tensor, NVal.idOn, hILt, hgs]
  have t3 : s3.tgt = s4.src := by simp [hs3, hs4, NVal.tensor, NVal.idOn, hgt, hfs]
  have t4 : s4.tgt = s5.src := by simp [hs4, hs5, NVal.tensor, NVal.idOn, hft, hALs]
  have t5 : s5.tgt = s6.src := by simp [hs5, hs6, NVal.tensor, NVal.idOn, hALt, hARs]
  -- s4 s5 ≈ (CR Y ⊗ AL) s4'
  have e45 : NVal.EqOn d (NVal.comp d s4 s5)
      (NVal.comp d (NVal.tensor (NVal.idOn (CR ++ Y)) AL) (NVal.tensor f (NVal.idOn VL))) := by
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) ?_ t4).trans sqA.symm
    rw [hs5, ← NVal.tensor_assoc_eq]
    exact NVal.EqOn.tensor (tensor_idOn_eqOn Y CR) (NVal.EqOn.refl _)
  -- s2 s3 (CR Y ⊗ AL) ≈ CR ⊗ βL
  have e23 : NVal.EqOn d (NVal.comp d s2 (NVal.comp d s3 (NVal.tensor (NVal.idOn (CR ++ Y)) AL)))
      (NVal.tensor (NVal.idOn CR) (betaV d Y IL g AL)) := by
    have a1 : NVal.EqOn d (NVal.tensor (NVal.idOn (CR ++ Y)) AL)
        (NVal.tensor (NVal.idOn CR) (NVal.tensor (NVal.idOn Y) AL)) := by
      rw [← NVal.tensor_assoc_eq]; exact NVal.EqOn.tensor (tensor_idOn_eqOn CR Y).symm (NVal.EqOn.refl _)
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) (NVal.EqOn.comp (NVal.EqOn.refl _) a1
      (by simp [hs3, NVal.tensor, NVal.idOn, hgt, hALs])) t2).trans ?_
    rw [hs2, hs3, NVal.tensor_assoc_eq]
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) (idOn_tensor_comp_eqOn CR g _ (by simp [NVal.tensor, NVal.idOn, hgt, hALs])).symm
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, hILt, hgs])).trans ?_
    exact (idOn_tensor_comp_eqOn CR _ _ (by simp [NVal.tensor, NVal.idOn, NVal.comp, hILt, hgs])).symm
  -- s1 (CR ⊗ βL) ≈ (UR ⊗ βL) (IR ⊗ Y VL)
  have e1 : NVal.EqOn d (NVal.comp d s1 (NVal.tensor (NVal.idOn CR) (betaV d Y IL g AL)))
      (NVal.comp d (NVal.tensor (NVal.idOn UR) (betaV d Y IL g AL)) (NVal.tensor IR (NVal.idOn (Y ++ VL)))) := by
    have sq := square_eqOn d IR (betaV d Y IL g AL)
    rw [hIRs, hIRt, bLs, bLt] at sq
    refine (NVal.EqOn.comp ?_ (NVal.EqOn.refl _) (by simp [hs1, NVal.tensor, NVal.idOn, hIRt, bLs])).trans sq.symm
    rw [hs1, NVal.tensor_assoc_eq]
    exact NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn UL Y)
  -- (IR ⊗ Y VL) s4' s6 ≈ βR ⊗ VL
  have e6 : NVal.EqOn d (NVal.comp d (NVal.tensor IR (NVal.idOn (Y ++ VL)))
        (NVal.comp d (NVal.tensor f (NVal.idOn VL)) s6))
      (NVal.tensor (betaV d Y IR f AR) (NVal.idOn VL)) := by
    have a6 : s6 = NVal.tensor (NVal.tensor (NVal.idOn Y) AR) (NVal.idOn VL) := by rw [hs6, NVal.tensor_assoc_eq]
    have a0 : NVal.EqOn d (NVal.tensor IR (NVal.idOn (Y ++ VL))) (NVal.tensor (NVal.tensor IR (NVal.idOn Y)) (NVal.idOn VL)) := by
      rw [NVal.tensor_assoc_eq]; exact NVal.EqOn.tensor (NVal.EqOn.refl _) (tensor_idOn_eqOn Y VL).symm
    rw [a6]
    refine (NVal.EqOn.comp a0 (NVal.EqOn.refl _) (by simp [NVal.tensor, NVal.idOn, NVal.comp, hIRt, hfs])).trans ?_
    refine (NVal.EqOn.comp (NVal.EqOn.refl _) (tensor_comp_idOn_eqOn _ _ VL (by simp [NVal.tensor, NVal.idOn, hft, hARs])).symm
      (by simp [NVal.tensor, NVal.idOn, NVal.comp, hIRt, hfs])).trans ?_
    exact (tensor_comp_idOn_eqOn _ _ VL (by simp [NVal.tensor, NVal.idOn, NVal.comp, hIRt, hfs])).symm
  -- assemble the chain
  set X5 := NVal.tensor (NVal.idOn (CR ++ Y)) AL with hX5
  set F6 := NVal.tensor f (NVal.idOn VL) with hF6
  set BL := NVal.tensor (NVal.idOn CR) (betaV d Y IL g AL) with hBL
  set UB := NVal.tensor (NVal.idOn UR) (betaV d Y IL g AL) with hUB
  set IY := NVal.tensor IR (NVal.idOn (Y ++ VL)) with hIY
  have q1 : X5.tgt = F6.src := by simp [hX5, hF6, NVal.tensor, NVal.idOn, hALt, hfs]
  have q2 : F6.tgt = s6.src := by simp [hF6, hs6, NVal.tensor, NVal.idOn, hft, hARs]
  have q3 : s3.tgt = X5.src := by simp [hs3, hX5, NVal.tensor, NVal.idOn, hgt, hALs]
  have q4 : BL.tgt = F6.src := by simp [hBL, hF6, NVal.tensor, NVal.idOn, bLt, hfs]
  have q5 : s1.tgt = BL.src := by simp [hs1, hBL, NVal.tensor, NVal.idOn, hIRt, bLs]
  have q6 : UB.tgt = IY.src := by simp [hUB, hIY, NVal.tensor, NVal.idOn, bLt, hIRs]
  have q7 : IY.tgt = F6.src := by simp [hIY, hF6, NVal.tensor, NVal.idOn, hIRt, hfs]
  have inner : NVal.EqOn d (NVal.comp d (NVal.comp d s3 s4) (NVal.comp d s5 s6))
      (NVal.comp d (NVal.comp d s3 X5) (NVal.comp d F6 s6)) := by
    refine (NVal.comp_assoc_eqOn s3 s4 (NVal.comp d s5 s6) t3 t4).trans ?_
    refine (NVal.EqOn.comp (NVal.EqOn.refl s3) (NVal.comp_assoc_eqOn s4 s5 s6 t4 t5).symm t3).trans ?_
    refine (NVal.EqOn.comp (NVal.EqOn.refl s3) (NVal.EqOn.comp e45 (NVal.EqOn.refl s6) t5) t3).trans ?_
    refine (NVal.EqOn.comp (NVal.EqOn.refl s3) (NVal.comp_assoc_eqOn X5 F6 s6 q1 q2) q3).trans ?_
    exact (NVal.comp_assoc_eqOn s3 X5 (NVal.comp d F6 s6) q3 q1).symm
  have hP : pairCrossV d CR CL f g = NVal.comp d s3 s4 := rfl
  rw [hP]
  refine (NVal.comp_assoc_eqOn s1 s2 (NVal.comp d (NVal.comp d s3 s4) (NVal.comp d s5 s6)) t1 t2).trans ?_
  refine (NVal.EqOn.comp (NVal.EqOn.refl s1) (NVal.EqOn.comp (NVal.EqOn.refl s2) inner t2) t1).trans ?_
  refine (NVal.EqOn.comp (NVal.EqOn.refl s1) (NVal.comp_assoc_eqOn s2 (NVal.comp d s3 X5) (NVal.comp d F6 s6) t2 q1).symm t1).trans ?_
  refine (NVal.EqOn.comp (NVal.EqOn.refl s1) (NVal.EqOn.comp e23 (NVal.EqOn.refl (NVal.comp d F6 s6)) q1) t1).trans ?_
  refine (NVal.comp_assoc_eqOn s1 BL (NVal.comp d F6 s6) q5 q4).symm.trans ?_
  refine (NVal.EqOn.comp e1 (NVal.EqOn.refl (NVal.comp d F6 s6)) q4).trans ?_
  refine (NVal.comp_assoc_eqOn UB IY (NVal.comp d F6 s6) q6 q7).trans ?_
  exact NVal.EqOn.comp (NVal.EqOn.refl UB) e6 q6

end Entries

end SymPlGH.Paper.Section14Composite
