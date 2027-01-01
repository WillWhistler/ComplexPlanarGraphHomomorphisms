module

public import SymPlGH.Paper.Section14RecordPlusValueOps

/-!
# A map bent round a string by a cup and a pairing

The crossing of a colour wire with a string `Y` from its left is the crossing at `Y^∨` from its right, between the cup
of `Y` and the pairing of `Y` (Section 14.10, 'The expansion of the closed diagram'). On the indices of its strings the
composite at `(y ++ [v], [x] ++ z)` is the entry of the bent map at `([v] ++ z.reverse, y.reverse ++ [x])`
(`bentRight_f`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

variable (d : ℕ → ℕ)

theorem nvalCupOf_f (W : Word) (o : List ℕ) :
    (NVal.cupOf W).f o [] = if o.drop W.length = (o.take W.length).reverse then 1 else 0 := by
  simp [NVal.cupOf]

theorem nvalCapOf_f (W : Word) (i : List ℕ) :
    (NVal.capOf W).f [] i = if i.drop W.length = (i.take W.length).reverse then 1 else 0 := by
  simp [NVal.capOf]

/-- The cup of `Y` beside identities, as the input of a map, sets the second half to the reverse of the first. -/
theorem cup_collapse (Y : Word) (A : Letter) (G : List ℕ → ℂ) {x : ℕ} {z : List ℕ} (vz : Valid d Y z)
    (hx : x < d A.1) :
    (sumOver d Y fun a => sumOver d (WordNode.dualWord Y) fun b => sumOver d ([A] ++ Y) fun ce =>
      G (a ++ b ++ ce) * ((NVal.cupOf Y).tensor ((NVal.idOn [A]).tensor (NVal.idOn Y))).f (a ++ b ++ ce) ([x] ++ z)) =
      sumOver d Y fun a => G (a ++ a.reverse ++ ([x] ++ z)) := by
  have hd : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  refine sumOver_congr d Y fun a va => ?_
  have la := valid_length va
  have vra : Valid d (WordNode.dualWord Y) a.reverse := valid_dualWord_reverse va
  rw [← sumOver_delta_l d (WordNode.dualWord Y) a.reverse vra (fun b => G (a ++ b ++ ([x] ++ z)))]
  refine sumOver_congr d _ fun b vb => ?_
  have lb : b.length = Y.length := (valid_length vb).trans hd
  rw [sumOver_app d [A] Y]
  have vxz : Valid d [A] [x] := List.Forall₂.cons hx List.Forall₂.nil
  rw [← sumOver_delta_l d [A] [x] vxz (fun c => (if a.reverse = b then 1 else 0) * G (a ++ b ++ (c ++ z)))]
  refine sumOver_congr d [A] fun c vc => ?_
  rw [← sumOver_delta_l d Y z vz (fun e => (if [x] = c then 1 else 0) *
    ((if a.reverse = b then 1 else 0) * G (a ++ b ++ (c ++ e))))]
  refine sumOver_congr d Y fun e ve => ?_
  have lc : c.length = 1 := valid_length vc
  have lab : (a ++ b).length = Y.length + (WordNode.dualWord Y).length := by simp [la, lb, hd]
  simp only [NVal.tensor, NVal.cupOf, NVal.idOn, List.length_append, List.length_singleton, List.length_nil,
    List.take_zero, List.drop_zero]
  rw [List.take_left' lab, List.drop_left' lab, List.take_left' la, List.drop_left' la, List.take_left' lc,
    List.drop_left' lc]
  by_cases h1 : b = a.reverse
  · subst h1
    by_cases h2 : c = [x]
    · subst h2
      by_cases h3 : e = z
      · subst h3; simp
      · have h3' : ¬ z = e := fun h => h3 h.symm
        simp [h3, h3']
    · have h2' : ¬ [x] = c := fun h => h2 h.symm
      simp [h2, h2']
  · have h1' : ¬ a.reverse = b := fun h => h1 h.symm
    simp [h1, h1']

/-- The map beside identities followed by the pairing of `Y`, at an input whose first half is reversed. -/
theorem cap_collapse (Y : Word) (A : Letter) (mf : List ℕ → List ℕ → ℂ) {y z a : List ℕ} {v x : ℕ}
    (vy : Valid d Y y) (vz : Valid d Y z) (va : Valid d Y a) (hv : v < d A.1) :
    (NVal.comp d ((NVal.idOn Y).tensor ((⟨WordNode.dualWord Y ++ [A], [A] ++ WordNode.dualWord Y, mf⟩ : NVal).tensor
        (NVal.idOn Y))) ((NVal.idOn Y).tensor ((NVal.idOn [A]).tensor (NVal.capOf Y)))).f
        (y ++ [v]) (a ++ a.reverse ++ ([x] ++ z)) =
      (if y = a then 1 else 0) * mf ([v] ++ z.reverse) (a.reverse ++ [x]) := by
  have hd : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  have la := valid_length va
  have ly := valid_length vy
  have lz := valid_length vz
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.capOf])]
  show sumOver d (Y ++ (([A] ++ WordNode.dualWord Y) ++ Y)) _ = _
  rw [sumOver_app d Y]
  have ev : ∀ g c h k, Valid d Y g → c.length = 1 → h.length = Y.length → k.length = Y.length →
      ((NVal.idOn Y).tensor ((NVal.idOn [A]).tensor (NVal.capOf Y))).f (y ++ [v]) (g ++ ((c ++ h) ++ k)) *
        ((NVal.idOn Y).tensor ((⟨WordNode.dualWord Y ++ [A], [A] ++ WordNode.dualWord Y, mf⟩ : NVal).tensor
          (NVal.idOn Y))).f (g ++ ((c ++ h) ++ k)) (a ++ a.reverse ++ ([x] ++ z)) =
        (if z = k then 1 else 0) * ((if k.reverse = h then 1 else 0) * ((if [v] = c then 1 else 0) *
          ((if y = g then 1 else 0) * ((if g = a then 1 else 0) * mf (c ++ h) (a.reverse ++ [x]))))) := by
    intro g c h k vg lc lh lk
    have lg := valid_length vg
    have e1 : a ++ a.reverse ++ ([x] ++ z) = a ++ ((a.reverse ++ [x]) ++ z) := by simp
    have lax : (a.reverse ++ [x]).length = (WordNode.dualWord Y ++ [A]).length := by simp [la, hd]
    have lch : (c ++ h).length = ([A] ++ WordNode.dualWord Y).length := by simp [lc, lh, hd]; omega
    rw [e1]
    simp only [NVal.tensor, NVal.idOn, NVal.capOf, List.length_append, List.length_singleton, List.length_nil]
    rw [List.take_left' lg, List.drop_left' lg, List.take_left' ly, List.drop_left' ly, List.take_left' la,
      List.drop_left' la]
    rw [show (WordNode.dualWord Y).length + 1 = (c ++ h).length by simp [lc, lh, hd]; omega,
      show 1 + (WordNode.dualWord Y).length = (c ++ h).length by simp [lc, lh, hd]]
    have l1 : (a.reverse ++ [x]).length = (c ++ h).length := by simp [lc, lh, la]; omega
    have hcc : c ++ h ++ k = c ++ (h ++ k) := List.append_assoc _ _ _
    rw [List.take_left' rfl, List.drop_left' rfl, List.take_left' l1, List.drop_left' l1, hcc,
      List.take_left' lc, List.drop_left' lc, List.take_left' lh, List.drop_left' lh]
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, true_and]
    have hkr : (k = h.reverse) ↔ (k.reverse = h) := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    simp only [show (z = k) ↔ (k = z) from eq_comm, show (k.reverse = h) ↔ (k = h.reverse) from hkr.symm]
    by_cases h5 : k = z
    · subst h5; split_ifs <;> simp_all
    · simp [h5]
  have hsum : ∀ g, Valid d Y g → (sumOver d (([A] ++ WordNode.dualWord Y) ++ Y) fun r =>
      ((NVal.idOn Y).tensor ((NVal.idOn [A]).tensor (NVal.capOf Y))).f (y ++ [v]) (g ++ r) *
        ((NVal.idOn Y).tensor ((⟨WordNode.dualWord Y ++ [A], [A] ++ WordNode.dualWord Y, mf⟩ : NVal).tensor
          (NVal.idOn Y))).f (g ++ r) (a ++ a.reverse ++ ([x] ++ z))) =
      (if y = g then 1 else 0) * ((if g = a then 1 else 0) * mf ([v] ++ z.reverse) (a.reverse ++ [x])) := by
    intro g vg
    rw [sumOver_app d ([A] ++ WordNode.dualWord Y) Y, sumOver_app d [A] (WordNode.dualWord Y)]
    have e2 : (sumOver d [A] fun c => sumOver d (WordNode.dualWord Y) fun h => sumOver d Y fun k =>
        ((NVal.idOn Y).tensor ((NVal.idOn [A]).tensor (NVal.capOf Y))).f (y ++ [v]) (g ++ (c ++ h ++ k)) *
          ((NVal.idOn Y).tensor ((⟨WordNode.dualWord Y ++ [A], [A] ++ WordNode.dualWord Y, mf⟩ : NVal).tensor
            (NVal.idOn Y))).f (g ++ (c ++ h ++ k)) (a ++ a.reverse ++ ([x] ++ z))) =
        sumOver d [A] fun c => sumOver d (WordNode.dualWord Y) fun h => sumOver d Y fun k =>
          (if z = k then 1 else 0) * ((if k.reverse = h then 1 else 0) * ((if [v] = c then 1 else 0) *
            ((if y = g then 1 else 0) * ((if g = a then 1 else 0) * mf (c ++ h) (a.reverse ++ [x]))))) :=
      sumOver_congr d _ fun c vc => sumOver_congr d _ fun h vh => sumOver_congr d _ fun k vk =>
        ev g c h k vg (valid_length vc) ((valid_length vh).trans hd) (valid_length vk)
    rw [e2]
    have vzr : Valid d (WordNode.dualWord Y) z.reverse := valid_dualWord_reverse vz
    have vv : Valid d [A] [v] := List.Forall₂.cons hv List.Forall₂.nil
    simp only [sumOver_delta_l d Y z vz, sumOver_delta_l d (WordNode.dualWord Y) z.reverse vzr,
      sumOver_delta_l d [A] [v] vv]
  rw [sumOver_congr d Y (fun g vg => hsum g vg), sumOver_delta_l d Y y vy]

/-- **A map from `Y^∨ A` to `A Y^∨` bent round `Y`**: the cup of `Y`, the map beside the identities, and the pairing
of `Y`, at the output `y ++ [v]` and the input `[x] ++ z`. -/
theorem bentRight_f (Y : Word) (A : Letter) (M : NVal) (hs : M.src = WordNode.dualWord Y ++ [A])
    (ht : M.tgt = [A] ++ WordNode.dualWord Y) {y z : List ℕ} {v x : ℕ} (vy : Valid d Y y) (vz : Valid d Y z)
    (hv : v < d A.1) (hx : x < d A.1) :
    (NVal.comp d (NVal.tensor (NVal.cupOf Y) (NVal.tensor (NVal.idOn [A]) (NVal.idOn Y)))
      (NVal.comp d (NVal.tensor (NVal.idOn Y) (NVal.tensor M (NVal.idOn Y)))
        (NVal.tensor (NVal.idOn Y) (NVal.tensor (NVal.idOn [A]) (NVal.capOf Y))))).f (y ++ [v]) ([x] ++ z) =
      M.f ([v] ++ z.reverse) (y.reverse ++ [x]) := by
  obtain ⟨ms, mt, mf⟩ := M
  dsimp only at hs ht
  subst hs ht
  have ly := valid_length vy
  have lz := valid_length vz
  have hd : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp])]
  show sumOver d ((Y ++ WordNode.dualWord Y) ++ ([A] ++ Y)) _ = _
  rw [sumOver_app d (Y ++ WordNode.dualWord Y), sumOver_app d Y, cup_collapse d Y A _ vz hx,
    sumOver_congr d Y (fun a va => cap_collapse d Y A mf vy vz va hv), sumOver_delta_l d Y y vy]

/-- **A crossing from the left beside a cup**: the cup of `Y` on the right of the colour, a map `K` from `A Y` to
`Y A`, and a map `c` on the colour between the two halves of the cup, at the output `u ++ (w ++ r)` and the input
`[x]`: the sum over the colour `a` between `K` and `c`, of `K` at `(u ++ a, [x] ++ r.reverse)` times `c` at
`(w, a)`. -/
theorem stripShape_f (Y : Word) (A : Letter) (K c : NVal) (hKs : K.src = [A] ++ Y) (hKt : K.tgt = Y ++ [A])
    (hcs : c.src = [A]) {u w r : List ℕ} {x : ℕ} (vu : Valid d Y u) (vw : Valid d c.tgt w)
    (vr : Valid d (WordNode.dualWord Y) r) (hx : x < d A.1) :
    (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf Y))
      (NVal.comp d (NVal.tensor K (NVal.idOn (WordNode.dualWord Y)))
        (NVal.tensor (NVal.idOn Y) (NVal.tensor c (NVal.idOn (WordNode.dualWord Y)))))).f (u ++ (w ++ r)) [x] =
      sumOver d [A] fun a => K.f (u ++ a) ([x] ++ r.reverse) * c.f w a := by
  obtain ⟨ks, kt, kf⟩ := K
  obtain ⟨cs, ct, cf⟩ := c
  dsimp only at hKs hKt hcs vw ⊢
  subst hKs hKt hcs
  have hd : (WordNode.dualWord Y).length = Y.length := length_dualWord Y
  have lu := valid_length vu
  have lw := valid_length vw
  have lr : r.length = Y.length := (valid_length vr).trans hd
  have vx : Valid d [A] [x] := List.Forall₂.cons hx List.Forall₂.nil
  have vrr : Valid d Y r.reverse := by
    have := valid_dualWord_reverse vr
    simpa [WordNode.dualWord, List.map_reverse, Function.comp_def] using this
  set M : NVal := NVal.comp d (NVal.tensor ⟨[A] ++ Y, Y ++ [A], kf⟩ (NVal.idOn (WordNode.dualWord Y)))
    (NVal.tensor (NVal.idOn Y) (NVal.tensor ⟨[A], ct, cf⟩ (NVal.idOn (WordNode.dualWord Y)))) with hM
  -- the second and third layers at an input `[x] ++ (m ++ m.reverse)`
  have layer2 : ∀ m, Valid d Y m → M.f (u ++ (w ++ r)) ([x] ++ (m ++ m.reverse)) =
      (if r.reverse = m then 1 else 0) * sumOver d [A] fun a => cf w a * kf (u ++ a) ([x] ++ m) := by
    intro m vm
    have lm := valid_length vm
    rw [hM, NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn])]
    show sumOver d ((Y ++ [A]) ++ WordNode.dualWord Y) _ = _
    rw [sumOver_app d (Y ++ [A]), sumOver_app d Y [A]]
    have pw : ∀ n a k, Valid d Y n → a.length = 1 → k.length = Y.length →
        (NVal.tensor (NVal.idOn Y) (NVal.tensor ⟨[A], ct, cf⟩ (NVal.idOn (WordNode.dualWord Y)))).f
            (u ++ (w ++ r)) (n ++ a ++ k) *
          (NVal.tensor ⟨[A] ++ Y, Y ++ [A], kf⟩ (NVal.idOn (WordNode.dualWord Y))).f (n ++ a ++ k)
            ([x] ++ (m ++ m.reverse)) =
        (if r = k then 1 else 0) * ((if u = n then 1 else 0) *
          ((if k = m.reverse then 1 else 0) * (cf w a * kf (n ++ a) ([x] ++ m)))) := by
      intro n a k vn la lk
      have ln := valid_length vn
      have e1 : [x] ++ (m ++ m.reverse) = ([x] ++ m) ++ m.reverse := by simp
      have e2 : n ++ a ++ k = n ++ (a ++ k) := List.append_assoc _ _ _
      have l1 : (n ++ a).length = (Y ++ [A]).length := by simp [ln, la]
      have l2 : ([x] ++ m).length = ([A] ++ Y).length := by simp [lm]
      simp only [NVal.tensor, NVal.idOn]
      rw [e1, List.take_left' l1, List.drop_left' l1, List.take_left' l2, List.drop_left' l2, e2,
        List.take_left' ln, List.drop_left' ln, List.take_left' lu, List.drop_left' lu, List.take_left' lw,
        List.drop_left' lw, List.take_left' (show a.length = [A].length from la),
        List.drop_left' (show a.length = [A].length from la)]
      by_cases h1 : r = k <;> by_cases h2 : u = n <;> by_cases h3 : k = m.reverse <;> simp [h1, h2, h3, eq_comm]
    have e3 : (sumOver d Y fun n => sumOver d [A] fun a => sumOver d (WordNode.dualWord Y) fun k =>
        (NVal.tensor (NVal.idOn Y) (NVal.tensor ⟨[A], ct, cf⟩ (NVal.idOn (WordNode.dualWord Y)))).f
            (u ++ (w ++ r)) (n ++ a ++ k) *
          (NVal.tensor ⟨[A] ++ Y, Y ++ [A], kf⟩ (NVal.idOn (WordNode.dualWord Y))).f (n ++ a ++ k)
            ([x] ++ (m ++ m.reverse))) =
        sumOver d Y fun n => sumOver d [A] fun a => sumOver d (WordNode.dualWord Y) fun k =>
          (if r = k then 1 else 0) * ((if u = n then 1 else 0) *
            ((if k = m.reverse then 1 else 0) * (cf w a * kf (n ++ a) ([x] ++ m)))) :=
      sumOver_congr d _ fun n vn => sumOver_congr d _ fun a va => sumOver_congr d _ fun k vk =>
        pw n a k vn (valid_length va) ((valid_length vk).trans hd)
    rw [e3]
    simp only [sumOver_delta_l d (WordNode.dualWord Y) r vr, sumOver_mul_left, sumOver_delta_l d Y u vu]
    have hr : (r = m.reverse) ↔ (r.reverse = m) := by
      constructor
      · rintro rfl; simp
      · rintro rfl; simp
    by_cases h : r.reverse = m
    · rw [if_pos (hr.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hr.mp h')), if_neg h]
  rw [NVal.comp_f_plus d (by rw [hM]; simp [NVal.tensor, NVal.idOn, NVal.cupOf, NVal.comp])]
  show sumOver d ([A] ++ (Y ++ WordNode.dualWord Y)) _ = _
  rw [sumOver_app d [A]]
  simp only [sumOver_app d Y (WordNode.dualWord Y)]
  have pw1 : ∀ a m e, a.length = 1 → Valid d Y m → e.length = Y.length →
      M.f (u ++ (w ++ r)) (a ++ (m ++ e)) * (NVal.tensor (NVal.idOn [A]) (NVal.cupOf Y)).f (a ++ (m ++ e)) [x] =
        (if [x] = a then 1 else 0) * ((if m.reverse = e then 1 else 0) * M.f (u ++ (w ++ r)) (a ++ (m ++ e))) := by
    intro a m e la vm le
    have lm := valid_length vm
    simp only [NVal.tensor, NVal.idOn, NVal.cupOf, List.length_singleton, List.length_nil, List.take_zero,
      List.drop_zero]
    rw [List.take_left' la, List.drop_left' la, List.take_left' lm, List.drop_left' lm]
    by_cases h1 : a = [x] <;> by_cases h2 : e = m.reverse <;> simp [h1, h2, eq_comm]
  have e4 : (sumOver d [A] fun a => sumOver d Y fun m => sumOver d (WordNode.dualWord Y) fun e =>
      M.f (u ++ (w ++ r)) (a ++ (m ++ e)) * (NVal.tensor (NVal.idOn [A]) (NVal.cupOf Y)).f (a ++ (m ++ e)) [x]) =
      sumOver d [A] fun a => sumOver d Y fun m => sumOver d (WordNode.dualWord Y) fun e =>
        (if [x] = a then 1 else 0) * ((if m.reverse = e then 1 else 0) * M.f (u ++ (w ++ r)) (a ++ (m ++ e))) :=
    sumOver_congr d _ fun a va => sumOver_congr d _ fun m vm => sumOver_congr d _ fun e ve =>
      pw1 a m e (valid_length va) vm ((valid_length ve).trans hd)
  rw [e4]
  simp only [sumOver_mul_left, sumOver_delta_l d [A] [x] vx]
  rw [sumOver_congr d Y fun m vm => by
    rw [sumOver_delta_l d (WordNode.dualWord Y) m.reverse (valid_dualWord_reverse vm), layer2 m vm]]
  rw [sumOver_delta_l d Y r.reverse vrr]
  exact sumOver_congr d [A] fun a _ => mul_comm _ _

/-- `stripShape_f` with the dual of the string written as any word equal to it. -/
theorem stripShape_f' (Y Ydw : Word) (hYd : WordNode.dualWord Y = Ydw) (A : Letter) (K c : NVal)
    (hKs : K.src = [A] ++ Y) (hKt : K.tgt = Y ++ [A]) (hcs : c.src = [A]) {u w r : List ℕ} {x : ℕ}
    (vu : Valid d Y u) (vw : Valid d c.tgt w) (vr : Valid d Ydw r) (hx : x < d A.1) :
    (NVal.comp d (NVal.tensor (NVal.idOn [A]) (NVal.cupOf Y))
      (NVal.comp d (NVal.tensor K (NVal.idOn Ydw))
        (NVal.tensor (NVal.idOn Y) (NVal.tensor c (NVal.idOn Ydw))))).f (u ++ (w ++ r)) [x] =
      sumOver d [A] fun a => K.f (u ++ a) ([x] ++ r.reverse) * c.f w a := by
  subst hYd
  exact stripShape_f d Y A K c hKs hKt hcs vu vw vr hx

/-- The pairing of the two colour legs after the colour `A'` beside a crossing: the crossing with its first colour leg
equal to the colour on `A'`. -/
theorem pairCross_f (A' A : Letter) (Yf : Word) (cF wF : List ℕ → List ℕ → ℂ) (hdd : d A'.1 = d A.1)
    (hTwo : ∀ x y, x < d A'.1 → y < d A.1 → wF [] [x, y] = if x = y then 1 else 0)
    {O : List ℕ} (vO : Valid d Yf O) {a0 : ℕ} (ha0 : a0 < d A'.1) (ub : List ℕ) :
    (NVal.comp d (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩)
      (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf))).f O ([a0] ++ ub) = cF ([a0] ++ O) ub := by
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn])]
  show sumOver d ([A'] ++ ([A] ++ Yf)) _ = _
  rw [sumOver_app d [A']]
  simp only [sumOver_app d [A] Yf]
  have pw : ∀ a1 a2 O', Valid d [A'] a1 → Valid d [A] a2 → O'.length = Yf.length →
      (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf)).f O (a1 ++ (a2 ++ O')) *
        (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩).f (a1 ++ (a2 ++ O')) ([a0] ++ ub) =
      (if [a0] = a1 then 1 else 0) * ((if a1 = a2 then 1 else 0) * ((if O = O' then 1 else 0) *
        cF (a2 ++ O') ub)) := by
    intro a1 a2 O' va1 va2 lO'
    obtain ⟨x1, rfl⟩ := List.length_eq_one_iff.mp (valid_length va1)
    obtain ⟨x2, rfl⟩ := List.length_eq_one_iff.mp (valid_length va2)
    have hx1 : x1 < d A'.1 := by cases va1 with | cons h _ => exact h
    have hx2 : x2 < d A.1 := by cases va2 with | cons h _ => exact h
    simp only [NVal.tensor, NVal.idOn, List.length_cons, List.length_nil, List.cons_append, List.nil_append,
      List.take_zero, List.drop_zero, List.take_succ_cons, List.drop_succ_cons, Nat.reduceAdd, List.length_append]
    rw [hTwo x1 x2 hx1 hx2]
    by_cases h1 : a0 = x1 <;> by_cases h2 : x1 = x2 <;> by_cases h3 : O = O' <;> simp [h1, h2, h3] <;>
      exact if_congr eq_comm rfl rfl
  have inner : ∀ a1, Valid d [A'] a1 → (sumOver d [A] fun a2 => sumOver d Yf fun O' =>
      (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf)).f O (a1 ++ (a2 ++ O')) *
        (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩).f (a1 ++ (a2 ++ O')) ([a0] ++ ub)) =
      (if [a0] = a1 then 1 else 0) * cF (a1 ++ O) ub := by
    intro a1 va1
    have va1' : Valid d [A] a1 := by
      obtain ⟨x1, rfl⟩ := List.length_eq_one_iff.mp (valid_length va1)
      have hx1 : x1 < d A'.1 := by cases va1 with | cons h _ => exact h
      exact List.Forall₂.cons (by rw [← hdd]; exact hx1) List.Forall₂.nil
    rw [sumOver_congr d [A] fun a2 va2 => sumOver_congr d Yf fun O' vO' => pw a1 a2 O' va1 va2 (valid_length vO')]
    simp only [sumOver_mul_left, sumOver_delta_l d Yf O vO]
    rw [sumOver_delta_l d [A] a1 va1']
  rw [sumOver_congr d [A'] fun a1 va1 => inner a1 va1]
  exact sumOver_delta_l d [A'] [a0] (List.Forall₂.cons ha0 List.Forall₂.nil) (fun a1 => cF (a1 ++ O) ub)

/-- **The map of a detached tree, read on the indices**: an inclusion into the two legs `A' A`, the tree hung from a
value of one leg equal to `1` between them, the leg `A` crossing the string of the tree, and the pairing of the two
legs; at the output `O` and the input `i`, the sum over the colours `a`, `b` of the two legs and the index list `u` of
the string of the tree. -/
theorem phiShape_f (A' A : Letter) (Ws Yf : Word) (iF oF tF cF wF : List ℕ → List ℕ → ℂ) (hdd : d A'.1 = d A.1)
    (hOne : ∀ c, Valid d [A] c → oF c [] = 1)
    (hTwo : ∀ x y, x < d A'.1 → y < d A.1 → wF [] [x, y] = if x = y then 1 else 0)
    {O i : List ℕ} (vO : Valid d Yf O) :
    (NVal.comp d (⟨Ws, [A', A], iF⟩ : NVal) (NVal.comp d (NVal.tensor (NVal.idOn [A'])
      (NVal.tensor (NVal.comp d (⟨[], [A], oF⟩ : NVal) ⟨[A], Yf, tF⟩) (NVal.idOn [A])))
      (NVal.comp d (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩)
        (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf))))).f O i =
      sumOver d [A'] fun a => sumOver d [A] fun b => iF (a ++ b) i *
        sumOver d Yf fun u => cF (a ++ O) (u ++ b) * sumOver d [A] fun c => tF u c := by
  have lO := valid_length vO
  have layer : ∀ a b, Valid d [A'] a → Valid d [A] b →
      (NVal.comp d (NVal.tensor (NVal.idOn [A'])
        (NVal.tensor (NVal.comp d (⟨[], [A], oF⟩ : NVal) ⟨[A], Yf, tF⟩) (NVal.idOn [A])))
        (NVal.comp d (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩)
          (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf)))).f O (a ++ b) =
      sumOver d Yf fun u => cF (a ++ O) (u ++ b) * sumOver d [A] fun c => tF u c := by
    intro a b va vb
    obtain ⟨a0, rfl⟩ := List.length_eq_one_iff.mp (valid_length va)
    obtain ⟨b0, rfl⟩ := List.length_eq_one_iff.mp (valid_length vb)
    have ha0 : a0 < d A'.1 := by cases va with | cons h _ => exact h
    rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.comp])]
    show sumOver d ([A'] ++ (Yf ++ [A])) _ = _
    rw [sumOver_app d [A']]
    simp only [sumOver_app d Yf [A]]
    have pw : ∀ a1 u b1, Valid d [A'] a1 → Valid d Yf u → Valid d [A] b1 →
        (NVal.comp d (NVal.tensor (NVal.idOn [A']) ⟨Yf ++ [A], [A] ++ Yf, cF⟩)
            (NVal.tensor ⟨[A', A], [], wF⟩ (NVal.idOn Yf))).f O (a1 ++ (u ++ b1)) *
          (NVal.tensor (NVal.idOn [A'])
            (NVal.tensor (NVal.comp d (⟨[], [A], oF⟩ : NVal) ⟨[A], Yf, tF⟩) (NVal.idOn [A]))).f
            (a1 ++ (u ++ b1)) ([a0] ++ [b0]) =
        (if [a0] = a1 then 1 else 0) * ((if [b0] = b1 then 1 else 0) *
          (cF (a1 ++ O) (u ++ b1) * sumOver d [A] fun c => tF u c)) := by
      intro a1 u b1 va1 vu vb1
      obtain ⟨x1, rfl⟩ := List.length_eq_one_iff.mp (valid_length va1)
      have hx1 : x1 < d A'.1 := by cases va1 with | cons h _ => exact h
      have lu := valid_length vu
      have lb1 : b1.length = 1 := valid_length vb1
      rw [show [x1] ++ (u ++ b1) = [x1] ++ (u ++ b1) from rfl, pairCross_f d A' A Yf cF wF hdd hTwo vO hx1]
      have hct : (NVal.comp d (⟨[], [A], oF⟩ : NVal) ⟨[A], Yf, tF⟩).tgt = Yf := rfl
      have hcs : (NVal.comp d (⟨[], [A], oF⟩ : NVal) ⟨[A], Yf, tF⟩).src = [] := rfl
      simp only [NVal.tensor, NVal.idOn, List.length_cons, List.length_nil, List.length_append, Nat.zero_add, hct, hcs]
      rw [NVal.comp_f_plus d (by simp)]
      simp only [List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons,
        List.drop_zero, List.take_left' lu, List.drop_left' lu]
      rw [sumOver_congr d [A] fun c vc => by rw [hOne c vc, mul_one]]
      by_cases h1 : x1 = a0
      · subst h1
        by_cases h2 : b1 = [b0]
        · subst h2; simp
        · have h2' : ¬ [b0] = b1 := fun h => h2 h.symm
          simp [h2, h2']
      · have h1' : ¬ a0 = x1 := fun h => h1 h.symm
        simp [h1, h1']
    rw [sumOver_congr d [A'] fun a1 va1 => sumOver_congr d Yf fun u vu => sumOver_congr d [A] fun b1 vb1 =>
      pw a1 u b1 va1 vu vb1]
    simp only [sumOver_mul_left, sumOver_delta_l d [A] [b0] vb]
    exact sumOver_delta_l d [A'] [a0] va (fun a1 => sumOver d Yf fun u => cF (a1 ++ O) (u ++ [b0]) *
      sumOver d [A] fun c => tF u c)
  rw [NVal.comp_f_plus d (by simp [NVal.tensor, NVal.idOn, NVal.comp])]
  show sumOver d ([A'] ++ [A]) _ = _
  rw [sumOver_app d [A']]
  refine sumOver_congr d [A'] fun a va => sumOver_congr d [A] fun b vb => ?_
  rw [layer a b va vb, mul_comm]

end SymPlGH.Paper.Section14Record
