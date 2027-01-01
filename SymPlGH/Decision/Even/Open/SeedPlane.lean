module

public import SymPlGH.Decision.Even.Open.SeedPairs

/-!
# The region maps of the seed state are plane

Theorem 42.1 (at the entrance every bounded old coupon is allowed) and Lemma 14.21 (a
plane construction in the alternating order, each new junction peeling the first incidence and leaving the rest
consecutive). The contents of a white corner, read on its legs with the dual of the string of grade one on the side of
its pair (after the legs at a corner of `R`, before them at a corner of `L`), are a rotation of a junction, of a vertex
coupon contracted with a junction, of a vertex coupon, or the cup of the string (`SeedMap.contentR_mem`,
`SeedMap.contentL_mem`). The map of a pair is the edge coupon between the contents of its two corners, contracted twice
by caps (`SeedMap.pairMap_mem`), and the region map of a face is the juxtaposition of its pairs
(`SeedMap.regionOf_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open scoped BigOperators

/-! ### Plane maps read on split assignments -/

section Planes

variable {dim : ℕ → ℕ} (PM : SymPlGH.Decision.Even.PlaneMaps dim ℂ)

/-- The first `|u|` entries of a valid assignment of `u ++ v` are a valid assignment of `u`. -/
theorem valid_take_append {u v : Word} {l : List ℕ} (h : Valid dim (u ++ v) l) : Valid dim u (l.take u.length) := by
  have := List.forall₂_take u.length h
  rwa [List.take_left' rfl] at this

/-- Dropping the first part of a valid index of an appended word gives a valid index of the second
    part. -/
theorem valid_drop_append {u v : Word} {l : List ℕ} (h : Valid dim (u ++ v) l) : Valid dim v (l.drop u.length) := by
  have := List.forall₂_drop u.length h
  rwa [List.drop_left' rfl] at this

/-- **A rotation read on the two blocks.** -/
theorem _root_.SymPlGH.Decision.Even.PlaneMaps.rot' {u v : Word} {t t' : List ℕ → ℂ} (h : PM.mem (u ++ v) t)
    (e : ∀ a b, Valid dim u a → Valid dim v b → t' (b ++ a) = t (a ++ b)) : PM.mem (v ++ u) t' := by
  refine PM.ext (PM.rot h) fun l hl => ?_
  have hb := valid_take_append hl
  have ha := valid_drop_append hl
  conv_rhs => rw [← List.take_append_drop v.length l]
  rw [e _ _ ha hb]

/-- **A cap read on the two outer blocks.** -/
theorem _root_.SymPlGH.Decision.Even.PlaneMaps.cap' {u Y v : Word} {t t' : List ℕ → ℂ}
    (h : PM.mem (u ++ Y ++ WordNode.dualWord Y ++ v) t) (e : ∀ a c, Valid dim u a → Valid dim v c →
      t' (a ++ c) = sumOver dim Y fun b => t (a ++ b ++ b.reverse ++ c)) : PM.mem (u ++ v) t' := by
  refine PM.ext (PM.cap h) fun l hl => ?_
  have ha := valid_take_append hl
  have hc := valid_drop_append hl
  conv_rhs => rw [← List.take_append_drop u.length l]
  rw [e _ _ ha hc]

/-- **The cup read on the two blocks.** -/
theorem _root_.SymPlGH.Decision.Even.PlaneMaps.cup' (Y : Word) {t : List ℕ → ℂ}
    (e : ∀ a b, Valid dim Y a → Valid dim (WordNode.dualWord Y) b → t (a ++ b) = if b = a.reverse then 1 else 0) :
    PM.mem (Y ++ WordNode.dualWord Y) t := by
  refine PM.ext (PM.cup Y) fun l hl => ?_
  have ha := valid_take_append hl
  have hb := valid_drop_append hl
  conv_rhs => rw [← List.take_append_drop Y.length l]
  rw [e _ _ ha hb]

end Planes

namespace SeedMap

variable {V : Type} [Fintype V] [DecidableEq V] (SM : SeedMap V) {Kt : OpenKit} (EK : EntKit Kt)
  (vcp : V → VCoupon)

/-! ### The contents of the corners by kind -/

section Content

variable (v : V)

/-- At a vertex of half-degree one the content is the decoder state. -/
theorem content_one (hm : SM.half v = 1) (l w : List ℕ) :
    SM.content EK vcp v 1 l w = (vcp v).B (w.reverse ++ l) := by
  simp [content, hm]

/-- At a vertex of larger half-degree the bottom content is the identity indicator. -/
theorem content_bot (hm : 1 < SM.half v) (l w : List ℕ) :
    SM.content EK vcp v 1 l w = if w = l then 1 else 0 := by
  simp [content, show (1 : ℕ) ≠ SM.half v by omega]

/-- In the middle the content is the junction state of the grade. -/
theorem content_mid {i : ℕ} (hi : 2 ≤ i) (him : i < SM.half v) (l w : List ℕ) :
    SM.content EK vcp v i l w = EK.jn (SM.shore v) (SM.gr EK vcp v i)
      (l.drop (SM.stripB EK vcp v (i - 1)).length ++
        (w.reverse ++ l.take (SM.stripB EK vcp v (i - 1)).length)) := by
  simp [content, show i ≠ SM.half v by omega, show i ≠ 1 by omega]

/-- At the top the content is the decoder state contracted with the junction state of the vertex
    grade. -/
theorem content_top (hm : 1 < SM.half v) (l w : List ℕ) :
    SM.content EK vcp v (SM.half v) l w = sumOver Kt.dim (EK.str (SM.shore v) (vcp v).grade) fun t =>
      (vcp v).B (t.reverse ++ l.drop (SM.stripB EK vcp v (SM.half v - 1)).length) *
        EK.jn (SM.shore v) (vcp v).grade
          (t ++ (w.reverse ++ l.take (SM.stripB EK vcp v (SM.half v - 1)).length)) := by
  simp [content, show SM.half v ≠ 1 by omega]

/-- The first strip names have the length of the strip word. -/
theorem length_stripA (i : ℕ) : (SM.stripA EK vcp v i).length = (SM.stripWord EK vcp v i).length := by
  simp [stripA]

/-- The second strip names have the length of the strip word. -/
theorem length_stripB (i : ℕ) : (SM.stripB EK vcp v i).length = (SM.stripWord EK vcp v i).length := by
  simp [stripB]

/-- Under chain grades the grade below is the predecessor grade. -/
theorem pred_gr (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v)) {i : ℕ} (hi : 2 ≤ i) (him : i ≤ SM.half v) :
    SM.gr EK vcp v (i - 1) = predGrade EK.N (SM.gr EK vcp v i) := by
  have := hg.step (i - 1) (by omega) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end Content

/-! ### The contents of a corner as plane states -/

section Plane

variable (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
    WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
  (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
    (vcp v).B)
  (v : V) (hg : ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))

/-- The contents of the white corner `c_i` read on its legs followed by the dual of the string of grade one. -/
def contentR (i : ℕ) (l : List ℕ) : ℂ :=
  SM.content EK vcp v i (l.take (SM.cornerLegs EK vcp v i).length)
    ((l.drop (SM.cornerLegs EK vcp v i).length).reverse)

/-- The contents of the white corner `c_i` read on the dual of the string of grade one followed by its legs. -/
def contentL (i : ℕ) (l : List ℕ) : ℂ :=
  SM.content EK vcp v i (l.drop (EK.str (SM.shore v) 1).length) ((l.take (EK.str (SM.shore v) 1).length).reverse)

include hJ hg in
/-- A junction corner, incidence first. -/
theorem contentL_mid_mem {i : ℕ} (hi : 2 ≤ i) (him : i < SM.half v) :
    PM.mem (WordNode.dualWord (EK.str (SM.shore v) 1) ++ (SM.cornerLegs EK vcp v i).map (SM.ltr EK vcp))
      (SM.contentL EK vcp v i) := by
  have hpred := SM.pred_gr EK vcp v hg hi him.le
  obtain ⟨hr₁, hr₂⟩ := hg.range i (by omega) him.le
  have hcw : (SM.cornerLegs EK vcp v i).map (SM.ltr EK vcp) =
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (SM.gr EK vcp v i))) ++
        EK.str (SM.shore v) (SM.gr EK vcp v i) := by
    rw [SM.cornerLegs_mid EK vcp v hi him, List.map_append, SM.ltr_stripB EK vcp v (by omega) (by omega),
      SM.ltr_stripA EK vcp v (by omega) him]
    unfold stripWord
    rw [hpred]
  rw [hcw, ← List.append_assoc]
  refine PM.rot' (hJ _ _ hr₁ hr₂) fun a b' ha hb' => ?_
  have hlen₁ : (WordNode.dualWord (EK.str (SM.shore v) 1)).length = (EK.str (SM.shore v) 1).length := by
    simp [WordNode.dualWord]
  have hlenp : (WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (SM.gr EK vcp v i)))).length =
      (SM.stripB EK vcp v (i - 1)).length := by
    rw [SM.length_stripB]
    simp [WordNode.dualWord, stripWord, hpred]
  have hx := (valid_take_append hb').length_eq.symm
  have hb := (valid_drop_append hb').length_eq.symm
  rw [hlen₁] at hx
  rw [hlen₁, hlenp] at hb
  rw [← List.take_append_drop (EK.str (SM.shore v) 1).length b']
  generalize b'.take (EK.str (SM.shore v) 1).length = x at hx ⊢
  generalize b'.drop (EK.str (SM.shore v) 1).length = b at hb ⊢
  unfold contentL
  rw [List.append_assoc, List.drop_left' hx, List.take_left' hx, SM.content_mid EK vcp v hi him,
    List.reverse_reverse, ← hb, List.drop_left' rfl, List.take_left' rfl]

include hJ hB hg in
/-- The coupon corner (`m > 1`): the vertex coupon contracted with the junction of its grade, incidence first. -/
theorem contentL_top_mem (hm : 1 < SM.half v) :
    PM.mem (WordNode.dualWord (EK.str (SM.shore v) 1) ++ (SM.cornerLegs EK vcp v (SM.half v)).map (SM.ltr EK vcp))
      (SM.contentL EK vcp v (SM.half v)) := by
  have hpred := SM.pred_gr EK vcp v hg (i := SM.half v) (by omega) le_rfl
  rw [SM.gr_top EK vcp v] at hpred
  obtain ⟨hr₁, hr₂⟩ := hg.range (SM.half v) (by omega) le_rfl
  rw [SM.gr_top EK vcp v] at hr₁ hr₂
  -- the junction of the grade of the coupon with its string moved last, against the vertex coupon
  have hJ' := PM.rot (u := EK.str (SM.shore v) (vcp v).grade)
    (v := WordNode.dualWord (EK.str (SM.shore v) 1) ++
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade))) (hJ _ _ hr₁ hr₂)
  have hcap := PM.cast (PM.juxt hJ' (hB v)) (show _ = (WordNode.dualWord (EK.str (SM.shore v) 1) ++
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade))) ++
      EK.str (SM.shore v) (vcp v).grade ++ WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++
      Kt.decWord (SM.shore v) (vcp v).dec by simp)
  have hcw : (SM.cornerLegs EK vcp v (SM.half v)).map (SM.ltr EK vcp) =
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade)) ++
        Kt.decWord (SM.shore v) (vcp v).dec := by
    rw [SM.cornerLegs_top EK vcp v hm, List.map_append, SM.ltr_stripB EK vcp v (by omega) (by omega),
      SM.ltr_decLegs EK vcp v]
    unfold stripWord
    rw [hpred]
  rw [hcw, ← List.append_assoc]
  refine PM.cap' hcap fun a z ha hz => ?_
  have hlen₁ : (WordNode.dualWord (EK.str (SM.shore v) 1)).length = (EK.str (SM.shore v) 1).length := by
    simp [WordNode.dualWord]
  have hlenp : (WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade))).length =
      (SM.stripB EK vcp v (SM.half v - 1)).length := by
    rw [SM.length_stripB]
    simp [WordNode.dualWord, stripWord, hpred]
  have hla := ha.length_eq.symm
  have hx := (valid_take_append ha).length_eq.symm
  have hb := (valid_drop_append ha).length_eq.symm
  rw [hlen₁] at hx
  rw [hlen₁, hlenp] at hb
  rw [← List.take_append_drop (EK.str (SM.shore v) 1).length a] at hla ⊢
  generalize a.take (EK.str (SM.shore v) 1).length = x at hx hla ⊢
  generalize a.drop (EK.str (SM.shore v) 1).length = b at hb hla ⊢
  unfold contentL
  rw [List.append_assoc, List.drop_left' hx, List.take_left' hx, SM.content_top EK vcp v hm,
    List.reverse_reverse, ← hb, List.drop_left' rfl, List.take_left' rfl]
  refine sumOver_congr Kt.dim _ fun t ht => ?_
  have ht' := ht.length_eq.symm
  have e₁ : x ++ b ++ t ++ t.reverse ++ z = (x ++ b ++ t) ++ (t.reverse ++ z) := by simp
  have e₂ : (x ++ b ++ t).length = (WordNode.dualWord (EK.str (SM.shore v) 1) ++
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade)) ++
      EK.str (SM.shore v) (vcp v).grade).length := by
    simp only [List.length_append] at hla ⊢
    omega
  have e₃ : (x ++ b).length = (WordNode.dualWord (EK.str (SM.shore v) 1) ++
      WordNode.dualWord (EK.str (SM.shore v) (predGrade EK.N (vcp v).grade))).length := by
    simpa using hla
  simp only [e₁]
  rw [List.take_left' e₂, List.drop_left' e₂, List.drop_left' e₃, List.take_left' e₃]
  ring

include hg in
/-- The lowest corner (`m > 1`): the cup of the string of grade one, incidence first. -/
theorem contentL_bot_mem (hm : 1 < SM.half v) :
    PM.mem (WordNode.dualWord (EK.str (SM.shore v) 1) ++ (SM.cornerLegs EK vcp v 1).map (SM.ltr EK vcp))
      (SM.contentL EK vcp v 1) := by
  have hcw : (SM.cornerLegs EK vcp v 1).map (SM.ltr EK vcp) =
      WordNode.dualWord (WordNode.dualWord (EK.str (SM.shore v) 1)) := by
    rw [SM.cornerLegs_bot EK vcp v hm, SM.ltr_stripA EK vcp v le_rfl hm, dualWord_dualWord]
    unfold stripWord
    rw [hg.bottom]
  rw [hcw]
  refine PM.cup' _ fun x a hx ha => ?_
  have hlen : x.length = (EK.str (SM.shore v) 1).length := by
    rw [← hx.length_eq]; simp [WordNode.dualWord]
  unfold contentL
  rw [List.drop_left' hlen, List.take_left' hlen, SM.content_bot EK vcp v hm]
  by_cases e : a = x.reverse
  · simp [e]
  · have e' : ¬ x.reverse = a := fun h => e h.symm
    simp only [e, e', ↓reduceIte]

include hB hg in
/-- The only corner of a vertex of degree two: the vertex coupon, incidence first. -/
theorem contentL_one_mem (hm : SM.half v = 1) :
    PM.mem (WordNode.dualWord (EK.str (SM.shore v) 1) ++ (SM.cornerLegs EK vcp v 1).map (SM.ltr EK vcp))
      (SM.contentL EK vcp v 1) := by
  have hg1 : (vcp v).grade = 1 := by
    rw [← SM.gr_top EK vcp v, hm]
    exact hg.bottom
  have hcw : (SM.cornerLegs EK vcp v 1).map (SM.ltr EK vcp) = Kt.decWord (SM.shore v) (vcp v).dec := by
    rw [SM.cornerLegs_one EK vcp v hm, SM.ltr_decLegs EK vcp v]
  rw [hcw]
  have h := hB v
  rw [hg1] at h
  refine PM.ext h fun l hl => ?_
  have hx := (valid_take_append hl).length_eq.symm
  have hlen : (WordNode.dualWord (EK.str (SM.shore v) 1)).length = (EK.str (SM.shore v) 1).length := by
    simp [WordNode.dualWord]
  rw [hlen] at hx
  unfold contentL
  rw [SM.content_one EK vcp v hm, List.reverse_reverse, List.take_append_drop]

include hJ hB hg in
/-- **The contents of a white corner, incidence first, are plane.** -/
theorem contentL_mem {i : ℕ} (hi : 1 ≤ i) (him : i ≤ SM.half v) :
    PM.mem (WordNode.dualWord (EK.str (SM.shore v) 1) ++ (SM.cornerLegs EK vcp v i).map (SM.ltr EK vcp))
      (SM.contentL EK vcp v i) := by
  rcases Nat.lt_or_ge 1 (SM.half v) with hm | hm
  · rcases Nat.lt_or_ge i (SM.half v) with h | h
    · rcases Nat.lt_or_ge 1 i with h' | h'
      · exact SM.contentL_mid_mem EK vcp PM hJ v hg (by omega) h
      · obtain rfl : i = 1 := by omega
        exact SM.contentL_bot_mem EK vcp PM v hg hm
    · obtain rfl : i = SM.half v := by omega
      exact SM.contentL_top_mem EK vcp PM hJ hB v hg hm
  · obtain rfl : i = 1 := by omega
    exact SM.contentL_one_mem EK vcp PM hB v hg (by omega)

include hJ hB hg in
/-- **The contents of a white corner, legs first, are plane** (the rotation of the contents incidence first). -/
theorem contentR_mem {i : ℕ} (hi : 1 ≤ i) (him : i ≤ SM.half v) :
    PM.mem ((SM.cornerLegs EK vcp v i).map (SM.ltr EK vcp) ++ WordNode.dualWord (EK.str (SM.shore v) 1))
      (SM.contentR EK vcp v i) := by
  refine PM.rot' (SM.contentL_mem EK vcp PM hJ hB v hg hi him) fun x b hx hb => ?_
  have hlx : x.length = (EK.str (SM.shore v) 1).length := by
    rw [← hx.length_eq]; simp [WordNode.dualWord]
  have hlb : b.length = (SM.cornerLegs EK vcp v i).length := by
    rw [← hb.length_eq]; simp
  unfold contentR contentL
  rw [List.take_left' hlb, List.drop_left' hlb, List.drop_left' hlx, List.take_left' hlx]

end Plane

/-! ### Pairs and regions -/

section Regions

variable (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ)
  (hJ : ∀ s j, 1 ≤ j → j ≤ EK.N → PM.mem (EK.str s j ++ (WordNode.dualWord (EK.str s 1) ++
    WordNode.dualWord (EK.str s (predGrade EK.N j)))) (EK.jn s j))
  (hB : ∀ v, PM.mem (WordNode.dualWord (EK.str (SM.shore v) (vcp v).grade) ++ Kt.decWord (SM.shore v) (vcp v).dec)
    (vcp v).B)
  (hE : PM.mem (EK.str true 1 ++ EK.str false 1) EK.edge)
  (hg : ∀ v, ChainGrades EK.N (SM.gr EK vcp v) (SM.half v))

/-- The legs of an odd dart are the corner legs of its corner index. -/
theorem legsOf_odd {y : SM.D} (hy : y.2.val % 2 = 1) :
    SM.legsOf EK vcp y = SM.cornerLegs EK vcp y.1 (SM.cornerIdx y) := by
  simp [legsOf, hy]

/-- The corner index of an odd dart lies between one and the half-degree. -/
theorem cornerIdx_range {y : SM.D} (hy : y.2.val % 2 = 1) : 1 ≤ SM.cornerIdx y ∧ SM.cornerIdx y ≤ SM.half y.1 := by
  have := y.2.isLt
  simp only [cornerIdx]
  omega

include hJ hB hE hg in
/-- **The map of a pair is plane**: the edge coupon between the contents of the corner of `R` (legs first) and the
corner of `L` (incidence first), contracted at the two incidences. -/
theorem pairMap_mem {y y' : SM.D} (hy : y.2.val % 2 = 1) (hy' : y'.2.val % 2 = 1) (hR : SM.shore y.1 = true)
    (hL : SM.shore y'.1 = false) :
    PM.mem ((SM.legsOf EK vcp y ++ SM.legsOf EK vcp y').map (SM.ltr EK vcp)) (SM.pairMap EK vcp y y') := by
  obtain ⟨hi₁, hi₂⟩ := SM.cornerIdx_range hy
  obtain ⟨hi₁', hi₂'⟩ := SM.cornerIdx_range hy'
  have hcR := SM.contentR_mem EK vcp PM hJ hB y.1 (hg y.1) hi₁ hi₂
  have hc_l := SM.contentL_mem EK vcp PM hJ hB y'.1 (hg y'.1) hi₁' hi₂'
  rw [hR] at hcR
  rw [hL] at hc_l
  rw [SM.legsOf_odd EK vcp hy, SM.legsOf_odd EK vcp hy', List.map_append]
  set cW := (SM.cornerLegs EK vcp y.1 (SM.cornerIdx y)).map (SM.ltr EK vcp)
  set cW' := (SM.cornerLegs EK vcp y'.1 (SM.cornerIdx y')).map (SM.ltr EK vcp)
  -- the edge coupon against the corner of `L`, contracted at its incidence
  have hG := PM.cap' (t' := fun l => sumOver Kt.dim (EK.str false 1) fun b =>
      EK.edge (l.take (EK.str true 1).length ++ b) *
        SM.content EK vcp y'.1 (SM.cornerIdx y') (l.drop (EK.str true 1).length) b)
    (PM.cast (PM.juxt hE hc_l) (show _ = EK.str true 1 ++ EK.str false 1 ++ WordNode.dualWord (EK.str false 1) ++ cW'
      by simp)) fun a c ha hc => by
      have hla : a.length = (EK.str true 1).length := ha.length_eq.symm
      refine sumOver_congr Kt.dim _ fun b hb => ?_
      have hlb : b.length = (EK.str false 1).length := hb.length_eq.symm
      rw [List.take_left' hla, List.drop_left' hla]
      have e₁ : (a ++ b ++ b.reverse ++ c).take (EK.str true 1 ++ EK.str false 1).length = a ++ b := by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc a]
        exact List.take_left' (by simp [hla, hlb])
      have e₂ : (a ++ b ++ b.reverse ++ c).drop (EK.str true 1 ++ EK.str false 1).length = b.reverse ++ c := by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc a]
        exact List.drop_left' (by simp [hla, hlb])
      rw [e₁, e₂]
      unfold contentL
      rw [List.drop_left' (by simp [hlb, hL]), List.take_left' (by simp [hlb, hL]), List.reverse_reverse]
  -- the corner of `R` against it, contracted at its incidence
  have hP := PM.cap' (t' := SM.pairMap EK vcp y y')
    (PM.cast (PM.juxt hcR hG) (show _ = cW ++ WordNode.dualWord (EK.str true 1) ++
      WordNode.dualWord (WordNode.dualWord (EK.str true 1)) ++ cW' by simp [dualWord_dualWord])) fun a c ha hc => by
      have hla : a.length = (SM.cornerLegs EK vcp y.1 (SM.cornerIdx y)).length := by
        rw [← ha.length_eq]; simp [cW]
      unfold pairMap
      rw [SM.legsOf_odd EK vcp hy, List.take_left' hla, List.drop_left' hla, sumOver_append_words,
        SymPlGH.Record.Direct.sumOver_dualWord]
      refine sumOver_congr Kt.dim _ fun w hw => ?_
      have hlw : w.length = (EK.str true 1).length := hw.length_eq.symm
      have hlw' : w.reverse.length = (cW ++ WordNode.dualWord (EK.str true 1)).length - a.length := by
        simp [hla, hlw, cW, WordNode.dualWord]
      have e₁ : (a ++ w.reverse ++ w.reverse.reverse ++ c).take (cW ++ WordNode.dualWord (EK.str true 1)).length =
          a ++ w.reverse := by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc a]
        exact List.take_left' (by simp [hla, hlw, cW, WordNode.dualWord])
      have e₂ : (a ++ w.reverse ++ w.reverse.reverse ++ c).drop (cW ++ WordNode.dualWord (EK.str true 1)).length =
          w.reverse.reverse ++ c := by
        rw [List.append_assoc, List.append_assoc, ← List.append_assoc a]
        exact List.drop_left' (by simp [hla, hlw, cW, WordNode.dualWord])
      rw [e₁, e₂, List.reverse_reverse]
      unfold contentR
      rw [List.take_left' hla, List.drop_left' hla, List.reverse_reverse, List.take_left' hlw,
        List.drop_left' hlw, ← sumOver_mul_left]
      refine sumOver_congr Kt.dim _ fun b _ => ?_
      rw [List.take_left' hlw, List.drop_left' hlw]
      ring
  exact hP

include hJ hB hE hg in
/-- **The region map of a list of corners read in pairs is plane**, when every pair is a corner of `R` followed by a
corner of `L`. -/
theorem regionOf_mem : ∀ cs : List SM.D, Even cs.length →
    (∀ pr ∈ SM.cornerPairs cs, pr.1.2.val % 2 = 1 ∧ pr.2.2.val % 2 = 1 ∧ SM.shore pr.1.1 = true ∧
      SM.shore pr.2.1 = false) →
    PM.mem ((cs.flatMap (SM.legsOf EK vcp)).map (SM.ltr EK vcp)) (SM.regionOf EK vcp cs)
  | [], _, _ => by
      refine PM.ext PM.unit fun l _ => ?_
      simp [regionOf]
  | [_], he, _ => by simp at he
  | y :: y' :: ys, he, hp => by
      obtain ⟨h1, h2, h3, h4⟩ := hp (y, y') (by simp [cornerPairs])
      have hys := regionOf_mem ys (by simp [Nat.even_add_one] at he ⊢; exact he)
        fun pr hpr => hp pr (by simp [cornerPairs, hpr])
      have hpm := SM.pairMap_mem EK vcp PM hJ hB hE hg h1 h2 h3 h4
      refine PM.ext (PM.cast (PM.juxt hpm hys) (by simp)) fun l _ => ?_
      simp only [regionOf, List.length_map, List.length_append]

end Regions

end SeedMap

end SymPlGH.Decision.Even.Open
