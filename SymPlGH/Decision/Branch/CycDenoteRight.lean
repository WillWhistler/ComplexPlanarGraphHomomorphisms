module

public import SymPlGH.Decision.Branch.CycDenote

/-!
# The right shore of the code's cyclic datum

Lemma 45.1, on the column shore (the same tests are used for columns): the statements
of `CycDenote` for the right fields.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- Every right field of the frame presentation is a product of a word in the right fields of the
    induced palette. -/
theorem frameRight_word (P : PrimaryData F B) (μ : Fin P.frame.presentation.rightFields.length) :
    ∃ ws : List (Fin P.lift.inducedPalette.rightFields.length),
      P.frame.presentation.rightFields.get μ = gradedProductTable P.lift.inducedPalette.rightFields ws ∧
      P.frame.residuePalette.right_grade μ =
        (ws.map fun m => P.lift.inducedGrading.right_grade m).sum % P.lift.inducedGrading.rightOrder :=
  frame_word _ _ _ _ _ _ _ _ _ _ μ

/-- Every product of a word in the right fields of the induced palette is a right field of the
    frame presentation. -/
theorem frameRight_of_word (P : PrimaryData F B) (ws : List (Fin P.lift.inducedPalette.rightFields.length)) :
    ∃ μ : Fin P.frame.presentation.rightFields.length,
      P.frame.presentation.rightFields.get μ = gradedProductTable P.lift.inducedPalette.rightFields ws ∧
      P.frame.residuePalette.right_grade μ =
        (ws.map fun m => P.lift.inducedGrading.right_grade m).sum % P.lift.inducedGrading.rightOrder :=
  frame_of_word _ _ _ _ _ _ _ _ _ _ ws

section Induced

variable (P : PrimaryData F B)

/-- The induced palette has as many right fields as the period of the cyclic datum. -/
theorem inducedRight_length : P.lift.inducedPalette.rightFields.length = P.D.period := by
  simp [TwoPrimaryMarkLift.inducedPalette, ShoreMark]

/-- The `m`-th right field of the induced palette is the projected field of the `m`-th source
    label. -/
theorem inducedRight_get (m : Fin P.lift.inducedPalette.rightFields.length) :
    P.lift.inducedPalette.rightFields.get m = P.lift.projectedField true (P.lift.sourceLabel true m) :=
  funext fun x => TwoPrimaryMarkLift.inducedMark_read P.lift true m x

/-- The moment mark degree of the `m`-th right source label is `m`. -/
theorem inducedRight_degree (m : Fin P.lift.inducedPalette.rightFields.length) :
    Primary.momentMarkDegree P.D true (P.lift.sourceLabel true m) = m.val := rfl

/-- The right order of the induced grading is `gcd(gradeOrder, 2^t)`. -/
theorem induced_order_right : P.lift.inducedGrading.rightOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
  Primary.inducedGrading_shoreOrder P.D P.lift (Primary.primaryLift_spec P.D P.A P.C P.row P.column P.positive
    P.oddPeriod P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns
    P.parentPeriod P.roots P.laws).1 true

/-- The right grade of the `m`-th induced field is `m` modulo `gcd(gradeOrder, 2^t)`. -/
theorem inducedRight_grade (m : Fin P.lift.inducedPalette.rightFields.length) :
    P.lift.inducedGrading.right_grade m = m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  have h := Primary.inducedGrading_shoreGrade P.D P.lift true m
  have ho := induced_order_right P
  change P.lift.inducedGrading.right_grade m = _ % _ % P.lift.inducedGrading.rightOrder at h
  rw [h, inducedRight_degree, ho, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _)]

/-- The induced word of marks has the grade of the sum of its degrees. -/
theorem inducedRight_wordGrade (ms : List (Fin P.lift.inducedPalette.rightFields.length)) :
    (ms.map fun m => P.lift.inducedGrading.right_grade m).sum % P.lift.inducedGrading.rightOrder =
      (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  rw [induced_order_right]
  have : (ms.map fun m => P.lift.inducedGrading.right_grade m) =
      (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
    rw [List.map_map]; exact List.map_congr_left fun m _ => inducedRight_grade P m
  rw [this, sum_mod_map_mod]

/-- The projected field of an induced mark, in `F`. -/
def indRightVal (m : Fin P.lift.inducedPalette.rightFields.length) (x : Fin P.n) : F.K :=
  P.lift.projectedField true (P.lift.sourceLabel true m) x

/-- The product of the projected fields of a word of induced marks, in `F`. -/
def indRightProd (ms : List (Fin P.lift.inducedPalette.rightFields.length)) (x : Fin P.n) : F.K :=
  (ms.map fun m => indRightVal P m x).prod

/-- The graded product table of a word of right fields of the induced palette is the listed
    product. -/
theorem gradedProductTable_inducedRight (ms : List (Fin P.lift.inducedPalette.rightFields.length)) (x : Fin P.n) :
    gradedProductTable P.lift.inducedPalette.rightFields ms x = indRightProd P ms x := by
  unfold gradedProductTable indRightProd
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, inducedRight_get]
    rfl

variable {P} {w : PrimCert}

/-- **The product of an induced word reads the product of the code's patterns up to a nonzero
constant.** -/
theorem indRightProd_scale (h : CertMatches w P) (ms : List (Fin P.lift.inducedPalette.rightFields.length)) :
    ∃ C : F.K, C ≠ 0 ∧ ∀ x : Fin P.n,
      F.complexEmbedding (indRightProd P ms x) =
        F.complexEmbedding C * (ms.map fun m => patVal (zetaTwo P.t) (momentPat w true m.val) x.val).prod := by
  induction ms with
  | nil => exact ⟨1, one_ne_zero, fun x => by simp [indRightProd]⟩
  | cons m ms ih =>
    obtain ⟨C, hC, hv⟩ := ih
    have hd : Primary.momentMarkDegree P.D true (P.lift.sourceLabel true m) < P.D.period := by
      rw [inducedRight_degree]; exact (inducedRight_length P) ▸ m.isLt
    obtain ⟨c, hc, hcv⟩ := projectedField_eq_scale h true (P.lift.sourceLabel true m) hd
    refine ⟨c * C, mul_ne_zero hc hC, fun x => ?_⟩
    have e1 : indRightProd P (m :: ms) x = indRightVal P m x * indRightProd P ms x := by
      simp only [indRightProd, List.map_cons, List.prod_cons]
    have e2 : F.complexEmbedding (indRightVal P m x) = F.complexEmbedding c *
        patVal (zetaTwo P.t) (momentPat w true m.val) x.val := hcv x
    rw [e1, map_mul, hv x, e2, map_mul, List.map_cons, List.prod_cons]
    ring

end Induced

section Datum

variable (P : PrimaryData F B)

/-- The right fields of the cyclic presentation are the images under the cyclic embedding of the
    right fields of the frame presentation. -/
theorem cycRight_get (μ : Fin P.frame.presentation.rightFields.length) (x : Fin P.n) :
    P.cycPres.rightFields.get (coefficientRightLabel P.cyclic.embed.toRingHom μ) x =
      P.cyclic.embed (P.frame.presentation.rightFields.get μ x) :=
  coefficientRightLabel_get P.cyclic.embed.toRingHom μ x

/-- The right grade of a field of the cyclic palette is the residue grade of the frame field
    reduced modulo the residue order. -/
theorem cycRight_grade (μ : Fin P.frame.presentation.rightFields.length) :
    P.cycPal.right_grade (coefficientRightLabel P.cyclic.embed.toRingHom μ) =
      P.frame.residuePalette.right_grade μ % (P.frame.residuePalette.rightOrder.gcd (2 ^ P.t)) := by
  change P.frame.residuePalette.right_grade ((coefficientRightLabel P.cyclic.embed.toRingHom).symm
    (coefficientRightLabel P.cyclic.embed.toRingHom μ)) % _ = _
  rw [Equiv.symm_apply_apply]

/-- The right order of the residue palette of the frame is `gcd(gradeOrder, 2^t)`. -/
theorem frameRight_order : P.frame.residuePalette.rightOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
  induced_order_right P

/-- The right order of the cyclic palette is `gcd(gradeOrder, 2^t)`. -/
theorem cycRight_order : P.cycPal.rightOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  change P.frame.residuePalette.rightOrder.gcd (2 ^ P.t) = _
  rw [frameRight_order, Nat.gcd_assoc, Nat.gcd_self]

/-- A datum label of the right shore is the image of an induced word, with its grade. -/
theorem cycRight_word (μ : Fin P.cycPres.rightFields.length) :
    ∃ ms : List (Fin P.lift.inducedPalette.rightFields.length),
      (∀ x, P.cycPres.rightFields.get μ x = P.cyclic.embed (indRightProd (F := F) P ms x)) ∧
      P.cycPal.right_grade μ = (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  obtain ⟨μ', rfl⟩ := (coefficientRightLabel P.cyclic.embed.toRingHom).surjective μ
  obtain ⟨ms, hv, hg⟩ := frameRight_word P μ'
  refine ⟨ms, fun x => ?_, ?_⟩
  · rw [cycRight_get, hv, gradedProductTable_inducedRight]
  · rw [cycRight_grade, hg, inducedRight_wordGrade, frameRight_order, Nat.gcd_assoc, Nat.gcd_self, Nat.mod_mod]

/-- Every induced word is the image of a datum label of the right shore, with its grade. -/
theorem cycRight_of_word (ms : List (Fin P.lift.inducedPalette.rightFields.length)) :
    ∃ μ : Fin P.cycPres.rightFields.length,
      (∀ x, P.cycPres.rightFields.get μ x = P.cyclic.embed (indRightProd (F := F) P ms x)) ∧
      P.cycPal.right_grade μ = (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  obtain ⟨μ', hv, hg⟩ := frameRight_of_word P ms
  refine ⟨coefficientRightLabel P.cyclic.embed.toRingHom μ', fun x => ?_, ?_⟩
  · rw [cycRight_get, hv, gradedProductTable_inducedRight]
  · rw [cycRight_grade, hg, inducedRight_wordGrade, frameRight_order, Nat.gcd_assoc, Nat.gcd_self, Nat.mod_mod]

end Datum

section Code

variable {P : PrimaryData F B} {w : PrimCert}

/-- The pairs of the right shore of the code. -/
def codeRight (w : PrimCert) : List (ℕ × Pat) :=
  satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 [])

/-- Every generator of the right shore is the pair `(j mod g, momentPat w true j)` for some
    exponent `j` below the period. -/
theorem mem_gensRight {g : ℕ} {v : ℕ × Pat} (hv : v ∈ shoreGens g w.period (w.moments.getD 1 [])) :
    ∃ j < w.period, v = (j % g, momentPat w true j) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- The pair `(j mod g, momentPat w true j)` is a right shore generator for every `j` below the
    period. -/
theorem gen_mem_gensRight (g j : ℕ) (hj : j < w.period) :
    (j % g, momentPat w true j) ∈ shoreGens g w.period (w.moments.getD 1 []) :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- For a matching certificate, every word of right shore generators is the image of a word in the
    right fields of the induced palette, each field `m` sent to the pair of `m mod g` and its
    moment pattern. -/
theorem gensRight_word (h : CertMatches w P) {g : ℕ} (ws : List (ℕ × Pat))
    (hws : ∀ v ∈ ws, v ∈ shoreGens g w.period (w.moments.getD 1 [])) :
    ∃ ms : List (Fin P.lift.inducedPalette.rightFields.length),
      ws = ms.map fun m => (m.val % g, momentPat w true m.val) := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons v ws ih =>
    obtain ⟨ms, hms⟩ := ih fun u hu => hws u (List.mem_cons_of_mem _ hu)
    obtain ⟨j, hj, rfl⟩ := mem_gensRight (hws v List.mem_cons_self)
    have hj' : j < P.lift.inducedPalette.rightFields.length := by
      rw [inducedRight_length, h.2.2.2.2.2.1]; exact hj
    exact ⟨⟨j, hj'⟩ :: ms, by rw [hms]; rfl⟩

/-- **A code pair of the right shore is a nonzero multiple of a datum field of the same grade.** -/
theorem codeRight_spec (h : CertMatches w P) {p : ℕ × Pat} (hp : p ∈ codeRight w) :
    ∃ C : F.K, C ≠ 0 ∧ ∃ μ : Fin P.cycPres.rightFields.length,
      (∀ x : Fin P.n, P.cycPres.field.complexEmbedding (P.cycPres.rightFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧ P.cycPal.right_grade μ = p.1 := by
  have hζ : zetaTwo w.t ^ (2 ^ w.t) = 1 := zetaTwo_pow w.t
  obtain ⟨ws, hws, htag, hval⟩ := saturate_sound hζ hp
  obtain ⟨ms, rfl⟩ := gensRight_word h ws hws
  obtain ⟨C, hC, hsc⟩ := indRightProd_scale h ms
  obtain ⟨μ, hμv, hμg⟩ := cycRight_of_word P ms
  refine ⟨C, hC, μ, fun x => ?_, ?_⟩
  · rw [hμv]
    refine (cyc_embed P _).trans ?_
    rw [hsc, h.2.2.2.1, hval x.val (h.2.2.1 ▸ x.isLt), List.map_map]
    rfl
  · have hlt : p.1 < gradeMod w.couponExponent w.period w.t :=
      saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_gensRight hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp
    rw [hμg, ← Nat.mod_eq_of_lt hlt, htag, gradeMod_eq h]
    have e : (ms.map fun m => (m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t), momentPat w true m.val)).map Prod.fst =
        (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
      rw [List.map_map, List.map_map]; rfl
    rw [e, sum_mod_map_mod]

/-- **A datum field of the right shore is a nonzero multiple of a code pair of the same grade.** -/
theorem datumRight_spec (h : CertMatches w P) (μ : Fin P.cycPres.rightFields.length) :
    ∃ p ∈ codeRight w, ∃ C : F.K, C ≠ 0 ∧
      (∀ x : Fin P.n, P.cycPres.field.complexEmbedding (P.cycPres.rightFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧ P.cycPal.right_grade μ = p.1 := by
  have hζ : zetaTwo w.t ^ (2 ^ w.t) = 1 := zetaTwo_pow w.t
  obtain ⟨ms, hμv, hμg⟩ := cycRight_word P μ
  obtain ⟨C, hC, hsc⟩ := indRightProd_scale h ms
  have hws : ∀ v ∈ ms.map (fun m => (m.val % gradeMod w.couponExponent w.period w.t, momentPat w true m.val)),
      v ∈ shoreGens (gradeMod w.couponExponent w.period w.t) w.period (w.moments.getD 1 []) := by
    intro v hv
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
    refine gen_mem_gensRight _ _ ?_
    rw [← h.2.2.2.2.2.1, ← inducedRight_length P]; exact m.isLt
  obtain ⟨p, hp, htag, hval⟩ := saturate_complete _ _ w.n hζ (gradeMod_pos _ _ _) (pow_pos (by norm_num) _) hws
  refine ⟨p, hp, C, hC, fun x => ?_, ?_⟩
  · rw [hμv]
    refine (cyc_embed P _).trans ?_
    rw [hsc, h.2.2.2.1, hval x.val (h.2.2.1 ▸ x.isLt), List.map_map]
    rfl
  · have hlt : p.1 < gradeMod w.couponExponent w.period w.t :=
      saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_gensRight hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp
    rw [hμg, ← Nat.mod_eq_of_lt hlt, htag, gradeMod_eq h]
    have e : (ms.map fun m => (m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t), momentPat w true m.val)).map Prod.fst =
        (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
      rw [List.map_map, List.map_map]; rfl
    rw [e, sum_mod_map_mod]

end Code


end SymPlGH.Decision.Branch
