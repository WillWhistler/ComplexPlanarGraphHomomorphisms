module

public import SymPlGH.Decision.Branch.CycGen
public import SymPlGH.Decision.Branch.CycCode
public import SymPlGH.Decision.Primary.Rescale

/-!
# The left fields of the code's cyclic datum and of the cyclic datum of Lemma 45.1

Lemma 45.1: on each shore the pairs `(j mod h₂, f_j)` are generated under addition of tags
and pointwise multiplication, including `(0,1)`.

* `frameLeft_word`, `frameLeft_of_word`: the fields of the frame of `primaryCyclic` are the products of words
  of induced fields, graded by the sum of the grades.
* `indLeftProd`, `indLeftProd_scale`: a word of induced fields reads the product of the code's patterns at
  its degrees up to a nonzero constant.
* `PrimaryData.cycPres`, `PrimaryData.cycPal`: the presentation and the palette of the cyclic datum.
* `cycLeft_word`, `cycLeft_of_word`: the datum's left fields are the images of the induced words, with the
  sum of the degrees modulo `g = gcd(gradeOrder, 2^t)` as grade.
* `codeLeft`, `codeLeft_spec`, `datumLeft_spec`: every left code pair is a nonzero multiple of a datum field
  of its grade and conversely, read through the complex embedding.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Branch

open SymPlGH.TwoSorted PlanarCounting.Statement

variable {l r : ℕ} {F : ExactFieldPresentation} {B : Fin l → Fin r → F.K}

/-- Every left field of the frame presentation is a product of a word in the left fields of the
    induced palette. -/
theorem frameLeft_word (P : PrimaryData F B) (μ : Fin P.frame.presentation.leftFields.length) :
    ∃ ws : List (Fin P.lift.inducedPalette.leftFields.length),
      P.frame.presentation.leftFields.get μ = gradedProductTable P.lift.inducedPalette.leftFields ws ∧
      P.frame.residuePalette.left_grade μ =
        (ws.map fun m => P.lift.inducedGrading.left_grade m).sum % P.lift.inducedGrading.leftOrder :=
  frame_word _ _ _ _ _ _ _ _ _ _ μ

/-- Every product of a word in the left fields of the induced palette is a left field of the frame
    presentation. -/
theorem frameLeft_of_word (P : PrimaryData F B) (ws : List (Fin P.lift.inducedPalette.leftFields.length)) :
    ∃ μ : Fin P.frame.presentation.leftFields.length,
      P.frame.presentation.leftFields.get μ = gradedProductTable P.lift.inducedPalette.leftFields ws ∧
      P.frame.residuePalette.left_grade μ =
        (ws.map fun m => P.lift.inducedGrading.left_grade m).sum % P.lift.inducedGrading.leftOrder :=
  frame_of_word _ _ _ _ _ _ _ _ _ _ ws

/-- The root `zetaTwo t` is a `2^t`-th root of unity. -/
theorem zetaTwo_pow (t : ℕ) : zetaTwo t ^ (2 ^ t) = 1 := by
  unfold zetaTwo
  rw [← Complex.exp_natCast_mul]
  have h : ((2 ^ t : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (by norm_num : 0 < 2) t).ne'
  rw [show (((2 ^ t : ℕ) : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((2 ^ t : ℕ) : ℂ)) = 2 * Real.pi * Complex.I by
    field_simp]
  exact Complex.exp_two_pi_mul_I

/-- Reducing the entries of a list modulo `g` before summing does not change the sum modulo `g`. -/
theorem sum_mod_map_mod (g : ℕ) (L : List ℕ) : (L.map (· % g)).sum % g = L.sum % g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, ih, Nat.mod_mod, ← Nat.add_mod]

section Induced

variable (P : PrimaryData F B)

/-- The induced palette has as many left fields as the period of the cyclic datum. -/
theorem inducedLeft_length : P.lift.inducedPalette.leftFields.length = P.D.period := by
  simp [TwoPrimaryMarkLift.inducedPalette, ShoreMark]

/-- The `m`-th left field of the induced palette is the projected field of the `m`-th source label. -/
theorem inducedLeft_get (m : Fin P.lift.inducedPalette.leftFields.length) :
    P.lift.inducedPalette.leftFields.get m = P.lift.projectedField false (P.lift.sourceLabel false m) :=
  funext fun x => TwoPrimaryMarkLift.inducedMark_read P.lift false m x

/-- The moment mark degree of the `m`-th left source label is `m`. -/
theorem inducedLeft_degree (m : Fin P.lift.inducedPalette.leftFields.length) :
    Primary.momentMarkDegree P.D false (P.lift.sourceLabel false m) = m.val := rfl

/-- The left order of the induced grading is `gcd(gradeOrder, 2^t)`. -/
theorem induced_order : P.lift.inducedGrading.leftOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
  Primary.inducedGrading_shoreOrder P.D P.lift (Primary.primaryLift_spec P.D P.A P.C P.row P.column P.positive
    P.oddPeriod P.oddPeriodOdd P.t P.tensor P.outerRoots P.innerRoots P.hadC P.oddRows P.oddColumns
    P.parentPeriod P.roots P.laws).1 false

/-- The left grade of the `m`-th induced field is `m` modulo `gcd(gradeOrder, 2^t)`. -/
theorem inducedLeft_grade (m : Fin P.lift.inducedPalette.leftFields.length) :
    P.lift.inducedGrading.left_grade m = m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  have h := Primary.inducedGrading_shoreGrade P.D P.lift false m
  have ho := induced_order P
  change P.lift.inducedGrading.left_grade m = _ % _ % P.lift.inducedGrading.leftOrder at h
  rw [h, inducedLeft_degree, ho, Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left _ _)]

/-- The induced word of marks has the grade of the sum of its degrees. -/
theorem inducedLeft_wordGrade (ms : List (Fin P.lift.inducedPalette.leftFields.length)) :
    (ms.map fun m => P.lift.inducedGrading.left_grade m).sum % P.lift.inducedGrading.leftOrder =
      (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  rw [induced_order]
  have : (ms.map fun m => P.lift.inducedGrading.left_grade m) =
      (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
    rw [List.map_map]; exact List.map_congr_left fun m _ => inducedLeft_grade P m
  rw [this, sum_mod_map_mod]

/-- The projected field of an induced mark, in `F`. -/
def indLeftVal (m : Fin P.lift.inducedPalette.leftFields.length) (x : Fin P.n) : F.K :=
  P.lift.projectedField false (P.lift.sourceLabel false m) x

/-- The product of the projected fields of a word of induced marks, in `F`. -/
def indLeftProd (ms : List (Fin P.lift.inducedPalette.leftFields.length)) (x : Fin P.n) : F.K :=
  (ms.map fun m => indLeftVal P m x).prod

/-- The graded product table of a word of left fields of the induced palette is the listed product. -/
theorem gradedProductTable_inducedLeft (ms : List (Fin P.lift.inducedPalette.leftFields.length)) (x : Fin P.n) :
    gradedProductTable P.lift.inducedPalette.leftFields ms x = indLeftProd P ms x := by
  unfold gradedProductTable indLeftProd
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.prod_cons, Pi.mul_apply, ih, inducedLeft_get]
    rfl

variable {P} {w : PrimCert}

/-- **The product of an induced word reads the product of the code's patterns up to a nonzero
constant.** -/
theorem indLeftProd_scale (h : CertMatches w P) (ms : List (Fin P.lift.inducedPalette.leftFields.length)) :
    ∃ C : F.K, C ≠ 0 ∧ ∀ x : Fin P.n,
      F.complexEmbedding (indLeftProd P ms x) =
        F.complexEmbedding C * (ms.map fun m => patVal (zetaTwo P.t) (momentPat w false m.val) x.val).prod := by
  induction ms with
  | nil => exact ⟨1, one_ne_zero, fun x => by simp [indLeftProd]⟩
  | cons m ms ih =>
    obtain ⟨C, hC, hv⟩ := ih
    have hd : Primary.momentMarkDegree P.D false (P.lift.sourceLabel false m) < P.D.period := by
      rw [inducedLeft_degree]; exact (inducedLeft_length P) ▸ m.isLt
    obtain ⟨c, hc, hcv⟩ := projectedField_eq_scale h false (P.lift.sourceLabel false m) hd
    refine ⟨c * C, mul_ne_zero hc hC, fun x => ?_⟩
    have e1 : indLeftProd P (m :: ms) x = indLeftVal P m x * indLeftProd P ms x := by
      simp only [indLeftProd, List.map_cons, List.prod_cons]
    have e2 : F.complexEmbedding (indLeftVal P m x) = F.complexEmbedding c *
        patVal (zetaTwo P.t) (momentPat w false m.val) x.val := hcv x
    rw [e1, map_mul, hv x, e2, map_mul, List.map_cons, List.prod_cons]
    ring

end Induced

section Datum

variable (P : PrimaryData F B)

/-- The presentation of the cyclic datum's palette. -/
abbrev PrimaryData.cycPres : Presentation P.n P.n :=
  (P.frame.presentation.coefficientExtend P.cyclic.embed.toRingHom).edgeScaled P.cyclic.root⁻¹

/-- **The palette of the cyclic datum of Lemma 45.1** (`primaryCyclic`, local palette). -/
abbrev PrimaryData.cycPal : ResiduePalette P.cycPres := P.cyclic.palette

/-- The embedding into the cyclic presentation field, followed by its complex embedding, is the
    complex embedding of the base field. -/
theorem cyc_embed (a : F.K) : P.cycPres.field.complexEmbedding (P.cyclic.embed a) = F.complexEmbedding a := by
  change SymPlGH.Bridge.qbarComplexEmbedding (P.cyclic.field.intoQbar (P.cyclic.embed a)) =
    SymPlGH.Bridge.qbarComplexEmbedding (F.intoQbar a)
  exact congrArg _ (P.cyclic.preserve a)

/-- The left fields of the cyclic presentation are the images under the cyclic embedding of the
    left fields of the frame presentation. -/
theorem cycLeft_get (μ : Fin P.frame.presentation.leftFields.length) (x : Fin P.n) :
    P.cycPres.leftFields.get (coefficientLeftLabel P.cyclic.embed.toRingHom μ) x =
      P.cyclic.embed (P.frame.presentation.leftFields.get μ x) :=
  coefficientLeftLabel_get P.cyclic.embed.toRingHom μ x

/-- The left grade of a field of the cyclic palette is the residue grade of the frame field reduced
    modulo the residue order. -/
theorem cycLeft_grade (μ : Fin P.frame.presentation.leftFields.length) :
    P.cycPal.left_grade (coefficientLeftLabel P.cyclic.embed.toRingHom μ) =
      P.frame.residuePalette.left_grade μ % (P.frame.residuePalette.leftOrder.gcd (2 ^ P.t)) := by
  change P.frame.residuePalette.left_grade ((coefficientLeftLabel P.cyclic.embed.toRingHom).symm
    (coefficientLeftLabel P.cyclic.embed.toRingHom μ)) % _ = _
  rw [Equiv.symm_apply_apply]

/-- The left order of the residue palette of the frame is `gcd(gradeOrder, 2^t)`. -/
theorem frameLeft_order : P.frame.residuePalette.leftOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) :=
  induced_order P

/-- The left order of the cyclic palette is `gcd(gradeOrder, 2^t)`. -/
theorem cycLeft_order : P.cycPal.leftOrder = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  change P.frame.residuePalette.leftOrder.gcd (2 ^ P.t) = _
  rw [frameLeft_order, Nat.gcd_assoc, Nat.gcd_self]

/-- A datum label of the left shore is the image of an induced word, with its grade. -/
theorem cycLeft_word (μ : Fin P.cycPres.leftFields.length) :
    ∃ ms : List (Fin P.lift.inducedPalette.leftFields.length),
      (∀ x, P.cycPres.leftFields.get μ x = P.cyclic.embed (indLeftProd (F := F) P ms x)) ∧
      P.cycPal.left_grade μ = (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  obtain ⟨μ', rfl⟩ := (coefficientLeftLabel P.cyclic.embed.toRingHom).surjective μ
  obtain ⟨ms, hv, hg⟩ := frameLeft_word P μ'
  refine ⟨ms, fun x => ?_, ?_⟩
  · rw [cycLeft_get, hv, gradedProductTable_inducedLeft]
  · rw [cycLeft_grade, hg, inducedLeft_wordGrade, frameLeft_order, Nat.gcd_assoc, Nat.gcd_self, Nat.mod_mod]

/-- Every induced word is the image of a datum label of the left shore, with its grade. -/
theorem cycLeft_of_word (ms : List (Fin P.lift.inducedPalette.leftFields.length)) :
    ∃ μ : Fin P.cycPres.leftFields.length,
      (∀ x, P.cycPres.leftFields.get μ x = P.cyclic.embed (indLeftProd (F := F) P ms x)) ∧
      P.cycPal.left_grade μ = (ms.map fun m => m.val).sum % Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  obtain ⟨μ', hv, hg⟩ := frameLeft_of_word P ms
  refine ⟨coefficientLeftLabel P.cyclic.embed.toRingHom μ', fun x => ?_, ?_⟩
  · rw [cycLeft_get, hv, gradedProductTable_inducedLeft]
  · rw [cycLeft_grade, hg, inducedLeft_wordGrade, frameLeft_order, Nat.gcd_assoc, Nat.gcd_self, Nat.mod_mod]

end Datum

section Code

variable {P : PrimaryData F B} {w : PrimCert}

/-- For a certificate matching the outcome `P`, the grade modulus of the certificate is
    `gcd(gradeOrder, 2^t)` of `P`. -/
theorem gradeMod_eq (h : CertMatches w P) :
    gradeMod w.couponExponent w.period w.t = Nat.gcd P.D.gradeOrder (2 ^ P.t) := by
  rw [gradeMod, ← h.2.2.2.2.2.2.1, ← h.2.2.2.2.2.1, ← h.2.2.2.1]
  rfl

/-- The grade modulus of a certificate is positive. -/
theorem gradeMod_pos (coupon per t : ℕ) : 0 < gradeMod coupon per t :=
  Nat.gcd_pos_of_pos_right _ (pow_pos (by norm_num) t)

/-- The pairs of the left shore of the code. -/
def codeLeft (w : PrimCert) : List (ℕ × Pat) :=
  satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 [])

/-- Every generator of the left shore is the pair `(j mod g, momentPat w false j)` for some
    exponent `j` below the period. -/
theorem mem_gensLeft {g : ℕ} {v : ℕ × Pat} (hv : v ∈ shoreGens g w.period (w.moments.getD 0 [])) :
    ∃ j < w.period, v = (j % g, momentPat w false j) := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
  exact ⟨j, List.mem_range.mp hj, rfl⟩

/-- The pair `(j mod g, momentPat w false j)` is a left shore generator for every `j` below the
    period. -/
theorem gen_mem_gensLeft (g j : ℕ) (hj : j < w.period) :
    (j % g, momentPat w false j) ∈ shoreGens g w.period (w.moments.getD 0 []) :=
  List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

/-- For a matching certificate, every word of left shore generators is the image of a word in the
    left fields of the induced palette, each field `m` sent to the pair of `m mod g` and its moment
    pattern. -/
theorem gensLeft_word (h : CertMatches w P) {g : ℕ} (ws : List (ℕ × Pat))
    (hws : ∀ v ∈ ws, v ∈ shoreGens g w.period (w.moments.getD 0 [])) :
    ∃ ms : List (Fin P.lift.inducedPalette.leftFields.length),
      ws = ms.map fun m => (m.val % g, momentPat w false m.val) := by
  induction ws with
  | nil => exact ⟨[], rfl⟩
  | cons v ws ih =>
    obtain ⟨ms, hms⟩ := ih fun u hu => hws u (List.mem_cons_of_mem _ hu)
    obtain ⟨j, hj, rfl⟩ := mem_gensLeft (hws v List.mem_cons_self)
    have hj' : j < P.lift.inducedPalette.leftFields.length := by
      rw [inducedLeft_length, h.2.2.2.2.2.1]; exact hj
    exact ⟨⟨j, hj'⟩ :: ms, by rw [hms]; rfl⟩

/-- **A code pair of the left shore is a nonzero multiple of a datum field of the same grade.** -/
theorem codeLeft_spec (h : CertMatches w P) {p : ℕ × Pat} (hp : p ∈ codeLeft w) :
    ∃ C : F.K, C ≠ 0 ∧ ∃ μ : Fin P.cycPres.leftFields.length,
      (∀ x : Fin P.n, P.cycPres.field.complexEmbedding (P.cycPres.leftFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧ P.cycPal.left_grade μ = p.1 := by
  have hζ : zetaTwo w.t ^ (2 ^ w.t) = 1 := zetaTwo_pow w.t
  obtain ⟨ws, hws, htag, hval⟩ := saturate_sound hζ hp
  obtain ⟨ms, rfl⟩ := gensLeft_word h ws hws
  obtain ⟨C, hC, hsc⟩ := indLeftProd_scale h ms
  obtain ⟨μ, hμv, hμg⟩ := cycLeft_of_word P ms
  refine ⟨C, hC, μ, fun x => ?_, ?_⟩
  · rw [hμv]
    refine (cyc_embed P _).trans ?_
    rw [hsc, h.2.2.2.1, hval x.val (h.2.2.1 ▸ x.isLt), List.map_map]
    rfl
  · have hlt : p.1 < gradeMod w.couponExponent w.period w.t :=
      saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_gensLeft hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp
    rw [hμg, ← Nat.mod_eq_of_lt hlt, htag, gradeMod_eq h]
    have e : (ms.map fun m => (m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t), momentPat w false m.val)).map Prod.fst =
        (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
      rw [List.map_map, List.map_map]; rfl
    rw [e, sum_mod_map_mod]

/-- **A datum field of the left shore is a nonzero multiple of a code pair of the same grade.** -/
theorem datumLeft_spec (h : CertMatches w P) (μ : Fin P.cycPres.leftFields.length) :
    ∃ p ∈ codeLeft w, ∃ C : F.K, C ≠ 0 ∧
      (∀ x : Fin P.n, P.cycPres.field.complexEmbedding (P.cycPres.leftFields.get μ x) =
        F.complexEmbedding C * patVal (zetaTwo P.t) p.2 x.val) ∧ P.cycPal.left_grade μ = p.1 := by
  have hζ : zetaTwo w.t ^ (2 ^ w.t) = 1 := zetaTwo_pow w.t
  obtain ⟨ms, hμv, hμg⟩ := cycLeft_word P μ
  obtain ⟨C, hC, hsc⟩ := indLeftProd_scale h ms
  have hws : ∀ v ∈ ms.map (fun m => (m.val % gradeMod w.couponExponent w.period w.t, momentPat w false m.val)),
      v ∈ shoreGens (gradeMod w.couponExponent w.period w.t) w.period (w.moments.getD 0 []) := by
    intro v hv
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
    refine gen_mem_gensLeft _ _ ?_
    rw [← h.2.2.2.2.2.1, ← inducedLeft_length P]; exact m.isLt
  obtain ⟨p, hp, htag, hval⟩ := saturate_complete _ _ w.n hζ (gradeMod_pos _ _ _) (pow_pos (by norm_num) _) hws
  refine ⟨p, hp, C, hC, fun x => ?_, ?_⟩
  · rw [hμv]
    refine (cyc_embed P _).trans ?_
    rw [hsc, h.2.2.2.1, hval x.val (h.2.2.1 ▸ x.isLt), List.map_map]
    rfl
  · have hlt : p.1 < gradeMod w.couponExponent w.period w.t :=
      saturate_tag_lt (gradeMod_pos _ _ _) (fun v hv => by
        obtain ⟨j, -, rfl⟩ := mem_gensLeft hv; exact Nat.mod_lt _ (gradeMod_pos _ _ _)) hp
    rw [hμg, ← Nat.mod_eq_of_lt hlt, htag, gradeMod_eq h]
    have e : (ms.map fun m => (m.val % Nat.gcd P.D.gradeOrder (2 ^ P.t), momentPat w false m.val)).map Prod.fst =
        (ms.map fun m => m.val).map (· % Nat.gcd P.D.gradeOrder (2 ^ P.t)) := by
      rw [List.map_map, List.map_map]; rfl
    rw [e, sum_mod_map_mod]

end Code

end SymPlGH.Decision.Branch
