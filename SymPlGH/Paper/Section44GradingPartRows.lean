module

public import SymPlGH.Decision.Compile.Bal.OddCol.SizeGP
public import SymPlGH.Decision.Compile.Bal.OddCol.GradBrg
public import SymPlGH.Decision.Compile.Bal.OddCol.GradLet
public import SymPlGH.Paper.Section44PrintedRowsSplit

/-!
# The numbers of the grading part of a graded table (Table 45.bounds, rows 13, 20, 22–24; (VB2))

The numbers of the grading part `gpartOf` of a graded table that the printed rows bound, read off the table:

* row 13: one bridge entry per bridge index (`length_brg_gpartOf`);
* row 20: the factors are those of the table (`fac_gpartOf`);
* rows 22 and 24: the summand words of the presented wraps, of the objects `B_r` of the rules and of the objects `A_Z`
  of the input letters have as many letters as their words have leaves (`wrap_words_le_gpartOf`,
  `rule_words_le_gpartOf`, `ans_words_le_gpartOf`);
* row 23: the reduced grade word of an input letter, the sum of the absolute values of its label exponents, is at most
  the length of its string (`gradeLen_le_gpartOf`);
* (VB2): the numbers of terms of the presentations are the numbers of summands of the presented objects
  (`wrap_terms_gpartOf`, `rule_terms_gpartOf`, `ans_terms_gpartOf`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Graded SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat

universe u v

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

/-! ### Presented objects as listed presented objects -/

section Pres

variable (hz : 𝟙 z = 0)
  (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
  (idx : ℕ → ℕ)

/-- **The terms of a listed presentation are the summands of the presented object.** -/
theorem length_presSums : (presSums (Db := extData G R D hz O) P idx).length = Fintype.card P.ι := by
  simp [presSums]

/-- **The words of the terms of a listed presentation have as many letters as the summand words have leaves.** -/
theorem presSums_word_le {W : ℕ} (hP : LeavesLe W P) :
    ∀ sm ∈ presSums (Db := extData G R D hz O) P idx, sm.1.length ≤ W := by
  intro sm hsm
  unfold presSums at hsm
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hsm
  have hq' : q < Fintype.card P.ι := List.mem_range.1 hq
  simp only [hq', ↓reduceDIte]
  exact (GradTab.ol_extData_len hz _).le.trans (hP _)

theorem presWords_presC_le {W : ℕ} (hP : LeavesLe W P) :
    ∀ w ∈ SymPlGH.Paper.PrintedRows.presWords (presC (Db := extData G R D hz O) P idx), w.length ≤ W := by
  intro w hw
  obtain ⟨sm, hsm, rfl⟩ := List.mem_map.1 hw
  exact presSums_word_le hz P idx hP sm hsm

end Pres

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC)

/-! ### Rows 13 and 20 -/

/-- Row 20: the factors of the grading part are those of the table. -/
theorem fac_gpartOf : (T.gpartOf hz k N₀ ms).fac = T.fac := rfl

/-- The witnesses of the memberships of the grading part. -/
theorem mems_gpartOf : (T.gpartOf hz k N₀ ms).mems = ms := rfl

/-! ### Rows 22 and 24: the words of the presentations -/

/-- **Row 22: the plain wires of a conjugate**: every summand word of every wrap entry has at most `W` letters when
the presented wraps of all grading letters have words of at most `W` leaves. -/
theorem wrap_words_le_gpartOf {W : ℕ} (hU : ∀ a, LeavesLe W (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe W ((T.gc.ltr a).W.letter l).obj) :
    ∀ wr ∈ (T.gpartOf hz k N₀ ms).wraps, ∀ sm ∈ wr.2.2, sm.1.length ≤ W := by
  intro wr hwr sm hsm
  rw [wraps_gpartOf] at hwr
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hwr
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hp
  refine presSums_word_le hz _ _ ?_ sm hsm
  unfold wrapObj
  split
  · exact hU _
  · exact hL _ _

/-- **Row 24: the plain wires of a relation**: every summand word of the object `B_r` of every rule entry has at most
`W` letters when the objects of all legal rules have words of at most `W` leaves. -/
theorem rule_words_le_gpartOf {W : ℕ} (hB : ∀ r h, LeavesLe W (T.gc.Rs.B r h)) :
    ∀ r ∈ (T.gpartOf hz k N₀ ms).rules, ∀ w ∈ SymPlGH.Paper.PrintedRows.presWords r.2.1, w.length ≤ W := by
  intro r hr w hw
  rw [rules_gpartOf] at hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
  refine presWords_presC_le hz _ _ ?_ w hw
  unfold ruleB
  simp only [hx, ↓reduceDIte]
  exact hB _ _

/-- **Row 24: the plain wires of a carried wire**: every summand word of the object `A_Z` of every input entry has at
most `W` letters when the objects of all input letters have words of at most `W` leaves. -/
theorem ans_words_le_gpartOf {W : ℕ} (hA : ∀ y, LeavesLe W (T.inp.A y)) :
    ∀ a ∈ (T.gpartOf hz k N₀ ms).ans, ∀ w ∈ SymPlGH.Paper.PrintedRows.presWords a.2.2.1, w.length ≤ W := by
  intro a ha w hw
  rw [ans_gpartOf] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  refine presWords_presC_le hz _ _ ?_ w hw
  unfold ansA
  simp only [hzi', ↓reduceDIte]
  exact hA _

/-! ### Row 23: the reduced grade word of a carried wire -/

theorem length_ansStr (fac : List ℕ) (exps : List ℤ) :
    (ansStr fac exps).length = ((List.range fac.length).map fun i => (exps.getD i 0).natAbs).sum := by
  unfold ansStr
  rw [List.length_flatMap]
  simp

theorem sum_natAbs_eq_of_length_le (exps : List ℤ) {n : ℕ} (h : exps.length ≤ n) :
    (exps.map Int.natAbs).sum = ((List.range n).map fun i => (exps.getD i 0).natAbs).sum := by
  induction exps generalizing n with
  | nil => simp
  | cons e es ih =>
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_map,
      ih (n := n) (by simp at h; omega)]
    simp only [List.getD_cons_zero]
    congr 1

/-- **Row 23: the reduced grade word of a carried wire** has at most as many letters as the string of the input
letter: the sum of the absolute values of the label exponents is the length of the answer string, when there is at
most one exponent per factor. -/
theorem gradeLen_le_gpartOf {S : ℕ} (hexp : ∀ y, (T.exps y).length ≤ T.fac.length)
    (hv : ∀ y, (T.inp.v y).length ≤ S) :
    ∀ a ∈ (T.gpartOf hz k N₀ ms).ans, SymPlGH.Paper.PrintedRows.gradeLen a ≤ S := by
  intro a ha
  rw [ans_gpartOf] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  show ((if h : zi < T.nZ then T.exps (T.eZ ⟨zi, h⟩) else []).map Int.natAbs).sum ≤ S
  simp only [hzi', ↓reduceDIte]
  set y := T.eZ ⟨zi, hzi'⟩
  have h1 := congrArg List.length (T.hv y)
  rw [List.length_map, length_ansStr] at h1
  rw [sum_natAbs_eq_of_length_le _ (hexp y), ← h1]
  exact hv y

/-! ### (VB2): the numbers of terms -/

/-- (VB2): the terms of a wrap entry are the summands of the presented wrap. -/
theorem wrap_terms_gpartOf : ∀ wr ∈ (T.gpartOf hz k N₀ ms).wraps, ∃ (a : GLetter T.gc.Φ.n) (c : ℕ),
    c ≤ (bimDims G R D z).length ∧ wr.1 = T.lets.idxOf a ∧ wr.2.1 = c ∧
      wr.2.2.length = Fintype.card (T.wrapObj a c).ι := by
  intro wr hwr
  rw [wraps_gpartOf] at hwr
  obtain ⟨p, hp, hpw⟩ := List.mem_flatMap.1 hwr
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hpw
  refine ⟨p.1, c, Nat.lt_succ_iff.1 (List.mem_range.1 hc), ?_, rfl, length_presSums hz _ _⟩
  obtain ⟨i, hi, rfl⟩ : ∃ i, ∃ hi : i < T.lets.length, p = (T.lets[i], i) := by
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hp
    rw [List.length_zipIdx] at hi
    refine ⟨i, hi, ?_⟩
    rw [← e, List.getElem_zipIdx]
    simp
  show i = T.lets.idxOf T.lets[i]
  exact (List.Nodup.idxOf_getElem T.lets_nodup i hi).symm

/-- (VB2): the terms of a rule entry are the summands of the object of its rule. -/
theorem rule_terms_gpartOf : ∀ r ∈ (T.gpartOf hz k N₀ ms).rules, ∃ (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ),
    r.1 = FactorsC.cr T.gc.Φ x ∧ r.2.1.2.length = Fintype.card (T.gc.Rs.B x h).ι ∧
      r.2.1.1 = (extData G R D hz O).flatCat.ol (T.gc.Rs.B x h).X := by
  intro r hr
  rw [rules_gpartOf] at hr
  obtain ⟨xc, hx, rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, hxl, rfl⟩ := FactorsC.exists_of_mem_allRules T.gc.Φ hx
  refine ⟨x, hxl, rfl, ?_, ?_⟩
  · show (presSums (Db := extData G R D hz O) (T.ruleB (FactorsC.cr T.gc.Φ x)) _).length = _
    rw [length_presSums, T.ruleB_eq hxl]
  · show (extData G R D hz O).flatCat.ol (T.ruleB (FactorsC.cr T.gc.Φ x)).X = _
    rw [T.ruleB_eq hxl]

/-- (VB2): the terms of an input entry are the summands of the object `A_Z` of its input letter. -/
theorem ans_terms_gpartOf : ∀ a ∈ (T.gpartOf hz k N₀ ms).ans, ∃ y : T.inp.ι,
    a.2.2.1.2.length = Fintype.card (T.inp.A y).ι ∧ a.2.2.1.1 = (extData G R D hz O).flatCat.ol (T.inp.A y).X := by
  intro a ha
  rw [ans_gpartOf] at ha
  obtain ⟨zi, hzi, rfl⟩ := List.mem_map.1 ha
  have hzi' : zi < T.nZ := List.mem_range.1 hzi
  refine ⟨T.eZ ⟨zi, hzi'⟩, ?_, ?_⟩
  · show (presSums (Db := extData G R D hz O) (T.ansA zi) _).length = _
    rw [length_presSums]
    unfold ansA
    simp only [hzi', ↓reduceDIte]
  · show (extData G R D hz O).flatCat.ol (T.ansA zi).X = _
    unfold ansA
    simp only [hzi', ↓reduceDIte]

end GradTab

/-! ### (VB2): the sizes of the presented objects -/

section Sizes

open SymPlGH.Paper.PrintedRows

/-- **The realized size of a word of the balanced data is at most the product of the sizes of its letter codes**
(the balanced product is at most as large as the product). -/
theorem card_balTree_le (Db : BalData) : ∀ W : Word ℕ,
    Fintype.card (BimTree.obj (balTree Db.A W)).bim.ι ≤ ((wflatU W).map Db.dimU).prod
  | .empty => by
    change Fintype.card (Fin Db.F.k) ≤ _
    simp
  | .letter g => by
    change Fintype.card (Db.A g).bim.ι ≤ _
    rw [Fintype.card_congr (Db.enum g), Fintype.card_fin]
    simp
  | .tensor U V => by
    refine (card_tensor_le _ _).trans ?_
    rw [wflatU_tensor, List.map_append, List.prod_append]
    exact Nat.mul_le_mul (card_balTree_le Db U) (card_balTree_le Db V)

/-- The realized size of an object of the balanced data is at most the product of the sizes of its letter list. -/
theorem card_bo_le (Db : BalData) (X : BalObj Db.A) :
    Fintype.card X.bo.bim.ι ≤ ((Db.flatCat.ol X).map Db.dimU).prod :=
  card_balTree_le Db X.word

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) (s : Shape)

/-- **The letter sizes of a shape whose letters have at least the sizes of the letters of the table** bound the sizes
of the letter codes of the balanced data: the unit, the letters of the shape and the outer letters of the grading
part. -/
theorem dimU_le_letterSize (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i) (c : ℕ) :
    (extData G R D hz O).dimU c ≤ letterSize s (T.gpartOf hz k N₀ ms) c := by
  unfold letterSize
  split_ifs with hc
  · rcases c with _ | i
    · show F.k ≤ s.cdim 0
      simp [Shape.cdim, hk]
    · show (extDims G R D z O).getD i 0 ≤ s.cdim (i + 1)
      have hi : i < (bimDims G R D z).length := by omega
      simp only [Shape.cdim, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [extDims, List.getD_append _ _ _ _ hi]
      exact hdim i hi
  · rw [outer_gpartOf, outerEntries]
    obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 := ⟨c - 1, by omega⟩
    show (extDims G R D z O).getD i 0 ≤ _
    set m' := i + 1 - s.dims.length - 1 with hm'
    by_cases hm : m' < O.length
    · have e : ((List.range O.length).map fun m' => ((extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'),
          (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i),
          (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i + 1))).getD m' (0, [], []) =
          ((extData G R D hz O).dimU ((bimDims G R D z).length + 1 + m'),
          (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i),
          (List.range k).map (fun i => N₀ + k + m' * (2 * k) + 2 * i + 1)) := by
        rw [List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_range]
      rw [e, show (bimDims G R D z).length + 1 + m' = i + 1 by omega]
      exact le_rfl
    · have h0 : (extDims G R D z O).getD i 0 = 0 :=
        List.getD_eq_default _ _ (by simp only [extDims, List.length_append, List.length_map]; omega)
      rw [h0]
      exact Nat.zero_le _

/-- **(VB2) The size of a listed presented object bounds the realized size of its object.** -/
theorem card_le_presSize (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (P : PObj (genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))))
    (idx : ℕ → ℕ) :
    Fintype.card P.X.bo.bim.ι ≤ presSize s (T.gpartOf hz k N₀ ms) (presC (Db := extData G R D hz O) P idx) := by
  show Fintype.card P.X.bo.bim.ι ≤ (((extData G R D hz O).flatCat.ol P.X).map (letterSize s (T.gpartOf hz k N₀ ms))).prod
  exact (card_bo_le (extData G R D hz O) P.X).trans
    (List.prod_le_prod fun c _ => T.dimU_le_letterSize hz k N₀ ms s hk hlen hdim c)

set_option maxHeartbeats 800000 in
/-- **(VB2) The size of the conjugate presented by a wrap entry bounds the realized size of the presented wrap.** -/
theorem card_le_wrapSize (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i) :
    ∀ wr ∈ (T.gpartOf hz k N₀ ms).wraps, ∃ (a : GLetter T.gc.Φ.n) (c : ℕ), c ≤ (bimDims G R D z).length ∧
      wr.2.2.length = Fintype.card (T.wrapObj a c).ι ∧
      Fintype.card (T.wrapObj a c).X.bo.bim.ι ≤ wrapSize s (T.gpartOf hz k N₀ ms) wr := by
  intro wr hwr
  obtain ⟨a, c, hc, h1, h2, h3⟩ := T.wrap_terms_gpartOf hz k N₀ ms wr hwr
  refine ⟨a, c, hc, h3, (card_bo_le (extData G R D hz O) (T.wrapObj a c).X).trans ?_⟩
  rw [T.ol_wrapObj hz a k N₀ hc]
  have hget : (T.gpartOf hz k N₀ ms).lets.getD wr.1 ((0, false), (0, 0), (0, 0, 0), 0) = T.letEntry k N₀ a := by
    have hlt := List.idxOf_lt_length_of_mem (T.mem_lets a)
    rw [h1, lets_gpartOf, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]
  have hcd : (extData G R D hz O).dimU c ≤ s.cdim c := by
    have := T.dimU_le_letterSize hz k N₀ ms s hk hlen hdim c
    unfold letterSize at this
    have hcl : c ≤ s.dims.length := by omega
    simpa only [hcl, ↓reduceIte] using this
  have hx := T.dimU_le_letterSize hz k N₀ ms s hk hlen hdim (lS (T.letEntry k N₀ a))
  have hy := T.dimU_le_letterSize hz k N₀ ms s hk hlen hdim (lSb (T.letEntry k N₀ a))
  unfold wrapSize
  rw [hget, h2, mul_assoc]
  calc ((wrapL (T.letEntry k N₀ a) [c]).map (extData G R D hz O).dimU).prod
      = (extData G R D hz O).dimU (lS (T.letEntry k N₀ a)) * ((extData G R D hz O).dimU c *
          (extData G R D hz O).dimU (lSb (T.letEntry k N₀ a))) := by
        simp only [wrapL, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one]
    _ ≤ _ := Nat.mul_le_mul hx (Nat.mul_le_mul hcd hy)

/-- **(VB2) A presentation with at most the square of the realized size of its object** (and at least one summand)
has at most the square of any bound of that size that is at least one. -/
theorem terms_le_sq {N M B : ℕ} (hN : N ≤ max 1 (M ^ 2)) (hM : M ≤ B) (hB : 1 ≤ B) : N ≤ B ^ 2 :=
  hN.trans (max_le (Nat.one_le_pow _ _ hB) (Nat.pow_le_pow_left hM 2))

end GradTab

end Sizes

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol
