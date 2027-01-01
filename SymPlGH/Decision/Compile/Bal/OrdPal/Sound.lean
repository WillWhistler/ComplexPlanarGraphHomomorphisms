module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt
public import SymPlGH.Decision.Branch.Of
public import SymPlGH.Decision.Compile.Bal.OrdPal.Prog

/-!
# Soundness of the ordinary branch with a nonzero odd moment

See Section 43. The branch is the row form (`rowsSpec`) with the palette and the
coordinate pairs of `OrdPal` (`ordData`). A passing certificate yields a model whose decoded test
values (`testSpan`) pass the linear tests at `mixedPairs k p`, the coordinate pairs of the mixed tests
(`k` classes, `p + 1 = ordDeg c` digits). The **row containment** of the certificate (`OrdRowContainment`,
Theorem 43.4 with the decoding of the intertwining form and the word lemma of Lemma 43.2) places the drawn
digit product of the class tables at the digit exponents of every two-mark graph with marks of degree
divisible by `l` (in its conjugate form, `drawnTab`) in the span of the decoded test values. With it,
`ordOdd_branchSound` gives `BranchSound` of the branch through `ordOdd_frt_of_drawn`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile
open PlanarHom SymPlGH
open scoped BigOperators Classical

/-- **The row-form data of the ordinary branch** (for Theorem 43.4): the palette of the code, the
coordinate pairs of the mixed tests at the classes and the digits of the code, and further identities. -/
def ordDataAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) : RowsData :=
  ordOddData (ordPalAt pf) (Prog.ordPal_computableAt pf)
    (fun c => mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c)))
    (mixedPairs_period_primrec.to_comp.comp Prog.nCls_computable (Prog.ordL_computableAt pf)) more hmore

/-- `ordDataAt` at the period of the procedure. -/
abbrev ordData := @ordDataAt codePeriod

/-- **The decoded test values** of a model at a list of tests: `M_ℓ · read h · M_r` for the listed
terms `h` of each tested space. -/
def testSpan {s : Shape} {A : ℕ → FM} (M : Model s A) (ts : List TestSpec) : Set FM :=
  {W | ∃ t ∈ ts, ∃ h ∈ M.hterms (s.odec t.1.1.1) (s.odec t.1.2.1) (s.canonS t.1.1.2) (s.canonS t.1.2.2),
    W = fmul (s.rows t.2.1.2) (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2))) (s.cols t.2.1.1)
      (s.mat A t.2.1.2)
      (fmul (s.csz (s.rl (s.odec t.1.2.1) ++ s.sl (s.canonS t.1.2.2)))
        (s.csz (s.rl (s.odec t.1.1.1) ++ s.sl (s.canonS t.1.1.2))) (s.cols t.2.1.1) (M.r.read h)
        (s.mat A t.2.1.1))}

/-- The conjugate of the drawn digit product of the class tables at the digit exponents `ordExp c t` of a
two-mark graph at the values `y`, as a state on `A A` (the literal state of the drawn graph assembled from the
palette, whose edge state on `X X` is the conjugate edge and whose vertex weights are the conjugate
weights). -/
def drawnTabAt (c : SheetCode) [NeZero (nCls c)] (y : ℕ → ℝ) {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) : FM :=
  flat (C := Fin (ordDegAt pf c) → Fin (nCls c)) 2 0
    (fun z _ => star (twoMarkTab G (Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
        ∏ t : Fin (ordDegAt pf c), NumC.val y (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t)))
      (fun v col => ∏ t : Fin (ordDegAt pf c), NumC.val y (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t))) z))

/-- `drawnTabAt` at the period of the procedure. -/
abbrev drawnTab := @drawnTabAt codePeriod

/-- **The row containment of a passing certificate** (Theorem 43.4 and Lemma 43.2, the
decoding of the intertwining form): at a code of an ordinary sheet, for a valid shape whose sentence
holds through the matrices `A` and a model with matching data passing the listed checks, the drawn
table of every two-mark graph whose marks have degree divisible by `l` lies in the span of the decoded
test values. -/
def OrdRowContainmentAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) : Prop :=
  ∀ (q : ℕ) (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape) (L : List ℝ)
    (A : ℕ → FM) (M : Model s A) (Dt : M.WData),
    Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → Described c (.ordinary P) L →
    rowsValid (ordDataAt pf more hmore) c s = true → s.Lits L A → s.Extra A → s.ActionChecks A →
    s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt → ∀ [NeZero (nCls c)],
    ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E) (h : ℕ),
      Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) = h) → h % ordLAt pf c = 0 →
      drawnTabAt pf c (envOf L) G ∈ Submodule.span ℂ (testSpan M (rowsTests (ordDataAt pf more hmore) c s))

/-- `OrdRowContainmentAt` at the period of the procedure. -/
abbrev OrdRowContainment := @OrdRowContainmentAt codePeriod

/-! ### Values at two descriptions -/

section Transfer

variable {c : SheetCode} {q : ℕ} {y y' : ℕ → ℝ} (hr : c.rows = q)
  (hag : ∀ x z : Fin q, NumC.Good y (c.entry x z) ∧ NumC.Good y' (c.entry x z) ∧
    NumC.val y (c.entry x z) = NumC.val y' (c.entry x z) ∧ NumC.val y (c.entry x z) ≠ 0)

include hr hag in
/-- Two assignments that agree on the described numbers give every entry of the code the same
    value. -/
theorem entry_agree {x z : ℕ} (hx : x < c.rows) (hz : z < c.rows) :
    NumC.val y (c.entry x z) = NumC.val y' (c.entry x z) :=
  (hag ⟨x, hr ▸ hx⟩ ⟨z, hr ▸ hz⟩).2.2.1

include hr hag in
/-- Two agreeing assignments give the class numbers `hN` the same value. -/
theorem hN_agree {C C' : ℕ} (hC : C < nCls c) (hC' : C' < nCls c) :
    NumC.val y (hN c C C') = NumC.val y' (hN c C C') := by
  have h0 : 0 < nCls c := lt_of_le_of_lt (Nat.zero_le _) hC
  simp only [hN, c0N, NumC.val_mul, NumC.val_inv]
  rw [entry_agree hr hag (rep_lt hC) (rep_lt hC'), entry_agree hr hag (rep_lt h0) (rep_lt h0)]

/-- Every representative is a row of the code. -/
theorem rep_lt' (hpos : 0 < c.rows) (C : ℕ) : rep c C < c.rows := by
  by_cases hC : C < nCls c
  · exact rep_lt hC
  · rw [rep, List.getD_eq_default _ _ (by simpa [nCls] using hC)]; exact hpos

include hr hag in
/-- Two such assignments give every phase code the same value. -/
theorem alphaN_agree (hpos : 0 < c.rows) {x : ℕ} (hx : x < c.rows) :
    NumC.val y (alphaN c x) = NumC.val y' (alphaN c x) := by
  simp only [alphaN, NumC.val_mul, NumC.val_inv]
  rw [entry_agree hr hag hx (rep_lt' hpos 0), entry_agree hr hag (rep_lt' hpos _) (rep_lt' hpos 0)]

/-- When the entries of the code are defined and nonzero, every phase code is defined. -/
theorem good_alphaN_of {w : ℕ → ℝ} (hpos : 0 < c.rows)
    (hw : ∀ {x z : ℕ}, x < c.rows → z < c.rows → NumC.Good w (c.entry x z) ∧ NumC.val w (c.entry x z) ≠ 0)
    {x : ℕ} (hx : x < c.rows) : NumC.Good w (alphaN c x) :=
  NumC.good_mul _ (hw hx (rep_lt' hpos 0)).1 (NumC.good_inv _ (hw (rep_lt' hpos _) (rep_lt' hpos 0)).2)

include hr hag in
/-- Two agreeing assignments give the moments `momN` the same value. -/
theorem momN_agree (hpos : 0 < c.rows) (a n C : ℕ) :
    NumC.val y (momN c a n C) = NumC.val y' (momN c a n C) := by
  have hw : ∀ {x z : ℕ}, x < c.rows → z < c.rows → NumC.Good y (c.entry x z) ∧ NumC.val y (c.entry x z) ≠ 0 :=
    fun hx hz => ⟨(hag ⟨_, hr ▸ hx⟩ ⟨_, hr ▸ hz⟩).1, (hag ⟨_, hr ▸ hx⟩ ⟨_, hr ▸ hz⟩).2.2.2⟩
  have hw' : ∀ {x z : ℕ}, x < c.rows → z < c.rows → NumC.Good y' (c.entry x z) ∧ NumC.val y' (c.entry x z) ≠ 0 :=
    fun hx hz => ⟨(hag ⟨_, hr ▸ hx⟩ ⟨_, hr ▸ hz⟩).2.1, by
      rw [← (hag ⟨_, hr ▸ hx⟩ ⟨_, hr ▸ hz⟩).2.2.1]; exact (hag ⟨_, hr ▸ hx⟩ ⟨_, hr ▸ hz⟩).2.2.2⟩
  have mem : ∀ x ∈ filt c C, x < c.rows := fun x hx => List.mem_range.mp (List.mem_filter.mp hx).1
  obtain ⟨-, v1⟩ := sumC_spec y ((filt c C).map fun x => NumC.npow (NumC.npow (alphaN c x) a) n) (by
    intro u hu; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    exact NumC.good_npow _ (NumC.good_npow _ (good_alphaN_of hpos hw (mem x hx)) a) n)
  obtain ⟨-, v2⟩ := sumC_spec y' ((filt c C).map fun x => NumC.npow (NumC.npow (alphaN c x) a) n) (by
    intro u hu; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    exact NumC.good_npow _ (NumC.good_npow _ (good_alphaN_of hpos hw' (mem x hx)) a) n)
  rw [momN, ← filt, v1, v2, List.map_map, List.map_map]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, NumC.val_npow]
  rw [alphaN_agree hr hag hpos (mem x hx)]

include hr hag in
/-- Two agreeing assignments give the same table of drawn graph values. -/
theorem drawnTab_agreeAt (hpos : 0 < c.rows) [NeZero (nCls c)] {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) : drawnTabAt pf c y G = drawnTabAt pf c y' G := by
  have h1 : (Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
        ∏ t : Fin (ordDegAt pf c), NumC.val y (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t))) =
      Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
        ∏ t : Fin (ordDegAt pf c), NumC.val y' (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t)) := by
    ext a b
    simp only [Matrix.of_apply]
    exact Finset.prod_congr rfl fun t _ => by
      rw [NumC.val_npow, NumC.val_npow, hN_agree hr hag (a t).isLt (b t).isLt]
  have h2 : (fun (v : V) (col : Fin (ordDegAt pf c) → Fin (nCls c)) =>
      ∏ t : Fin (ordDegAt pf c), NumC.val y (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t))) =
      fun v col => ∏ t : Fin (ordDegAt pf c), NumC.val y' (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t)) := by
    funext v col
    exact Finset.prod_congr rfl fun t _ => momN_agree hr hag hpos _ _ _
  rw [drawnTabAt, drawnTabAt, h1, h2]

/-- `drawnTab_agreeAt` at the period of the procedure. -/
theorem drawnTab_agree {c : SheetCode} {q : ℕ} {y : ℕ → ℝ} {y' : ℕ → ℝ} (hr : c.rows = q) (hag : ∀ x z : Fin q, NumC.Good y (c.entry x z) ∧ NumC.Good y' (c.entry x z) ∧     NumC.val y (c.entry x z) = NumC.val y' (c.entry x z) ∧ NumC.val y (c.entry x z) ≠ 0) (hpos : 0 < c.rows) [NeZero (nCls c)] {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin 2 ⊕ V) E) : drawnTab c y G = drawnTab c y' G :=
  drawnTab_agreeAt codePeriod (c := c) (q := q) (y := y) (y' := y') (hr := hr) (hag := hag) (hpos := hpos) (V := V) (E := E) (G := G)

end Transfer

/-! ### The branch -/

/-- Every row test of the ordinary data uses the mixed pairs of the classes. -/
theorem rowsTests_pairsAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) (c : SheetCode)
    (s : Shape) {t : TestSpec} (ht : t ∈ rowsTests (ordDataAt pf more hmore) c s) :
    t.2.2.2 = mixedPairs (nCls c) (SymPlGH.Decision.Arithmetic.mixedPrefix (ordLAt pf c)) := by
  unfold rowsTests at ht
  cases hl : s.layout RowsLayout with
  | none => simp [hl] at ht
  | some lay =>
    simp only [hl, Option.elim, rowsTestsAt] at ht
    exact testsAtFn_pairs ht

/-- Every row test of the ordinary data is at the pair `(1, 1)`. -/
theorem rowsTests_oneAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2) (c : SheetCode)
    (s : Shape) {t : TestSpec} (ht : t ∈ rowsTests (ordDataAt pf more hmore) c s) : t.2.2.1 = (1, 1) := by
  unfold rowsTests at ht
  cases hl : s.layout RowsLayout with
  | none => simp [hl] at ht
  | some lay =>
    simp only [hl, Option.elim, rowsTestsAt] at ht
    exact testsAtFn_one ht

/-- The validity test of the rows specification is `rowsValid`. -/
theorem rowsSpec_valid (D : RowsData) : (rowsSpec D).valid = rowsValid D := rfl

/-- The tests of the rows specification are `rowsTests`. -/
theorem rowsSpec_tests (D : RowsData) : (rowsSpec D).tests = rowsTests D := rfl

/-- Half the order of the code times the sheet period is a multiple of the order. -/
theorem half_sheetPeriod_modAt {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (c : SheetCode) :
    ordLAt pf c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS % ordLAt pf c = 0 := by
  obtain ⟨u, hu⟩ := sheetPeriod_even P hS
  rw [hu, ordL_eqAt pf c]
  simp [Nat.mul_mod_right, show ordLAt pf c / 2 * (2 * u) = 2 * (ordLAt pf c / 2) * u by ring]

/-- `half_sheetPeriod_modAt` at the period of the procedure. -/
theorem half_sheetPeriod_mod {q : ℕ} (P : SymPlGH.GHStatement.Presentation q)
    (hS : (EdgeProblem.ordinary P).IsSheet) (c : SheetCode) :
    ordL c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS % ordL c = 0 :=
  half_sheetPeriod_modAt codePeriod (q := q) (P := P) (hS := hS) (c := c)

/-- **Soundness of the ordinary branch with a nonzero odd moment** (Theorem 43.4), from
the row containment of passing certificates. -/
theorem ordOdd_branchSoundAt (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2)
    (spec : Branch → BranchSpec) (hspec : spec .ordinaryOdd = rowsSpec (ordDataAt pf more hmore))
    (hRC : OrdRowContainmentAt pf more hmore) : BranchSound branchOf spec .ordinaryOdd := by
  intro c S s L hb hd hS hD hv hcomp
  rw [hspec, rowsSpec_valid] at hv
  rw [hspec, rowsSpec_tests] at hcomp
  have ho : c.ordinary = true := branchOf_mode.1 (Or.inl hb)
  cases S with
  | sorted F B =>
    exfalso
    have := hd.1
    rw [ho] at this
    exact Bool.noConfusion this
  | ordinary P =>
    rename_i q
    have Lf := Classical.choice hS
    obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
    change c.rows = q at hr
    change c.cols = q at hc
    have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
        P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
      fun x y => he' x y
    have hq : 0 < q := by
      obtain ⟨x, -⟩ := exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
      exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
    have hk : 0 < nCls c := (clsN_spec Lf.toPeriodicLift hL' hr hc he ⟨0, hq⟩).1.trans_le' (Nat.zero_le _)
    have : NeZero (nCls c) := ⟨hk.ne'⟩
    obtain ⟨A, -, hLits, hExtra, hAct, hSym, ⟨M, Dt, hDt, hck, hrep⟩, -⟩ :=
      Shape.listed_of_compileV s _ L hcomp
    have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
        NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
        NumC.val (envOf L) (c.entry x z) ≠ 0 := by
      intro x z
      have h1 := hD.2 x z
      have h2 := he x z
      refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
      rw [← h1.2]
      exact D_ne Lf.toPeriodicLift x z
    refine ordOdd_frt_of_drawnAt pf P hS Lf hL' hr hc he (testSpan M (rowsTests (ordDataAt pf more hmore) c s))
      (fun v hv p hp => ?_) (fun V E _ _ G hG hdeg => ?_)
    · obtain ⟨t, ht, h, hh, rfl⟩ := hv
      exact hrep.one ht (rowsTests_oneAt pf more hmore c s ht) hh (by rw [rowsTests_pairsAt pf more hmore c s ht]; exact hp)
    · show drawnTabAt pf c (envOf L') G ∈ _
      rw [← drawnTab_agreeAt pf hr hag (hr ▸ hq) G]
      exact hRC q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck V E G
        (ordLAt pf c / 2 * (EdgeProblem.ordinary P).sheetPeriod hS) hG hdeg (half_sheetPeriod_modAt pf P hS c)

end SymPlGH.Decision.Compile.Bal.OrdPal
