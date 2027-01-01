module

public import SymPlGH.Paper.Section44GradingPartRows
public import SymPlGH.Paper.Section44MembershipRowsTable

/-!
# The printed rows of the grading part of a graded table (Table 45.bounds, rows 13, 20, 22–24; (VB2))

The rows of `PrintedRowsG` at the grading part `gpartOf` of a graded table, from bounds on the table:

* row 13: at most `ν_num` bridge indices;
* row 20: at most `ν_num²` factors, each of order at most `ℓ_cut^{ν_num²}`;
* row 22: presented wraps whose summand words have at most `l_cj` leaves;
* row 23: input strings of at most `l_gw` letters, with one exponent per factor at most;
* row 24: objects of the rules and of the input letters whose summand words have at most `l_rel` leaves, and the
  memberships within `MemRows` at every layout of the shape;
* (VB2): the presentations of the rules and of the input letters with at most the square of the realized dimension
  of their objects summands (at least one), at a shape whose letters have at least the sizes of the letters of the
  table; for the presented wraps (Condition (PC6)), the realized dimension and the bound on the listed terms at it
  (`wrapTerms_balanced`), which the recorded dimensions of the conjugates read (`WrapDimsVB2`).

`printedRowsG_gpartOf` assembles them.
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
open SymPlGH.Paper.PrintedRows

universe u v

section Tab

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

namespace GradTab

variable (T : GradTab G R D z O Gs) (hz : 𝟙 z = 0) (k N₀ : ℕ) (ms : List MemC) (s : Shape)

/-- **(VB2) The size of a listed presentation bounds the realized size of its object** when the letter list of
the presentation is that of the object. -/
theorem card_bo_le_presSize (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (X : BalObj (extA G R D z O)) (p : PresC) (hp : p.1 = (extData G R D hz O).flatCat.ol X) :
    Fintype.card X.bo.bim.ι ≤ presSize s (T.gpartOf hz k N₀ ms) p := by
  show _ ≤ (p.1.map (letterSize s (T.gpartOf hz k N₀ ms))).prod
  rw [hp]
  exact (card_bo_le (extData G R D hz O) X).trans
    (List.prod_le_prod fun c _ => T.dimU_le_letterSize hz k N₀ ms s hk hlen hdim c)

/-- **(VB2) at the balanced dimension on the listed wraps**: every listed wrap is the presentation of a presented
wrap `F_s(A)` whose summands are its terms; the balanced dimension `M` of the realized `F_s(A)` is at most the listed
size, and the listed terms are within (VB2) at `M`. -/
theorem wrapTerms_balanced (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (hcW : ∀ a c, c ≤ (bimDims G R D z).length →
      Fintype.card (T.wrapObj a c).ι ≤ max 1 (Fintype.card (T.wrapObj a c).X.bo.bim.ι ^ 2)) :
    ∀ wr ∈ (T.gpartOf hz k N₀ ms).wraps, ∃ (a : GLetter T.gc.Φ.n) (c : ℕ), c ≤ (bimDims G R D z).length ∧
      wr.2.2.length = Fintype.card (T.wrapObj a c).ι ∧
      Fintype.card (T.wrapObj a c).X.bo.bim.ι ≤ wrapSize s (T.gpartOf hz k N₀ ms) wr ∧
      vb2Slots (Fintype.card (T.wrapObj a c).X.bo.bim.ι) wr.2.2.length := by
  intro wr hwr
  obtain ⟨a, c, hc, h1, h2⟩ := T.card_le_wrapSize hz k N₀ ms s hk hlen hdim wr hwr
  refine ⟨a, c, hc, h1, h2, ?_⟩
  rw [h1]
  exact vb2Slots_of_le (hcW a c hc) le_rfl

/-- **(VB2) at the balanced dimension on the listed rules**: the listed presentation of the object `B_r` of a rule
has the summands of `B_r` as its terms, within (VB2) at the balanced dimension `M` of `B_r`, which is at most the
listed size. -/
theorem ruleTerms_balanced (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (hcB : ∀ r h, Fintype.card (T.gc.Rs.B r h).ι ≤ max 1 (Fintype.card (T.gc.Rs.B r h).X.bo.bim.ι ^ 2)) :
    ∀ r ∈ (T.gpartOf hz k N₀ ms).rules, ∃ (x : Rule T.gc.Φ.n) (h : x.Legal T.gc.Φ),
      r.2.1.2.length = Fintype.card (T.gc.Rs.B x h).ι ∧
      Fintype.card (T.gc.Rs.B x h).X.bo.bim.ι ≤ presSize s (T.gpartOf hz k N₀ ms) r.2.1 ∧
      vb2Slots (Fintype.card (T.gc.Rs.B x h).X.bo.bim.ι) r.2.1.2.length := by
  intro r hr
  obtain ⟨x, hx, -, h1, h2⟩ := T.rule_terms_gpartOf hz k N₀ ms r hr
  refine ⟨x, hx, h1, T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2, ?_⟩
  rw [h1]
  exact vb2Slots_of_le (hcB x hx) le_rfl

/-- **(VB2) at the balanced dimension on the listed input letters**: the listed presentation of the object `A_Z`
has the summands of `A_Z` as its terms, within (VB2) at the balanced dimension `M` of `A_Z`, which is at most the
listed size. -/
theorem ansTerms_balanced (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (hcA : ∀ y, Fintype.card (T.inp.A y).ι ≤ max 1 (Fintype.card (T.inp.A y).X.bo.bim.ι ^ 2)) :
    ∀ a ∈ (T.gpartOf hz k N₀ ms).ans, ∃ y : T.inp.ι, a.2.2.1.2.length = Fintype.card (T.inp.A y).ι ∧
      Fintype.card (T.inp.A y).X.bo.bim.ι ≤ presSize s (T.gpartOf hz k N₀ ms) a.2.2.1 ∧
      vb2Slots (Fintype.card (T.inp.A y).X.bo.bim.ι) a.2.2.1.2.length := by
  intro a ha
  obtain ⟨y, h1, h2⟩ := T.ans_terms_gpartOf hz k N₀ ms a ha
  refine ⟨y, h1, T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2, ?_⟩
  rw [h1]
  exact vb2Slots_of_le (hcA y) le_rfl

/-- **The printed rows on the grading part of a graded table** (Table 45.bounds, rows 13, 20, 22–24, with
(VB2)) at the printed integers of `n` and `ℓ`, at a shape `s` whose letters have at least the sizes of the letters
of the table and whose memberships are within `MemRows` at its layout. -/
theorem printedRowsG_gpartOf {n ℓ : ℕ} (hnI : T.nI ≤ nuNum n) (hfacN : T.fac.length ≤ nuNum n ^ 2)
    (hfacB : ∀ o ∈ T.fac, o ≤ lCut n ℓ ^ (nuNum n ^ 2))
    (hU : ∀ a, LeavesLe (lCj n ℓ) (T.gc.ltr a).W.unit.obj)
    (hL : ∀ a l, LeavesLe (lCj n ℓ) ((T.gc.ltr a).W.letter l).obj)
    (hB : ∀ r h, LeavesLe (lRel n ℓ) (T.gc.Rs.B r h)) (hA : ∀ y, LeavesLe (lRel n ℓ) (T.inp.A y))
    (hexp : ∀ y, (T.exps y).length ≤ T.fac.length) (hv : ∀ y, (T.inp.v y).length ≤ lGw n ℓ)
    (hcB : ∀ r h, Fintype.card (T.gc.Rs.B r h).ι ≤ max 1 (Fintype.card (T.gc.Rs.B r h).X.bo.bim.ι ^ 2))
    (hcA : ∀ y, Fintype.card (T.inp.A y).ι ≤ max 1 (Fintype.card (T.inp.A y).X.bo.bim.ι ^ 2))
    (hk : F.k ≤ s.kdim) (hlen : s.dims.length = (bimDims G R D z).length)
    (hdim : ∀ i < (bimDims G R D z).length, (bimDims G R D z).getD i 0 ≤ s.dim i)
    (hmem : ∀ lay : Cols.ColsLayout, s.layout Cols.ColsLayout = some lay →
      MemRows (lFix n ℓ) (lCj n ℓ * (lenListed n ℓ + 2 * nCmp n + 6)) s (T.gpartOf hz k N₀ ms) lay) :
    PrintedRowsG n ℓ s (T.gpartOf hz k N₀ ms) where
  components_le := by rw [T.length_brg_gpartOf hz k N₀ ms]; exact hnI
  factors_le := hfacN
  order_le := hfacB
  conj_le := T.wrap_words_le_gpartOf hz k N₀ ms hU hL
  gradeWord_le := T.gradeLen_le_gpartOf hz k N₀ ms hexp hv
  rel_le := T.rule_words_le_gpartOf hz k N₀ ms hB
  carried_le := T.ans_words_le_gpartOf hz k N₀ ms hA
  mem_le := hmem
  ruleTerms_le r hr := by
    obtain ⟨x, hx, -, h1, h2⟩ := T.rule_terms_gpartOf hz k N₀ ms r hr
    rw [h1]
    exact vb2Slots_of_le (hcB x hx) (T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2)
  ansTerms_le a ha := by
    obtain ⟨y, h1, h2⟩ := T.ans_terms_gpartOf hz k N₀ ms a ha
    rw [h1]
    exact vb2Slots_of_le (hcA y) (T.card_bo_le_presSize hz k N₀ ms s hk hlen hdim _ _ h2)

end GradTab

end Tab

end SymPlGH.Decision.Compile.Bal.OddCol
