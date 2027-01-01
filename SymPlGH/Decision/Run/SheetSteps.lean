module

public import SymPlGH.Decision.Run.SheetGate
public import SymPlGH.Decision.Run.LiftStep
public import SymPlGH.Structure.Universal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The steps of the sheet stage

Lemma 25.1 at a lifted edge denoted by the input code.

* `shape_data`: a passing shape gives a solution at the numbers of the code.
* `sorted_sheet_step`, `ordinary_sheet_step`: at the shape found, the
  presentation of the solution (`gridOf`) is reduced and in the mode of the
  edge; its zero sheet, enumerated in increasing order, is denoted by the zero
  code, is a sheet, and has transfers both ways with the edge
  (`zeroSheet_transfers` and a relabelling).
* `uni_of_lift`: on a lifted edge the core classes of word zero have one size
  on each shore, so the zero code passes the gate (`gate_zero`).
* `pass_of_m2Pass`: a reduced presentation in the mode of the edge gives a
  passing shape, through its normalization (`normalize_pow`).
-/

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure SymPlGH.Assembly
open PlanarCounting.Statement SymPlGH.GHStatement

/-- An enumeration of the rows of word zero is a relabelling of `zeroRow`. -/
theorem exists_zeroRow_equiv {S : EdgeProblem} (G : GridPresentation S.entry) {n : ℕ}
    (E : Fin n → Fin S.rows) (inj : Function.Injective E)
    (word : ∀ i, G.leftWord (E i) = fun _ => false)
    (onto : ∀ x, G.leftWord x = (fun _ => false) → ∃ i, E i = x) :
    ∃ π : Fin n ≃ Fin (EdgeProblem.zeroRowCount G), ∀ i, EdgeProblem.zeroRow G (π i) = E i := by
  let ζ : Fin n → {x : Fin S.rows // G.leftWord x = fun _ => false} := fun i => ⟨E i, word i⟩
  have hb : Function.Bijective ζ := ⟨fun i j h => inj (congrArg Subtype.val h), fun x => by
    obtain ⟨i, hi⟩ := onto x.1 x.2
    exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨(Equiv.ofBijective ζ hb).trans (Fintype.equivFin _), fun i => ?_⟩
  change ((Fintype.equivFin _).symm (Fintype.equivFin _ (ζ i))).1 = E i
  rw [Equiv.symm_apply_apply]

/-- An enumeration of the columns of word zero is a relabelling of `zeroCol`. -/
theorem exists_zeroCol_equiv {S : EdgeProblem} (G : GridPresentation S.entry) {n : ℕ}
    (E : Fin n → Fin S.cols) (inj : Function.Injective E)
    (word : ∀ i, G.rightWord (E i) = fun _ => false)
    (onto : ∀ y, G.rightWord y = (fun _ => false) → ∃ i, E i = y) :
    ∃ π : Fin n ≃ Fin (EdgeProblem.zeroColCount G), ∀ i, EdgeProblem.zeroCol G (π i) = E i := by
  let ζ : Fin n → {y : Fin S.cols // G.rightWord y = fun _ => false} := fun i => ⟨E i, word i⟩
  have hb : Function.Bijective ζ := ⟨fun i j h => inj (congrArg Subtype.val h), fun y => by
    obtain ⟨i, hi⟩ := onto y.1 y.2
    exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨(Equiv.ofBijective ζ hb).trans (Fintype.equivFin _), fun i => ?_⟩
  change ((Fintype.equivFin _).symm (Fintype.equivFin _ (ζ i))).1 = E i
  rw [Equiv.symm_apply_apply]

/-- A passing shape gives a solution at the numbers of the code. -/
theorem shape_data {c : SheetCode} {S : EdgeProblem} {g : Shape} (hD : Denotes c S)
    (hp : passB c g = true) :
    ∃ (L : List ℝ) (u : ℕ → ℂ), List.Forall₂ Describes c.vars L ∧
      (∀ (x : Fin S.rows) (y : Fin S.cols), NumC.Good (envOf L) (c.entry x y) ∧
        S.entry x y = NumC.val (envOf L) (c.entry x y)) ∧ Disc c.rows c.cols c.ordinary g ∧
      Sem (fun x y => NumC.val (envOf L) (c.entry x y)) c.rows c.cols (Nt c) c.ordinary g u := by
  simp only [passB, Bool.and_eq_true] at hp
  obtain ⟨hd, hs⟩ := hp
  obtain ⟨L0, hL0, -, u, hsem⟩ := sentB_sound hs
  obtain ⟨-, -, -, L, hL, hent⟩ := hD
  have e : L0 = L := forall₂_describes_unique hL0 hL
  subst e
  exact ⟨L0, u, hL0, hent, (discB_iff _ _ _ _).1 hd, hsem⟩

section Zero

variable {l r N : ℕ} {A : Fin l → Fin r → ℂ} {A' : ℕ → ℕ → ℂ} {ord : Bool} {g : Shape}
  {u : ℕ → ℂ} (hN : 0 < N) (hA : ∀ (x : Fin l) (y : Fin r), A x y = A' x y)
  (hd : Disc l r ord g) (hs : Sem A' l r N ord g u)

/-- The listed zero rows have the zero left word. -/
theorem zero_word (i : Fin (zRows l g).length) :
    (gridOf hN hA hd hs).leftWord (flE l (fun x => decide (g.lw x = 0)) i) = fun _ => false :=
  (gridOf_leftWord_eq_zero hN hA hd hs _).2 (zRows_get i.2).2

/-- Every row with the zero left word is a listed zero row. -/
theorem zero_onto (x : Fin l) (hx : (gridOf hN hA hd hs).leftWord x = fun _ => false) :
    ∃ i, flE l (fun x => decide (g.lw x = 0)) i = x := by
  obtain ⟨i, hi, e⟩ := fl_onto (p := fun x => decide (g.lw x = 0)) x.2
    (decide_eq_true ((gridOf_leftWord_eq_zero hN hA hd hs x).1 hx))
  exact ⟨⟨i, hi⟩, Fin.ext e⟩

/-- The listed zero columns have the zero right word. -/
theorem zero_word' (j : Fin (zCols r g).length) :
    (gridOf hN hA hd hs).rightWord (flE r (fun y => decide (g.rw y = 0)) j) = fun _ => false :=
  (gridOf_rightWord_eq_zero hN hA hd hs _).2 (zCols_get j.2).2

/-- Every column with the zero right word is a listed zero column. -/
theorem zero_onto' (y : Fin r) (hy : (gridOf hN hA hd hs).rightWord y = fun _ => false) :
    ∃ j, flE r (fun y => decide (g.rw y = 0)) j = y := by
  obtain ⟨j, hj, e⟩ := fl_onto (p := fun y => decide (g.rw y = 0)) y.2
    (decide_eq_true ((gridOf_rightWord_eq_zero hN hA hd hs y).1 hy))
  exact ⟨⟨j, hj⟩, Fin.ext e⟩

include hN hA hd hs in
/-- **On a lifted table the core classes of word zero have one size.** -/
theorem uni_of_lift (rowU : ∀ x x', rowClassSize A x = rowClassSize A x')
    (colU : ∀ y y', rowClassSize (transposeTable A) y = rowClassSize (transposeTable A) y')
    (hl : 0 < l) (hr : 0 < r) :
    Uni (zRows l g).length (zCols r g).length (zeroShape l r g) := by
  have hm := hd.1
  let G := gridOf hN hA hd hs
  let L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ (flE l _) (flE_injective _ _)
    (zero_word hN hA hd hs) (zero_onto hN hA hd hs) (flE r _) (flE_injective _ _)
    (zero_word' hN hA hd hs) (zero_onto' hN hA hd hs)
  have keyL : ∀ a (ha : a < g.m), cntL (zRows l g).length (zeroShape l r g).lc a =
      rowClassSize A ⟨0, hl⟩ := by
    intro a ha
    have h1 := card_eq_cntL (n := (zRows l g).length)
      (fun i => (⟨g.lc ((zRows l g).getD i 0), dig_lt hm _ _⟩ : Fin g.m))
      (zeroShape l r g).lc (fun i => (zeroShape_lc hm i.2).symm) ⟨a, ha⟩
    have h2 : Fintype.card {i : Fin (zRows l g).length //
        Fintype.equivFin (Fin g.m) ⟨g.lc ((zRows l g).getD i 0), dig_lt hm _ _⟩ =
          Fintype.equivFin (Fin g.m) ⟨a, ha⟩} = rowClassSize A ⟨0, hl⟩ :=
      L0.row_card (Fintype.equivFin G.Core ⟨a, ha⟩)
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => (Equiv.apply_eq_iff_eq _).symm)
  have keyR : ∀ b (hb : b < g.m), cntL (zCols r g).length (zeroShape l r g).rc b =
      rowClassSize (transposeTable A) ⟨0, hr⟩ := by
    intro b hb
    have h1 := card_eq_cntL (n := (zCols r g).length)
      (fun j => (⟨g.rc ((zCols r g).getD j 0), dig_lt hm _ _⟩ : Fin g.m))
      (zeroShape l r g).rc (fun j => (zeroShape_rc hm j.2).symm) ⟨b, hb⟩
    have h2 : Fintype.card {j : Fin (zCols r g).length //
        Fintype.equivFin (Fin g.m) ⟨g.rc ((zCols r g).getD j 0), dig_lt hm _ _⟩ =
          Fintype.equivFin (Fin g.m) ⟨b, hb⟩} = rowClassSize (transposeTable A) ⟨0, hr⟩ :=
      L0.col_card (Fintype.equivFin G.Core ⟨b, hb⟩)
    refine h1.symm.trans (Eq.trans ?_ h2)
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun j => (Equiv.apply_eq_iff_eq _).symm)
  exact ⟨fun a ha => by rw [keyL a ha, keyL 0 hm], fun b hb => by rw [keyR b hb, keyR 0 hm]⟩

end Zero

/-! ### The step -/

/-- **The sheet step in sorted mode.** -/
theorem sorted_sheet_step (forward : ZeroSheetForward) (reverse : ZeroSheetReverse) {l r : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.sorted F B)) (lifted : (EdgeProblem.sorted F B).Lifted)
    (hp : passB c g = true) :
    ∃ T : EdgeProblem, Denotes (zeroCode c g) T ∧ T.IsSheet ∧ Transfers (.sorted F B) T := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = l at hrows
  change r' = r at hcols
  change o = false at hord
  subst hrows hcols hord
  have hN := Nt_pos (false, (l', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.sorted F B).rows) (y : Fin (EdgeProblem.sorted F B).cols), (EdgeProblem.sorted F B).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols false g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y))
      (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols (Nt (false, (l', r'), vs, es)) false g u := hsem
  let G : GridPresentation (EdgeProblem.sorted F B).entry := gridOf hN hA hd' hsem
  obtain ⟨-, tr⟩ := zeroSheet_transfers forward reverse (.sorted F B) G lifted trivial
    (gridOf_reduced hN hA hd' hsem)
  let E : Fin (zRows l' g).length → Fin (EdgeProblem.sorted F B).rows :=
    flE l' (fun x => decide (g.lw x = 0))
  let E' : Fin (zCols r' g).length → Fin (EdgeProblem.sorted F B).cols :=
    flE r' (fun y => decide (g.rw y = 0))
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  obtain ⟨π', hπ'⟩ := exists_zeroCol_equiv G E' (flE_injective _ _) (zero_word' hN hA hd' hsem)
    (zero_onto' hN hA hd' hsem)
  have tr2 := Lift.sorted_relabel_transfers F
    (fun i j => B (EdgeProblem.zeroRow (S := .sorted F B) G i)
      (EdgeProblem.zeroCol (S := .sorted F B) G j)) π π'
  have key : ∀ (i : Fin (zRows l' g).length) (j : Fin (zCols r' g).length),
      (EdgeProblem.sorted F B).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroCol G (π' j)) =
        (EdgeProblem.sorted F B).entry (E i) (E' j) := fun i j =>
    congrArg₂ (EdgeProblem.sorted F B).entry (hπ i) (hπ' j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  refine ⟨_, ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩, ?_, tr.trans tr2⟩
  · rw [zeroCode_entry _ g i.2 j.2]
    exact ⟨(hent (E i) (E' j)).1, (key i j).trans (hent (E i) (E' j)).2⟩
  · have L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E' (flE_injective _ _)
      (zero_word' hN hA hd' hsem) (zero_onto' hN hA hd' hsem)
    have hfun : (fun i j => F.complexEmbedding (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
        (EdgeProblem.zeroCol (S := .sorted F B) G (π' j)))) =
        fun i j => (EdgeProblem.sorted F B).entry (E i) (E' j) := by
      funext i j
      rw [hπ, hπ']
      rfl
    change Nonempty (PeriodicLift fun i j => F.complexEmbedding
      (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i)) (EdgeProblem.zeroCol (S := .sorted F B) G (π' j))))
    rw [hfun]
    exact ⟨L0⟩

/-- **The sheet step in ordinary mode.** -/
theorem ordinary_sheet_step (forward : ZeroSheetForward) (reverse : ZeroSheetReverse) {q : ℕ}
    (P : Presentation q) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.ordinary P)) (lifted : (EdgeProblem.ordinary P).Lifted)
    (hp : passB c g = true) :
    ∃ T : EdgeProblem, Denotes (zeroCode c g) T ∧ T.IsSheet ∧ Transfers (.ordinary P) T := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = q at hrows
  change r' = q at hcols
  change o = true at hord
  subst hrows hcols hord
  have hN := Nt_pos (true, (r', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols), (EdgeProblem.ordinary P).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols true g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y))
      (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols (Nt (true, (r', r'), vs, es)) true g u := hsem
  have hzc : zCols r' g = zRows r' g := zCols_eq_zRows (hd' : Disc r' r' true g)
  let G : GridPresentation (EdgeProblem.ordinary P).entry := gridOf hN hA hd' hsem
  have mode : G.IsOrdinary := gridOf_isOrdinary hN hA hd' hsem
  obtain ⟨-, tr⟩ := zeroSheet_transfers forward reverse (.ordinary P) G lifted mode
    (gridOf_reduced hN hA hd' hsem)
  let E : Fin (zRows r' g).length → Fin (EdgeProblem.ordinary P).rows :=
    flE r' (fun x => decide (g.lw x = 0))
  have word' : ∀ i, G.rightWord (E i) = fun _ => false := fun i => by
    rw [mode.2.1]; exact zero_word hN hA hd' hsem i
  have onto' : ∀ y, G.rightWord y = (fun _ => false) → ∃ i, E i = y := fun y hy =>
    zero_onto hN hA hd' hsem y (mode.2.1 ▸ hy)
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  have tr2 := Lift.ordinary_relabel_transfers
    ({ field := P.field, interaction := ⟨fun i j => P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G i) (EdgeProblem.zeroRow (S := .ordinary P) G j),
      fun _ _ => P.interaction.symmetric _ _⟩ } : Presentation (EdgeProblem.zeroRowCount G)) π
  have key : ∀ (i j : Fin (zRows r' g).length),
      (EdgeProblem.ordinary P).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroRow G (π j)) =
        (EdgeProblem.ordinary P).entry (E i) (E j) := fun i j =>
    congrArg₂ (EdgeProblem.ordinary P).entry (hπ i) (hπ j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  refine ⟨_, ⟨rfl, rfl, ?_, L, hL, fun i j => ?_⟩, ?_, tr.trans tr2⟩
  · change (zCols r' g).length = (zRows r' g).length
    rw [hzc]
  · have hj : (j : ℕ) < (zCols r' g).length := by rw [hzc]; exact j.2
    rw [zeroCode_entry _ g i.2 hj]
    change NumC.Good (envOf L) (SheetCode.entry (true, (r', r'), vs, es) ((zRows r' g).getD i 0)
      ((zCols r' g).getD j 0)) ∧ _ = NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es)
      ((zRows r' g).getD i 0) ((zCols r' g).getD j 0))
    rw [hzc]
    exact ⟨(hent (E i) (E j)).1, (key i j).trans (hent (E i) (E j)).2⟩
  · let L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E (flE_injective _ _) word' onto'
    obtain ⟨hc, hw, hph, hs⟩ := mode
    have OL : OrdinaryLift fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) :=
      { L0 with
        class_eq := by
          funext i
          change Fintype.equivFin G.Core (G.leftCore _) = Fintype.equivFin G.Core (G.rightCore _)
          rw [hc]
        phase_eq := by
          funext i
          change G.leftPhase _ = G.rightPhase _
          rw [hph]
        core_symmetric := by
          ext a b
          change G.core _ _ = G.core _ _
          have h := congrFun (congrFun hs ((Fintype.equivFin G.Core).symm a))
            ((Fintype.equivFin G.Core).symm b)
          simpa only [Matrix.transpose_apply] using h }
    have hfun : (fun i j => P.field.complexEmbedding (P.interaction.table
        (EdgeProblem.zeroRow (S := .ordinary P) G (π i)) (EdgeProblem.zeroRow (S := .ordinary P) G (π j)))) =
        fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) := by
      funext i j
      rw [hπ, hπ]
      rfl
    change Nonempty (OrdinaryLift fun i j => P.field.complexEmbedding (P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G (π i)) (EdgeProblem.zeroRow (S := .ordinary P) G (π j))))
    rw [hfun]
    exact ⟨OL⟩

/-- **The sheet step.** -/
theorem sheet_step (forward : ZeroSheetForward) (reverse : ZeroSheetReverse) {c d : SheetCode}
    {S : EdgeProblem} (hD : Denotes c S) (lifted : S.Lifted) (h : run c = some d) :
    ∃ T : EdgeProblem, Denotes d T ∧ T.IsSheet ∧ Transfers S T := by
  obtain ⟨g, hf, rfl, -⟩ := run_eq_some h
  have hp := (findShape_some hf).2
  cases S with
  | ordinary P => exact ordinary_sheet_step forward reverse P c g hD lifted hp
  | sorted F B => exact sorted_sheet_step forward reverse F B c g hD lifted hp

end SymPlGH.Decision.Run.Sheet
