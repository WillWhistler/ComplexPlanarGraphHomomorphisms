module

public import SymPlGH.Decision.Run.SheetRun
public import SymPlGH.Structure.Sheet.Extension

/-!
# The gate of the sheet stage

* `gate_sound`: a code passing the gate denotes a sheet, with no assumption on
  the code. The described numbers and the entries are algebraic
  (`isAlgebraic_val`), so the entries lie in an exact field
  (`ExactFieldPresentation.exists_extension_of_isAlgebraic`), and the solution
  of the equations of the passing shape is a periodic lift of the table
  (`liftOf`, `ordinaryLiftOf`).
* `gate_zero`: the zero code of a solved shape passes the gate when the core
  classes of the rows and columns of word zero have one size on each shore.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure SymPlGH.Assembly
open PlanarCounting.Statement SymPlGH.GHStatement

/-- The period bound `Nt c` is positive. -/
theorem Nt_pos (c : SheetCode) : 0 < Nt c := by
  unfold Nt Spec.tExp
  have := torsionExp_pos (degBound c.vars)
  omega

/-- The entries of a code are algebraic at described numbers. -/
theorem isAlgebraic_val {ds : List Iso} {L : List ℝ} (hL : List.Forall₂ Describes ds L) (a : NumC) :
    IsAlgebraic ℚ (NumC.val (envOf L) a) := by
  obtain ⟨fin, -⟩ := finrank_genField_le hL
  have := fin
  have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ)
    (⟨NumC.val (envOf L) a, val_mem_genField L a⟩ : genField L)
  have h2 := IntermediateField.isAlgebraic_iff.1 h
  exact h2

/-- A covering of `m` labels by `n` indices. -/
theorem le_of_onto {m n : ℕ} {f : ℕ → ℕ} (h : ∀ a < m, ∃ i < n, f i = a) : m ≤ n := by
  classical
  have hsub : Finset.range m ⊆ (Finset.range n).image f := by
    intro a ha
    obtain ⟨i, hi, e⟩ := h a (Finset.mem_range.1 ha)
    exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, e⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  exact this.trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- **A code passing the gate denotes a sheet.** -/
theorem gate_sound {d : SheetCode} (h : gate d = true) : ∃ T : EdgeProblem, Denotes d T ∧ T.IsSheet := by
  obtain ⟨g, hg, hp⟩ := List.any_eq_true.1 h
  simp only [gatePassB, Bool.and_eq_true] at hp
  obtain ⟨⟨hd, hu⟩, hs⟩ := hp
  rw [discB_iff] at hd
  rw [uniB_iff] at hu
  have he := e_of_mem_gateShapes hg
  obtain ⟨L, hL, hgood, u, hsem⟩ := sentB_sound hs
  have hN := Nt_pos d
  obtain ⟨o, ⟨l, r⟩, vs, es⟩ := d
  have alg : ∀ x y, IsAlgebraic ℚ (NumC.val (envOf L) (SheetCode.entry (o, (l, r), vs, es) x y)) :=
    fun x y => isAlgebraic_val hL _
  cases o with
  | false =>
    obtain ⟨K, -, w, -, hw⟩ := ExactFieldPresentation.exists_extension_of_isAlgebraic
      (conjugateClosedExactField ∅) (A := Fin l × Fin r)
      (fun p => NumC.val (envOf L) (SheetCode.entry (false, (l, r), vs, es) p.1 p.2))
      (fun p => alg _ _)
    refine ⟨.sorted K (fun x y => w (x, y)), ⟨rfl, rfl, rfl, L, hL, fun x y =>
      ⟨hgood x x.2 y y.2, hw (x, y)⟩⟩, ⟨liftOf hN (fun x y => hw (x, y)) hd he hu hsem⟩⟩
  | true =>
    obtain ⟨h13, -, hrl⟩ := hd.2.2.2 rfl
    change r = l at hrl
    subst hrl
    obtain ⟨K, -, w, -, hw⟩ := ExactFieldPresentation.exists_extension_of_isAlgebraic
      (conjugateClosedExactField ∅) (A := Fin r × Fin r)
      (fun p => NumC.val (envOf L) (SheetCode.entry (true, (r, r), vs, es) p.1 p.2))
      (fun p => alg _ _)
    have hsym : ∀ x y : Fin r, w (x, y) = w (y, x) := by
      intro x y
      apply K.complexEmbedding.injective
      rw [hw, hw]
      obtain ⟨hθ, hH⟩ := hsem.ord rfl
      have hrc : ∀ z, g.rc z = g.lc z := fun z => by
        change dig g.m g.n3 z = dig g.m g.n1 z; rw [h13]
      change NumC.val (envOf L) (SheetCode.entry (true, (r, r), vs, es) x y) =
        NumC.val (envOf L) (SheetCode.entry (true, (r, r), vs, es) y x)
      rw [hsem.entry x x.2 y y.2, hsem.entry y y.2 x x.2, hθ x x.2, hθ y y.2, hrc, hrc,
        hH (g.lc x) (dig_lt hd.1 _ _) (g.lc y) (dig_lt hd.1 _ _)]
      simp only [wfC, he, Finset.range_zero, Finset.prod_empty]
      ring
    let P : Presentation r := ⟨K, ⟨fun x y => w (x, y), hsym⟩⟩
    refine ⟨.ordinary P, ⟨rfl, rfl, rfl, L, hL, fun x y => ⟨hgood x x.2 y y.2, hw (x, y)⟩⟩,
      ⟨ordinaryLiftOf (D := fun x y => K.complexEmbedding (w (x, y))) hN (fun x y => hw (x, y))
        hd he hu hsem⟩⟩

/-- **The zero code of a solved shape passes the gate**, when its core
classes have one size on each shore. -/
theorem gate_zero {c : SheetCode} {g : Shape} {L : List ℝ} {u : ℕ → ℂ}
    (hL : List.Forall₂ Describes c.vars L)
    (hgood : ∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y))
    (hd : Disc c.rows c.cols c.ordinary g)
    (hsem : Sem (fun x y => NumC.val (envOf L) (c.entry x y)) c.rows c.cols (Nt c) c.ordinary g u)
    (huni : Uni (zRows c.rows g).length (zCols c.cols g).length (zeroShape c.rows c.cols g)) :
    gate (zeroCode c g) = true := by
  have hm := hd.1
  set g' := zeroShape c.rows c.cols g
  -- the label conditions of the zero shape
  have onto : ∀ a < g.m, ∃ i < (zRows c.rows g).length, g'.lc i = a ∧ g'.lw i = 0 := by
    intro a ha
    obtain ⟨x, hx, h1, h2⟩ := hd.2.1 a ha 0 (Nat.two_pow_pos _)
    obtain ⟨i, hi, e⟩ := fl_onto (p := fun x => decide (g.lw x = 0)) hx (decide_eq_true h2)
    change i < (zRows c.rows g).length at hi
    change (zRows c.rows g).getD i 0 = x at e
    exact ⟨i, hi, by rw [zeroShape_lc hm hi, e, h1],
      zeroShape_lw i⟩
  have onto' : ∀ b < g.m, ∃ j < (zCols c.cols g).length, g'.rc j = b ∧ g'.rw j = 0 := by
    intro b hb
    obtain ⟨y, hy, h1, h2⟩ := hd.2.2.1 b hb 0 (Nat.two_pow_pos _)
    obtain ⟨j, hj, e⟩ := fl_onto (p := fun y => decide (g.rw y = 0)) hy (decide_eq_true h2)
    change j < (zCols c.cols g).length at hj
    change (zCols c.cols g).getD j 0 = y at e
    exact ⟨j, hj, by rw [zeroShape_rc hm hj, e, h1],
      zeroShape_rw j⟩
  have hd' : Disc (zeroCode c g).rows (zeroCode c g).cols (zeroCode c g).ordinary g' := by
    refine ⟨hm, fun a ha w hw => ?_, fun b hb w hw => ?_, fun ho => ?_⟩
    · have hw0 : w = 0 := by simpa [g', zeroShape, Shape.e] using hw
      subst hw0; exact onto a ha
    · have hw0 : w = 0 := by simpa [g', zeroShape, Shape.e] using hw
      subst hw0; exact onto' b hb
    · change c.ordinary = true at ho
      rw [ho] at hd
      obtain ⟨h13, -, -⟩ := hd.2.2.2 rfl
      have hzc := zCols_eq_zRows hd
      refine ⟨?_, rfl, ?_⟩
      · change enc g.m (fun j => g.rc ((zCols c.cols g).getD j 0)) (zCols c.cols g).length =
          enc g.m (fun i => g.lc ((zRows c.rows g).getD i 0)) (zRows c.rows g).length
        rw [hzc]
        simp only [Shape.rc, Shape.lc, h13]
      · change (zCols c.cols g).length = (zRows c.rows g).length
        rw [hzc]
  have hmem : g' ∈ gateShapes (zeroCode c g).rows (zeroCode c g).cols :=
    mem_gateShapes (le_of_onto fun a ha => (onto a ha).imp fun i h => ⟨h.1, h.2.1⟩) rfl
      (enc_lt _ fun _ _ => dig_lt hm _ _) rfl (enc_lt _ fun _ _ => dig_lt hm _ _) rfl
  have hgood' : ∀ i < (zeroCode c g).rows, ∀ j < (zeroCode c g).cols,
      NumC.Good (envOf L) ((zeroCode c g).entry i j) := by
    intro i hi j hj
    rw [zeroCode_entry c g hi hj]
    exact hgood _ (zRows_get hi).1 _ (zCols_get hj).1
  have hsent : sentB (zeroCode c g) (Nt (zeroCode c g)) g' = true := by
    refine sentB_complete hL hgood' (zeroVals c.rows c.cols g u) fun u' hu' => ?_
    refine Sem.congr_a (fun i hi j hj => ?_) (sem_zero hd hsem u' hu')
    change NumC.val (envOf L) (c.entry ((zRows c.rows g).getD i 0) ((zCols c.cols g).getD j 0)) =
      NumC.val (envOf L) ((zeroCode c g).entry i j)
    rw [zeroCode_entry c g hi hj]
  refine List.any_eq_true.2 ⟨g', hmem, ?_⟩
  simp only [gatePassB, Bool.and_eq_true]
  exact ⟨⟨(discB_iff _ _ _ _).2 hd', (uniB_iff _ _ _).2 huni⟩, hsent⟩

end SymPlGH.Decision.Run.Sheet
