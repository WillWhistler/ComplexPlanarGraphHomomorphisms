module

public import SymPlGH.Decision.Run.SheetSteps

/-!
# Rejections of the sheet stage

Lemma 25.1 with the Grid theorem Theorem 24.2. At a lifted edge denoted by
the input code:

* `pass_of_m2Pass`: a reduced presentation in the mode of the edge, normalized
  at a row and a column of word zero, has roots of unity of order dividing
  `Nt c` (`normalize_pow`, with the field of the code) and solves the
  equations of its shape, which lies in the list `shapes`; so the search
  finds a shape. A failed search therefore means hardness
  (`hard_of_not_m2Pass`).
* the zero code of a found shape passes the gate (`uni_of_lift`,
  `gate_zero`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure SymPlGH.Assembly
open PlanarCounting.Statement SymPlGH.GHStatement

/-- **A reduced presentation in the mode of the edge gives a passing shape.** -/
theorem pass_of_m2Pass {c : SheetCode} {S : EdgeProblem} (hD : Denotes c S) (lifted : S.Lifted)
    (h : S.M2Pass) : ∃ g ∈ shapes c.rows c.cols, passB c g = true := by
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  have hT : ∀ w ∈ (genField L).toSubfield, IsOfFinOrder w →
      w ^ Spec.tExp (o, (l', r'), vs, es) = 1 := fun w hw ht => M1.pow_tExp hL hw ht
  cases S with
  | sorted F B =>
    change l' = _ at hrows
    change r' = _ at hcols
    change o = false at hord
    subst hrows hcols hord
    obtain ⟨G, -, red⟩ := h
    obtain ⟨hl, hr, -⟩ := lifted
    obtain ⟨x0, -, hx0⟩ := G.left_onto (G.leftCore ⟨0, hl⟩) (fun _ => false)
    obtain ⟨y0, -, hy0⟩ := G.right_onto (G.rightCore ⟨0, hr⟩) (fun _ => false)
    have hAK : ∀ x y, (EdgeProblem.sorted F B).entry x y ∈ (genField L).toSubfield := fun x y => by
      rw [(hent x y).2]; exact val_mem_genField L _
    obtain ⟨hp, hp', hc⟩ := G.normalize_pow _ hAK _ hT x0 y0 hx0 hy0
    have hA' : ∀ (x : Fin (EdgeProblem.sorted F B).rows) (y : Fin (EdgeProblem.sorted F B).cols),
        (EdgeProblem.sorted F B).entry x y =
        (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y)) x y :=
      fun x y => (hent x y).2
    have hsem := sem_valsOf (G := G.normalize x0 y0)
      (A' := fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y)) hA' (G.normalize_reduced x0 y0 red) hp hp' hc
      false (fun h => absurd h (by simp))
    have hdisc := shapeOf_disc (G.normalize x0 y0) hl false (fun h => absurd h (by simp))
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := shapeOf_bounds (G.normalize x0 y0) hl
    refine ⟨shapeOf (G.normalize x0 y0), mem_shapes b1 b2 b3 b4 b5 b6, ?_⟩
    simp only [passB, Bool.and_eq_true]
    exact ⟨(discB_iff _ _ _ _).2 hdisc, sentB_complete hL
      (fun x hx y hy => (hent ⟨x, hx⟩ ⟨y, hy⟩).1) _ hsem⟩
  | ordinary P =>
    change l' = _ at hrows
    change r' = _ at hcols
    change o = true at hord
    subst hrows hcols hord
    obtain ⟨G, mode, red⟩ := h
    obtain ⟨hl, -, -⟩ := lifted
    obtain ⟨x0, -, hx0⟩ := G.left_onto (G.leftCore ⟨0, hl⟩) (fun _ => false)
    have hy0 : G.rightWord x0 = fun _ => false := by rw [mode.2.1]; exact hx0
    have hAK : ∀ x y, (EdgeProblem.ordinary P).entry x y ∈ (genField L).toSubfield := fun x y => by
      rw [(hent x y).2]; exact val_mem_genField L _
    obtain ⟨hp, hp', hc⟩ := G.normalize_pow _ hAK _ hT x0 x0 hx0 hy0
    have hA' : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols),
        (EdgeProblem.ordinary P).entry x y =
        (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y)) x y :=
      fun x y => (hent x y).2
    obtain ⟨hdo, hso⟩ := ordinary_shapeOf (G.normalize_isOrdinary mode x0)
    have hsem := sem_valsOf (G := G.normalize x0 x0)
      (A' := fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y)) hA' (G.normalize_reduced x0 x0 red) hp hp' hc
      true (fun _ => hso)
    have hdisc := shapeOf_disc (G.normalize x0 x0) hl true (fun _ => hdo)
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := shapeOf_bounds (G.normalize x0 x0) hl
    refine ⟨shapeOf (G.normalize x0 x0), mem_shapes b1 b2 b3 b4 b5 b6, ?_⟩
    simp only [passB, Bool.and_eq_true]
    exact ⟨(discB_iff _ _ _ _).2 hdisc, sentB_complete hL
      (fun x hx y hy => (hent ⟨x, hx⟩ ⟨y, hy⟩).1) _ hsem⟩

/-- At a lifted edge, the zero code of a found shape passes the gate. -/
theorem gate_of_found {c : SheetCode} {S : EdgeProblem} {g : Shape} (hD : Denotes c S)
    (lifted : S.Lifted) (hp : passB c g = true) : gate (zeroCode c g) = true := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  have hN := Nt_pos c
  have hgood : ∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y) :=
    fun x hx y hy => (hent ⟨x, hrows ▸ hx⟩ ⟨y, hcols ▸ hy⟩).1
  refine gate_zero hL hgood hd hsem ?_
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  cases S with
  | sorted F B =>
    change l' = _ at hrows
    change r' = _ at hcols
    subst hrows hcols
    have hA : ∀ (x : Fin (EdgeProblem.sorted F B).rows) (y : Fin (EdgeProblem.sorted F B).cols),
        (EdgeProblem.sorted F B).entry x y =
        (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (o, (l', r'), vs, es) x y)) x y :=
      fun x y => (hent x y).2
    exact uni_of_lift (A := (EdgeProblem.sorted F B).entry) hN hA hd hsem rowU colU hl hr
  | ordinary P =>
    change l' = _ at hrows
    change r' = _ at hcols
    subst hrows hcols
    have hA : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols),
        (EdgeProblem.ordinary P).entry x y =
        (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (o, (r', r'), vs, es) x y)) x y :=
      fun x y => (hent x y).2
    exact uni_of_lift (A := (EdgeProblem.ordinary P).entry) hN hA hd hsem rowU colU hl hr

/-- **A rejection means hardness.** -/
theorem sheet_reject (grid : GridStructure) {c : SheetCode} {S : EdgeProblem} (hD : Denotes c S)
    (lifted : S.Lifted) (h : run c = none) : IsTuringHard S.member.2 := by
  cases hf : findShape c with
  | none =>
    refine hard_of_not_m2Pass grid S lifted fun hm => ?_
    obtain ⟨g, hg, hp⟩ := pass_of_m2Pass hD lifted hm
    have := findShape_none hf g hg
    rw [hp] at this
    exact Bool.noConfusion this
  | some g =>
    exfalso
    have hgate := gate_of_found hD lifted (findShape_some hf).2
    rw [run, hf, Option.bind_some, hgate] at h
    cases h

end SymPlGH.Decision.Run.Sheet
