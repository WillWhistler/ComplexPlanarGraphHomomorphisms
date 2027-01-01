module

public import SymPlGH.Decision.Run.SheetAtoms
public import SymPlGH.Decision.Run.M1Law

/-!
# The run of the sheet stage

See Lemmas 25.1 and 45.3. On a code `c`:

* `findShape c` searches the finite list `shapes` for a shape whose label
  conditions hold (`discB`) and whose equations have a solution with roots of
  unity of order dividing `Nt c = 2 · tExp c` (`sentB`, decided by the real
  solver on the code);
* `zeroCode c g` keeps the rows and columns of word zero of the shape found;
* `gate d` accepts a code when some shape without axes has core classes of
  one size on each shore (`uniB`) and solvable equations: the code of a
  periodic lift;
* `run c` returns the zero code when it passes the gate.
-/

@[expose] public section

namespace SymPlGH.Decision.Run.Sheet

open SymPlGH.Decision.RealTest SymPlGH.Structure

/-! ### The sentence of a shape -/

/-- The orders of the roots of unity searched for. -/
def Nt (c : SheetCode) : ℕ := 2 * Spec.tExp c

/-- The equations of the shape `g` on the code `c` have a solution. -/
def sentB (c : SheetCode) (N : ℕ) (g : Shape) : Bool :=
  decideTokens (describeTokens c.vars (exC (size c.rows c.cols N g) (atoms c N g)).code)

/-- If the sheet sentence test passes, there are values of the described numbers at which the
    entries are well defined and the sheet conditions hold. -/
theorem sentB_sound {c : SheetCode} {N : ℕ} {g : Shape} (h : sentB c N g = true) :
    ∃ L : List ℝ, List.Forall₂ Describes c.vars L ∧
      (∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y)) ∧
      ∃ u, Sem (fun x y => NumC.val (envOf L) (c.entry x y)) c.rows c.cols N c.ordinary g u := by
  rw [sentB, decideTokens_describeTokens] at h
  obtain ⟨L, hL, hφ⟩ := h
  rw [holds_exC] at hφ
  obtain ⟨L', hlen, hall⟩ := hφ
  obtain ⟨hg, hs⟩ := (holds_atoms L L' hlen).1 hall
  exact ⟨L, hL, hg, _, hs⟩

/-- If the sheet conditions hold at values of the described numbers, the sheet sentence test
    passes. -/
theorem sentB_complete {c : SheetCode} {N : ℕ} {g : Shape} {L : List ℝ}
    (hL : List.Forall₂ Describes c.vars L)
    (hg : ∀ x < c.rows, ∀ y < c.cols, NumC.Good (envOf L) (c.entry x y)) (v : Vals)
    (hv : ∀ u, Agree c.rows c.cols N g v u →
      Sem (fun x y => NumC.val (envOf L) (c.entry x y)) c.rows c.cols N c.ordinary g u) :
    sentB c N g = true := by
  obtain ⟨L', hlen, hu⟩ := exists_reals (fun i : Fin (size c.rows c.cols N g) => decode v i)
  have hag : Agree c.rows c.cols N g v (CP.unknown (prepend L' (envOf L))) :=
    agree_of_eq _ _ _ _ _ _ fun i hi => hu (envOf L) ⟨i, hi⟩
  rw [sentB, decideTokens_describeTokens]
  exact ⟨L, hL, (holds_exC _ _ _).2 ⟨L', hlen, (holds_atoms L L' hlen).2 ⟨hg, hv _ hag⟩⟩⟩

/-- The sheet semantics depends only on the entries of the table in range. -/
theorem Sem.congr_a {A A₂ : ℕ → ℕ → ℂ} {l r N : ℕ} {ord : Bool} {g : Shape} {u : ℕ → ℂ}
    (h : ∀ x < l, ∀ y < r, A x y = A₂ x y) (hs : Sem A l r N ord g u) : Sem A₂ l r N ord g u :=
  { hs with entry := fun x hx y hy => by rw [← h x hx y hy]; exact hs.entry x hx y hy }

/-! ### Label conditions -/

/-- `Disc` as a test. -/
def discB (l r : ℕ) (ord : Bool) (g : Shape) : Bool :=
  decide (0 < g.m) &&
    ((List.range g.m).all fun a => (List.range (2 ^ g.e)).all fun w =>
      (List.range l).any fun x => decide (g.lc x = a) && decide (g.lw x = w)) &&
    ((List.range g.m).all fun b => (List.range (2 ^ g.e)).all fun w =>
      (List.range r).any fun y => decide (g.rc y = b) && decide (g.rw y = w)) &&
    (!ord || (decide (g.n3 = g.n1) && decide (g.n4 = g.n2) && decide (r = l)))

/-- The Boolean discriminant test passes exactly when the discriminant conditions hold. -/
theorem discB_iff (l r : ℕ) (ord : Bool) (g : Shape) : discB l r ord g = true ↔ Disc l r ord g := by
  unfold discB Disc
  cases ord <;> simp [List.all_eq_true, List.any_eq_true, and_assoc]

/-- `Uni` as a test. -/
def uniB (l r : ℕ) (g : Shape) : Bool :=
  ((List.range g.m).all fun a => decide (cntL l g.lc a = cntL l g.lc 0)) &&
    ((List.range g.m).all fun b => decide (cntL r g.rc b = cntL r g.rc 0))

/-- The Boolean uniqueness test passes exactly when the uniqueness conditions hold. -/
theorem uniB_iff (l r : ℕ) (g : Shape) : uniB l r g = true ↔ Uni l r g := by
  unfold uniB Uni
  simp [List.all_eq_true]

/-! ### The lists of shapes -/

/-- Shapes with at most `l` core labels and axes. -/
def shapes (l r : ℕ) : List Shape :=
  (List.range (l + 1)).flatMap fun m => (List.range (l + 1)).flatMap fun e =>
    (List.range (m ^ l)).flatMap fun n1 => (List.range ((2 ^ e) ^ l)).flatMap fun n2 =>
      (List.range (m ^ r)).flatMap fun n3 => (List.range ((2 ^ e) ^ r)).map fun n4 =>
        (m, e, n1, n2, n3, n4)

/-- Every shape within the size bounds occurs in the enumeration `shapes`. -/
theorem mem_shapes {l r : ℕ} {g : Shape} (h1 : g.m ≤ l) (h2 : g.e ≤ l) (h3 : g.n1 < g.m ^ l)
    (h4 : g.n2 < (2 ^ g.e) ^ l) (h5 : g.n3 < g.m ^ r) (h6 : g.n4 < (2 ^ g.e) ^ r) :
    g ∈ shapes l r := by
  obtain ⟨m, e, n1, n2, n3, n4⟩ := g
  simp only [Shape.m, Shape.e, Shape.n1, Shape.n2, Shape.n3, Shape.n4] at h1 h2 h3 h4 h5 h6
  simp only [shapes, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨m, by omega, e, by omega, n1, h3, n2, h4, n3, h5, n4, h6, rfl⟩

/-- Shapes without axes with at most `l` core labels. -/
def gateShapes (l r : ℕ) : List Shape :=
  (List.range (l + 1)).flatMap fun m => (List.range (m ^ l)).flatMap fun n1 =>
    (List.range (m ^ r)).map fun n3 => (m, 0, n1, 0, n3, 0)

/-- Every gate shape within the size bounds occurs in the enumeration `gateShapes`. -/
theorem mem_gateShapes {l r : ℕ} {g : Shape} (h1 : g.m ≤ l) (h2 : g.e = 0) (h3 : g.n1 < g.m ^ l)
    (h4 : g.n2 = 0) (h5 : g.n3 < g.m ^ r) (h6 : g.n4 = 0) : g ∈ gateShapes l r := by
  obtain ⟨m, e, n1, n2, n3, n4⟩ := g
  simp only [Shape.m, Shape.e, Shape.n1, Shape.n2, Shape.n3, Shape.n4] at h1 h2 h3 h4 h5 h6
  subst h2 h4 h6
  simp only [gateShapes, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨m, by omega, n1, h3, n3, h5, rfl⟩

/-- Every gate shape has no word bits. -/
theorem e_of_mem_gateShapes {l r : ℕ} {g : Shape} (h : g ∈ gateShapes l r) : g.e = 0 := by
  simp only [gateShapes, List.mem_flatMap, List.mem_range, List.mem_map] at h
  obtain ⟨m, -, n1, -, n3, -, rfl⟩ := h
  rfl

/-! ### The search -/

/-- The test of a shape on a code. -/
def passB (c : SheetCode) (g : Shape) : Bool :=
  discB c.rows c.cols c.ordinary g && sentB c (Nt c) g

/-- The first passing shape. -/
def findShape (c : SheetCode) : Option Shape :=
  ((List.range (shapes c.rows c.cols).length).find? fun i =>
      passB c ((shapes c.rows c.cols).getD i default)).map
    fun i => (shapes c.rows c.cols).getD i default

/-- A shape found by the search is enumerated and passes. -/
theorem findShape_some {c : SheetCode} {g : Shape} (h : findShape c = some g) :
    g ∈ shapes c.rows c.cols ∧ passB c g = true := by
  rw [findShape, Option.map_eq_some_iff] at h
  obtain ⟨i, hi, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hi
  have hp := List.find?_some hi
  rw [List.mem_range] at hmem
  refine ⟨?_, hp⟩
  rw [List.getD_eq_getElem _ _ hmem]
  exact List.getElem_mem hmem

/-- If the search finds no shape, no enumerated shape passes. -/
theorem findShape_none {c : SheetCode} (h : findShape c = none) :
    ∀ g ∈ shapes c.rows c.cols, passB c g = false := by
  rw [findShape, Option.map_eq_none_iff, List.find?_eq_none] at h
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  have := h i (List.mem_range.2 hi)
  rw [List.getD_eq_getElem _ _ hi] at this
  simpa using this

/-! ### The zero code -/

/-- The code of the rows and columns of word zero. -/
def zeroCode (c : SheetCode) (g : Shape) : SheetCode :=
  (c.ordinary, ((zRows c.rows g).length, (zCols c.cols g).length), c.vars,
    (zRows c.rows g).map fun x => (zCols c.cols g).map fun y => c.entry x y)

/-- The entries of the zero code are the entries of the code at the zero rows and columns. -/
theorem zeroCode_entry (c : SheetCode) (g : Shape) {i j : ℕ} (hi : i < (zRows c.rows g).length)
    (hj : j < (zCols c.cols g).length) :
    (zeroCode c g).entry i j = c.entry ((zRows c.rows g).getD i 0) ((zCols c.cols g).getD j 0) := by
  change (((zRows c.rows g).map fun x => (zCols c.cols g).map fun y => c.entry x y).getD i []).getD j
    (CP.int 0, CP.int 1) = _
  have h1 : ((zRows c.rows g).map fun x => (zCols c.cols g).map fun y => c.entry x y).getD i [] =
      (zCols c.cols g).map fun y => c.entry ((zRows c.rows g).getD i 0) y := by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]
  rw [h1, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-! ### The gate and the run -/

/-- A shape without axes passes on a code. -/
def gatePassB (d : SheetCode) (g : Shape) : Bool :=
  discB d.rows d.cols d.ordinary g && uniB d.rows d.cols g && sentB d (Nt d) g

/-- **The admissibility test**: the code is the code of a periodic lift in
its mode. -/
def gate (d : SheetCode) : Bool := (gateShapes d.rows d.cols).any (gatePassB d)

/-- **The run of the sheet stage.** -/
def run (c : SheetCode) : Option SheetCode :=
  (findShape c).bind fun g => bif gate (zeroCode c g) then some (zeroCode c g) else none

/-- A successful run finds a passing shape, outputs its zero code, and the output passes the gate. -/
theorem run_eq_some {c d : SheetCode} (h : run c = some d) :
    ∃ g, findShape c = some g ∧ d = zeroCode c g ∧ gate d = true := by
  rw [run, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, h⟩ := h
  cases hgate : gate (zeroCode c g)
  · rw [hgate] at h; cases h
  · rw [hgate] at h
    cases h
    exact ⟨g, hg, rfl, hgate⟩

/-- The output of a successful run passes the gate. -/
theorem gate_of_run {c d : SheetCode} (h : run c = some d) : gate d = true := by
  obtain ⟨g, -, rfl, h⟩ := run_eq_some h
  exact h

end SymPlGH.Decision.Run.Sheet
