module

public import SymPlGH.Decision.Spaces.Pair.NaturalCategory
public import SymPlGH.Evaluation.Odd.Detectors.PassNatural

/-!
# A finite table of columns from finitely many passage tuples

Section 43, the existence lemma. The expressions are maps `U : L_g → T` from lines `L_g` of an ambient
`ℂ`-linear monoidal dagger category with detectors (Section 44), built from finitely many leaves by joins (from the
lines `L_g`, `L_{g'}` to the line `L_{g g'}`) and bends (on the same line).

* **The passage tuple** of `u : L → T` at a detector `X` is `t_X(u) = (u^† 1_X) r^X_T (1_X u) : X L → L X`
  (`DetectorPassage.lineTuple`). When `U^† U = c h` with `h` a self-adjoint idempotent fixing `u`, and the
  projection `u u^†` on the image intertwines the passage, the projection equation gives
  `t_X(u) (u 1_X) = c (r^X_T (1_X u))` and `(1_X u^†) t_X(u) = c ((u^† 1_X) r^X_T)` (`pass_line`, `pass_coline`).
* **The coefficient** (`natural_line_coeff`, `line_coeff_comp`): for two such maps `u`, `U` on the same line with the
  same projection and equal normalized tuples `c⁻¹ t_X(u) = c'⁻¹ t_X(U)`, the map `u^† U` intertwines the passage and
  `u (c⁻¹ (u^† U)) = U` (the first identity applied to `U` with its scale restored and
  the second to `u_a`; equal tuples `t_X` give the intertwining).
* **The table** (`exists_line_table`): the expressions (`LineExpr`) are evaluated by the data `LineData`. If every
  expression has Gram `c h` with `h` a self-adjoint idempotent fixing it (`LineGram`), `c = 0` only when it vanishes
  (`LinePos`), every projection `U U^†` intertwines every passage (`LineProj`), and the tuples `(g, h, c⁻¹ t_X(U))`
  of the nonzero expressions lie in a list of length at most `n` (`LineTuples`), then there are at most `n`
  representatives, each nonzero of depth at most `n`, such
  that every leaf, every join of two representatives and every bend of a representative vanishes or is `u_a B` with
  `B` natural. The tuples of the expressions of depth at most `k` increase with `k`, so they agree at some `k ≤ n`
  and `k + 1`; one representative of depth at most `k` per tuple covers every row on the representatives (begin with
  no representatives and add the normalized output `u_a` of each leaf or row on current representatives that
  gives a new tuple; the bound on the number of tuples stops this).
* **The lengths** (`LineExpr.len_wd_le`): with leaves of length at most `w ≥ 2`, joins adding lengths and bends adding
  two letters, an expression of depth `k` has length at most `2^k w` (so every
  representative word has length at most `2^n w`).

The passages enter only at the words of the expressions (Section 43: unitary passages
`r^X_T : X F(T) → F(T) X` on carrier
words). So the identities are proved at one unitary passage (`passTuple`, `passTuple_line`,
`passTuple_coline`, `passTuple_coeff_natural`, with `Detectors.PassNatural`), and the table is stated for passages
through the words of the table (`WordPassages`, `WordPassages.exists_line_table`); a detector passing every object
gives such passages (`DetectorPassage.passageAt`, `DetectorPassage.atWords`), and the forms at detectors are its
instances.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening
open SymPlGH.Evaluation.Odd (Structure.Passage)

universe u v

/-! ### Expressions on lines -/

/-- **The data evaluating the expressions of Section 43**: lines `L_g` and words with their objects, the leaves (line,
word and map), and the joins and bends on lines, on words and on maps. -/
structure LineData (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  Gl : Type
  Lo : Gl → C
  W : Type
  ob : W → C
  m : ℕ
  Y : Type
  ll : Fin m → Gl
  lw : Fin m → W
  lst : ∀ i, Lo (ll i) ⟶ ob (lw i)
  jl : Gl → Gl → Gl
  jw : W → W → W
  jst : ∀ {g g' : Gl} {a b : W}, (Lo g ⟶ ob a) → (Lo g' ⟶ ob b) → (Lo (jl g g') ⟶ ob (jw a b))
  bw : Y → W → W
  bst : ∀ (y : Y) {g : Gl} {a : W}, (Lo g ⟶ ob a) → (Lo g ⟶ ob (bw y a))

section Expr

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The expressions of Section 43**, indexed by their line: the leaves, the joins of two expressions and the bends of
an expression at a carrier. -/
inductive LineExpr (T : LineData C) : T.Gl → Type
  | leaf (i : Fin T.m) : LineExpr T (T.ll i)
  | join {g g' : T.Gl} (a : LineExpr T g) (b : LineExpr T g') : LineExpr T (T.jl g g')
  | bend {g : T.Gl} (y : T.Y) (a : LineExpr T g) : LineExpr T g

namespace LineExpr

variable {T : LineData C}

/-- The depth of an expression: `0` at the leaves. -/
def depth : ∀ {g : T.Gl}, LineExpr T g → ℕ
  | _, leaf _ => 0
  | _, join a b => max a.depth b.depth + 1
  | _, bend _ a => a.depth + 1

/-- The word of an expression. -/
def wd : ∀ {g : T.Gl}, LineExpr T g → T.W
  | _, leaf i => T.lw i
  | _, join a b => T.jw a.wd b.wd
  | _, bend y a => T.bw y a.wd

/-- **The map of an expression**, from its line to the object of its word. -/
def ev : ∀ {g : T.Gl} (e : LineExpr T g), T.Lo g ⟶ T.ob e.wd
  | _, leaf i => T.lst i
  | _, join a b => T.jst a.ev b.ev
  | _, bend y a => T.bst y a.ev

/-- **The rows over a list of representatives**: every leaf, the join of every ordered pair of representatives and
the bend of every representative at every listed carrier. -/
def rowsOver (reps : List (Σ g, LineExpr T g)) (Ys : List T.Y) : List (Σ g, LineExpr T g) :=
  (List.finRange T.m).map (fun i => ⟨T.ll i, leaf i⟩) ++
    reps.flatMap (fun a => reps.map fun b => ⟨T.jl a.1 b.1, join a.2 b.2⟩) ++
    Ys.flatMap fun y => reps.map fun a => ⟨a.1, bend y a.2⟩

/-- The rows over representatives of depth at most `k` have depth at most `k + 1`. -/
theorem depth_le_of_mem_rowsOver {reps : List (Σ g, LineExpr T g)} {Ys : List T.Y} {k : ℕ}
    (hr : ∀ r ∈ reps, r.2.depth ≤ k) {e : Σ g, LineExpr T g} (he : e ∈ rowsOver reps Ys) : e.2.depth ≤ k + 1 := by
  simp only [rowsOver, List.mem_append, List.mem_map, List.mem_flatMap] at he
  rcases he with (⟨i, -, rfl⟩ | ⟨a, ha, b, hb, rfl⟩) | ⟨y, -, a, ha, rfl⟩
  · exact Nat.zero_le _
  · have := hr a ha; have := hr b hb; simp only [depth]; omega
  · have := hr a ha; simp only [depth]; omega

/-- **The lengths of the words of the expressions** (for Theorem 43.9): with leaves of length at
most `w ≥ 2`, joins adding
the lengths and bends adding two letters, an expression of depth `k` has length at most `2^k w`. -/
theorem len_wd_le (len : T.W → ℕ) {w : ℕ} (hw : 2 ≤ w) (hl : ∀ i, len (T.lw i) ≤ w)
    (hj : ∀ a b, len (T.jw a b) = len a + len b) (hb : ∀ y a, len (T.bw y a) = len a + 2) :
    ∀ {g : T.Gl} (e : LineExpr T g), len e.wd ≤ 2 ^ e.depth * w
  | _, leaf i => by simp only [wd, depth, pow_zero, one_mul]; exact hl i
  | _, join a b => by
    have ha := len_wd_le len hw hl hj hb a
    have hb' := len_wd_le len hw hl hj hb b
    have pa : 2 ^ a.depth * w ≤ 2 ^ max a.depth b.depth * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have pb : 2 ^ b.depth * w ≤ 2 ^ max a.depth b.depth * w :=
      Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    have e : 2 ^ (max a.depth b.depth + 1) * w = 2 ^ max a.depth b.depth * w + 2 ^ max a.depth b.depth * w := by
      ring
    simp only [wd, depth, hj]
    rw [e]; omega
  | _, bend y a => by
    have ha := len_wd_le len hw hl hj hb a
    have p1 : w ≤ 2 ^ a.depth * w := Nat.le_mul_of_pos_left w (Nat.two_pow_pos _)
    have e : 2 ^ (a.depth + 1) * w = 2 ^ a.depth * w + 2 ^ a.depth * w := by ring
    simp only [wd, depth, hb]
    rw [e]; omega

end LineExpr

end Expr

/-! ### Passage tuples -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}

namespace DetectorPassage

/-- A self-adjoint `h` fixing `u` on the left fixes `u^†` on the right. -/
theorem adjoint_comp_proj {L T : C} {u : L ⟶ T} {h : L ⟶ L} (hh : h ≫ u = u) (hsa : d.adjoint h = h) :
    d.adjoint u ≫ h = d.adjoint u := by
  rw [← hsa, ← d.adjoint_comp, hh]

end DetectorPassage

section PassNaturalScalars

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

variable {Xo : C}

/-- Maps natural for passages are closed under scalar multiplication. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul (a : ℂ) {T T' : C}
    {p : Structure.Passage d Xo T} {p' : Structure.Passage d Xo T'}
    {f : T ⟶ T'} (hf : PassNatural p p' f) : PassNatural p p' (a • f) := by
  unfold PassNatural at *
  rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, hf, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- The zero map is natural for passages. -/
theorem _root_.SymPlGH.Evaluation.Odd.Detectors.PassNatural.zero {T T' : C}
    {p : Structure.Passage d Xo T} {p' : Structure.Passage d Xo T'} : PassNatural p p' (0 : T ⟶ T') := by
  simp [PassNatural]

end PassNaturalScalars

section PassMap

open SymPlGH.Evaluation.Odd.Structure SymPlGH.Evaluation.Odd.Detectors

variable (d) in
/-- **The tuple of a map through a passage**: `(u^† 1_X) p (1_X u) : X L → L X` for a passage `p` of an
object `X` through `T` and a map `u : L → T`. -/
def passTuple {Xo L T : C} (p : Structure.Passage d Xo T) (u : L ⟶ T) : Xo ⊗ L ⟶ L ⊗ Xo :=
  Xo ◁ u ≫ p.map ≫ d.adjoint u ▷ Xo

variable {Xo : C}

/-- **The passage of a map from a line** (Section 43, the projection equation): `t(u) (u 1_X) = c (p (1_X u))` when
`u^† u = c h` with `h u = u` and `u u^†` intertwines the passage `p`. -/
theorem passTuple_line {L T : C} {p : Structure.Passage d Xo T} {u : L ⟶ T} {h : L ⟶ L} {c : ℂ}
    (hu : u ≫ d.adjoint u = c • h) (hh : h ≫ u = u) (hn : PassNatural p p (d.adjoint u ≫ u)) :
    passTuple d p u ≫ u ▷ Xo = c • (Xo ◁ u ≫ p.map) := by
  unfold PassNatural at hn
  have e1 : passTuple d p u ≫ u ▷ Xo = Xo ◁ u ≫ p.map ≫ (d.adjoint u ≫ u) ▷ Xo := by
    simp only [passTuple, comp_whiskerRight, Category.assoc]
  have e2 : Xo ◁ u ≫ p.map ≫ (d.adjoint u ≫ u) ▷ Xo = Xo ◁ (u ≫ d.adjoint u ≫ u) ≫ p.map := by
    rw [← hn]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e1, e2, ← Category.assoc u, hu, Linear.smul_comp, hh, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]

/-- **The passage of the adjoint of a map from a line** (Section 43, the projection equation):
`(1_X u^†) t(u) = c ((u^† 1_X) p)` when `u^† u = c h` with `h u = u`, `h` self-adjoint, and `u u^†` intertwines the
passage `p`. -/
theorem passTuple_coline {L T : C} {p : Structure.Passage d Xo T} {u : L ⟶ T} {h : L ⟶ L} {c : ℂ}
    (hu : u ≫ d.adjoint u = c • h) (hh : h ≫ u = u) (hsa : d.adjoint h = h)
    (hn : PassNatural p p (d.adjoint u ≫ u)) :
    Xo ◁ d.adjoint u ≫ passTuple d p u = c • (p.map ≫ d.adjoint u ▷ Xo) := by
  unfold PassNatural at hn
  have e1 : Xo ◁ d.adjoint u ≫ passTuple d p u = (Xo ◁ (d.adjoint u ≫ u) ≫ p.map) ≫ d.adjoint u ▷ Xo := by
    simp only [passTuple, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e1, hn, Category.assoc, ← comp_whiskerRight, Category.assoc, hu, Linear.comp_smul,
    DetectorPassage.adjoint_comp_proj hh hsa, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

/-- **The coefficient between two maps with equal tuples intertwines the passages** (Section 43): if `u^† u = c h`,
`U^† U = c' h` on the same line with `h u = u`, `h U = U`, `h` self-adjoint, both projections `u u^†`, `U U^†`
intertwine the passages `p`, `p'` and `c⁻¹ t(u) = c'⁻¹ t(U)`, then `u^† U` intertwines them. -/
theorem passTuple_coeff_natural {L T T' : C} {p : Structure.Passage d Xo T} {p' : Structure.Passage d Xo T'} {u : L ⟶ T}
    {U : L ⟶ T'} {h : L ⟶ L} {c c' : ℂ}
    (hu : u ≫ d.adjoint u = c • h) (hU : U ≫ d.adjoint U = c' • h) (hhu : h ≫ u = u) (hhU : h ≫ U = U)
    (hsa : d.adjoint h = h) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hn : PassNatural p p (d.adjoint u ≫ u)) (hn' : PassNatural p' p' (d.adjoint U ≫ U))
    (ht : c⁻¹ • passTuple d p u = c'⁻¹ • passTuple d p' U) : PassNatural p p' (d.adjoint u ≫ U) := by
  have h1 : Xo ◁ U ≫ p'.map = (c⁻¹ • passTuple d p u) ≫ U ▷ Xo := by
    rw [ht, Linear.smul_comp, passTuple_line hU hhU hn', smul_smul, inv_mul_cancel₀ hc', one_smul]
  have h2 : Xo ◁ d.adjoint u ≫ (c⁻¹ • passTuple d p u) = p.map ≫ d.adjoint u ▷ Xo := by
    rw [Linear.comp_smul, passTuple_coline hu hhu hsa hn, smul_smul, inv_mul_cancel₀ hc, one_smul]
  unfold PassNatural
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, h1, ← Category.assoc, h2, Category.assoc,
    comp_whiskerRight]

end PassMap

namespace DetectorPassage

variable (X : DetectorPassage d)

/-- **The passage of a detector through one object**, as a unitary passage. -/
def passageAt (T : C) : Structure.Passage d X.obj T :=
  ⟨X.pass T, X.unitary' T, X.unitary T⟩

/-- **The passage tuple of a map from a line** `u : L → T`: `(u^† 1_X) r^X_T (1_X u) : X L → L X`. -/
def lineTuple {L T : C} (u : L ⟶ T) : X.obj ⊗ L ⟶ L ⊗ X.obj :=
  X.obj ◁ u ≫ X.pass T ≫ d.adjoint u ▷ X.obj

variable {X}

end DetectorPassage

/-! ### Passages through the words of a table -/

variable (d) in
/-- **Passages through the words of a table** (Section 43: finitely many objects `X` with unitary passages
`r^X_T : X F(T) → F(T) X` on carrier words): an object with a unitary passage through the object of every
word. -/
structure WordPassages (T : LineData C) where
  obj : C
  pass : ∀ w : T.W, Structure.Passage d obj (T.ob w)

/-- **A detector passes through the words of every table.** -/
def DetectorPassage.atWords (X : DetectorPassage d) (T : LineData C) : WordPassages d T :=
  ⟨X.obj, fun w => X.passageAt (T.ob w)⟩

namespace WordPassages

variable {T : LineData C} (X : WordPassages d T)

/-- The identity for the passages through two words. -/
def Natural {w w' : T.W} (f : T.ob w ⟶ T.ob w') : Prop :=
  SymPlGH.Evaluation.Odd.Detectors.PassNatural (X.pass w) (X.pass w') f

/-- **The passage tuple of a map from a line into a word**. -/
def lineTuple {L : C} {w : T.W} (u : L ⟶ T.ob w) : X.obj ⊗ L ⟶ L ⊗ X.obj := passTuple d (X.pass w) u

end WordPassages

/-- **The coefficient recovers the map** (Section 43, `B_{U,a} u_a = U h = U`): if `u^† u = c h` with `c ≠ 0` and
`h U = U`, then `u (c⁻¹ (u^† U)) = U`. -/
theorem line_coeff_comp {L T T' : C} {u : L ⟶ T} {U : L ⟶ T'} {h : L ⟶ L} {c : ℂ}
    (hu : u ≫ d.adjoint u = c • h) (hhU : h ≫ U = U) (hc : c ≠ 0) : u ≫ (c⁻¹ • (d.adjoint u ≫ U)) = U := by
  rw [Linear.comp_smul, ← Category.assoc, hu, Linear.smul_comp, hhU, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-! ### The table -/

section Table

variable {Ξ : Type} (Xs : Ξ → DetectorPassage d) (T : LineData C)

/-- **The tuple of a map from a line** with Gram `c h` (Section 43): the line, the projection `h` and the normalized
passage tuples `c⁻¹ t_X(U)`. -/
def lineKey {g : T.Gl} {W : C} (U : T.Lo g ⟶ W) (c : ℂ) (h : T.Lo g ⟶ T.Lo g) :
    Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj :=
  ⟨g, h, fun x => c⁻¹ • (Xs x).lineTuple U⟩

variable (d) in
/-- **The Gram of the expressions** (for Theorem 43.9): every expression has Gram `c h` with `h` self-adjoint and
fixing it. -/
def LineGram : Prop :=
  ∀ (g : T.Gl) (e : LineExpr T g), ∃ (c : ℂ) (h : T.Lo g ⟶ T.Lo g),
    e.ev ≫ d.adjoint e.ev = c • h ∧ h ≫ e.ev = e.ev ∧ d.adjoint h = h

variable (d) in
/-- **Positivity** (for Theorem 43.9): an expression with Gram `0 · h` vanishes. -/
def LinePos : Prop :=
  ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g), e.ev ≫ d.adjoint e.ev = c • h → c = 0 → e.ev = 0

/-- **The projection rule** (Sections 15 and 43): the projection `U U^†` on the image of every expression intertwines
every passage. -/
def LineProj : Prop := ∀ (g : T.Gl) (e : LineExpr T g) (x : Ξ), (Xs x).Natural (d.adjoint e.ev ≫ e.ev)

/-- **The tuple bound** (Lemma 42.3 and Theorem 44.4): the tuples (line, `h`, `c⁻¹ t_X(U)`) of the
nonzero expressions lie
in a list of length at most `n`. -/
def LineTuples (n : ℕ) : Prop :=
  ∃ l : List (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj),
    l.length ≤ n ∧ ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g),
      e.ev ≫ d.adjoint e.ev = c • h → h ≫ e.ev = e.ev → d.adjoint h = h → c ≠ 0 → lineKey Xs T e.ev c h ∈ l

end Table

namespace WordPassages

section Table

variable {Ξ : Type} {T : LineData C} (Xs : Ξ → WordPassages d T)

/-- **The tuple of a map from a line into a word** with Gram `c h` (Section 43): the line, the projection `h` and the
normalized passage tuples `c⁻¹ t_X(U)`. -/
def lineKey {g : T.Gl} {w : T.W} (U : T.Lo g ⟶ T.ob w) (c : ℂ) (h : T.Lo g ⟶ T.Lo g) :
    Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj :=
  ⟨g, h, fun x => c⁻¹ • (Xs x).lineTuple U⟩

/-- **The projection rule** (Sections 15 and 43) at passages through the words: the projection `U U^†` on the image
of every expression intertwines every passage. -/
def LineProj : Prop := ∀ (g : T.Gl) (e : LineExpr T g) (x : Ξ), (Xs x).Natural (d.adjoint e.ev ≫ e.ev)

/-- **The tuple bound** (Lemma 42.3 and Theorem 44.4) at passages through the words: the tuples (line, `h`, `c⁻¹
t_X(U)`) of
the nonzero expressions lie in a list of length at most `n`. -/
def LineTuples (n : ℕ) : Prop :=
  ∃ l : List (Σ g' : T.Gl, (T.Lo g' ⟶ T.Lo g') × ∀ x, (Xs x).obj ⊗ T.Lo g' ⟶ T.Lo g' ⊗ (Xs x).obj),
    l.length ≤ n ∧ ∀ (g : T.Gl) (e : LineExpr T g) (c : ℂ) (h : T.Lo g ⟶ T.Lo g),
      e.ev ≫ d.adjoint e.ev = c • h → h ≫ e.ev = e.ev → d.adjoint h = h → c ≠ 0 → lineKey Xs e.ev c h ∈ l

/-- **A finite table of columns at passages through the words** (Section 43, existence lemma): if every expression has
Gram `c h` with `h` a self-adjoint idempotent fixing it, `c = 0` only when the expression vanishes, every projection
`U U^†` intertwines every passage, and the tuples (line, `h`, `c⁻¹ t_X(U)`) of the nonzero expressions lie in a list
of
length at most `n`, then there are at most `n` representatives, each nonzero of depth at most `n`, such that every
leaf, every join of two representatives and every bend of a representative at a listed carrier vanishes or is
`u_a B`, on the same line, with `B` intertwining every passage. -/
theorem exists_line_table (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T) (proj : LineProj Xs)
    (fin : LineTuples Xs n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth ≤ n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev := by
  classical
  unfold LineGram at gram
  unfold LinePos at pos
  unfold LineProj at proj
  unfold LineTuples at fin
  obtain ⟨l, hl, hmem⟩ := fin
  -- the Gram scalar, the projection and the tuple of an expression
  choose cE hE hspec using gram
  have hcne : ∀ g (e : LineExpr T g), e.ev ≠ 0 → cE g e ≠ 0 := fun g e he h0 =>
    he (pos g e _ _ (hspec g e).1 h0)
  have hin : ∀ g (e : LineExpr T g), e.ev ≠ 0 →
      ∃ i : Fin l.length, l.get i = lineKey Xs e.ev (cE g e) (hE g e) := fun g e he =>
    List.mem_iff_get.1 (hmem g e _ _ (hspec g e).1 (hspec g e).2.1 (hspec g e).2.2 (hcne g e he))
  -- the tuples of the expressions of depth at most `k`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → Finset (Fin l.length), ∀ k i, i ∈ S k ↔ ∃ r : Σ g, LineExpr T g,
      r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧ l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) :=
    ⟨fun k => Finset.univ.filter fun i => ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2), fun k i => by simp⟩
  have hSmono : ∀ k, S k ⊆ S (k + 1) := fun k i hi => by
    obtain ⟨r, hr, h1, h2⟩ := (hS k i).1 hi
    exact (hS (k + 1) i).2 ⟨r, by omega, h1, h2⟩
  -- the sets agree at some `k ≤ n` and `k + 1`
  have hk : ∃ k ≤ n, S (k + 1) ⊆ S k := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ k ≤ n + 1, k ≤ (S k).card := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk1
        have hne : S k ≠ S (k + 1) := fun h => hno k (by omega) (fun a ha => h ▸ ha)
        have hlt : (S k).card < (S (k + 1)).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSmono k, hne⟩)
        have := ih (by omega)
        omega
    have h1 := hgrow (n + 1) le_rfl
    have h2 : (S (n + 1)).card ≤ l.length := (Finset.card_le_univ _).trans (by simp)
    omega
  obtain ⟨k, hkn, hsub⟩ := hk
  -- one representative of depth at most `k` per tuple
  have hex : ∀ i ∈ S k, ∃ r : Σ g, LineExpr T g, r.2.depth ≤ k ∧ r.2.ev ≠ 0 ∧
      l.get i = lineKey Xs r.2.ev (cE r.1 r.2) (hE r.1 r.2) := fun i hi => (hS k i).1 hi
  choose pick hpick using hex
  have hrep : ∀ r ∈ (S k).attach.toList.map (fun i => pick i.1 i.2), r.2.depth ≤ k ∧ r.2.ev ≠ 0 := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    exact ⟨(hpick i.1 i.2).1, (hpick i.1 i.2).2.1⟩
  refine ⟨(S k).attach.toList.map fun i => pick i.1 i.2, ?_, fun r hr => ⟨(hrep r hr).1.trans hkn, (hrep r hr).2⟩,
    ?_⟩
  · rw [List.length_map, Finset.length_toList, Finset.card_attach]
    exact ((Finset.card_le_univ _).trans (by simp)).trans hl
  · rintro ⟨g, e⟩ he
    have hdep := LineExpr.depth_le_of_mem_rowsOver (fun r hr => (hrep r hr).1) he
    by_cases h0 : e.ev = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi⟩ := hin g e h0
      have hik : i ∈ S k := hsub ((hS (k + 1) i).2 ⟨⟨g, e⟩, hdep, h0, hi⟩)
      have hrm : pick i hik ∈ (S k).attach.toList.map (fun j => pick j.1 j.2) :=
        List.mem_map.2 ⟨⟨i, hik⟩, Finset.mem_toList.2 (Finset.mem_attach _ _), rfl⟩
      obtain ⟨-, hne, ht⟩ := hpick i hik
      generalize pick i hik = r at hrm hne ht
      obtain ⟨g', r⟩ := r
      have hsig := ht.symm.trans hi
      unfold lineKey at hsig
      obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.1 hsig
      have hpr := eq_of_heq hh
      simp only [Prod.mk.injEq] at hpr
      obtain ⟨hhE, htup⟩ := hpr
      have hu := (hspec _ r).1
      have hhu := (hspec _ r).2.1
      rw [hhE] at hu hhu
      refine ⟨⟨_, r⟩, hrm, rfl, (cE _ r)⁻¹ • (d.adjoint r.ev ≫ e.ev), fun x => ?_, ?_⟩
      · exact SymPlGH.Evaluation.Odd.Detectors.PassNatural.smul _ (passTuple_coeff_natural hu (hspec _ e).1 hhu
          (hspec _ e).2.1 (hspec _ e).2.2 (hcne _ r hne) (hcne _ e h0) (proj _ r x) (proj _ e x) (congrFun htup x))
      · simp only [eqToHom_refl, Category.id_comp]
        exact line_coeff_comp hu (hspec _ e).2.1 (hcne _ r hne)

end Table

end WordPassages

section TableDetectors

variable {Ξ : Type} (Xs : Ξ → DetectorPassage d) (T : LineData C)

/-- **A finite table of columns** (Section 43, existence lemma): if every expression has Gram `c h` with `h` a
self-adjoint idempotent fixing it, `c = 0` only when the expression vanishes, every projection `U U^†` intertwines
every passage, and the tuples (line, `h`, `c⁻¹ t_X(U)`) of the nonzero expressions lie in a list of length at most
`n`, then there are at most `n` representatives, each nonzero of depth at most `n`, such that every leaf, every join
of two representatives and every bend of a representative at a listed carrier vanishes or is `u_a B`, on the same
line, with `B` intertwining every passage. -/
theorem exists_line_table (n : ℕ) (Ys : List T.Y) (gram : LineGram d T) (pos : LinePos d T) (proj : LineProj Xs T)
    (fin : LineTuples Xs T n) :
    ∃ reps : List (Σ g, LineExpr T g), reps.length ≤ n ∧ (∀ r ∈ reps, r.2.depth ≤ n ∧ r.2.ev ≠ 0) ∧
      ∀ e ∈ LineExpr.rowsOver reps Ys, e.2.ev = 0 ∨ ∃ r ∈ reps, ∃ (hg : r.1 = e.1)
        (B : T.ob r.2.wd ⟶ T.ob e.2.wd), (∀ x, (Xs x).Natural B) ∧
          r.2.ev ≫ B = eqToHom (congrArg T.Lo hg) ≫ e.2.ev :=
  WordPassages.exists_line_table (fun x => (Xs x).atWords T) n Ys gram pos proj fin

end TableDetectors

end SymPlGH.Decision.Spaces.Pair
