module

public import SymPlGH.Decision.Diagram.TwoMarkGenerated

/-!
# Admissible spiders of the parity palette at the vertices of a drawn graph

Section 43 (the parity palette on `A, X`: the balanced products, the unit on `A`, the edge state `vec S` and
the weights `W'(n, j)` of parity `n`; the edge ends of each inner vertex and its weight are joined by the
coordinate spider, and the ends at each mark into an `A` output without a weight) and Section 17 (the balanced
products `μ_(r,s) : V_r ⊗ V_s → V_(r+s)`).

The sorts are `Bool` (`false` the even sort `A`, `true` the odd sort `X`); the edges of a drawn
graph have the sort `X`, the apex edges the sort `A` (`srtP`). The products merge parities by `xor`
and carry the factor `m` exactly at `X X → A` (`mP`). Merging the legs of a vertex by products from
the right gives the parity of the number of `X` legs (`foldS_xor`) and the factor `m ^ ⌊#X / 2⌋`,
whatever the order of the legs (`treeFac_parity`). The number of `X` legs at a rotation row of a
vertex is its number of edge ends (`portDeg`, loops twice; `count_psorts_row`). Hence every vertex
row is admissible in the tree form (`parity_hAdm`): an inner vertex with a weight effect of the
parity of its degree, and a mark of even degree with the unit when `m ^ (deg / 2) = 1`.

* `ordTwoMark_state_lit`: the ordinary corollary from the palette's literal facts: every drawn
  two-mark table, with the table itself, is a literal state on the tested word `A A`, the form in which
  the row-form soundness chain consumes it (Theorem 43.4: the palette enters as literal states). It is the
  adjoint of the literal effect of the conjugate data (edge state of `conj W`, conjugate weights).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

/-- The sort of the parity `n`: `true` (the odd sort `X`) when `n` is odd. -/
def parS (n : ℕ) : Bool := decide (n % 2 = 1)

/-- The sorts of the apex network of a drawn graph: `X` on the edges of the graph, `A` on the apex
edges. -/
def srtP {E0 : Type} (p : Port E0) : Bool := Sum.elim (fun _ => true) (fun _ => false) p.1

/-- The factors of the balanced products: `m` at `X X → A`, one elsewhere. -/
def mP {Col : Type} (m : Col → ℂ) (r s : Bool) : Col → ℂ := fun c => if r && s then m c else 1

/-- The parity sign alternates. -/
theorem parS_succ (k : ℕ) : parS (k + 1) = !parS k := by
  unfold parS
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h, Nat.add_mod]

/-- **Merging parities**: the merged sort of a list of sorts is the parity of its odd sorts. -/
theorem foldS_xor : ∀ ss : List Bool, foldS xor false ss = parS (ss.count true)
  | [] => rfl
  | [s] => by cases s <;> rfl
  | s :: s' :: ss => by
    rw [foldS, foldS_xor (s' :: ss), List.count_cons (l := s' :: ss)]
    cases s
    · simp
    · simp [parS_succ]

/-- **The factor of a merging tree** is `m ^ ⌊#X / 2⌋`, whatever the order of the legs. -/
theorem treeFac_parity {Col : Type} (m : Col → ℂ) (c : Col) :
    ∀ ss : List Bool, treeFac xor false (mP m) ss c = m c ^ (ss.count true / 2)
  | [] => rfl
  | [s] => by cases s <;> simp [treeFac]
  | s :: s' :: ss => by
    simp only [treeFac, treeFac_parity m c (s' :: ss), List.count_cons (l := s' :: ss), foldS_xor, mP]
    set ss := s' :: ss
    cases s
    · simp
    · simp only [Bool.true_and, beq_self_eq_true, ite_true, parS]
      rcases Nat.mod_two_eq_zero_or_one (ss.count true) with h | h
      · have : (ss.count true + 1) / 2 = ss.count true / 2 := by omega
        simp [h, this]
      · have : (ss.count true + 1) / 2 = ss.count true / 2 + 1 := by omega
        simp [h, this, pow_succ, mul_comm]

open scoped Classical in
/-- The number of edge ends of the graph at a vertex (loops twice): the `X` ports at its row. -/
def portDeg {V E0 : Type} [Fintype E0] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0)
    (u : Fin 2 ⊕ V) : ℕ :=
  (Finset.univ.filter fun p : Port E0 => srtP p = true ∧ portAt G p = some u).card

open scoped Classical in
/-- At a rotation row of a vertex the number of `X` legs is its number of edge ends. -/
theorem count_psorts_row {V E0 : Type} [Fintype E0] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0)
    (u : Fin 2 ⊕ V) (w : List (Port E0)) (hnd : w.Nodup)
    (hrow : ∀ p, p ∈ w ↔ portAt G p = some u) :
    (psorts srtP w).count true = portDeg G u := by
  have h1 : (psorts srtP w).count true = (w.filter fun p => srtP p).length := by
    rw [psorts, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  rw [h1, portDeg, ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext p
  simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, Finset.mem_univ, true_and, hrow]
  tauto

section Palette

variable {κ Λ Col : Type} [Fintype Col] [ColNum Col] [DecidableEq Col] [Nonempty Col]
  {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}

/-- **Every vertex row of a drawn graph is admissible** for the parity palette (Section 43): the inner
vertex `v` carries the weight effect `wv (nv v)` of the parity of its degree times the factor of its
merging tree, a mark of even degree carries the unit. -/
theorem parity_hAdm {lt : Bool → Λ ⊕ κ} (m : Col → ℂ) (wv : ℕ → Col → ℂ)
    (hη : LitF nL base .empty (wT lt [false]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hwv : ∀ n, LitF nL base (wT lt [parS n]) .empty 1 0 fun _ x => single (wv n) x)
    {V E0 : Type} [Fintype E0] (G : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (nv : V → ℕ)
    (hpar : ∀ v, parS (nv v) = parS (portDeg G (.inr v)))
    (heven : ∀ i, portDeg G (.inl i) % 2 = 0) (hmark : ∀ i c, m c ^ (portDeg G (.inl i) / 2) = 1) :
    ∀ (u : Fin 2 ⊕ V) (w : List (Port E0)), w.Nodup → (∀ p, p ∈ w ↔ portAt G p = some u) →
      TreeAdm nL base lt xor false (mP m) (psorts srtP w)
        (markWeight (fun v c => wv (nv v) c * m c ^ (portDeg G (.inr v) / 2)) u) := by
  intro u w hnd hrow
  have hc := count_psorts_row G u w hnd hrow
  rcases u with i | v
  · refine ⟨fun _ => 1, ?_, fun c => ?_⟩
    · have he : LitF nL base (wT lt [false]) .empty 1 0 fun _ x => single (fun _ : Col => (1 : ℂ)) x :=
        (LitF.adjoint hη).congr fun _ x _ hx => by
          match x, hx with
          | [c], _ => simp [single]
      have hf : foldS xor false (psorts srtP w) = false := by
        rw [foldS_xor, hc, parS]; simp [heven i]
      rw [hf]; exact he
    · rw [treeFac_parity, hc, hmark i c]
      simp [markWeight]
  · refine ⟨wv (nv v), ?_, fun c => ?_⟩
    · rw [foldS_xor, hc, ← hpar v]; exact hwv _
    · rw [treeFac_parity, hc]
      rfl

local notation "q" => Fintype.card Col

/-- **The ordinary corollary at the literal level** (for Theorem 43.4): from the palette's literal
facts — the coordinate cups on `A A` and `X X` with
weights `γ` (`|γ| = 1`, `γ A = 1`), the unit `η` on `A`, the balanced products with the factor `m` at
`X X → A`, the weight effects `wv n` on the parity of `n`, and the edge state of `conj W` on `X X` —
the two-mark table of every drawn graph whose marks have even degree with `m ^ (deg / 2) = 1`, and
whose inner vertex `v` has the weight `conj (wv (nv v) · m ^ ⌊deg / 2⌋)` with `nv v` of the parity of
its degree, is a literal state on the tested word `A A`. It is the adjoint of the literal effect of the
conjugate data (`twoMark_realized`, `gval_star`). -/
theorem ordTwoMark_state_lit {lt : Bool → Λ ⊕ κ} (hlt : ∀ s, nL (lt s) = q) (γ : Bool → Col → ℂ)
    (hγ : ∀ s c, γ s c * star (γ s c) = 1)
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 fun y _ => pairD (γ s) y)
    (hγA : ∀ c, γ false c = 1) (m : Col → ℂ)
    (hη : LitF nL base .empty (wT lt [false]) 0 1 fun y _ => single (fun _ : Col => (1 : ℂ)) y)
    (hμ : ∀ a b, LitF nL base (wT lt [a, b]) (wT lt [xor a b]) 2 1 (prodT (mP m a b)))
    (wv : ℕ → Col → ℂ) (hwv : ∀ n, LitF nL base (wT lt [parS n]) .empty 1 0 fun _ x => single (wv n) x)
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0]
    (Gr : PlanarHom.MultiGraph (Fin 2 ⊕ V) E0) (Dr : SymPlGH.OrderedBoundaryDrawing Gr)
    (W : Matrix Col Col ℂ) (hWc : W.map star ∈ edgeWs nL base lt true true) (nv : V → ℕ)
    (hpar : ∀ v, parS (nv v) = parS (portDeg Gr (.inr v)))
    (heven : ∀ i, portDeg Gr (.inl i) % 2 = 0) (hmark : ∀ i c, m c ^ (portDeg Gr (.inl i) / 2) = 1) :
    LitF nL base .empty (wT lt [false, false]) 0 2 fun y _ => twoMarkTab Gr W
      (fun v c => star (wv (nv v) c * m c ^ (portDeg Gr (.inr v) / 2))) y := by
  have hT := twoMark_realized hlt (fun s => s) (fun _ => rfl) γ hγ hcup
    (TreeAdm nL base lt xor false (mP m)) (treeAdm_spider hlt xor false (mP m) hη hμ) false rfl
    hγA Gr Dr (W.map star) (fun v c => wv (nv v) c * m c ^ (portDeg Gr (.inr v) / 2)) srtP
    (fun _ _ => rfl) (fun _ => hWc) (parity_hAdm m wv hη hwv Gr nv hpar heven hmark)
  refine (LitF.adjoint hT).congr fun y _ hy _ => ?_
  match y, hy with
  | [x₀, x₁], _ =>
    simp only [twoMarkTab]
    rw [gval_star]
    congr 1
    ext a b; simp

end Palette

end SymPlGH.Decision.Diagram
