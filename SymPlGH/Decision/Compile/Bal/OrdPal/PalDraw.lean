module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Frt
public import SymPlGH.Decision.Diagram.ParityAdm

@[expose] public section

attribute [local simp] Function.swap

/-!
# The drawn table of a graph from the palette

Section 43 (the edge ends of each inner vertex and its weight are joined by the
coordinate spider, and the ends at each mark into an `A` output without a weight) with Lemma 41.2 (the
mixed replica). From the primitive states of the palette as literal expressions (and the cups of the two
sorts), the conjugate of the drawn digit product of the class tables at the digit exponents `ordExp c t`
of every two-mark graph whose marks have degree `h ≡ 0 (mod l)` is a literal state on `A A`
(`drawn_conj_litF`): the generators are unbent from their primitive states (`gen_litFA`), the graph is
assembled by `ordTwoMark_state_lit`, the vertex weights are closed by the conjugate weight of index
`n ≡ −d (mod l)` (`spider_rep`), and the marks carry the factor one (`mark_rep`).

`portDeg_eq_degree`: the number of edge ports at a vertex is its degree.
-/

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile SymPlGH.Decision.Spaces
open PlanarHom SymPlGH
open scoped BigOperators Classical

/-- **The edge ports at a vertex are its edge ends.** -/
theorem portDeg_eq_degree {V E0 : Type} [Fintype E0] (G : MultiGraph (Fin 2 ⊕ V) E0) (u : Fin 2 ⊕ V) :
    portDeg G u = G.degree u := by
  unfold portDeg MultiGraph.degree
  have i1 : Function.Injective fun e : E0 => (((.inl e : E0 ⊕ Fin 2), true) : Port E0) := fun a b h => by
    simpa using h
  have i2 : Function.Injective fun e : E0 => (((.inl e : E0 ⊕ Fin 2), false) : Port E0) := fun a b h => by
    simpa using h
  have e : (Finset.univ.filter fun p : Port E0 => srtP p = true ∧ portAt G p = some u) =
      ((Finset.univ.filter fun e => G.src e = u).image fun e => (((.inl e : E0 ⊕ Fin 2), true) : Port E0)) ∪
      ((Finset.univ.filter fun e => G.dst e = u).image fun e => (((.inl e : E0 ⊕ Fin 2), false) : Port E0)) := by
    ext ⟨a, b⟩
    rw [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases a with e | i <;> cases b <;> simp [srtP, portAt]
  have hd : Disjoint ((Finset.univ.filter fun e => G.src e = u).image
      fun e => (((.inl e : E0 ⊕ Fin 2), true) : Port E0))
      ((Finset.univ.filter fun e => G.dst e = u).image fun e => (((.inl e : E0 ⊕ Fin 2), false) : Port E0)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    obtain ⟨e, -, rfl⟩ := h1
    obtain ⟨e', -, h⟩ := h2
    simp at h
  rw [e, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1,
    Finset.card_image_of_injective _ i2]
  congr

/-! ### Indices of the closing weights -/

/-- Adding the negative residue of `d` modulo `l` to `d` gives a multiple of `l`. -/
theorem nv_add_mod (l d : ℕ) (hl : 0 < l) : ((l - d % l) % l + d) % l = 0 := by
  have hr := Nat.mod_lt d hl
  by_cases h0 : d % l = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, zero_add, h0]
  · rw [Nat.mod_eq_of_lt (by omega : l - d % l < l), Nat.add_mod, Nat.mod_eq_of_lt (by omega : l - d % l < l),
      show l - d % l + d % l = l by omega, Nat.mod_self]

/-- The negative residue of `d` modulo `2 L` has the parity of `d`. -/
theorem nv_par (L d : ℕ) (hL : 0 < L) : ((2 * L - d % (2 * L)) % (2 * L)) % 2 = d % 2 := by
  have hl : 0 < 2 * L := by omega
  have h := nv_add_mod (2 * L) d hl
  have h2 : ((2 * L - d % (2 * L)) % (2 * L) + d) % 2 = 0 := by
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h
    rw [ht]; simp [Nat.mul_assoc, Nat.mul_mod_right]
  omega

/-- For even `l`, the negative residue of `d` modulo `l` has the parity of `d`. -/
theorem nv_par' (l d : ℕ) (hl : 0 < l) (he : l % 2 = 0) : ((l - d % l) % l) % 2 = d % 2 := by
  obtain ⟨L, rfl⟩ : ∃ L, l = 2 * L := ⟨l / 2, by omega⟩
  exact nv_par L d (by omega)

/-- The order of a code is even. -/
theorem ordL_mod_twoAt (c : SheetCode) : ordLAt pf c % 2 = 0 := (ordLAt_even_one_lt pf c).1

/-- A multiple of the order of a code is even. -/
theorem even_of_mod_ordLAt {c : SheetCode} {h : ℕ} (hh : h % ordLAt pf c = 0) : h % 2 = 0 := by
  obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hh
  rw [ht, ordL_eqAt pf c]; simp [Nat.mul_assoc, Nat.mul_mod_right]

/-! ### The drawn table -/

section Draw

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
  {lt : Bool → Λ ⊕ κ}

/-- **The conjugate drawn table is a literal state** (for Theorem 43.4): from the cups of the two sorts and the
primitive states of the palette at a lift, the conjugate of the drawn digit product of the class tables
at the digit exponents of a two-mark graph whose marks have degree `h ≡ 0 (mod l)` is a literal
expression on `A A`. -/
theorem drawn_conj_litFAt {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
    (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) [NeZero (nCls c)]
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT (ordRepAt pf c (envOf L)) s))
    (hσ : ∀ (g : Gen) (adj : Bool), LitF nL base .empty (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)) 0
      ((g.srcA adj).length + (g.tgtA adj).length) (sigmaA (ordRepAt pf c (envOf L)) g adj))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : OrderedBoundaryDrawing G) {h : ℕ} (hdeg : ∀ i, G.degree (.inl i) = h) (hh : h % ordLAt pf c = 0) :
    LitF nL base .empty (wT lt [false, false]) 0 2 fun z _ =>
      star (twoMarkTab G (Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
          ∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t)))
        (fun v col => ∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t)))
        z) := by
  set P := ordRepAt pf c (envOf L) with hP
  have hH : ∀ col, star (P.H col col) * P.H col col = 1 :=
    H_unit_rep Lf hr he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
  have gl := gen_litFA hlt P hH hcup hσ
  have hl : 0 < ordLAt pf c := by have := (ordLAt_even_one_lt pf c).2; omega
  have hγ : ∀ s col, cw P s col * star (cw P s col) = 1 := by
    intro s col; cases s
    · simp [cw]
    · simpa [cw, mul_comm] using hH col
  have hcup' : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 fun y _ => pairD (cw P s) y := fun s =>
    (hcup s).congr fun y _ hy _ => by
      match y, hy with
      | [a, b], _ => rfl
  have hη : LitF nL base .empty (wT lt [false]) 0 1 fun y _ => single (fun _ => (1 : ℂ)) y :=
    (gl .eta false).congr fun y x hy hx => by
      match y, hy, x, hx with
      | [a], _, [], _ => rfl
  have hμ : ∀ a b, LitF nL base (wT lt [a, b]) (wT lt [xor a b]) 2 1 (prodT (mP P.m a b)) := fun a b =>
    (gl (.mu a b) false).congr fun y x hy hx => by
      match y, hy, x, hx with
      | [e], _, [a', b'], _ => rfl
  have hwv : ∀ n, LitF nL base (wT lt [parS n]) .empty 1 0 fun _ x => single (fun col => star (P.w n col)) x :=
    fun n => (gl (.wt n) true).congr fun y x hy hx => by
      match y, hy, x, hx with
      | [], _, [e], _ => rfl
  have hWc : ((Matrix.of P.H).map star).map star ∈ edgeWs nL base lt true true := by
    have he' := (gl .edge false).congr (T' := fun y _ => pairM (Matrix.of P.H) y) fun y x hy hx => by
      match y, hy, x, hx with
      | [a, b], _, [], _ => rfl
    have e : ((Matrix.of P.H).map star).map star = Matrix.of P.H := by ext; simp
    rw [e]; exact he'
  set nv : V → ℕ := fun v => (ordLAt pf c - G.degree (.inr v) % ordLAt pf c) % ordLAt pf c
  have hpar : ∀ v, parS (nv v) = parS (portDeg G (.inr v)) := by
    intro v
    have h2 : nv v % 2 = G.degree (.inr v) % 2 := nv_par' _ _ hl (ordL_mod_twoAt pf c)
    simp only [parS, portDeg_eq_degree, h2]
  have heven : ∀ i, portDeg G (.inl i) % 2 = 0 := fun i => by
    rw [portDeg_eq_degree, hdeg]; exact even_of_mod_ordLAt pf hh
  have hmark : ∀ i col, P.m col ^ (portDeg G (.inl i) / 2) = 1 := fun i col => by
    rw [portDeg_eq_degree, hdeg]; exact mark_repAt pf Lf hL hr he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) hh col
  have hT := ordTwoMark_state_lit (base := base) hlt (cw P) hγ hcup' (fun _ => rfl) P.m hη hμ
    (fun n col => star (P.w n col)) hwv G Dr ((Matrix.of P.H).map star) hWc nv hpar heven hmark
  have hW : (Matrix.of P.H).map star = (Matrix.of fun a b : Fin (ordDegAt pf c) → Fin (nCls c) =>
      ∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (ordExpAt pf c t))).map star := rfl
  have hwt : (fun v col => star (star (P.w (nv v) col) * P.m col ^ (portDeg G (.inr v) / 2))) =
      fun v col =>
        star (∏ t : Fin (ordDegAt pf c), NumC.val (envOf L) (momN c (ordExpAt pf c t) (G.degree (.inr v)) (col t))) := by
    funext v col
    rw [portDeg_eq_degree]
    have hs := spider_repAt pf Lf hL hr hc he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) (n := nv v)
      (d' := G.degree (.inr v)) (nv_add_mod _ _ hl) col
    rw [mul_comm] at hs
    rw [hs]
  rw [hW, hwt] at hT
  refine hT.congr fun z _ hz _ => ?_
  match z, hz with
  | [x₀, x₁], _ =>
    simp only [twoMarkTab]
    rw [gval_star]

end Draw

end SymPlGH.Decision.Compile.Bal.OrdPal
