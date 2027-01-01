module

public import SymPlGH.Decision.Compile.Bal.OrdPal.PalDraw
public import SymPlGH.Paper.PowRowsAt.Lift
public import SymPlGH.Paper.PowRowsAt.Literal

@[expose] public section

attribute [local simp] Function.swap

/-!
# The drawn table of the synchronised power at a period `ℓ` is a literal state
-/

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.OrdPal.PowPal

open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly

open SymPlGH.Decision.Diagram SymPlGH.Decision.Compile SymPlGH.Decision.Spaces

open PlanarHom SymPlGH

open scoped BigOperators Classical

section Draw

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
  {lt : Bool → Λ ⊕ κ}

/-- **The conjugate drawn table is a literal state**: from the cups of the two sorts and the
primitive states of the palette at a lift, the conjugate of the drawn digit product of the class tables
at the digit exponents of a two-mark graph whose marks have degree `h ≡ 0 (mod ℓ)` is a literal
expression on `A A`. -/
theorem drawn_conj_litFL {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
    (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)
    (ℓ : ℕ) (hℓ1 : 1 < ℓ) (hℓ2 : ℓ % 2 = 0) (hℓB : SymPlGH.Decision.Compile.Bal.OrdPal.periodB c ℓ = true)
    [NeZero (nCls c)]
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (degL ℓ) → Fin (nCls c)))
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT (ordRepL c ℓ (envOf L)) s))
    (hσ : ∀ (g : Gen) (adj : Bool), LitF nL base .empty (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)) 0
      ((g.srcA adj).length + (g.tgtA adj).length) (sigmaA (ordRepL c ℓ (envOf L)) g adj))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : OrderedBoundaryDrawing G) {h : ℕ} (hdeg : ∀ i, G.degree (.inl i) = h) (hh : h % ℓ = 0) :
    LitF nL base .empty (wT lt [false, false]) 0 2 fun z _ =>
      star (twoMarkTab G (Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
          ∏ t : Fin (degL ℓ), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (expL ℓ t)))
        (fun v col => ∏ t : Fin (degL ℓ), NumC.val (envOf L) (momN c (expL ℓ t) (G.degree (.inr v)) (col t)))
        z) := by
  set P := ordRepL c ℓ (envOf L) with hP
  have hH : ∀ col, star (P.H col col) * P.H col col = 1 :=
    H_unit_rep Lf hr he hcl hph (fun t : Fin (degL ℓ) => expL ℓ t)
  have gl := gen_litFA hlt P hH hcup hσ
  have hl : 0 < ℓ := by omega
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
  set nv : V → ℕ := fun v => (ℓ - G.degree (.inr v) % ℓ) % ℓ
  have hpar : ∀ v, parS (nv v) = parS (portDeg G (.inr v)) := by
    intro v
    have h2 : nv v % 2 = G.degree (.inr v) % 2 := nv_par' _ _ hl hℓ2
    simp only [parS, portDeg_eq_degree, h2]
  have heven : ∀ i, portDeg G (.inl i) % 2 = 0 := fun i => by
    rw [portDeg_eq_degree, hdeg]; obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero hh; rw [ht, Nat.mul_mod, hℓ2, zero_mul, Nat.zero_mod]
  have hmark : ∀ i col, P.m col ^ (portDeg G (.inl i) / 2) = 1 := fun i col => by
    rw [portDeg_eq_degree, hdeg]; exact mark_rep_ℓ Lf hL hr he hcl hph ℓ hℓ1 hℓ2 hℓB (fun t : Fin (degL ℓ) => expL ℓ t) hh col
  have hT := ordTwoMark_state_lit (base := base) hlt (cw P) hγ hcup' (fun _ => rfl) P.m hη hμ
    (fun n col => star (P.w n col)) hwv G Dr ((Matrix.of P.H).map star) hWc nv hpar heven hmark
  have hW : (Matrix.of P.H).map star = (Matrix.of fun a b : Fin (degL ℓ) → Fin (nCls c) =>
      ∏ t : Fin (degL ℓ), NumC.val (envOf L) (NumC.npow (hN c (a t) (b t)) (expL ℓ t))).map star := rfl
  have hwt : (fun v col => star (star (P.w (nv v) col) * P.m col ^ (portDeg G (.inr v) / 2))) =
      fun v col =>
        star (∏ t : Fin (degL ℓ), NumC.val (envOf L) (momN c (expL ℓ t) (G.degree (.inr v)) (col t))) := by
    funext v col
    rw [portDeg_eq_degree]
    have hs := spider_rep_ℓ Lf hL hr hc he hcl hph ℓ hℓ1 hℓ2 hℓB (fun t : Fin (degL ℓ) => expL ℓ t) (n := nv v)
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

end SymPlGH.Decision.Compile.Bal.OrdPal.PowPal
