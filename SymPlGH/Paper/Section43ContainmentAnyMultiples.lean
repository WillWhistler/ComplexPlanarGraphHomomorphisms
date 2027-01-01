module

public import SymPlGH.Paper.OddMomentContainmentPrinted

/-!
# Theorem 43.4 at two terminals whose degrees are any multiples of the period

Theorem 43.4 says: the certified space contains the power `pw(f)` of the value `f` of every connected gadget with
two terminals whose degrees are positive multiples of the period `ℓ`; the two multiples may differ. Every step of
the proof reads the degree of each terminal separately (only its class modulo `ℓ` enters), and the statements here
take, for each terminal, a degree divisible by `ℓ`.

* `SymPlGH.FiniteType.ordinaryMultipleTables`: the tables of connected gadgets with two distinct ordered cofacial
  terminals, each of degree a multiple of `ℓ`.
* `drawn_conj_litFAny`, `drawn_mem_rowSpanAny`, `ordRowContainmentAny`, `exact_table_classesAny`: the drawn table, the
  row containment and the exact table on classes at such terminals.
* `ordOdd_certified_contains_powersAny`, `ordOdd_printed_contains_powersAny`: the second assertion.
* `theorem_43_4_anyMultiples`: **Theorem 43.4**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped Classical Matrix

/-- Ordinary two-mark tables of connected graphs with two distinct ordered cofacial marks, each of degree a
multiple of `ℓ` (the two multiples may differ). -/
def ordinaryMultipleTables {C K : Type} [Fintype C] [Field K] (M : Matrix C C K) (ℓ : ℕ) : Set (Matrix C C K) :=
  {t | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ GraphConnected G ∧ (∀ i, ℓ ∣ G.degree (.inl i)) ∧
      t = Matrix.of fun x y => boundaryGraphValue G (fun _ => M) (fun _ => 1) ![x, y]}

/-- Every table at two marks of one degree `k ℓ` is a table at marks of degrees multiples of `ℓ`. -/
theorem ordinaryExactTables_subset_multiple {C K : Type} [Fintype C] [Field K] (M : Matrix C C K) (k ℓ : ℕ) :
    ordinaryExactTables M (k * ℓ) ⊆ ordinaryMultipleTables M ℓ := by
  rintro t ⟨V, E, hV, hE, G, hD, hc, hdeg, rfl⟩
  exact ⟨V, E, hV, hE, G, hD, hc, fun i => by rw [hdeg i]; exact Dvd.intro_left k rfl, rfl⟩

end SymPlGH.FiniteType

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open PlanarHom SymPlGH
open scoped BigOperators Classical

local notation "wsD" => SymPlGH.Decision.Diagram.wsize

section Draw

variable {Λ κ : Type} {nL : Λ ⊕ κ → ℕ} {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop}
  {lt : Bool → Λ ⊕ κ}

/-- **The conjugate drawn table is a literal state** (for Theorem 43.4), at two marks whose degrees are each
divisible by `l`. -/
theorem drawn_conj_litFAny {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
    (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) [NeZero (nCls c)]
    (hlt : ∀ s, nL (lt s) = Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)))
    (hcup : ∀ s, LitF nL base .empty (wT lt [s, s]) 0 2 (cupT (ordRepAt pf c (envOf L)) s))
    (hσ : ∀ (g : Gen) (adj : Bool), LitF nL base .empty (wT lt ((g.srcA adj).reverse ++ g.tgtA adj)) 0
      ((g.srcA adj).length + (g.tgtA adj).length) (sigmaA (ordRepAt pf c (envOf L)) g adj))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : OrderedBoundaryDrawing G) (hdeg : ∀ i, G.degree (.inl i) % ordLAt pf c = 0) :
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
    rw [portDeg_eq_degree]; exact even_of_mod_ordLAt pf (hdeg i)
  have hmark : ∀ i col, P.m col ^ (portDeg G (.inl i) / 2) = 1 := fun i col => by
    rw [portDeg_eq_degree]; exact mark_repAt pf Lf hL hr he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) (hdeg i) col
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

/-- **The drawn table lies in the row span** (for Theorem 43.4), at two marks whose degrees are each divisible by
`l`. -/
theorem drawn_mem_rowSpanAny {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode}
    {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
    (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase) [NeZero (nCls c)]
    {J Jp : FM} {v : ℝ} (hv : v ≠ 0) (hJ : Boxed (qRAt pf c * qRAt pf c) (qRAt pf c) J) (hJpb : Boxed (qRAt pf c) (qRAt pf c * qRAt pf c) Jp)
    (hJp : Jp = (v : ℂ) • fadj (qRAt pf c * qRAt pf c) (qRAt pf c) J)
    (hpj : fmul (qRAt pf c) (qRAt pf c * qRAt pf c) (qRAt pf c) Jp J = fid (qRAt pf c))
    (basePh : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop)
    (hbox : ∀ X Y t, basePh X Y t → Boxed (wsD (sz1 (qRAt pf c)) Y) (wsD (sz1 (qRAt pf c)) X) t)
    (hcupA : LitGen (sz1 (qRAt pf c)) basePh .empty (carW (wT sortL [false, false]))
      (carEnc (qRAt pf c) J Jp .empty (wT sortL [false, false])
        (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) false))))
    (hP : LitGen (sz1 (qRAt pf c)) basePh (carW (.letter (.inl true))) (carW (.letter (.inl true)))
      (fmul (qRAt pf c * qRAt pf c) (qRAt pf c) (qRAt pf c * qRAt pf c) J Jp))
    {ι : Type} (T : ι → Word (Unit ⊕ Empty))
    (u : ∀ a, 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (T a))
    (Du : LetterDuals (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))))
    (hcap : ∀ y, LPh (sz1 (qRAt pf c)) basePh (U := .tensor (.letter (Du.dual y)) (.letter y)) (V := .empty) (Du.cap y))
    (hempty : 𝟙 (𝟙_ _) ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u .empty)
    (hleaf : ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primEnc (ordRepAt pf c (envOf L)) J Jp) X,
      σ ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u X)
    (hcapX : (ofFMOn (capXVal (Col := ordColAt pf c) (carEnc (qRAt pf c) J Jp .empty (wT sortL [true, true])
        (flat (C := ordColAt pf c) 2 0 (cupT (ordRepAt pf c (envOf L)) true)))) :
        𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) carXX) ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u carXX)
    (hjoin : ∀ b c', (λ_ (𝟙_ _)).inv ≫ (u b ⊗ₘ u c') ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (T b) (T c')))
    (hbend : ∀ y a, Du.cup y ≫ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) y ◁
      ((λ_ ((letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y))).inv ≫
        u a ▷ (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (Du.dual y)) ∈
      RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (.tensor (.letter y) (.tensor (T a) (.letter (Du.dual y)))))
    {V E0 : Type} [Fintype V] [Fintype E0] [DecidableEq E0] (G : MultiGraph (Fin 2 ⊕ V) E0)
    (Dr : OrderedBoundaryDrawing G) (hdeg : ∀ i, G.degree (.inl i) % ordLAt pf c = 0) :
    ∃ F : 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))) ⟶
        real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) (carW (wT sortL [false, false])),
      toFM F = drawnTabAt pf c (envOf L) G ∧
        F ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u (carW (wT sortL [false, false])) := by
  set P := ordRepAt pf c (envOf L) with hP'
  have hH : ∀ col, star (P.H col col) * P.H col col = 1 :=
    H_unit_rep Lf hr he hcl hph (fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)
  -- the drawn table is a generated state of the sweep of the two sorts
  have hprim : ∀ (g : Gen) (adj : Bool), flat ((g.srcA adj).length + (g.tgtA adj).length) 0 (sigmaA P g adj) ∈
      palPrims P (wT sortL ((g.srcA adj).reverse ++ g.tgtA adj)) := fun g adj => ⟨g, adj, rfl, rfl⟩
  have h0 : SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) (.empty : Word (Bool ⊕ Empty)) = qRAt pf c ^ 0 := by
    simp [SymPlGH.Decision.Diagram.wsize]
  have hcupPh : ∀ s, LitF (sz2 (qRAt pf c)) (cupBase P) .empty (wT sortL [s, s]) 0 2 (cupT P s) := fun s =>
    ⟨h0, wsize_wT (fun _ => rfl) [s, s], LitGen.base ⟨s, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  have hcup' : ∀ s, LitF (sz2 (qRAt pf c)) (BaseP (cupBase P) (palPrims P)) .empty (wT sortL [s, s]) 0 2 (cupT P s) :=
    fun s => ⟨h0, wsize_wT (fun _ => rfl) [s, s], LitGen.base (Or.inl ⟨s, Or.inl ⟨rfl, rfl, rfl⟩⟩)⟩
  have hσ' : ∀ (g : Gen) (adj : Bool), LitF (sz2 (qRAt pf c)) (BaseP (cupBase P) (palPrims P)) .empty
      (wT sortL ((g.srcA adj).reverse ++ g.tgtA adj)) 0 ((g.srcA adj).length + (g.tgtA adj).length)
      (sigmaA P g adj) := fun g adj =>
    litF_cast ⟨h0, wsize_wT (fun _ => rfl) _, LitGen.base (Or.inr ⟨rfl, by simpa using hprim g adj⟩)⟩ rfl (by simp)
  have hdraw := drawn_conj_litFAny pf Lf hL hr hc he hcl hph (lt := sortL) (fun _ => rfl) hcup' hσ' G Dr hdeg
  have hboxP : ∀ W, ∀ p ∈ palPrims P W, Boxed (SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) W) 1 p := by
    rintro W p ⟨g, adj, rfl, rfl⟩
    rw [wsize_wT (fun _ => rfl), show (1 : ℕ) = qRAt pf c ^ 0 from (pow_zero _).symm]
    simpa using boxed_flat (C := ordColAt pf c) _ 0 (sigmaA P g adj)
  have hadj : ∀ W, ∀ p ∈ palPrims P W, GenL (sz2 (qRAt pf c)) (LPh (sz2 (qRAt pf c)) (cupBase P))
      (primsOn (sz2 (qRAt pf c)) (palPrims P)) W .empty (fadj (SymPlGH.Decision.Diagram.wsize (sz2 (qRAt pf c)) W) 1 p) := by
    rintro W p ⟨g, adj, rfl, rfl⟩
    exact palette_hadj (fun _ => rfl) P hH (cupBase P) hcupPh (palPrims P) hprim g adj
  obtain ⟨⟨F₂, hF₂, hF₂v⟩, -⟩ := genL_of_litGen (cupBase P) (palPrims P) (cupBase_sym P) (cupBase_boxed P)
    hboxP hadj hdraw.2.2
  -- its encoding is a generated state of the sweep of the carrier
  have hcapE : ∀ s, carEnc (qRAt pf c) J Jp (wT sortL [s, s]) .empty
      (fadj (qRAt pf c ^ 2) 1 (flat (C := ordColAt pf c) 2 0 (cupT P s))) =
        ((v : ℂ) ^ nX .empty * ((v : ℂ))⁻¹ ^ nX (wT sortL [s, s]))⁻¹ •
          fadj (wsD (sz1 (qRAt pf c)) (carW (wT sortL [s, s]))) (wsD (sz1 (qRAt pf c)) (carW .empty))
            (carEnc (qRAt pf c) J Jp .empty (wT sortL [s, s]) (flat (C := ordColAt pf c) 2 0 (cupT P s))) := by
    intro s
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
    have e := carEnc_adj hJ hv hJp .empty (wT sortL [s, s]) (flat (C := ordColAt pf c) 2 0 (cupT P s))
    rw [wsize_wT (fun _ => rfl)] at e
    have hc0 : ((v : ℂ) ^ nX .empty * ((v : ℂ))⁻¹ ^ nX (wT sortL [s, s])) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hv') (pow_ne_zero _ (inv_ne_zero hv'))
    rw [e, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rfl
  -- the encodings of the cups and caps of the two sorts are generated maps of the sweep of the carrier
  have hbase : ∀ X Y t, cupBase P X Y t → GenL (sz1 (qRAt pf c)) (LPh (sz1 (qRAt pf c)) basePh)
      (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (carW X) (carW Y) (carEnc (qRAt pf c) J Jp X Y t) := by
    rintro X Y t ⟨s, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · cases s
      · exact genL_of_ph basePh _ hbox hcupA
      · refine genL_prim_mem (boxed_carEnc .empty _ _) (Or.inl ⟨wT sortL [true, true], rfl, _, ?_, rfl⟩)
        exact ⟨.id true, false, rfl, by rw [sigmaA_id]; rfl⟩
    · rw [hcapE s]
      cases s
      · exact genL_of_ph basePh _ hbox (LitGen.smul _ (LitGen.adjoint hcupA))
      · exact GenL.smul _ (genL_capX P hbox hcupA)
  have hPh : ∀ {U V : Word (Bool ⊕ Empty)} (f : real (letterOn (Bool ⊕ Empty) (sz2 (qRAt pf c))) U ⟶
      real (letterOn (Bool ⊕ Empty) (sz2 (qRAt pf c))) V), LPh (sz2 (qRAt pf c)) (cupBase P) f →
      GenL (sz1 (qRAt pf c)) (LPh (sz1 (qRAt pf c)) basePh) (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (carW U) (carW V)
        (carEnc (qRAt pf c) J Jp U V (toFM f)) := fun f hf =>
    (genL_carEnc hJ hJpb hv hJp hpj hbox (cupBase_boxed P) (cupBase_sym P) hbase hP hf).1
  have hpr : ∀ W t, t ∈ palPrims P W → carEnc (qRAt pf c) J Jp .empty W t ∈ primX P J Jp (carW W) :=
    fun W t ht => Or.inl ⟨W, rfl, t, ht, rfl⟩
  obtain ⟨F, hF, hFv⟩ := genS_carEnc hJpb hpj hPh hpr hF₂
  have hb₂ : Boxed (qRAt pf c ^ 2) 1 (toFM F₂) := by
    have := boxed_toFM F₂
    rwa [osize_real, osize_unit, wsize_wT (fun _ => rfl)] at this
  refine ⟨F, ?_, ?_⟩
  · exact hFv.trans ((carEnc_AA hb₂).trans hF₂v)
  · have hleaf' : ∀ X, ∀ σ ∈ primsOn (sz1 (qRAt pf c)) (primX P J Jp) X,
        σ ∈ RowSpan (LPh (sz1 (qRAt pf c)) basePh) T u X := by
      intro X σ hσ
      rcases (hσ : toFM σ ∈ primX P J Jp X) with h | ⟨rfl, h⟩
      · exact hleaf X σ h
      · have hb : Boxed (osize (real (letterOn (Unit ⊕ Empty) (sz1 (qRAt pf c))) carXX))
            (osize (𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 (qRAt pf c)))))) (toFM σ) := boxed_toFM σ
        rw [h] at hb
        rw [toFM_injective (h.trans (toFM_ofFMOn_of_boxed hb).symm)]
        exact hcapX
    have hs := genS_state_mem (prims := primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (wordClosed_LPh basePh) hF
    exact map_span_mem LinearMap.id (fun x hx => rows_containment (LPh (sz1 (qRAt pf c)) basePh) Du
      (primsOn (sz1 (qRAt pf c)) (primX P J Jp)) (wordClosed_LPh basePh) hcap hempty hleaf' hjoin hbend hx) hs

/-- **The row containment of a passing certificate** (Theorem 43.4 and Lemma 43.2), at two marks whose degrees are
each divisible by `l`. -/
theorem ordRowContainmentAny (more : SheetCode → Shape → RowsLayout → Ids)
    (hmore : Computable fun x : SheetCode × Shape × RowsLayout => more x.1 x.2.1 x.2.2)
    (hCR : OrdCertRowsAt pf more hmore) : 
    ∀ (q : ℕ) (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape) (L : List ℝ)
      (A : ℕ → FM) (M : Model s A) (Dt : M.WData),
      Denotes c (.ordinary P) → (EdgeProblem.ordinary P).IsSheet → Described c (.ordinary P) L →
      rowsValid (ordDataAt pf more hmore) c s = true → s.Lits L A → s.Extra A → s.ActionChecks A →
      s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt → ∀ [NeZero (nCls c)],
      ∀ (V E : Type) [Fintype V] [Fintype E] (G : MultiGraph (Fin 2 ⊕ V) E),
        Nonempty (OrderedBoundaryDrawing G) → (∀ i, G.degree (.inl i) % ordLAt pf c = 0) →
        drawnTabAt pf c (envOf L) G ∈ Submodule.span ℂ (testSpan M (rowsTests (ordDataAt pf more hmore) c s)) := by
  intro q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck _ V E _ _ G hG hdeg
  classical
  obtain ⟨Dr⟩ := hG
  have hCR' := hCR q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck
  obtain ⟨J, Jp, w, hw, hJ, hJpb, hJp, hpj, basePh, hbox, hcupA, hP, ι, T, u, Du, hcap, hempty, hleaf, hcapX,
    hjoin, hbend, hdec⟩ := hCR'
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  have hvd : ordRepAt pf c (envOf L) = ordRepAt pf c (envOf L') := by
    show (repData fun t : Fin (ordDegAt pf c) => valData c (envOf L) (ordExpAt pf c t)) = _
    rw [valData_agree hr hag (hr ▸ hq)]
  rw [hvd] at hcupA hleaf hcapX
  have hF := drawn_mem_rowSpanAny pf Lf.toPeriodicLift hL' hr hc he Lf.class_eq.symm Lf.phase_eq.symm
    hw hJ hJpb hJp hpj basePh hbox hcupA hP T u Du hcap hempty hleaf hcapX hjoin hbend G Dr hdeg
  obtain ⟨F, hFv, hFmem⟩ := hF
  rw [drawnTab_agreeAt pf hr hag (hr ▸ hq) G, ← hFv]
  have hmem := map_span_mem (toFML _ _) (Q := Submodule.span ℂ (testSpan M (rowsTests (ordDataAt pf more hmore) c s)))
    (fun x hx => by obtain ⟨a, B, hB, rfl⟩ := hx; exact hdec a B hB) hFmem
  exact hmem

section Lift

variable {q : ℕ} {D : Fin q → Fin q → ℂ} (Lf : PeriodicLift D) {c : SheetCode} {L : List ℝ}
  (hL : List.Forall₂ Describes c.vars L) (hr : c.rows = q) (hc : c.cols = q)
  (he : ∀ x y : Fin q, NumC.Good (envOf L) (c.entry x y) ∧ D x y = NumC.val (envOf L) (c.entry x y))
  (hcl : Lf.colClass = Lf.rowClass) (hph : Lf.colPhase = Lf.rowPhase)

include Lf hL hr hc he hcl hph in
/-- **An exact two-mark table on classes** (for Theorem 43.4), at marks whose degrees are each divisible by `l`. -/
theorem exact_table_classesAny {K : Type} [Field K] (ι : K →+* ℂ) (M : Matrix (Fin q) (Fin q) K)
    (hM : ∀ x y, D x y = ι (M x y)) {t : Matrix (Fin q) (Fin q) K}
    (ht : t ∈ SymPlGH.FiniteType.ordinaryMultipleTables M (ordLAt pf c)) :
    ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin 2 ⊕ V) E),
      Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) % ordLAt pf c = 0) ∧
      ∀ x y : Fin q, ι (t x y) = NumC.val (envOf L) (c0N c) ^ Fintype.card E *
        Negative.gval G (Matrix.of fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
          (fun v C => NumC.val (envOf L) (momN c 1 (G.degree (.inr v)) C))
          ![clsOf Lf hr hc hL he x, clsOf Lf hr hc hL he y] := by
  obtain ⟨V, E, hV, hE, G, hD, -, hdeg, rfl⟩ := ht
  refine ⟨V, E, hV, hE, G, hD, fun i => Nat.mod_eq_zero_of_dvd (hdeg i), fun x y => ?_⟩
  have hfac : ∀ a b, ι (M a b) = NumC.val (envOf L) (c0N c) * NumC.val (envOf L) (alphaN c a) *
      NumC.val (envOf L) (alphaN c b) *
      (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C'))
        (clsOf Lf hr hc hL he a) (clsOf Lf hr hc hL he b) := fun a b => by
    rw [← hM]; exact entry_factor Lf hL hr hc he hcl hph a b
  rw [Matrix.of_apply, twoMark_factor ι M (NumC.val (envOf L) (c0N c))
    (fun z : Fin q => NumC.val (envOf L) (alphaN c z)) (clsOf Lf hr hc hL he)
    (fun C C' : Fin (nCls c) => NumC.val (envOf L) (hN c C C')) hfac G x y]
  have hpow : ∀ (z : Fin q) (i : Fin 2), NumC.val (envOf L) (alphaN c z) ^ G.degree (.inl i) = 1 := by
    intro z i
    obtain ⟨u, hu⟩ := hdeg i
    rw [hu, pow_mul, alpha_pow_ordLAt pf Lf hL hr hc he hcl hph z, one_pow]
  rw [hpow x 0, hpow y 1, one_mul, mul_one]
  congr 1
  unfold Negative.gval
  refine Finset.sum_congr rfl fun g _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  have h1 := fiber_momN Lf hL hr hc he 1 (G.degree (.inr v)) (g v)
  simp only [pow_one] at h1
  exact h1

end Lift

/-- **Theorem 43.4, second assertion**, for every connected gadget with two distinct terminals whose degrees are
multiples of the period `ℓ = ordL c`, the two multiples arbitrary. -/
theorem ordOdd_certified_contains_powersAny {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode)
    (s : Shape) (L : List ℝ) (A : ℕ → FM) (M : Model s A) (Dt : M.WData)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : rowsValid (ordData ordMore ordMore_computable) c s = true) (hLits : s.Lits L A) (hExtra : s.Extra A)
    (hAct : s.ActionChecks A) (hSym : s.SymChecks A) (hDt : Dt.Matches) (hck : M.ListedChecksAt Dt)
    [NeZero (nCls c)] :
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ t : Matrix (Fin q) (Fin q) P.field.K,
        t ∈ SymPlGH.FiniteType.ordinaryMultipleTables (Matrix.of P.interaction.table) (ordL c) →
        ∃ (f : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordL c)) (c' : ℂ), c' ≠ 0 ∧
          (∀ x y, P.field.complexEmbedding (t x y) = c' * (f (x, y) : ℂ)) ∧
          ∃ F ∈ Submodule.span ℂ (testSpan M (rowsTests (ordData ordMore ordMore_computable) c s)),
            ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordL c) + 1) → Fin q × Fin q,
              F (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                  (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                star (SymPlGH.Decision.Replica.mixedReplica (ordL c)
                  (SymPlGH.Decision.Arithmetic.mixedExp (ordL c)) f w) := by
  have Lf := Classical.choice hS
  obtain ⟨-, hr, hc, L', hL', he'⟩ := id hd
  change c.rows = q at hr
  change c.cols = q at hc
  have he : ∀ x y : Fin q, NumC.Good (envOf L') (c.entry x y) ∧
      P.field.complexEmbedding (P.interaction.table x y) = NumC.val (envOf L') (c.entry x y) :=
    fun x y => he' x y
  have hq : 0 < q := by
    obtain ⟨x, -⟩ := SymPlGH.Decision.Branch.exists_row Lf.toPeriodicLift ⟨0, Lf.order_pos⟩
    exact lt_of_le_of_lt (Nat.zero_le _) x.isLt
  have hag : ∀ x z : Fin q, NumC.Good (envOf L) (c.entry x z) ∧ NumC.Good (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) = NumC.val (envOf L') (c.entry x z) ∧
      NumC.val (envOf L) (c.entry x z) ≠ 0 := by
    intro x z
    have h1 := hD.2 x z
    have h2 := he x z
    refine ⟨h1.1, h2.1, h1.2.symm.trans h2.2, ?_⟩
    rw [← h1.2]
    exact D_ne Lf.toPeriodicLift x z
  have hRC := ordRowContainmentAny codePeriod ordMore ordMore_computable ordCertRows_more
  have hl : 0 < ordL c := lt_trans Nat.zero_lt_one (ordL_one_lt c)
  have hl1 : 1 < ordL c := ordL_one_lt c
  have hcop : ∀ i, (SymPlGH.Decision.Arithmetic.mixedExp (ordL c) i).Coprime (ordL c) :=
    SymPlGH.Decision.Arithmetic.mixedExp_coprime hl1
  have hcl : Lf.colClass = Lf.rowClass := Lf.class_eq.symm
  have hph : Lf.colPhase = Lf.rowPhase := Lf.phase_eq.symm
  refine ⟨clsOf Lf.toPeriodicLift hr hc hL' he, fun _ => rfl, fun t ht => ?_⟩
  obtain ⟨V, E, hV, hE, G, hDr, hdeg, htab⟩ := exact_table_classesAny codePeriod Lf.toPeriodicLift hL' hr hc he hcl hph
    P.field.complexEmbedding (Matrix.of P.interaction.table) (fun _ _ => rfl) ht
  obtain ⟨g, hg1, hgt⟩ := classTable_field Lf.toPeriodicLift hL' hr hc he hcl hph G
  refine ⟨fun p => g ![clsOf Lf.toPeriodicLift hr hc hL' he p.1, clsOf Lf.toPeriodicLift hr hc hL' he p.2],
    NumC.val (envOf L') (c0N c) ^ Fintype.card E, ?_, fun x y => ?_, drawnTab c (envOf L') G, ?_, fun w => ?_⟩
  · have h0 : 0 < nCls c := Nat.pos_of_ne_zero (NeZero.ne _)
    refine pow_ne_zero _ ?_
    rw [show c0N c = c.entry (repF hr h0) (repF hr h0) from rfl, entry_val he]
    exact D_ne Lf.toPeriodicLift _ _
  · rw [htab x y, hg1]
  · rw [← drawnTab_agree hr hag (hr ▸ hq) G]
    exact hRC q P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck V E G hDr hdeg
  · refine (flat_apply_idx (C := Fin (ordDeg c) → Fin (nCls c)) (m := 2) (n := 0) _
      [fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).1), fun i => (clsOf Lf.toPeriodicLift hr hc hL' he (w i).2)]
      [] rfl rfl).trans ?_
    simp only [twoMarkTab]
    rw [gval_repBy G (fun t C C' => NumC.val (envOf L') (NumC.npow (hN c C C') (ordExp c t)))
      (fun t v C => NumC.val (envOf L') (momN c (ordExp c t) (G.degree (.inr v)) C)),
      SymPlGH.Decision.Replica.mixedReplica_apply, star_prod, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hgt _ (hcop i)]
    rfl

/-- **Theorem 43.4, second assertion, at the value of the gadget of the matrix**, for every connected gadget with two
distinct terminals whose degrees are multiples of the period `ℓ = ordL c`, the two multiples arbitrary. -/
theorem ordOdd_printed_contains_powersAny {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode)
    (s : Shape) (L : List ℝ) (A : ℕ → FM) (M : Model s A) (Dt : M.WData)
    (hd : Denotes c (.ordinary P)) (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : rowsValid (ordData ordMore ordMore_computable) c s = true) (hLits : s.Lits L A) (hExtra : s.Extra A)
    (hAct : s.ActionChecks A) (hSym : s.SymChecks A) (hDt : Dt.Matches) (hck : M.ListedChecksAt Dt)
    [NeZero (nCls c)] :
    ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
      ∀ t : Matrix (Fin q) (Fin q) P.field.K,
        t ∈ SymPlGH.FiniteType.ordinaryMultipleTables (Matrix.of P.interaction.table) (ordL c) →
        ∀ ft : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordL c),
        (∀ x y, P.field.complexEmbedding (t x y) = (ft (x, y) : ℂ)) →
          ∃ G ∈ PowPal.printedSpace M (rowsTests (ordData ordMore ordMore_computable) c s),
            ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordL c) + 1) → Fin q × Fin q,
              G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                  (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                SymPlGH.Decision.Replica.mixedReplica (ordL c) (SymPlGH.Decision.Arithmetic.mixedExp (ordL c)) ft w := by
  obtain ⟨π, hπ, hall⟩ :=
    ordOdd_certified_contains_powersAny P c s L A M Dt hd hS hD hv hLits hExtra hAct hSym hDt hck
  refine ⟨π, hπ, fun t ht ft hft => ?_⟩
  obtain ⟨f, c', hc', htf, F, hF, hread⟩ := hall t ht
  have hG := PowPal.star_mem_printedSpace M _ hF
  have hcoe : ∀ z, (ft z : ℂ) = c' * (f z : ℂ) := fun z => by rw [← hft z.1 z.2, htf]
  by_cases h0 : ∀ z, f z = 0
  · have hz : ∀ z, ft z = 0 := fun z => Subtype.ext (by rw [hcoe, h0]; simp)
    refine ⟨0, Submodule.zero_mem _, fun w => ?_⟩
    rw [SymPlGH.Decision.Replica.mixedReplica_apply,
      Finset.prod_eq_zero (i := 0) (Finset.mem_univ _) (by rw [hz, map_zero]; rfl)]
    rfl
  · push Not at h0
    obtain ⟨z0, hz0⟩ := h0
    set u := ft z0 / f z0
    have hu : ∀ z, ft z = u * f z := fun z => Subtype.ext (by
      have hne : (f z0 : ℂ) ≠ 0 := fun h => hz0 (Subtype.ext (by simpa using h))
      have hu' : ((u : _) : ℂ) = c' := by
        simp only [u, IntermediateField.coe_div, hcoe z0]; field_simp
      rw [IntermediateField.coe_mul, hu', hcoe])
    set κ : ℂ := ∏ i, ((SymPlGH.Decision.Arithmetic.cycTwist (ordL c)
      (SymPlGH.Decision.Arithmetic.mixedExp (ordL c) i) u : _) : ℂ)
    refine ⟨κ • fun i j => star (F i j), Submodule.smul_mem _ _ hG, fun w => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hread, star_star, SymPlGH.Decision.Replica.mixedReplica_apply,
      SymPlGH.Decision.Replica.mixedReplica_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hu, map_mul, IntermediateField.coe_mul]

end SymPlGH.Decision.Compile.Bal.OrdPal

namespace SymPlGH.Paper.OddMomentCert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram
open SymPlGH.Decision.Compile.Bal.RowsTok SymPlGH.Decision.Compile.Bal.RowsEnc
open SymPlGH.Decision.Compile.Bal.RowsRd
open SymPlGH.Decision.Run SymPlGH.Decision.Branch SymPlGH.Decision.RealTest SymPlGH.Assembly
open SymPlGH.Decision.Compile.Bal.OrdPal

/-- **Theorem 43.4 (containment, nonzero moment at an odd degree).** At a code `c` of the branch of a nonzero moment
at an odd degree denoting an ordinary sheet (a nonbipartite twinned Hadamard matrix whose Hadamard factor has order at
least two, with a nonzero moment at an odd degree), let a valid shape `s` of a certificate of this case, completed,
have a true sentence at the described numbers `L`. Then the matrix has finite type; and for every choice of matrices
`A`, with the model `M` and the data `Dt` read from them, that make the sentence true, the certified space
`certifiedSpace43 M Dt` (43.certified), read at the colours through their twin classes, contains the power `pw(f)` of
the value `f` of every connected gadget with two distinct terminals whose degrees are multiples of the period
`ℓ = ordL c` of Section 43.1 (each its own multiple), its values lying in `ℚ(ζ_ℓ)`. -/
theorem theorem_43_4_anyMultiples {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) (c : SheetCode) (s : Shape)
    (L : List ℝ) (hb : branchOf c = .ordinaryOdd) (hd : Denotes c (.ordinary P))
    (hS : (EdgeProblem.ordinary P).IsSheet) (hD : Described c (.ordinary P) L)
    (hv : (rowsSpec (ordData ordMore ordMore_computable)).valid c s = true)
    (hcomp : (s.compileV ((rowsSpec (ordData ordMore ordMore_computable)).tests c s)).Holds (envOf L)) :
    (EdgeProblem.ordinary P).FRT ∧ 0 < nCls c ∧
      ∀ (A : ℕ → FM) (M : Model s A) (Dt : M.WData), s.Lits L A → s.Extra A → s.ActionChecks A →
        s.SymChecks A → Dt.Matches → M.ListedChecksAt Dt →
        ∀ [NeZero (nCls c)], ∃ π : Fin q → Fin (nCls c), (∀ x, (π x : ℕ) = clsN c x) ∧
          ∀ t : Matrix (Fin q) (Fin q) P.field.K,
            t ∈ SymPlGH.FiniteType.ordinaryMultipleTables (Matrix.of P.interaction.table) (ordL c) →
            ∀ ft : Fin q × Fin q → SymPlGH.Decision.Arithmetic.cycField (ordL c),
            (∀ x y, P.field.complexEmbedding (t x y) = (ft (x, y) : ℂ)) →
              ∃ G ∈ certifiedSpace43 M Dt,
                ∀ w : Fin (SymPlGH.Decision.Arithmetic.mixedPrefix (ordL c) + 1) → Fin q × Fin q,
                  G (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).1
                      (posRep _ (nCls c) fun i => (π (w i).1, π (w i).2)).2 =
                    SymPlGH.Decision.Replica.mixedReplica (ordL c)
                      (SymPlGH.Decision.Arithmetic.mixedExp (ordL c)) ft w := by
  obtain ⟨hfrt, hk, -⟩ := ordOdd_theorem_containmentAt P c s L hb hd hS hD hv hcomp
  have hv' : rowsValid (ordData ordMore ordMore_computable) c s = true := by rwa [rowsSpec_valid] at hv
  refine ⟨hfrt, hk, fun A M Dt hLits hExtra hAct hSym hDt hck _ => ?_⟩
  obtain ⟨π, hπ, hall⟩ :=
    ordOdd_printed_contains_powersAny P c s L A M Dt hd hS hD hv' hLits hExtra hAct hSym hDt hck
  refine ⟨π, hπ, fun t ht ft hft => ?_⟩
  obtain ⟨G, hG, hread⟩ := hall t ht ft hft
  exact ⟨G, printedSpace_le_certifiedSpace hv' hDt hck hExtra hLits hG, hread⟩

end SymPlGH.Paper.OddMomentCert
