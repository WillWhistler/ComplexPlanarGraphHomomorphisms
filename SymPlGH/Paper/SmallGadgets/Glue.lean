module

public import SymPlGH.Paper.SmallGadgets.Restrict
public import SymPlGH.Paper.GadgetsGluing
public import SymPlGH.Paper.Classification.Bridges

/-!
# Gluing gadgets

Three plane constructions of gadgets, with their values.

* The seam join of two gadgets (`seamGadget`): the last `b` terminals of the
  first are identified with the last `b` terminals of the second and become
  inner vertices; its value sums the product of the two values over the
  colours of the identified terminals (`gadgetValue_seamGadget`).
* Identifying a final interval of terminals into one terminal
  (`gatherLast`, `gadgetValue_gatherLast`).
* A gadget with every edge replaced by `ℓ - 1` parallel edges (`conjEdges`),
  connected with the gadget when `ℓ ≥ 2` (`isConnectedGraph_conjEdges`).

From these: a gadget `Γ` with terminals `1, …, n` glued along all its terminals
to `Φ` with every edge replaced by `ℓ - 1` parallel edges, the drawing of the
second reflected below the line of the terminals; the vertex at the first
terminal is the one terminal of the result (`glueConj`), with the value
`x ↦ ∑_{x₂,…,xₙ} Γ(x, x₂, …) Φ'(x, x₂, …)` (`gadgetValue_glueConj`). And an
edge attached at the terminal of a gadget with one terminal, its other end a
second terminal (`pendant`): connected when the gadget is
(`isConnectedGraph_pendant`), with the value `M x y Υ(y)`
(`gadgetValue_pendant`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

variable {X : Type} [Fintype X] (M : X → X → Qbar)

/-- The value of a gadget is the value of the working definitions. -/
theorem gadgetValue_eq_paper {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : MultiGraph (Fin n ⊕ V) E) :
    gadgetValue M G = SymPlGH.Paper.gadgetValue (Matrix.of M) G := by
  funext x
  simp only [gadgetValue, SymPlGH.Paper.gadgetValue, Matrix.of_apply]

/-! ### The seam join -/

section Seam

variable {a b c : ℕ} {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

omit [Fintype V] [Fintype W] [Fintype E] [Fintype F] in
theorem seamGadget_drawing' (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (hG : Nonempty (TerminalDrawing G))
    (hH : Nonempty (TerminalDrawing H)) :
    Nonempty (TerminalDrawing (SymPlGH.Paper.seamGadget G H)) :=
  (nonempty_terminalDrawing_iff _).2 (SymPlGH.Paper.seamGadget_drawing G H
    ((nonempty_terminalDrawing_iff _).1 hG) ((nonempty_terminalDrawing_iff _).1 hH))

/-- A sum over the functions on a disjoint union as a double sum. -/
theorem sum_elim {A B R : Type} [Fintype A] [Fintype B] [AddCommMonoid R]
    {inst : Fintype (A ⊕ B → X)} (f : (A ⊕ B → X) → R) :
    @Finset.sum _ _ _ (@Finset.univ _ inst) f = ∑ γ : A → X, ∑ δ : B → X, f (Sum.elim γ δ) := by
  rw [univ_congr' inst inferInstance]
  refine (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow A B X) _
    (fun p => f (Sum.elim p.1 p.2)) fun σ => ?_).trans (Fintype.sum_prod_type _)
  congr 1
  funext u
  rcases u with u | u <;> rfl

/-- **The value of the seam join.** -/
theorem gadgetValue_seamGadget (G : MultiGraph (Fin (a + b) ⊕ V) E)
    (H : MultiGraph (Fin (c + b) ⊕ W) F) (α : Fin (a + c) → X) :
    gadgetValue M (SymPlGH.Paper.seamGadget G H) α =
      ∑ γ : Fin b → X, gadgetValue M G (Fin.append (fun i => α (Fin.castAdd c i)) γ) *
        gadgetValue M H (Fin.append (fun i => α (Fin.natAdd a i.rev)) γ) := by
  unfold gadgetValue
  rw [sum_elim]
  refine Finset.sum_congr (univ_congr' _ _) fun γ _ => ?_
  rw [sum_elim, Finset.sum_mul_sum]
  refine Finset.sum_congr (univ_congr' _ _) fun β₁ _ => Finset.sum_congr (univ_congr' _ _)
    fun β₂ _ => ?_
  rw [Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [SymPlGH.Paper.seamGadget_src_inl, SymPlGH.Paper.seamGadget_dst_inl,
      SymPlGH.Paper.TwinnedHadamard.elim_seamLeftVertex,
      SymPlGH.Paper.TwinnedHadamard.elim_seamLeftVertex]
  · refine Finset.prod_congr rfl fun e _ => ?_
    rw [SymPlGH.Paper.seamGadget_src_inr, SymPlGH.Paper.seamGadget_dst_inr,
      SymPlGH.Paper.TwinnedHadamard.elim_seamRightVertex,
      SymPlGH.Paper.TwinnedHadamard.elim_seamRightVertex]

end Seam

/-! ### Identifying a final interval of terminals -/

section Gather

variable {a b : ℕ} {V E : Type}

/-- **The last `b + 1` terminals identified into one terminal**, the last. -/
def gatherLast (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) : MultiGraph (Fin (a + 1) ⊕ V) E :=
  SymPlGH.Paper.ofLibGraph (SymPlGH.copyGatherGraph (SymPlGH.Paper.toLibGraph G))

theorem gatherLast_src (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (e : E) :
    (gatherLast G).src e = SymPlGH.copyGatherVertex (G.src e) := rfl

theorem gatherLast_dst (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (e : E) :
    (gatherLast G).dst e = SymPlGH.copyGatherVertex (G.dst e) := rfl

theorem gatherLast_drawing (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E)
    (hG : Nonempty (TerminalDrawing G)) : Nonempty (TerminalDrawing (gatherLast G)) := by
  obtain ⟨d⟩ := (nonempty_terminalDrawing_iff G).1 hG
  exact (nonempty_terminalDrawing_iff _).2
    ⟨SymPlGH.Paper.TerminalDrawing.ofOrdered d.toOrdered.gatherCopyTail⟩

theorem elim_copyGatherVertex {X : Type} (x : Fin (a + 1) → X) (σ : V → X) (u : Fin (a + (b + 1)) ⊕ V) :
    Sum.elim x σ (SymPlGH.copyGatherVertex u) =
      Sum.elim (SymPlGH.copyGatherPins (b := b) x) σ u := by
  rcases u with i | v
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [SymPlGH.copyGatherVertex_kept, Sum.elim_inl, SymPlGH.copyGatherPins,
        Fin.append_left, Function.comp_apply]
    · simp only [SymPlGH.copyGatherVertex_merged, Sum.elim_inl, SymPlGH.copyGatherPins,
        Fin.append_right]
  · rfl

/-- The value after identifying the last terminals. -/
theorem gadgetValue_gatherLast [Fintype V] [Fintype E] (G : MultiGraph (Fin (a + (b + 1)) ⊕ V) E) (x : Fin (a + 1) → X) :
    gadgetValue M (gatherLast G) x = gadgetValue M G (SymPlGH.copyGatherPins (b := b) x) := by
  unfold gadgetValue
  refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun e _ => ?_
  rw [gatherLast_src, gatherLast_dst, elim_copyGatherVertex, elim_copyGatherVertex]

end Gather

/-! ### Parallel edges -/

section Parallel

variable {k : ℕ} {V E : Type} [Fintype V] [Fintype E]

theorem conjEdges_drawing' (G : MultiGraph (Fin k ⊕ V) E) (hG : Nonempty (TerminalDrawing G))
    (ℓ : ℕ) : Nonempty (TerminalDrawing (SymPlGH.Paper.conjEdges G ℓ)) :=
  (nonempty_terminalDrawing_iff _).2
    (SymPlGH.Paper.conjEdges_drawing G ((nonempty_terminalDrawing_iff _).1 hG) ℓ)

/-- With every edge replaced by `ℓ - 1` parallel edges, every edge entry is raised
to the power `ℓ - 1`. -/
theorem gadgetValue_conjEdges (G : MultiGraph (Fin k ⊕ V) E) (ℓ : ℕ) (x : Fin k → X) :
    gadgetValue M (SymPlGH.Paper.conjEdges G ℓ) x =
      ∑ σ : V → X, ∏ e, M (Sum.elim x σ (G.src e)) (Sum.elim x σ (G.dst e)) ^ (ℓ - 1) := by
  unfold gadgetValue
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [SymPlGH.Paper.conjEdges_src, SymPlGH.Paper.conjEdges_dst]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

omit [Fintype V] [Fintype E] in
/-- With at least one parallel copy of every edge, a connected gadget stays
connected. -/
theorem isConnectedGraph_conjEdges (G : MultiGraph (Fin k ⊕ V) E) (hG : IsConnectedGraph G)
    {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : IsConnectedGraph (SymPlGH.Paper.conjEdges G ℓ) := by
  intro u v
  have key : ∀ a b, Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) a b →
      Relation.EqvGen (fun a b => ∃ e, (SymPlGH.Paper.conjEdges G ℓ).src e = a ∧
        (SymPlGH.Paper.conjEdges G ℓ).dst e = b) a b := by
    intro a b h
    induction h with
    | rel a b h =>
      obtain ⟨e, rfl, rfl⟩ := h
      exact .rel _ _ ⟨⟨e, ⟨0, by omega⟩⟩, rfl, rfl⟩
    | refl => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact key _ _ (hG u v)

end Parallel

/-! ### A gadget glued to the parallel copy of another -/

section GlueConj

variable {b : ℕ} {V W E F : Type} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

/-- **`Γ` glued along all its terminals to `Φ` with `ℓ - 1` parallel copies of
every edge**: the vertex at the first terminal is the one terminal. -/
def glueConj (Γ : MultiGraph (Fin (1 + b) ⊕ V) E) (Φ : MultiGraph (Fin (1 + b) ⊕ W) F) (ℓ : ℕ) :
    MultiGraph (Fin (0 + 1) ⊕ (Fin b ⊕ (V ⊕ W))) (E ⊕ (Σ _ : F, Fin (ℓ - 1))) :=
  gatherLast (a := 0) (b := 1) (SymPlGH.Paper.seamGadget (a := 1) (c := 1) Γ
    (SymPlGH.Paper.conjEdges Φ ℓ))

omit [Fintype V] [Fintype E] in
theorem glueConj_drawing (Γ : MultiGraph (Fin (1 + b) ⊕ V) E) (Φ : MultiGraph (Fin (1 + b) ⊕ W) F)
    (ℓ : ℕ) (hΓ : Nonempty (TerminalDrawing Γ)) (hΦ : Nonempty (TerminalDrawing Φ)) :
    Nonempty (TerminalDrawing (glueConj Γ Φ ℓ)) :=
  gatherLast_drawing _ (seamGadget_drawing' _ _ hΓ (conjEdges_drawing' Φ hΦ ℓ))

/-- **The value of the glued gadget**: at the colour `x` of its terminal, the
sum over the colours of the other identified terminals of the product of the
two values. -/
theorem gadgetValue_glueConj (Γ : MultiGraph (Fin (1 + b) ⊕ V) E)
    (Φ : MultiGraph (Fin (1 + b) ⊕ W) F) (ℓ : ℕ) (x : Fin (0 + 1) → X) :
    gadgetValue M (glueConj Γ Φ ℓ) x =
      ∑ γ : Fin b → X, gadgetValue M Γ (Fin.append (fun _ : Fin 1 => x 0) γ) *
        gadgetValue M (SymPlGH.Paper.conjEdges Φ ℓ) (Fin.append (fun _ : Fin 1 => x 0) γ) := by
  rw [glueConj, gadgetValue_gatherLast, gadgetValue_seamGadget]
  refine Finset.sum_congr rfl fun γ _ => ?_
  congr 2 <;> (congr 1; funext i; fin_cases i; rfl)

end GlueConj

/-! ### An edge attached at the terminal -/

section Pendant

variable {V E : Type} [Fintype V] [Fintype E]

/-- **A pendant edge**: an edge from a new first terminal to the terminal of a
gadget with one terminal, which becomes the second terminal. -/
def pendant (Υ : MultiGraph (Fin 1 ⊕ V) E) :
    MultiGraph (Fin (1 + 1) ⊕ (Fin 0 ⊕ ((SymPlGH.FiniteType.Gad.edges 1).I ⊕ V)))
      ((SymPlGH.FiniteType.Gad.edges 1).E ⊕ E) :=
  gatherLast (a := 1) (b := 1) (SymPlGH.Paper.seamGadget (a := 2) (b := 0) (c := 1)
    (SymPlGH.Paper.bundle 1) Υ)

omit [Fintype V] [Fintype E] in
theorem pendant_drawing (Υ : MultiGraph (Fin 1 ⊕ V) E) (hΥ : Nonempty (TerminalDrawing Υ)) :
    Nonempty (TerminalDrawing (pendant Υ)) :=
  gatherLast_drawing _ (seamGadget_drawing' _ _
    ((nonempty_terminalDrawing_iff _).2 (SymPlGH.Paper.bundle_drawing 1)) hΥ)

/-- **The value of the pendant edge**: `M x y` times the value of the gadget at
`y`. -/
theorem gadgetValue_pendant (Υ : MultiGraph (Fin 1 ⊕ V) E) (x : Fin (1 + 1) → X) :
    gadgetValue M (pendant Υ) x = M (x 0) (x 1) * gadgetValue M Υ (fun _ => x 1) := by
  rw [pendant, gadgetValue_gatherLast, gadgetValue_seamGadget, Fintype.sum_unique,
    gadgetValue_eq_paper M (SymPlGH.Paper.bundle 1), SymPlGH.Paper.gadgetValue_bundle, pow_one]
  congr 1
  congr 1
  funext i
  fin_cases i
  rfl

end Pendant

/-! ### Connectivity -/

section Connectivity

/-- Chains of edges map along maps of graphs. -/
theorem eqvGen_graphMap {W W' F F' : Type} (G : MultiGraph W F) (H : MultiGraph W' F')
    (f : W → W') (g : F → F') (hs : ∀ e, H.src (g e) = f (G.src e))
    (hd : ∀ e, H.dst (g e) = f (G.dst e)) {u v : W}
    (h : Relation.EqvGen (fun a b => ∃ e, G.src e = a ∧ G.dst e = b) u v) :
    Relation.EqvGen (fun a b => ∃ e, H.src e = a ∧ H.dst e = b) (f u) (f v) := by
  induction h with
  | rel a b hab =>
    obtain ⟨e, rfl, rfl⟩ := hab
    exact .rel _ _ ⟨g e, hs e, hd e⟩
  | refl => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem isConnectedGraph_bundle (k : ℕ) (hk : 0 < k) :
    IsConnectedGraph (SymPlGH.Paper.bundle k) :=
  SymPlGH.FiniteType.Gad.toGraph_connected _ (SymPlGH.FiniteType.Gad.conn_edges hk)

variable {V E : Type}

/-- **The pendant edge of a connected gadget is connected.** -/
theorem isConnectedGraph_pendant (Υ : MultiGraph (Fin 1 ⊕ V) E) (hΥ : IsConnectedGraph Υ) :
    IsConnectedGraph (pendant Υ) := by
  let φB : Fin 2 ⊕ (SymPlGH.FiniteType.Gad.edges 1).I → _ := fun u =>
    SymPlGH.copyGatherVertex (a := 1) (b := 1) (SymPlGH.Paper.seamLeftVertex (a := 2) (b := 0)
      (c := 1) (W := V) u)
  let φΥ : Fin 1 ⊕ V → _ := fun u =>
    SymPlGH.copyGatherVertex (a := 1) (b := 1) (SymPlGH.Paper.seamRightVertex (a := 2) (b := 0)
      (c := 1) (V := (SymPlGH.FiniteType.Gad.edges 1).I) u)
  have hB : ∀ u, Relation.EqvGen (fun a b => ∃ e, (pendant Υ).src e = a ∧ (pendant Υ).dst e = b)
      (φB (.inl 1)) (φB u) := fun u =>
    eqvGen_graphMap (SymPlGH.Paper.bundle 1) (pendant Υ) φB Sum.inl
      (fun e => congrArg (SymPlGH.copyGatherVertex (a := 1) (b := 1))
        (SymPlGH.Paper.seamGadget_src_inl (a := 2) (b := 0) (c := 1) (SymPlGH.Paper.bundle 1) Υ e))
      (fun e => congrArg (SymPlGH.copyGatherVertex (a := 1) (b := 1))
        (SymPlGH.Paper.seamGadget_dst_inl (a := 2) (b := 0) (c := 1) (SymPlGH.Paper.bundle 1) Υ e))
      (isConnectedGraph_bundle 1 one_pos _ _)
  have hU : ∀ u, Relation.EqvGen (fun a b => ∃ e, (pendant Υ).src e = a ∧ (pendant Υ).dst e = b)
      (φΥ (.inl 0)) (φΥ u) := fun u =>
    eqvGen_graphMap Υ (pendant Υ) φΥ Sum.inr
      (fun e => congrArg (SymPlGH.copyGatherVertex (a := 1) (b := 1))
        (SymPlGH.Paper.seamGadget_src_inr (a := 2) (b := 0) (c := 1) (SymPlGH.Paper.bundle 1) Υ e))
      (fun e => congrArg (SymPlGH.copyGatherVertex (a := 1) (b := 1))
        (SymPlGH.Paper.seamGadget_dst_inr (a := 2) (b := 0) (c := 1) (SymPlGH.Paper.bundle 1) Υ e))
      (hΥ _ _)
  have hroot : φB (.inl 1) = φΥ (.inl 0) := rfl
  have hall : ∀ w, Relation.EqvGen (fun a b => ∃ e, (pendant Υ).src e = a ∧ (pendant Υ).dst e = b)
      (φB (.inl 1)) w := by
    rintro (i | (j | (e | v)))
    · fin_cases i
      · exact hB (.inl 0)
      · exact .refl _
    · exact j.elim0
    · exact e.elim
    · rw [hroot]
      exact hU (.inr v)
  exact fun u v => ((hall u).symm _ _).trans _ _ _ (hall v)

end Connectivity

end SymPlGH.Classification
