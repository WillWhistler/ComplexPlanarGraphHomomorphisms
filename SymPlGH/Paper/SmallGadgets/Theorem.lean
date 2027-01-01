module

public import SymPlGH.Paper.SmallGadgets.BlockForm
public import SymPlGH.Paper.OpeningTorsion

/-!
# Finite type of a symmetric matrix by gadgets with one or two terminals

Lemma 46.12 and Corollary 46.13. Let `M` be a symmetric matrix with algebraic
entries, with zero entries allowed.

* `M` has finite type exactly when every block of `M` has finite type in the
  sense of condition (a) (an isolated colour, a twinned Hadamard matrix of finite
  type, or a bipartite block whose matrix is a twinned Hadamard matrix of the
  bipartite kind and of finite type) and every connected gadget with one terminal
  has a torsion value (`finiteType_iff_blocks_and_oneTerminal`).
* `M` has finite type exactly when every connected gadget with two terminals has
  a torsion value (`finiteType_iff_twoTerminal`).

Gadgets are those of Section 2.4: distinct terminals on the line, degrees not
restricted; a gadget is connected when its graph is. No normalisation of the
entries across blocks is assumed: every block carries its own scalar.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Classification

open PlanarCounting.Statement
open scoped Classical

variable {X : Type} [Fintype X] (M : X → X → Qbar)

/-- A gadget value here is a gadget value of the library's ordered graphs. -/
theorem mem_ordinaryMarkedTensors {n : ℕ} {f : (Fin n → X) → Qbar} (hf : IsGadgetValue M n f) :
    f ∈ SymPlGH.FiniteType.ordinaryMarkedTensors (Matrix.of M) n := by
  obtain ⟨V, E, _, _, G, ⟨d⟩, rfl⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, SymPlGH.Paper.toLibGraph G, ⟨d.toPaper.toOrdered⟩,
    fun _ => Matrix.of M, fun _ => rfl,
    (gadgetValue_eq_paper M G).trans
      (SymPlGH.Paper.gadgetValue_ofLibGraph (Matrix.of M) (SymPlGH.Paper.toLibGraph G))⟩

theorem isTorsion_of_hasTorsionRatios {I : Type} {f : I → Qbar} (h : SymPlGH.HasTorsionRatios f) :
    IsTorsion f :=
  fun i j hi hj => isRootOfUnity_iff_isOfFinOrder.2 (h i j hi hj)

/-- **Lemma 2.1 here**: if `M` has finite type, every gadget with one terminal and
every gadget with two terminals has a torsion value. -/
theorem isTorsion_of_finiteType (h : FiniteType M) {n : ℕ} (hn : n = 1 ∨ n = 2)
    (f : (Fin n → X) → Qbar) (hf : IsGadgetValue M n f) : IsTorsion f := by
  have frt := (SymPlGH.Paper.finiteType_iff_ordinaryFRT _).1 ((finiteType_iff_paper M).1 h)
  rcases hn with rfl | rfl
  · exact isTorsion_of_hasTorsionRatios
      (SymPlGH.Paper.OpeningTorsion.ordinary_oneTerminal_torsion _ frt f
        (mem_ordinaryMarkedTensors M hf))
  · exact isTorsion_of_hasTorsionRatios
      (SymPlGH.Paper.OpeningTorsion.ordinary_twoTerminal_torsion _ frt f
        (mem_ordinaryMarkedTensors M hf))

variable (hM : ∀ a b, M a b = M b a)
include hM

/-- **Torsion at two terminals gives torsion at one**: attach to the terminal of
a connected gadget with one terminal an edge to a new second terminal. -/
theorem isTorsion_oneTerminal_of_twoTerminal
    (h2 : ∀ f, IsConnectedGadgetValue M 2 f → IsTorsion f) (f : (Fin 1 → X) → Qbar)
    (hf : IsConnectedGadgetValue M 1 f) : IsTorsion f := by
  obtain ⟨V, E, _, _, G, hd, hG, rfl⟩ := hf
  intro x x' hx hx'
  have hx1 : ∀ z : Fin 1 → X, (fun _ : Fin 1 => z 0) = z := fun z => funext fun i => by
    fin_cases i
    rfl
  by_cases hE : IsEmpty E
  · have hconst : gadgetValue M G x = gadgetValue M G x' := by
      unfold gadgetValue
      simp only [Fintype.prod_empty]
    rw [hconst, div_self hx']
    exact isRootOfUnity_one
  · obtain ⟨e0⟩ := not_isEmpty_iff.1 hE
    -- the terminal has an edge
    have hterm : ∃ e, G.src e = .inl 0 ∨ G.dst e = .inl 0 := by
      by_contra hno
      push Not at hno
      have hp : ∀ e, (fun u => u = (.inl 0 : Fin 1 ⊕ V)) (G.src e) ↔
          (fun u => u = (.inl 0 : Fin 1 ⊕ V)) (G.dst e) :=
        fun e => ⟨fun h => absurd h (hno e).1, fun h => absurd h (hno e).2⟩
      exact (hno e0).1 ((iff_of_eqvGen G (fun u => u = (.inl 0 : Fin 1 ⊕ V)) hp
        (hG (.inl 0) (G.src e0))).1 rfl)
    obtain ⟨e, he⟩ := hterm
    have hy : ∀ z : Fin 1 → X, gadgetValue M G z ≠ 0 → ∃ y, M y (z 0) ≠ 0 := by
      intro z hz
      obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      have hw := Finset.prod_ne_zero_iff.1 hσ e (Finset.mem_univ _)
      rcases he with he | he
      · rw [he, Sum.elim_inl, hM] at hw
        exact ⟨_, hw⟩
      · rw [he, Sum.elim_inl] at hw
        exact ⟨_, hw⟩
    obtain ⟨y, hy1⟩ := hy x hx
    obtain ⟨y', hy2⟩ := hy x' hx'
    have hval : ∀ (u : X) (z : Fin 1 → X),
        gadgetValue M (pendant G) ![u, z 0] = M u (z 0) * gadgetValue M G z := by
      intro u z
      rw [gadgetValue_pendant]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hx1]
    have hP := h2 _ ⟨_, _, inferInstance, inferInstance, pendant G, pendant_drawing G hd,
      isConnectedGraph_pendant G hG, rfl⟩ ![y, x 0] ![y', x' 0]
      (by rw [hval]; exact mul_ne_zero hy1 hx) (by rw [hval]; exact mul_ne_zero hy2 hx')
    have hE2 := h2 _ (isConnectedGadgetValue_edge M) ![y, x 0] ![y', x' 0] hy1 hy2
    rw [hval, hval] at hP
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hE2
    have e : gadgetValue M G x / gadgetValue M G x' =
        (M y (x 0) * gadgetValue M G x / (M y' (x' 0) * gadgetValue M G x')) /
          (M y (x 0) / M y' (x' 0)) := by
      field_simp
    rw [e]
    exact hP.div' hE2

/-- **Lemma 46.12 (finite type of `M` at one terminal).** A symmetric matrix `M`
with algebraic entries has finite type exactly when (a) every block of `M` is an
isolated colour, or a twinned Hadamard matrix of finite type, or a bipartite block
whose matrix is a twinned Hadamard matrix of the bipartite kind and of finite type
as a bipartite block, and (b) every connected gadget of `M` with one terminal has a
torsion value. -/
theorem finiteType_iff_blocks_and_oneTerminal :
    FiniteType M ↔ (∀ x, BlockHasFiniteType M (blockOf M x)) ∧
      ∀ f, IsConnectedGadgetValue M 1 f → IsTorsion f := by
  constructor
  · intro h
    have h2 : ∀ f, IsConnectedGadgetValue M 2 f → IsTorsion f :=
      fun f ⟨V, E, i1, i2, G, hd, _, hf⟩ =>
        isTorsion_of_finiteType M h (Or.inr rfl) f ⟨V, E, i1, i2, G, hd, hf⟩
    exact ⟨fun x => blockHasFiniteType_of_twoTerminal M hM h2 x,
      fun f ⟨V, E, i1, i2, G, hd, _, hf⟩ =>
        isTorsion_of_finiteType M h (Or.inl rfl) f ⟨V, E, i1, i2, G, hd, hf⟩⟩
  · rintro ⟨ha, hb⟩
    exact finiteType_of_blocks_of_oneTerminal M hM ha hb

/-- **Corollary 46.13 (finite type of `M` at two terminals).** A symmetric matrix
`M` with algebraic entries has finite type exactly when every connected gadget of
`M` with two terminals has a torsion value. -/
theorem finiteType_iff_twoTerminal :
    FiniteType M ↔ ∀ f, IsConnectedGadgetValue M 2 f → IsTorsion f := by
  constructor
  · intro h f ⟨V, E, i1, i2, G, hd, _, hf⟩
    exact isTorsion_of_finiteType M h (Or.inr rfl) f ⟨V, E, i1, i2, G, hd, hf⟩
  · intro h2
    exact finiteType_of_blocks_of_oneTerminal M hM (blockHasFiniteType_of_twoTerminal M hM h2)
      (isTorsion_oneTerminal_of_twoTerminal M hM h2)

end SymPlGH.Classification
