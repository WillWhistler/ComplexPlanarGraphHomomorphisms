module

public import SymPlGH.FiniteType.ClosedComponents
public import SymPlGH.Problem.Ordered.OrderedBoundaryBarePort
public import SymPlGH.Problem.Ordered.OrderedBoundaryAdjacentEdge
public import SymPlGH.FiniteType.Comparison
public import SymPlGH.Problem.Ordered.OrderedBoundaryCap
public import SymPlGH.Problem.Ordered.OrderedBoundaryCutRotate
public import SymPlGH.Problem.BoundaryArrayWitness

/-!
# Ordinary boundary values with prescribed mark degrees

Lemma 7.6 attaches paths at
an exposed mark: in its exterior sector `r` paths go to distinct new
terminals, with `h-1` edges at the old end and one at the new end of
each path. Here the degrees of all marks are tracked through the
ordered operations used for this: a bare new port, an edge
between the first two ports, a block rotation of the cut and closing
the first port.

* `pendant`: at the first mark `X` of `[X, w]`, append a new mark `y`
  joined to `X` by a path with one edge at `y` and `h-1` at `X`.
* `fanStep`: `r` pendants at the first mark, then close it.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.FiniteType

open PlanarHom SymPlGH
open scoped BigOperators Classical

variable {C K : Type} [Fintype C] [Field K]

/-- Ordinary values at `n` distinct ordered marks of prescribed degrees. -/
def degTensors (M : Matrix C C K) (n : ℕ) (d : Fin n → ℕ) : Set ((Fin n → C) → K) :=
  {f | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (G : MultiGraph (Fin n ⊕ V) E),
    Nonempty (OrderedBoundaryDrawing G) ∧ (∀ i, G.degree (.inl i) = d i) ∧
      f = boundaryGraphValue G (fun _ => M) (fun _ => 1)}

/-- Every ordered boundary tensor of `M` lies among the degree tensors of some degree vector. -/
theorem degTensors_of_mem {M : Matrix C C K} {n : ℕ}
    {f : (Fin n → C) → K} (hf : f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix C C K)) n) :
    ∃ d, f ∈ degTensors M n d := by
  obtain ⟨V, E, _, _, G, hD, A, hA, rfl⟩ := hf
  have hA' : A = fun _ => M := funext fun e => Set.mem_singleton_iff.mp (hA e)
  subst hA'
  exact ⟨fun i => G.degree (.inl i), V, E, inferInstance, inferInstance, G, hD, fun _ => rfl, rfl⟩

/-- A tensor with prescribed mark degrees is an ordered boundary graph value of the matrix. -/
theorem degTensors_mem_values {M : Matrix C C K} {n : ℕ} {d : Fin n → ℕ}
    {f : (Fin n → C) → K} (hf : f ∈ degTensors M n d) :
    f ∈ orderedBoundaryGraphValues ({M} : Set (Matrix C C K)) n := by
  obtain ⟨V, E, _, _, G, hD, -, rfl⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, G, hD, fun _ => M, fun _ => rfl, rfl⟩

/-- A degree tensor with all degrees one is an ordinary degree-one tensor. -/
theorem degTensors_degreeOne {M : Matrix C C K} {n : ℕ} {f : (Fin n → C) → K}
    (hf : f ∈ degTensors M n (fun _ => 1)) : f ∈ ordinaryDegreeOneTensors M n := by
  obtain ⟨V, E, _, _, G, hD, hdeg, rfl⟩ := hf
  exact ⟨V, E, inferInstance, inferInstance, G, hD, hdeg, rfl⟩

section Degrees

/-- The number of elements of `α ⊕ β` satisfying `P` is the number of left elements satisfying it
    plus the number of right elements satisfying it. -/
theorem card_filter_sum {α β : Type} [Fintype α] [Fintype β] (P : α ⊕ β → Prop)
    [DecidablePred P] [DecidablePred (P ∘ Sum.inl)] [DecidablePred (P ∘ Sum.inr)] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter (P ∘ Sum.inl)).card + (Finset.univ.filter (P ∘ Sum.inr)).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext x
  cases x <;> simp

/-- Adding an edge `uv` raises the degree of `w` by one for each endpoint equal to `w`. -/
theorem degree_withEdge {V E : Type} [Fintype E] (G : MultiGraph V E) (u v w : V) :
    (G.withEdge u v).degree w = G.degree w + (if u = w then 1 else 0) + (if v = w then 1 else 0) := by
  unfold MultiGraph.degree
  rw [card_filter_sum, card_filter_sum]
  have e1 : (Finset.univ.filter ((fun e => (G.withEdge u v).src e = w) ∘ Sum.inl)) =
      Finset.univ.filter (fun e => G.src e = w) := Finset.filter_congr fun e _ => Iff.rfl
  have e2 : (Finset.univ.filter ((fun e => (G.withEdge u v).dst e = w) ∘ Sum.inl)) =
      Finset.univ.filter (fun e => G.dst e = w) := Finset.filter_congr fun e _ => Iff.rfl
  rw [e1, e2]
  have e3 : (Finset.univ.filter ((fun e => (G.withEdge u v).src e = w) ∘ Sum.inr)).card =
      if u = w then 1 else 0 := by
    by_cases h : u = w
    · simp [MultiGraph.withEdge, h]
    · simp [MultiGraph.withEdge, h]
  have e4 : (Finset.univ.filter ((fun e => (G.withEdge u v).dst e = w) ∘ Sum.inr)).card =
      if v = w then 1 else 0 := by
    by_cases h : v = w
    · simp [MultiGraph.withEdge, h]
    · simp [MultiGraph.withEdge, h]
  rw [e3, e4]
  ring

/-- Degrees along a vertex map that keeps the edges. -/
theorem degree_map {V W E : Type} [Fintype E] (G : MultiGraph V E) (G' : MultiGraph W E)
    (φ : V → W) (hs : ∀ e, G'.src e = φ (G.src e)) (hd : ∀ e, G'.dst e = φ (G.dst e))
    (w : W) (v : V) (hφ : ∀ u, φ u = w ↔ u = v) : G'.degree w = G.degree v := by
  have e1 : (Finset.univ.filter fun e => G'.src e = w) = Finset.univ.filter fun e => G.src e = v :=
    Finset.filter_congr fun e _ => by rw [hs]; exact hφ _
  have e2 : (Finset.univ.filter fun e => G'.dst e = w) = Finset.univ.filter fun e => G.dst e = v :=
    Finset.filter_congr fun e _ => by rw [hd]; exact hφ _
  unfold MultiGraph.degree
  rw [e1, e2]

end Degrees

section Primitive

variable {M : Matrix C C K}

/-- Reindexing the ports keeps the degrees. -/
theorem degree_reindex_ports {P Q V E : Type} [Fintype E] (G : MultiGraph (P ⊕ V) E)
    (σ : P ≃ Q) (j : Q) :
    (G.reindex (σ.sumCongr (Equiv.refl V)) (Equiv.refl E)).degree (.inl j) =
      G.degree (.inl (σ.symm j)) := by
  simp only [degree_eq_sum, MultiGraph.reindex, Equiv.refl_symm, Equiv.refl_apply]
  have key : ∀ u : P ⊕ V, ((σ.sumCongr (Equiv.refl V)) u = .inl j) ↔ u = .inl (σ.symm j) := by
    intro u
    rw [← Equiv.eq_symm_apply]
    rfl
  simp only [key]
  convert rfl

/-- Reindexing a tensor with prescribed mark degrees along a cast of the number of marks keeps it
    in the degree class. -/
theorem degTensors_cast {n n' : ℕ} {d : Fin n → ℕ} {f : (Fin n → C) → K}
    (hf : f ∈ degTensors M n d) (h : n = n') :
    (fun p : Fin n' → C => f (p ∘ Fin.cast h)) ∈ degTensors M n' (d ∘ Fin.cast h.symm) := by
  subst h
  exact hf

/-- Membership in the degree class respects equality of degrees and of tensors. -/
theorem degTensors_congr {n : ℕ} {d d' : Fin n → ℕ} {f f' : (Fin n → C) → K}
    (hf : f ∈ degTensors M n d) (hd : d = d') (hff : f = f') : f' ∈ degTensors M n d' := by
  subst hd hff
  exact hf

/-- A new isolated first mark. -/
theorem degTensors_prepend {n : ℕ} {d : Fin (n + 1) → ℕ} {f : (Fin (n + 1) → C) → K}
    (hf : f ∈ degTensors M (n + 1) d) :
    (fun x => f (x ∘ Fin.succ)) ∈ degTensors M (n + 2) (Fin.cons 0 d) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, prependBarePortGraph G, ⟨D.prependBarePort⟩,
    fun i => ?_, funext fun x => (boundaryGraphValue_prependBarePort G _ x).symm⟩
  have hsrc : ∀ e, (prependBarePortGraph G).src e = Sum.map Fin.succ id (G.src e) := fun _ => rfl
  have hdst : ∀ e, (prependBarePortGraph G).dst e = Sum.map Fin.succ id (G.dst e) := fun _ => rfl
  simp only [degree_eq_sum, hsrc, hdst]
  refine Fin.cases ?_ (fun j => ?_) i
  · have : ∀ u : Fin (n + 1) ⊕ V, Sum.map Fin.succ id u ≠ .inl 0 := by
      rintro (k | v) <;> simp [Fin.succ_ne_zero]
    simp [this]
  · have : ∀ u : Fin (n + 1) ⊕ V, (Sum.map Fin.succ id u = .inl j.succ) ↔ u = .inl j := by
      rintro (k | v) <;> simp
    simp only [this, Fin.cons_succ, ← hdeg j, degree_eq_sum]
    convert rfl

/-- One edge between the first two marks. -/
theorem degTensors_edge01 {n : ℕ} {d : Fin (n + 2) → ℕ} {f : (Fin (n + 2) → C) → K}
    (hf : f ∈ degTensors M (n + 2) d) :
    (fun x => f x * M (x 0) (x 1)) ∈ degTensors M (n + 2)
      (fun j => d j + (if j = 0 then 1 else 0) + (if j = 1 then 1 else 0)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  let i : Fin (n + 2 - 1) := ⟨0, by omega⟩
  have D' : OrderedBoundaryDrawing (G.withEdge (.inl 0) (.inl 1)) := D.addAdjacentEdge i
  refine ⟨V, E ⊕ Unit, inferInstance, inferInstance, G.withEdge (.inl 0) (.inl 1), ⟨D'⟩,
    fun j => ?_, ?_⟩
  · rw [degree_withEdge, hdeg]
    by_cases h0 : j = 0
    · subst h0
      simp [Fin.ext_iff]
    · by_cases h1 : j = 1
      · subst h1
        simp [Fin.ext_iff]
      · have h0' : ¬ (0 : Fin (n + 2)) = j := Ne.symm h0
        have h1' : ¬ (1 : Fin (n + 2)) = j := Ne.symm h1
        simp [h0, h1, h0', h1']
  · funext x
    simp only [boundaryGraphValue, MultiGraph.withEdge, Fintype.prod_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.prod_unique, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring

/-- Multiplying a degree tensor by `M (x 0) (x 1) ^ k` gives a degree tensor whose first two
    degrees are raised by `k`. -/
theorem degTensors_edge01_pow {n : ℕ} {d : Fin (n + 2) → ℕ} {f : (Fin (n + 2) → C) → K}
    (hf : f ∈ degTensors M (n + 2) d) (k : ℕ) :
    (fun x => f x * M (x 0) (x 1) ^ k) ∈ degTensors M (n + 2)
      (fun j => d j + (if j = 0 then k else 0) + (if j = 1 then k else 0)) := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have := degTensors_edge01 ih
    refine degTensors_congr this ?_ ?_
    · funext j
      split_ifs <;> omega
    · funext x
      ring

/-- Move the first block of the cut to the end. -/
theorem degTensors_rotateBlocks {a b : ℕ} {d : Fin (a + b) → ℕ} {f : (Fin (a + b) → C) → K}
    (hf : f ∈ degTensors M (a + b) d) :
    (fun p : Fin (b + a) → C => f (p ∘ finAddFlip)) ∈ degTensors M (b + a) (d ∘ finAddFlip.symm) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, cyclicBlockBoundaryGraph G, ⟨D.rotateBlocks⟩,
    fun j => ?_, ?_⟩
  · rw [cyclicBlockBoundaryGraph, degree_reindex_ports, hdeg]
    rfl
  · exact funext fun x => (boundaryGraphValue_reindex_ports G finAddFlip _ _ x).symm

/-- The vertex map of the initial cap. -/
def capVertex' {n : ℕ} {V : Type} : Fin (2 + n) ⊕ V → Fin n ⊕ (Unit ⊕ V)
  | .inl i => Fin.addCases (fun _ => .inr (.inl ())) Sum.inl i
  | .inr v => .inr (.inr v)

/-- Cap the first two marks. -/
theorem degTensors_cap {n : ℕ} {d : Fin (2 + n) → ℕ} {f : (Fin (2 + n) → C) → K}
    (hf : f ∈ degTensors M (2 + n) d) :
    (fun x => ∑ c, f (Fin.append (fun _ : Fin 2 => c) x)) ∈
      degTensors M n (fun i => d (Fin.natAdd 2 i)) := by
  obtain ⟨V, E, _, _, G, ⟨D⟩, hdeg, rfl⟩ := hf
  refine ⟨Unit ⊕ V, E, inferInstance, inferInstance, capInitialBoundaryGraph G, ⟨D.capInitial⟩,
    fun j => ?_, funext fun x => (boundaryGraphValue_capInitial G _ x).symm⟩
  show _ = d (Fin.natAdd 2 j)
  rw [← hdeg]
  refine degree_map G (capInitialBoundaryGraph G) capVertex' (fun _ => rfl) (fun _ => rfl) _ _ ?_
  rintro (i | v)
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [capVertex', Fin.addCases_left, reduceCtorEq, false_iff, Sum.inl.injEq]
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · simp [capVertex']
  · simp [capVertex']

/-- Close the first mark: a bare mark is put in front and capped with it. -/
theorem degTensors_hide {n : ℕ} {d : Fin (n + 2) → ℕ} {f : (Fin (n + 2) → C) → K}
    (hf : f ∈ degTensors M (n + 2) d) :
    (fun p => ∑ c, f (Fin.cons c p)) ∈ degTensors M (n + 1) (fun i => d i.succ) := by
  have h1 := degTensors_cast (degTensors_prepend hf) (by omega : n + 1 + 2 = 2 + (n + 1))
  have h2 := degTensors_cap h1
  refine degTensors_congr h2 ?_ ?_
  · funext i
    simp only [Function.comp_apply]
    have : Fin.cast (by omega : 2 + (n + 1) = n + 1 + 2) (Fin.natAdd 2 i) = (i.succ).succ := by
      ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    rw [this, Fin.cons_succ]
  · funext p
    refine Finset.sum_congr rfl fun c _ => ?_
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    funext i
    simp only [Function.comp_apply, append_apply_val, cons_apply_val, Fin.val_cast, Fin.val_succ]
    by_cases hi : (i : ℕ) = 0
    · simp [hi]
    · have h3 : ¬ ((i : ℕ) + 1 < 2) := by omega
      simp only [h3, hi, dite_false]
      congr 1

end Primitive

end SymPlGH.FiniteType
