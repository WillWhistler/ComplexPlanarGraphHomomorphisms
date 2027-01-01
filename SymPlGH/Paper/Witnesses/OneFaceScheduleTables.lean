module

public import SymPlGH.Paper.Witnesses.OneFaceScheduleStatement
public import SymPlGH.Paper.Witnesses.MapSurgery

/-!
# The combinatorial map of a plane component

The dart `(e, b)` of a component with `m` edges is numbered `2e + [b]`. The
rotation and the reversal of darts, read through this numbering, form a
well-formed combinatorial map; its tables are the tables computed from the
data of the component, and it is connected when the component has an edge.
-/

@[expose] public section

namespace SymPlGH.Paper.Witnesses

open PlanarCounting.Statement PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
  PlanarHom.PlanarityLRRealization
open SymPlGH SymPlGH.Source SymPlGH.Algorithm.Pfaffian

/-! ### Numbering the darts -/

/-- The number `2e + [b]` of a dart, as an element of `Fin (2m)`. -/
def dartIndex {m : ℕ} (a : Dart (Fin m)) : Fin (2 * m) :=
  ⟨2 * a.1.val + if a.2 then 1 else 0, by have := a.1.isLt; split <;> omega⟩

/-- The dart with a given number. -/
def indexDart {m : ℕ} (d : Fin (2 * m)) : Dart (Fin m) :=
  (⟨d.val / 2, by have := d.isLt; omega⟩, decide (d.val % 2 = 1))

/-- **The numbering of darts**, a bijection onto `Fin (2m)`. -/
def dartEquiv (m : ℕ) : Dart (Fin m) ≃ Fin (2 * m) where
  toFun := dartIndex
  invFun := indexDart
  left_inv a := by
    obtain ⟨e, b⟩ := a
    cases b <;> simp only [indexDart, dartIndex] <;> ext <;> simp; omega
  right_inv d := by
    apply Fin.ext
    simp only [indexDart, dartIndex]
    by_cases h : d.val % 2 = 1 <;> simp [h] <;> omega

theorem dartEquiv_val {m : ℕ} (a : Dart (Fin m)) :
    (dartEquiv m a).val = rawDartNumber (a.1.val, a.2) := rfl

theorem dartEquiv_reverse {m : ℕ} (a : Dart (Fin m)) :
    (dartEquiv m (reversePerm _ a)).val =
      if (dartEquiv m a).val % 2 = 0 then (dartEquiv m a).val + 1 else (dartEquiv m a).val - 1 := by
  obtain ⟨e, b⟩ := a
  cases b <;> simp [dartEquiv, dartIndex, reversePerm]

/-! ### Blocks of two -/

theorem length_flatMap_pair (f g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap fun e => [f e, g e]).length = 2 * m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

theorem getElem?_flatMap_pair (f g : ℕ → ℕ) (m d : ℕ) :
    ((List.range m).flatMap fun e => [f e, g e])[d]? =
      if d < 2 * m then some (if d % 2 = 0 then f (d / 2) else g (d / 2)) else none := by
  induction m generalizing d with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.getElem?_append, length_flatMap_pair]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases h1 : d < 2 * m
    · rw [ite_eq_left h1, ih, ite_eq_left h1, ite_eq_left (show d < 2 * (m + 1) by omega)]
    · rw [ite_eq_right h1]
      by_cases h2 : d < 2 * (m + 1)
      · rw [ite_eq_left h2]
        obtain h | h : d = 2 * m ∨ d = 2 * m + 1 := by omega
        · subst h
          rw [show 2 * m - 2 * m = 0 by omega, show 2 * m % 2 = 0 by omega, show 2 * m / 2 =
              m by omega]
          simp
        · subst h
          rw [show 2 * m + 1 - 2 * m = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
            show (2 * m + 1) / 2 = m by omega]
          simp
      · rw [ite_eq_right h2]
        apply List.getElem?_eq_none_iff.mpr
        simp
        omega

theorem flatMap_pair_eq_ofFn (f g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).flatMap fun e => [f e, g e]) =
      List.ofFn fun d : Fin (2 * m) => if d.val % 2 = 0 then f (d.val / 2) else g (d.val / 2) := by
  apply List.ext_getElem?
  intro d
  rw [getElem?_flatMap_pair, List.getElem?_ofFn]
  by_cases hd : d < 2 * m
  · simp [hd]
  · simp [hd]

theorem dartNumbers_eq (x : RawComponent) :
    dartNumbers x = List.ofFn fun d : Fin (2 * x.2.1.length) => d.val := by
  rw [dartNumbers, flatMap_pair_eq_ofFn]
  congr 1
  funext d
  split <;> omega

/-! ### The map of a component -/

variable (c : PlaneComponent)

/-- **The combinatorial map of a plane component**: the rotation and the
reversal of darts, on the dart numbers. -/
def componentMap : MapCode where
  dartCount := 2 * c.graph.edges.length
  rotation d := dartEquiv _ (c.rotation.rotation ((dartEquiv _).symm d))
  pairing d := dartEquiv _ (reversePerm _ ((dartEquiv _).symm d))

theorem componentMap_wellFormed : (componentMap c).WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · exact ((dartEquiv _).symm.trans (c.rotation.rotation.trans (dartEquiv _))).bijective
  · intro d
    have hrr : ∀ a : Dart (Fin c.graph.edges.length), reversePerm _ (reversePerm _ a) = a :=
      fun ⟨e, b⟩ => by
      simp [reversePerm]
    simp only [componentMap, Equiv.symm_apply_apply, hrr]
    exact (dartEquiv _).apply_symm_apply d
  · intro d h
    have h' := congrArg (dartEquiv _).symm h
    simp only [componentMap, Equiv.symm_apply_apply] at h'
    revert h'
    generalize (dartEquiv c.graph.edges.length).symm d = a
    obtain ⟨e, b⟩ := a
    simp [reversePerm]

theorem componentMap_rotation (a : Dart (Fin c.graph.edges.length)) :
    (componentMap c).rotation (dartEquiv _ a) = dartEquiv _ (c.rotation.rotation a) := by
  simp [componentMap]

theorem componentMap_pairing (a : Dart (Fin c.graph.edges.length)) :
    (componentMap c).pairing (dartEquiv _ a) = dartEquiv _ (reversePerm _ a) := by
  simp [componentMap]

theorem componentMap_faceRotation (a : Dart (Fin c.graph.edges.length)) :
    (componentMap c).faceRotation (dartEquiv _ a) = dartEquiv _ (c.rotation.facePerm a) := by
  simp only [MapCode.faceRotation, componentMap_pairing, componentMap_rotation]
  rfl

/-! ### The tables -/

theorem raw_rows : c.raw.2.2 = List.ofFn fun v => (c.rotation.row v).map fun a =>
    (a.1.val, a.2) := by
  simp [PlaneComponent.raw, PlaneComponent.rawRows, List.map_ofFn, Function.comp_def]

theorem successorPairs_eq :
    successorPairs c.raw = (List.ofFn fun v =>
      rowSuccessors ((c.rotation.row v).map fun a => (dartEquiv _ a).val)).flatten := by
  rw [successorPairs, raw_rows, List.flatMap_def, List.map_ofFn]
  congr 1
  congr 1
  funext v
  simp only [Function.comp_apply, List.map_map]
  rfl

theorem successorPairs_keys_nodup : ((successorPairs c.raw).map Prod.fst).Nodup := by
  rw [successorPairs_eq, List.map_flatten, List.map_ofFn]
  simp only [Function.comp_def, map_fst_rowSuccessors]
  rw [List.nodup_flatten]
  constructor
  · intro l hl
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hl
    exact List.Nodup.map (fun a b h => (dartEquiv _).injective (Fin.ext h)) (c.rotation.nodup v)
  · rw [List.pairwise_ofFn]
    intro v w hvw x hx hx'
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, hab⟩ := List.mem_map.mp hx'
    have hab' : b = a := (dartEquiv _).injective (Fin.ext hab)
    subst hab'
    have h1 := (c.rotation.mem v b).mp ha
    have h2 := (c.rotation.mem w b).mp hb
    exact absurd (h1.symm.trans h2) (ne_of_lt hvw)

theorem successorPairs_mem (a : Dart (Fin c.graph.edges.length)) :
    ((dartEquiv _ a).val, (dartEquiv _ (c.rotation.rotation a)).val) ∈ successorPairs c.raw := by
  rw [successorPairs_eq]
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr
      ⟨(codeGraph c.graph c.valid |>.dartPair a).1, rfl⟩, ?_⟩
  have hnd : ((c.rotation.row (codeGraph c.graph c.valid |>.dartPair a).1).map
      fun a => (dartEquiv _ a).val).Nodup :=
    List.Nodup.map (fun a b h => (dartEquiv _).injective (Fin.ext h)) (c.rotation.nodup _)
  have hmem : (dartEquiv _ a).val ∈ (c.rotation.row (codeGraph c.graph c.valid |>.dartPair a).1).map
      fun a => (dartEquiv _ a).val :=
    List.mem_map.mpr ⟨a, (c.rotation.mem _ a).mpr rfl, rfl⟩
  have h := mem_rowSuccessors hnd hmem
  have hf : ((c.rotation.row (codeGraph c.graph c.valid |>.dartPair a).1).map
      fun a => (dartEquiv _ a).val).formPerm (dartEquiv _ a).val =
        (dartEquiv _ (c.rotation.rotation a)).val := by
    rw [formPerm_map_apply (fun a => (dartEquiv c.graph.edges.length a).val)
      (fun x y h => (dartEquiv _).injective (Fin.ext h))]
    rfl
  rwa [hf] at h

/-- **The tables of the data are the tables of the map.** -/
theorem mapTables_eq :
    mapTables c.raw = (numericSuccessorTable (componentMap c).rotation,
      numericSuccessorTable (componentMap c).pairing) := by
  unfold mapTables
  congr 1
  · rw [rotationTable, dartNumbers_eq, List.map_ofFn]
    unfold numericSuccessorTable
    congr 1
    funext d
    simp only [Function.comp_apply]
    obtain ⟨a, rfl⟩ := (dartEquiv c.graph.edges.length).surjective d
    rw [lookup_of_mem (successorPairs_keys_nodup c) (successorPairs_mem c a), componentMap_rotation]
  · rw [pairingTable, flatMap_pair_eq_ofFn]
    unfold numericSuccessorTable
    congr 1
    funext d
    obtain ⟨a, rfl⟩ := (dartEquiv c.graph.edges.length).surjective d
    rw [componentMap_pairing, dartEquiv_reverse]
    obtain ⟨e, b⟩ := a
    cases b <;> simp [dartEquiv, dartIndex]; omega

/-! ### Connectivity -/

theorem eqvGen_of_sameCycle {a b : Dart (Fin c.graph.edges.length)}
    (h : c.rotation.rotation.SameCycle a b) :
    Relation.EqvGen (componentMap c).ComponentStep (dartEquiv _ a) (dartEquiv _ b) := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => exact Relation.EqvGen.refl _
  | succ n ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ (Or.inl ?_))
    rw [componentMap_rotation, pow_succ', Equiv.Perm.mul_apply]

/-- **The map of a component with an edge is connected.** -/
theorem componentMap_connected (_hm : 0 < c.graph.edges.length) : (componentMap c).Connected := by
  intro s t
  rw [MapCode.mem_reachableFrom_iff_eqvGen _ (componentMap_wellFormed c)]
  set G := codeGraph c.graph c.valid
  let E := Relation.EqvGen (componentMap c).ComponentStep
  let P : Fin c.graph.vertices → Fin c.graph.vertices → Prop := fun u v =>
    u = v ∨ ((∃ a, (G.dartPair a).1 = u) ∧ (∃ b, (G.dartPair b).1 = v) ∧
      ∀ a b, (G.dartPair a).1 = u → (G.dartPair b).1 = v → E (dartEquiv _ a) (dartEquiv _ b))
  have hsame : ∀ a b, (G.dartPair a).1 = (G.dartPair b).1 → E (dartEquiv _ a) (dartEquiv _ b) :=
    fun a b h => eqvGen_of_sameCycle c (rotation_sameCycle c.rotation h)
  have hP : ∀ u v, G.componentSetoid Finset.univ u v → P u v := by
    intro u v h
    induction h with
    | rel u v h =>
      obtain ⟨e, -, rfl, rfl⟩ := h
      refine Or.inr ⟨⟨(e, true), rfl⟩, ⟨(e, false), rfl⟩, fun a b ha hb => ?_⟩
      refine Relation.EqvGen.trans _ _ _ (hsame a (e, true) ha) ?_
      refine Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr ?_))
          (hsame (e, false) b hb.symm)
      rw [componentMap_pairing]
      rfl
    | refl => exact Or.inl rfl
    | symm u v _ ih =>
      rcases ih with h | ⟨hu, hv, h⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hv, hu, fun a b ha hb => Relation.EqvGen.symm _ _ (h b a hb ha)⟩
    | trans u v w _ _ ih₁ ih₂ =>
      rcases ih₁ with rfl | ⟨hu, ⟨d, hd⟩, h₁⟩
      · exact ih₂
      rcases ih₂ with rfl | ⟨-, hw, h₂⟩
      · exact Or.inr ⟨hu, ⟨d, hd⟩, h₁⟩
      exact Or.inr ⟨hu, hw, fun a b ha hb => Relation.EqvGen.trans _ _ _ (h₁ a d ha hd)
          (h₂ d b hd hb)⟩
  obtain ⟨a, rfl⟩ := (dartEquiv c.graph.edges.length).surjective s
  obtain ⟨b, rfl⟩ := (dartEquiv c.graph.edges.length).surjective t
  rcases hP _ _ (c.connected (G.dartPair a).1 (G.dartPair b).1) with h | ⟨-, -, h⟩
  · exact hsame a b h
  · exact h a b rfl rfl

end SymPlGH.Paper.Witnesses
