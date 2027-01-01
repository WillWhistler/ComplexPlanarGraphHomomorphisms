module

public import SymPlGH.Structure.Primary.PlaneNetworkValue
public import SymPlGH.Structure.Primary.CornerLinks

/-!
# Field networks and their corner links

See Section 10. A field network is a bipartite plane network of old vertices (the ports
and the private old vertices) and midpoints, with half-edges from the midpoints to the old
vertices. The network of the operator `L` has one midpoint on every edge of `L` with two
half-edges to its two ends; the networks of a section of a moment have the columns as
midpoints. It is given by rotation rows of the graph with an apex joined to the ports, with
Euler measure zero and the ports in order around the apex.

The corner links of the text are the rim of `StarCentres` around all old
vertices: one link between the midpoints of every two consecutive half-edges at an old vertex.
At a port the two links through the exterior gap end at the apex and are dropped.

* `FieldNetwork n`: the data.
* `FieldNetwork.centres`: the old vertices as independent star centres.
* `FieldNetwork.linkGraph`, `FieldNetwork.linkRows`, `FieldNetwork.linkRows_plane`: the graph
  with the links and its rows.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Structure.Primary

open SymPlGH SymPlGH.TwoSorted PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Bridge.RotationContour
open scoped BigOperators

/-- An old vertex among all vertices of a subdivided network. -/
def oldVertex {n : ℕ} {V M : Type} : Fin n ⊕ V → Fin n ⊕ (V ⊕ M) := Sum.map id Sum.inl

/-- The source of a half-edge: its midpoint. -/
def halfSrc {n : ℕ} {V M H : Type} (mid : H → M) (h : H) : Fin n ⊕ (V ⊕ M) := .inr (.inr (mid h))

/-- The target of a half-edge: its old vertex. -/
def halfDst {n : ℕ} {V M H : Type} (old : H → Fin n ⊕ V) (h : H) : Fin n ⊕ (V ⊕ M) :=
  oldVertex (old h)

/-- **A field network** (for Lemma 10.4): a bipartite plane network of old vertices
(the ports and the private old vertices) and midpoints, with half-edges from midpoints to old
vertices. For the network of the operator `L` the midpoints subdivide its edges and have two
half-edges each. It is given by rotation rows of the graph with an apex joined to the ports,
with Euler measure zero and the ports in order around the apex. -/
structure FieldNetwork (n : ℕ) where
  V : Type
  M : Type
  H : Type
  [finV : Fintype V]
  [finM : Fintype M]
  [finH : Fintype H]
  [decV : DecidableEq V]
  [decM : DecidableEq M]
  [decH : DecidableEq H]
  mid : H → M
  old : H → Fin n ⊕ V
  rows : RotationRows (apexGraph (halfSrc (V := V) mid) (halfDst (M := M) old))
  plane : (rotationSystem rows).planarEulerMeasure = 0
  apexRow : rows.row none ~r List.ofFn (fun i => ((Sum.inl i : Fin n ⊕ H), true))

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n)

attribute [instance] FieldNetwork.finV FieldNetwork.finM FieldNetwork.finH FieldNetwork.decV
  FieldNetwork.decM FieldNetwork.decH

/-- The subdivided graph with its apex. -/
abbrev graph := apexGraph (halfSrc (V := N.V) N.mid) (halfDst (M := N.M) N.old)

/-- An old vertex (a port or a private old vertex). -/
def IsOld (u : Option (Fin n ⊕ (N.V ⊕ N.M))) : Prop := ∃ w : Fin n ⊕ N.V, u = some (oldVertex w)

/-- Edges do not start at old vertices. -/
theorem src_not_old (e : Fin n ⊕ N.H) : ¬ N.IsOld (N.graph.src e) := by
  rintro ⟨w, hw⟩
  rcases e with i | p
  · cases hw
  · rcases w with i | v <;> cases hw

/-- Every edge of a field network ends at an old vertex. -/
theorem dst_old_or_none (e : Fin n ⊕ N.H) : N.IsOld (N.graph.dst e) := by
  rcases e with i | p
  · exact ⟨.inl i, rfl⟩
  · exact ⟨N.old p, rfl⟩

/-- **The old vertices are independent star centres.** -/
abbrev centres : StarCentres N.graph where
  selected := N.IsOld
  independent d := by
    rcases d with ⟨e, b⟩
    cases b
    · intro _ h
      exact N.src_not_old e h
    · intro h _
      exact N.src_not_old e h

/-- The graph with the corner links. -/
abbrev linkGraph := (N.centres).graph N.rows

/-- If every vertex and every midpoint has a half-edge, every vertex of the network graph is the
    end of some dart. -/
theorem incident (nPos : 0 < n) (degree : ∀ v : N.V, ∃ h : N.H, N.old h = .inr v)
    (midDegree : ∀ μ : N.M, ∃ h : N.H, N.mid h = μ)
    (u : Option (Fin n ⊕ (N.V ⊕ N.M))) : ∃ d : Dart (Fin n ⊕ N.H), (N.graph.dartPair d).1 = u := by
  rcases u with _ | (i | (v | μ))
  · exact ⟨(.inl ⟨0, nPos⟩, true), rfl⟩
  · exact ⟨(.inl i, false), rfl⟩
  · obtain ⟨p, hp⟩ := degree v
    refine ⟨(.inr p, false), ?_⟩
    change some (halfDst N.old p) = _
    simp [halfDst, hp, oldVertex]
  · obtain ⟨p, hp⟩ := midDegree μ
    refine ⟨(.inr p, true), ?_⟩
    change some (halfSrc N.mid p) = _
    simp [halfSrc, hp]

end FieldNetwork

/-- Being an old vertex of a field network is decidable. -/
instance FieldNetwork.instIsOldDecidable {n : ℕ} (N : FieldNetwork n) : DecidablePred N.IsOld :=
  fun _ => Classical.propDecidable _

/-- Darts of the link graph of a field network have decidable equality. -/
instance FieldNetwork.instLinkDartDecidableEq {n : ℕ} (N : FieldNetwork n) :
    DecidableEq (Dart ((Fin n ⊕ N.H) ⊕ N.centres.Spoke)) :=
  fun a b => instDecidableEqProd a b

/-- The rows of the graph with the corner links. -/
def FieldNetwork.linkRows {n : ℕ} (N : FieldNetwork n) (nPos : 0 < n)
    (degree : ∀ v : N.V, ∃ h : N.H, N.old h = .inr v) (midDegree : ∀ μ : N.M, ∃ h : N.H, N.mid h = μ) :
    RotationRows N.linkGraph :=
  RimRows.rimRows N.centres N.rows (N.incident nPos degree midDegree)

/-- The link rows of a field network have planar Euler measure zero. -/
theorem FieldNetwork.linkRows_plane {n : ℕ} (N : FieldNetwork n) (nPos : 0 < n)
    (degree : ∀ v : N.V, ∃ h : N.H, N.old h = .inr v) (midDegree : ∀ μ : N.M, ∃ h : N.H, N.mid h = μ) :
    (rotationSystem (N.linkRows nPos degree midDegree)).planarEulerMeasure = 0 :=
  RimRows.rimRows_plane N.centres N.rows (N.incident nPos degree midDegree) N.plane

namespace FieldNetwork

variable {n : ℕ} (N : FieldNetwork n)

/-- The dart of the designated edge to port `i`, at the apex. -/
abbrev outerDart (i : Fin n) : Dart (Fin n ⊕ N.H) := (.inl i, true)

/-- Outer darts are Peripheral. -/
theorem outerDart_peripheral (i : Fin n) : (N.centres.rim N.rows).Peripheral (N.outerDart i) :=
  ⟨.inl i, rfl⟩

/-- The rotation moves each outer dart to the next. -/
theorem rows_rotation_outer (i : Fin n) (h : i.val + 1 < n) :
    N.rows.rotation (N.outerDart i) = N.outerDart ⟨i.val + 1, h⟩ := by
  rw [RotationRows.rotation_apply]
  change (N.rows.row none).formPerm (N.outerDart i) = _
  have nodup : (List.ofFn fun j : Fin n => ((Sum.inl j : Fin n ⊕ N.H), true)).Nodup := by
    rw [List.nodup_ofFn]
    intro a b hab
    simpa using hab
  rw [List.formPerm_eq_of_isRotated (N.rows.nodup none) N.apexRow]
  have get := List.formPerm_apply_lt_getElem _ nodup i.val (by simpa using h)
  simpa using get

/-- Three rim rotation steps lead from one designated dart at the apex to the next. -/
theorem rim_rotation_three (i : Fin n) (h : i.val + 1 < n) :
    ((N.centres.rim N.rows).rotation ^ 3) ((N.centres.rim N.rows).old (N.outerDart i)) =
      (N.centres.rim N.rows).old (N.outerDart ⟨i.val + 1, h⟩) := by
  set R := N.centres.rim N.rows
  have p1 := R.rotation_old_near (N.outerDart_peripheral i)
  have next := N.rows_rotation_outer i h
  simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply]
  rw [p1, R.rotation_incoming]
  have back : (rotationSystem N.rows).right ((rotationSystem N.rows).right (N.outerDart i)) = N.outerDart i := rfl
  simp only [back]
  change R.rotation (R.firstAt (N.rows.rotation (N.outerDart i))) = _
  rw [next]
  have near := N.outerDart_peripheral ⟨i.val + 1, h⟩
  simp only [SymPlGH.Source.Permutation.StarRim.firstAt]
  rw [dite_eq_left_of_eq_true (eq_true near), R.rotation_outgoing]
  rfl

variable (nPos : 0 < n) (degree : ∀ v : N.V, ∃ h : N.H, N.old h = .inr v)
  (midDegree : ∀ μ : N.M, ∃ h : N.H, N.mid h = μ)

/-- The designated dart at the apex in the graph with links. -/
abbrev linkOuter (i : Fin n) : Dart ((Fin n ⊕ N.H) ⊕ N.centres.Spoke) := (.inl (.inl i), true)

/-- Powers of the link rotation agree with the rim rotation. -/
theorem linkRows_pow (k : ℕ) (d : Dart ((Fin n ⊕ N.H) ⊕ N.centres.Spoke)) :
    RimRows.index N.centres N.rows (((N.linkRows nPos degree midDegree).rotation ^ k) d) =
      ((N.centres.rim N.rows).rotation ^ k) (RimRows.index N.centres N.rows d) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      change RimRows.index N.centres N.rows ((RimRows.rimRows N.centres N.rows _).rotation _) = _
      rw [RimRows.rimRows_rotation, RimRows.rotation_step]

/-- Three link rotations move to the next outer dart. -/
theorem linkRows_step (i : Fin n) (h : i.val + 1 < n) :
    ((N.linkRows nPos degree midDegree).rotation ^ 3) (N.linkOuter i) = N.linkOuter ⟨i.val + 1, h⟩ := by
  apply (RimRows.index N.centres N.rows).injective
  rw [linkRows_pow]
  exact N.rim_rotation_three i h

/-- Three darts at the apex for every port: the designated dart and the two links through
the exterior gap. -/
def apexDart (p : Fin 3 × Fin n) : Dart ((Fin n ⊕ N.H) ⊕ N.centres.Spoke) :=
  match p.1 with
  | 0 => N.linkOuter p.2
  | 1 => (RimRows.index N.centres N.rows).symm
      ((N.centres.rim N.rows).incoming ⟨(rotationSystem N.rows).right (N.outerDart p.2),
        N.outerDart_peripheral p.2⟩)
  | 2 => (RimRows.index N.centres N.rows).symm
      ((N.centres.rim N.rows).outgoing ⟨(rotationSystem N.rows).right (N.outerDart p.2),
        N.outerDart_peripheral p.2⟩)

/-- The apex dart map is injective. -/
theorem apexDart_injective : Function.Injective N.apexDart := by
  rintro ⟨a, i⟩ ⟨b, j⟩ h
  have key := congrArg (RimRows.index N.centres N.rows) h
  fin_cases a <;> fin_cases b <;>
    simp [apexDart, linkOuter, RimRows.index] at key ⊢ <;>
    first
    | exact key
    | (have := congrArg Subtype.val key; simpa [outerDart] using this)

/-- Apex darts start at the apex. -/
theorem apexDart_host (p : Fin 3 × Fin n) : (N.linkGraph.dartPair (N.apexDart p)).1 = none := by
  obtain ⟨a, i⟩ := p
  fin_cases a
  · rfl
  · simp only [apexDart]
    rw [RimRows.host_read, Equiv.apply_symm_apply]
    rfl
  · simp only [apexDart]
    rw [RimRows.host_read, Equiv.apply_symm_apply]
    rfl

/-- The apex row has at least `3 n` darts. -/
theorem apexRow_length : 3 * n ≤ ((N.linkRows nPos degree midDegree).row none).length := by
  have nodup := (N.linkRows nPos degree midDegree).nodup none
  have sub : Finset.univ.image N.apexDart ⊆ ((N.linkRows nPos degree midDegree).row none).toFinset := by
    intro d hd
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hd
    exact List.mem_toFinset.mpr (((N.linkRows nPos degree midDegree).mem none _).mpr (N.apexDart_host p))
  have card := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ N.apexDart_injective, List.toFinset_card_of_nodup nodup] at card
  simpa using card

/-- **The ports in order on the apex of the graph with links.** -/
theorem linkRows_sublist :
    ∃ k, (List.ofFn N.linkOuter).Sublist (((N.linkRows nPos degree midDegree).row none).rotate k) :=
  sublist_of_iterates (N.linkRows nPos degree midDegree) none N.linkOuter 3 (by norm_num)
    (fun _ => rfl) (N.linkRows_step nPos degree midDegree) (N.apexRow_length nPos degree midDegree)

/-- A dart at an old vertex has its other end at the apex or at a midpoint. -/
theorem far_of_old (d : Dart (Fin n ⊕ N.H)) (hd : N.IsOld (N.graph.dartPair d).1) :
    (N.graph.dartPair (PlanarHom.PlanarityLRRealization.reversePerm _ d)).1 = none ∨
      ∃ μ, (N.graph.dartPair (PlanarHom.PlanarityLRRealization.reversePerm _ d)).1 = some (.inr (.inr μ)) := by
  obtain ⟨e, b⟩ := d
  rcases e with i | p <;> cases b
  · exact .inl rfl
  · exact absurd hd (N.src_not_old (.inl i))
  · exact .inr ⟨N.mid p, rfl⟩
  · exact absurd hd (N.src_not_old (.inr p))

/-- The ends of a link edge that avoid the apex are midpoints. -/
theorem link_src (a : N.centres.Spoke) (h : N.linkGraph.src (.inr a) ≠ none) :
    ∃ μ, N.linkGraph.src (.inr a) = some (.inr (.inr μ)) := by
  rcases N.far_of_old a.val a.property with h' | h'
  · exact absurd h' h
  · exact h'

/-- A spoke of the link graph with a target ends at a midpoint. -/
theorem link_dst (a : N.centres.Spoke) (h : N.linkGraph.dst (.inr a) ≠ none) :
    ∃ μ, N.linkGraph.dst (.inr a) = some (.inr (.inr μ)) := by
  have old : N.IsOld (N.graph.dartPair (N.rows.rotation a.val)).1 := by
    have := N.rows.next_host a.val
    rw [RotationRows.rotation_apply, this]
    exact a.property
  rcases N.far_of_old _ old with h' | h'
  · exact absurd h' h
  · exact h'

end FieldNetwork

end SymPlGH.Structure.Primary
