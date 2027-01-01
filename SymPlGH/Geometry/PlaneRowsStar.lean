module

public import SymPlGH.Geometry.PlaneRows
public import SymPlGH.Source.GeneratedComponentEulerSurgery
public import PlanarHom.ListRotationFilterTransport
public import SymPlGH.Problem.StoredRotationRowCuts

/-!
# Joining components of plane rotation rows at a new vertex

Let `R` be plane rows of a multigraph `G`, let `w` be a vertex without darts
and `r 0, …, r (c - 1)` vertices with darts in pairwise different components.
Adding the edges `w — r j` keeps the rows plane (`starRows_plane`): the new
darts at `r j` come first in its row, the row of `w` lists them in order.

The proof is on the two-permutation system: the new edges form a separate
plane system of `c` disjoint edges; every rotation transposition that inserts
a new dart joins two different components, which keeps the Euler potential
(`eulerPotential_swapLeft_eq_of_not_connected`). Components are separated by
labels constant along both generators.
-/

@[expose] public section

noncomputable section
set_option linter.unusedSectionVars false

namespace SymPlGH.StarInsertion

open PlanarHom PlanarHom.MultiGraph PlanarHom.MultiGraph.Kasteleyn
open PlanarHom.PlanarityLRRealization SymPlGH.Source SymPlGH.Source.Permutation
open SymPlGH.Bridge.RotationContour
open scoped Classical

/-! ### Labels and chains of rotation transpositions -/

section Chain

variable {α : Type} [Fintype α] [DecidableEq α]

/-- A labelling constant along both generators of a system. -/
def Respects (S : PermutationSystem α) (L : α → ℕ) : Prop :=
  (∀ a, L (S.left a) = L a) ∧ ∀ a, L (S.right a) = L a

/-- A labelling respecting a permutation system is constant on connected darts. -/
theorem Respects.connected {S : PermutationSystem α} {L : α → ℕ} (h : Respects S L) {a b : α}
    (hc : S.Connected a b) : L a = L b := by
  induction hc with
  | rel x y step =>
    rcases step with s | s
    · change S.left x = y at s; rw [← s, h.1]
    · change S.right x = y at s; rw [← s, h.2]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Merge the class of `b` into the class of `a`. -/
def merge (L : α → ℕ) (a b : α) : α → ℕ := fun d => if L d = L b then L a else L d

/-- Composing a respecting labelling with any function gives a respecting labelling. -/
theorem Respects.of_comp {S : PermutationSystem α} {L : α → ℕ} (h : Respects S L) (f : ℕ → ℕ) :
    Respects S (f ∘ L) :=
  ⟨fun a => by simp [h.1 a], fun a => by simp [h.2 a]⟩

/-- Merging the labels of `a` and `b` respects the system with their left successors swapped. -/
theorem Respects.swapLeft {S : PermutationSystem α} {L : α → ℕ} (h : Respects S L) (a b : α) :
    Respects (S.swapLeft a b) (merge L a b) := by
  have factor : merge L a b = (fun n => if n = L b then L a else n) ∘ L := rfl
  have h' := factor ▸ h.of_comp (fun n => if n = L b then L a else n)
  refine ⟨fun d => ?_, fun d => h'.2 d⟩
  change merge L a b (Equiv.swap a b (S.left d)) = merge L a b d
  have key : ∀ z, merge L a b (Equiv.swap a b z) = merge L a b z := by
    intro z
    rcases eq_or_ne z a with rfl | hza
    · simp [merge]
    rcases eq_or_ne z b with rfl | hzb
    · simp [merge]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  rw [key]
  exact h'.1 d

/-- Apply rotation transpositions in order. -/
def swapChain (S : PermutationSystem α) : List (α × α) → PermutationSystem α
  | [] => S
  | p :: ps => swapChain (S.swapLeft p.1 p.2) ps

/-- Each transposition joins two classes of the labelling as merged so far. -/
def Good : (α → ℕ) → List (α × α) → Prop
  | _, [] => True
  | L, p :: ps => L p.1 ≠ L p.2 ∧ Good (merge L p.1 p.2) ps

/-- A chain of swaps keeps the Euler potential. -/
theorem eulerPotential_swapChain (S : PermutationSystem α) (L : α → ℕ) (h : Respects S L)
    (ps : List (α × α)) (good : Good L ps) :
    (swapChain S ps).eulerPotential = S.eulerPotential := by
  induction ps generalizing S L with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ne, good⟩ := good
    change (swapChain (S.swapLeft p.1 p.2) ps).eulerPotential = _
    rw [ih _ _ (h.swapLeft p.1 p.2) good]
    exact S.eulerPotential_swapLeft_eq_of_not_connected (fun hc => ne (h.connected hc))

/-- A chain of swaps keeps the right permutation. -/
theorem swapChain_right (S : PermutationSystem α) (ps : List (α × α)) :
    (swapChain S ps).right = S.right := by
  induction ps generalizing S with
  | nil => rfl
  | cons p ps ih => exact (ih _).trans rfl

/-- A chain of swaps multiplies the left permutation by the product of the swaps. -/
theorem swapChain_left (S : PermutationSystem α) (ps : List (α × α)) :
    (swapChain S ps).left = (ps.reverse.map fun p => Equiv.swap p.1 p.2).prod * S.left := by
  induction ps generalizing S with
  | nil => simp [swapChain]
  | cons p ps ih =>
    change (swapChain (S.swapLeft p.1 p.2) ps).left = _
    rw [ih]
    simp [PermutationSystem.swapLeft, mul_assoc]

section Swaps

variable {c : ℕ} (f g : Fin c → α) (hf : Function.Injective f) (hg : Function.Injective g)
  (hfg : ∀ i j, f i ≠ g j)

/-- A product of disjoint swaps fixes points outside them. -/
theorem prod_swaps_fix (l : List (Fin c)) (z : α) (hz : ∀ j ∈ l, z ≠ f j ∧ z ≠ g j) :
    (l.map fun j => Equiv.swap (f j) (g j)).prod z = z := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [ih (fun j hj => hz j (List.mem_cons_of_mem _ hj))]
    exact Equiv.swap_apply_of_ne_of_ne (hz i List.mem_cons_self).1 (hz i List.mem_cons_self).2

include hf hg hfg in
/-- A product of disjoint swaps sends each first point to its partner. -/
theorem prod_swaps_left (l : List (Fin c)) (nd : l.Nodup) (j : Fin c) (hj : j ∈ l) :
    (l.map fun j => Equiv.swap (f j) (g j)).prod (f j) = g j := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at nd
    rcases eq_or_ne j i with rfl | hji
    · rw [prod_swaps_fix f g l (f j) (fun k hk => ⟨fun e => nd.1 (hf e ▸ hk), hfg _ _⟩)]
      exact Equiv.swap_apply_left _ _
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
      rw [ih nd.2 hj']
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hfg _ _ e.symm) (fun e => hji (hg e))

include hf hg hfg in
/-- A product of disjoint swaps sends each second point to its partner. -/
theorem prod_swaps_right (l : List (Fin c)) (nd : l.Nodup) (j : Fin c) (hj : j ∈ l) :
    (l.map fun j => Equiv.swap (f j) (g j)).prod (g j) = f j := by
  induction l with
  | nil => simp at hj
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
    rw [List.nodup_cons] at nd
    rcases eq_or_ne j i with rfl | hji
    · rw [prod_swaps_fix f g l (g j) (fun k hk => ⟨fun e => hfg _ _ e.symm, fun e => nd.1 (hg e ▸ hk)⟩)]
      exact Equiv.swap_apply_right _ _
    · have hj' : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
      rw [ih nd.2 hj']
      exact Equiv.swap_apply_of_ne_of_ne (fun e => hji (hf e)) (hfg _ _)

end Swaps

end Chain

/-! ### A plane system of disjoint edges -/

section Edges

open unitInterval

/-- `c` disjoint edges. -/
def edgesGraph (c : ℕ) : MultiGraph (Fin c ⊕ Fin c) (Fin c) where
  src := Sum.inl
  dst := Sum.inr

/-- The graph of isolated edges is planar. -/
theorem edgesGraph_planar (c : ℕ) : (edgesGraph c).Planar := by
  let point : Fin c ⊕ Fin c → Plane := Sum.elim (fun j => ((j : ℝ), 0)) (fun j => ((j : ℝ), 1))
  have point_injective : Function.Injective point := by
    rintro (a | a) (b | b) h <;> simp [point, Prod.ext_iff] at h
    · exact congrArg Sum.inl (Fin.ext (by exact_mod_cast h))
    · exact congrArg Sum.inr (Fin.ext (by exact_mod_cast h))
  let curve : Fin c → C(I, Plane) := fun j => ⟨fun t => ((j : ℝ), (t : ℝ)), by fun_prop⟩
  refine ⟨{
    point := point
    point_injective := point_injective
    curve := curve
    curve_zero := fun j => by simp [curve, point, edgesGraph]
    curve_one := fun j => by simp [curve, point, edgesGraph]
    interior_injective := fun e e' s t _ _ h => ?_
    interior_avoids := fun e t ht v => ?_ }⟩
  · simp only [curve, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    exact ⟨Fin.ext (by exact_mod_cast h.1), Subtype.ext h.2⟩
  · intro h
    rcases v with v | v
    · simp only [curve, point, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq] at h
      exact absurd h.2 (ne_of_gt ht.1)
    · simp only [curve, point, ContinuousMap.coe_mk, Sum.elim_inr, Prod.mk.injEq] at h
      exact absurd h.2 (ne_of_lt ht.2)

/-- The two-permutation system of `c` disjoint edges. -/
def edgeSystem (c : ℕ) : PermutationSystem (Dart (Fin c)) := ⟨1, reversePerm (Fin c)⟩

/-- The isolated edge system has Euler measure zero. -/
theorem edgeSystem_planarEulerMeasure (c : ℕ) : (edgeSystem c).planarEulerMeasure = 0 := by
  obtain ⟨R, hR⟩ := exists_planeRows (edgesGraph c) (edgesGraph_planar c)
  have hrot : R.rotation = 1 := by
    apply Equiv.ext
    intro d
    rw [RotationRows.rotation_apply]
    have single : R.row ((edgesGraph c).dartPair d).1 = [d] := by
      have mem := (R.mem _ d).mpr rfl
      have all : ∀ x ∈ R.row ((edgesGraph c).dartPair d).1, x = d := by
        intro x hx
        have hx' := (R.mem _ x).mp hx
        rcases x with ⟨i, bi⟩; rcases d with ⟨j, bj⟩
        cases bi <;> cases bj <;> simp [MultiGraph.dartPair, edgesGraph] at hx' ⊢ <;> exact hx'
      have hrep := List.eq_replicate_iff.mpr ⟨rfl, all⟩
      have nd := R.nodup ((edgesGraph c).dartPair d).1
      rw [hrep, List.nodup_replicate] at nd
      have pos : 0 < (R.row ((edgesGraph c).dartPair d).1).length := List.length_pos_of_mem mem
      rw [hrep, show (R.row ((edgesGraph c).dartPair d).1).length = 1 by omega]
      rfl
    rw [single]; simp
  have : rotationSystem R = edgeSystem c := by
    simp [rotationSystem, edgeSystem, hrot]
  rw [← this]; exact hR

end Edges

/-! ### Merging along lists of pairs -/

section Lists

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The labelling after merging along a list of pairs. -/
def mergeAll : (α → ℕ) → List (α × α) → α → ℕ
  | L, [] => L
  | L, p :: ps => mergeAll (merge L p.1 p.2) ps

/-- A good list of merges stays good when appended. -/
theorem good_append (L : α → ℕ) (l₁ l₂ : List (α × α)) (h₁ : Good L l₁) (h₂ : Good (mergeAll L l₁) l₂) :
    Good L (l₁ ++ l₂) := by
  induction l₁ generalizing L with
  | nil => exact h₂
  | cons p ps ih => exact ⟨h₁.1, ih _ h₁.2 h₂⟩

/-- Merging along a concatenation merges in turn. -/
theorem mergeAll_append (L : α → ℕ) (l₁ l₂ : List (α × α)) :
    mergeAll L (l₁ ++ l₂) = mergeAll (mergeAll L l₁) l₂ := by
  induction l₁ generalizing L with
  | nil => rfl
  | cons p ps ih => exact ih _

/-- Pairs whose `2n` labels are pairwise distinct are good; merging along them
moves the class of each second entry to the class of its first entry and keeps
every other class. -/
theorem good_disjoint (L : α → ℕ) (l : List (α × α))
    (distinct : ((l.flatMap fun p => [p.1, p.2]).map L).Nodup) :
    Good L l ∧ (∀ d, (∀ q ∈ l, L d ≠ L q.2) → mergeAll L l d = L d) ∧
      ∀ q ∈ l, ∀ d, L d = L q.2 → mergeAll L l d = L q.1 := by
  induction l generalizing L with
  | nil => simp [Good, mergeAll]
  | cons p l ih =>
    have e : ((p :: l).flatMap fun p => [p.1, p.2]).map L =
        L p.1 :: L p.2 :: (l.flatMap fun p => [p.1, p.2]).map L := by simp
    rw [e, List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at distinct
    obtain ⟨⟨h12, h1m⟩, h2m, rest⟩ := distinct
    have h2l : ∀ x ∈ l.flatMap (fun p => [p.1, p.2]), L x ≠ L p.2 :=
      fun x hx e => h2m (List.mem_map.mpr ⟨x, hx, e⟩)
    have h1l : ∀ x ∈ l.flatMap (fun p => [p.1, p.2]), L x ≠ L p.1 :=
      fun x hx e => h1m (List.mem_map.mpr ⟨x, hx, e⟩)
    have hne : L p.1 ≠ L p.2 := h12
    have keepIn : ∀ x ∈ l.flatMap (fun p => [p.1, p.2]), merge L p.1 p.2 x = L x := by
      intro x hx
      simp only [merge]
      rw [ite_eq_right_iff.mpr (fun e => absurd e (h2l x hx))]
    have hmap : ((l.flatMap fun p => [p.1, p.2]).map (merge L p.1 p.2)) =
        ((l.flatMap fun p => [p.1, p.2]).map L) :=
      List.map_congr_left keepIn
    obtain ⟨good, fixes, moves⟩ := ih (merge L p.1 p.2) (by rw [hmap]; exact rest)
    have mem1 : ∀ q ∈ l, q.1 ∈ l.flatMap (fun p => [p.1, p.2]) :=
      fun q hq => List.mem_flatMap.mpr ⟨q, hq, by simp⟩
    have mem2 : ∀ q ∈ l, q.2 ∈ l.flatMap (fun p => [p.1, p.2]) :=
      fun q hq => List.mem_flatMap.mpr ⟨q, hq, by simp⟩
    refine ⟨⟨hne, good⟩, fun d hd => ?_, fun q hq d hdq => ?_⟩
    · change mergeAll (merge L p.1 p.2) l d = L d
      have hd2 : L d ≠ L p.2 := hd p List.mem_cons_self
      have hm : merge L p.1 p.2 d = L d := by simp [merge, hd2]
      rw [fixes d (fun q hq => by rw [hm, keepIn _ (mem2 q hq)]; exact hd q (List.mem_cons_of_mem _ hq)), hm]
    · change mergeAll (merge L p.1 p.2) l d = L q.1
      rcases List.mem_cons.mp hq with rfl | hq
      · have hm : merge L q.1 q.2 d = L q.1 := by simp [merge, hdq]
        rw [fixes d (fun q' hq' => by
          rw [hm, keepIn _ (mem2 q' hq')]
          exact fun e => h1l q'.2 (mem2 q' hq') e.symm), hm]
      · have hm : merge L p.1 p.2 d = L d := by
          simp only [merge]
          rw [ite_eq_right_iff.mpr (fun e => absurd (hdq.symm.trans e) (h2l q.2 (mem2 q hq)))]
        rw [moves q hq d (by rw [hm, keepIn _ (mem2 q hq)]; exact hdq), keepIn _ (mem1 q hq)]

/-- The transpositions of a cyclic row, innermost first. -/
def pairsOf : List α → List (α × α)
  | x :: y :: rest => pairsOf (y :: rest) ++ [(x, y)]
  | _ => []

/-- The product of the consecutive pair swaps is the cyclic permutation of the list. -/
theorem pairsOf_prod (l : List α) :
    ((pairsOf l).reverse.map fun p => Equiv.swap p.1 p.2).prod = l.formPerm := by
  induction l with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => simp [pairsOf]
    | cons y rest' =>
      simp only [pairsOf, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.map_cons, List.prod_cons, List.formPerm_cons_cons]
      rw [show pairsOf (y :: rest') = pairsOf (y :: rest') from rfl, ← ih]

/-- If the labels on `x :: rest` are distinct, its consecutive pairs form a good merge list, and
    merging along them gives the label of `x` to every dart whose label occurs in `rest`. -/
theorem good_pairsOf (L : α → ℕ) (x : α) (rest : List α) (nd : ((x :: rest).map L).Nodup) :
    Good L (pairsOf (x :: rest)) ∧
      ∀ d, mergeAll L (pairsOf (x :: rest)) d = if L d ∈ rest.map L then L x else L d := by
  induction rest generalizing x with
  | nil => simp [pairsOf, Good, mergeAll]
  | cons y rest' ih =>
    have nd' : ((y :: rest').map L).Nodup := (List.nodup_cons.mp nd).2
    have hx : L x ∉ (y :: rest').map L := (List.nodup_cons.mp nd).1
    have hy : L y ∉ rest'.map L := (List.nodup_cons.mp nd').1
    obtain ⟨good, formula⟩ := ih y nd'
    have Mx : mergeAll L (pairsOf (y :: rest')) x = L x := by
      rw [formula, ite_eq_right_iff]
      intro h; exact absurd (List.mem_cons_of_mem _ h) hx
    have My : mergeAll L (pairsOf (y :: rest')) y = L y := by
      rw [formula, ite_eq_right_iff]
      intro h; exact absurd h hy
    have hxy : L x ≠ L y := fun e => hx (e ▸ List.mem_cons_self)
    refine ⟨good_append _ _ _ good ⟨by rw [Mx, My]; exact hxy, trivial⟩, fun d => ?_⟩
    change mergeAll L (pairsOf (y :: rest') ++ [(x, y)]) d = _
    rw [mergeAll_append]
    change merge (mergeAll L (pairsOf (y :: rest'))) x y d = _
    simp only [merge, Mx, My, formula]
    by_cases h1 : L d ∈ rest'.map L
    · simp only [h1, ite_true, List.map_cons, List.mem_cons, or_true]
    · by_cases h2 : L d = L y
      · simp [h2]
      · simp [h1, h2]

end Lists

/-! ### The star rows -/

section Star

variable {W E0 : Type} [Fintype W] [Fintype E0] [DecidableEq W] [DecidableEq E0]
variable (G : MultiGraph W E0) (R : RotationRows G) (w : W) {c : ℕ} (r : Fin c → W)

/-- The graph with the new edges `w — r j`. -/
def starGraph : MultiGraph W (E0 ⊕ Fin c) where
  src := Sum.elim G.src fun _ => w
  dst := Sum.elim G.dst r

/-- An old dart. -/
def liftDart (d : Dart E0) : Dart (E0 ⊕ Fin c) := (.inl d.1, d.2)

/-- The end of the new edge `j` at `r j`. -/
def newX (j : Fin c) : Dart (E0 ⊕ Fin c) := (.inr j, false)

/-- The end of the new edge `j` at `w`. -/
def newY (j : Fin c) : Dart (E0 ⊕ Fin c) := (.inr j, true)

/-- The rows with the new edges. -/
def starRow (v : W) : List (Dart (E0 ⊕ Fin c)) :=
  (if v = w then List.ofFn newY else []) ++
    ((List.finRange c).filter fun j => r j = v).map newX ++ (R.row v).map liftDart

/-- Lifting darts to the star is injective. -/
theorem liftDart_injective : Function.Injective (liftDart (E0 := E0) (c := c)) := by
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  simp only [liftDart, Prod.mk.injEq, Sum.inl.injEq] at h
  rw [h.1, h.2]

/-- Lifted darts keep their hosts. -/
theorem host_liftDart (d : Dart E0) :
    ((starGraph G w r).dartPair (liftDart d)).1 = (G.dartPair d).1 := by
  rcases d with ⟨e, b⟩; cases b <;> rfl

variable (hw : ∀ d : Dart E0, (G.dartPair d).1 ≠ w) (hrw : ∀ j, r j ≠ w) (hr : Function.Injective r)

include hr in
/-- For an injective labelling, the indices with the same label as `j` are just `j`. -/
theorem filter_eq (j : Fin c) : ((List.finRange c).filter fun i => r i = r j) = [j] := by
  have : (List.finRange c).filter (fun i => r i = r j) = (List.finRange c).filter (fun i => i = j) := by
    apply List.filter_congr; intro i _; simp [hr.eq_iff]
  rw [this]
  have nd := (List.nodup_finRange c).filter (fun i => decide (i = j))
  have mem : j ∈ (List.finRange c).filter (fun i => decide (i = j)) := by simp
  have all : ∀ x ∈ (List.finRange c).filter (fun i => decide (i = j)), x = j := by simp
  have hrep := List.eq_replicate_iff.mpr ⟨rfl, all⟩
  rw [hrep, List.nodup_replicate] at nd
  have pos := List.length_pos_of_mem mem
  rw [hrep, show ((List.finRange c).filter (fun i => decide (i = j))).length = 1 by omega]
  rfl

include hw in
/-- The new centre has an empty row. -/
theorem row_w_nil : R.row w = [] := by
  rcases h : R.row w with _ | ⟨d, _⟩
  · rfl
  · exact absurd ((R.mem w d).mp (by rw [h]; exact List.mem_cons_self)) (hw d)

include hrw hr in
/-- In the star graph, the row at the ray endpoint `r j` is `newX j` followed by the lifted old row
    at `r j`. -/
theorem starRow_r (j : Fin c) : starRow G R w r (r j) = newX j :: (R.row (r j)).map liftDart := by
  simp [starRow, hrw j, filter_eq r hr j]

include hw hrw in
/-- The row of the centre in the star graph lists the new darts. -/
theorem starRow_w : starRow G R w r w = List.ofFn newY := by
  have : ((List.finRange c).filter fun j => r j = w) = [] := by
    rw [List.filter_eq_nil_iff]; intro j _; simpa using hrw j
  simp [starRow, this, row_w_nil G R w hw]

/-- The other rows of the star graph are the lifted rows. -/
theorem starRow_other (v : W) (hv : ∀ j, r j ≠ v) (hvw : v ≠ w) :
    starRow G R w r v = (R.row v).map liftDart := by
  have : ((List.finRange c).filter fun j => r j = v) = [] := by
    rw [List.filter_eq_nil_iff]; intro j _; simpa using hv j
  simp [starRow, this, hvw]

include hw hrw hr in
/-- **The star rows.** -/
def starRows : RotationRows (starGraph G w r) where
  row := starRow G R w r
  nodup v := by
    by_cases hvw : v = w
    · rw [hvw, starRow_w G R w r hw hrw]
      exact List.nodup_ofFn.mpr (fun i j h => by simpa [newY] using h)
    by_cases hv : ∃ j, r j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [starRow_r G R w r hrw hr j, List.nodup_cons]
      exact ⟨by simp [newX, liftDart], (R.nodup _).map liftDart_injective⟩
    · simp only [not_exists] at hv
      rw [starRow_other G R w r v hv hvw]
      exact (R.nodup _).map liftDart_injective
  mem v z := by
    rcases z with ⟨e | j, b⟩
    · have hz : ((Sum.inl e : E0 ⊕ Fin c), b) = liftDart (e, b) := rfl
      rw [hz, host_liftDart]
      simp only [starRow, List.mem_append, List.mem_map]
      constructor
      · rintro ((h | ⟨i, _, hi⟩) | ⟨d, hd, hdz⟩)
        · split_ifs at h <;> simp [newY, liftDart] at h
        · simp [newX, liftDart] at hi
        · rw [← liftDart_injective hdz]; exact (R.mem v d).mp hd
      · intro h
        exact Or.inr ⟨(e, b), (R.mem v _).mpr h, rfl⟩
    · cases b
      · change _ ↔ r j = v
        simp only [starRow, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · rintro ((h | ⟨i, hi, hiz⟩) | ⟨d, _, hdz⟩)
          · split_ifs at h <;> simp [newY] at h
          · simp only [newX, Prod.mk.injEq, Sum.inr.injEq, and_true] at hiz
            subst hiz; simpa using hi
          · simp [liftDart] at hdz
        · intro h
          exact Or.inl (Or.inr ⟨j, by simpa using h, rfl⟩)
      · change _ ↔ w = v
        simp only [starRow, List.mem_append, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · rintro ((h | ⟨i, _, hiz⟩) | ⟨d, _, hdz⟩)
          · split_ifs at h with hvw
            · exact hvw.symm
            · simp at h
          · simp [newX] at hiz
          · simp [liftDart] at hdz
        · rintro rfl
          exact Or.inl (Or.inl (by simp [List.mem_ofFn]; exact ⟨j, rfl⟩))

end Star

/-! ### The Euler measure of the star rows -/

section StarMeasure

variable {W E0 : Type} [Fintype W] [Fintype E0] [DecidableEq W] [DecidableEq E0]
variable (G : MultiGraph W E0) (R : RotationRows G) (w : W) {c : ℕ} (r : Fin c → W)
variable (hw : ∀ d : Dart E0, (G.dartPair d).1 ≠ w) (hrw : ∀ j, r j ≠ w) (hr : Function.Injective r)
variable (hne : ∀ j, R.row (r j) ≠ [])

/-- The first dart at `r j`. -/
def headDart (j : Fin c) : Dart E0 := (R.row (r j)).head (hne j)

/-- The head dart at `j` lies at the ray endpoint `r j`. -/
theorem host_headDart (j : Fin c) : (G.dartPair (headDart G R r hne j)).1 = r j :=
  (R.mem _ _).mp (List.head_mem _)

include hr in
/-- Head darts at different indices differ. -/
theorem headDart_eq_iff (d : Dart E0) (j : Fin c) (hd : (G.dartPair d).1 = r j) (i : Fin c) :
    d = headDart G R r hne i → i = j := by
  intro h
  apply hr
  rw [← host_headDart G R r hne i, ← h, hd]

/-- Old darts and the darts of the new edges. -/
def dartEquiv : Dart (E0 ⊕ Fin c) ≃ Dart E0 ⊕ Dart (Fin c) where
  toFun z := match z with
    | (.inl e, b) => .inl (e, b)
    | (.inr j, b) => .inr (j, b)
  invFun y := match y with
    | .inl (e, b) => (.inl e, b)
    | .inr (j, b) => (.inr j, b)
  left_inv z := by rcases z with ⟨e | j, b⟩ <;> rfl
  right_inv y := by rcases y with ⟨e, b⟩ | ⟨j, b⟩ <;> rfl

/-- The disjoint sum of the rotation system of the rows and the edge system of the `c` new edges. -/
abbrev sumSystem := PermutationSystem.sum (rotationSystem R) (edgeSystem c)

/-- The transpositions inserting the new darts at the vertices `r j`. -/
def attachPairs : List ((Dart E0 ⊕ Dart (Fin c)) × (Dart E0 ⊕ Dart (Fin c))) :=
  (List.finRange c).map fun j => (.inl (headDart G R r hne j), .inr (j, false))

/-- The row of the new vertex. -/
def rootList : List (Dart E0 ⊕ Dart (Fin c)) := List.ofFn fun j : Fin c => .inr (j, true)

/-- The rotation system obtained from the sum system by the swap chain that attaches the components
    at the new vertex. -/
def finalSystem : PermutationSystem (Dart E0 ⊕ Dart (Fin c)) :=
  swapChain (sumSystem G R (c := c)) (attachPairs G R r hne ++ pairsOf (rootList (E0 := E0)))

variable (lab : W → ℕ) (hlab : ∀ e, lab (G.src e) = lab (G.dst e)) (hlabr : ∀ j, lab (r j) = j)

/-- Component labels: the label of the host of an old dart, a fresh label for a new edge. -/
def initialLabel : Dart E0 ⊕ Dart (Fin c) → ℕ
  | .inl d => lab (G.dartPair d).1
  | .inr x => c + x.1.val

include hlab in
/-- The initial labelling respects the sum system. -/
theorem respects_initial : Respects (sumSystem G R (c := c)) (initialLabel G lab) := by
  constructor
  · rintro (d | x)
    · change lab (G.dartPair (R.rotation d)).1 = lab (G.dartPair d).1
      rw [RotationRows.rotation_host]
    · rfl
  · rintro (⟨e, b⟩ | ⟨j, b⟩)
    · change lab (G.dartPair (e, !b)).1 = lab (G.dartPair (e, b)).1
      cases b <;> simp [MultiGraph.dartPair, hlab]
    · rfl

include hlab hlabr hr in
/-- The final merge list is good. -/
theorem good_final : Good (initialLabel G lab)
    (attachPairs G R r hne ++ pairsOf (rootList (E0 := E0) (c := c))) := by
  have distinct : (((attachPairs G R r hne).flatMap fun p => [p.1, p.2]).map (initialLabel G lab)).Nodup := by
    have : ((attachPairs G R r hne).flatMap fun p => [p.1, p.2]).map (initialLabel G lab) =
        (List.finRange c).flatMap fun j => [j.val, c + j.val] := by
      simp only [attachPairs, List.flatMap_map, List.map_flatMap]
      exact congrArg (fun f => List.flatMap f (List.finRange c))
        (funext fun j => by simp [initialLabel, host_headDart, hlabr])
    rw [this, List.nodup_flatMap]
    refine ⟨fun j _ => by have := j.isLt; simp; omega, ?_⟩
    refine (List.nodup_finRange c).pairwise_of_forall_ne fun i _ j _ hij => ?_
    have hij' : i.val ≠ j.val := fun e => hij (Fin.ext e)
    intro x hx hx'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
    have := i.isLt; have := j.isLt
    omega
  obtain ⟨g1, _, moves⟩ := good_disjoint _ _ distinct
  refine good_append _ _ _ g1 ?_
  have hM : ∀ j : Fin c, mergeAll (initialLabel G lab) (attachPairs G R r hne) (.inr (j, true)) = j := by
    intro j
    have := moves (.inl (headDart G R r hne j), .inr (j, false))
      (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩) (.inr (j, true)) rfl
    rw [this]
    simp [initialLabel, host_headDart, hlabr]
  have labels : ((rootList (E0 := E0) (c := c)).map
      (mergeAll (initialLabel G lab) (attachPairs G R r hne))).Nodup := by
    have : (rootList (E0 := E0) (c := c)).map (mergeAll (initialLabel G lab) (attachPairs G R r hne)) =
        List.ofFn fun j : Fin c => (j : ℕ) := by
      simp [rootList, List.map_ofFn, Function.comp_def, hM]
    rw [this, List.nodup_ofFn]
    exact fun i j h => Fin.ext h
  revert labels
  rcases rootList (E0 := E0) (c := c) with _ | ⟨y, rest⟩
  · intro _; simp [pairsOf, Good]
  · intro labels
    exact (good_pairsOf _ y rest labels).1

include hr in
/-- The head dart map is injective. -/
theorem headDart_injective : Function.Injective (headDart G R r hne) := by
  intro i j h
  apply hr
  rw [← host_headDart G R r hne i, ← host_headDart G R r hne j, h]

/-- The product of the insertion transpositions. -/
abbrev attachProd : Equiv.Perm (Dart E0 ⊕ Dart (Fin c)) :=
  ((List.finRange c).reverse.map fun j =>
    Equiv.swap (Sum.inl (headDart G R r hne j) : Dart E0 ⊕ Dart (Fin c)) (.inr (j, false))).prod

/-- The left permutation of the final system is the root cycle times the attaching product times
    the left permutation of the sum system. -/
theorem finalSystem_left :
    (finalSystem G R r hne).left =
      (rootList (E0 := E0) (c := c)).formPerm * attachProd G R r hne * (sumSystem G R (c := c)).left := by
  have h : (attachPairs G R r hne).reverse.map (fun p => Equiv.swap p.1 p.2) =
      (List.finRange c).reverse.map fun j =>
        Equiv.swap (Sum.inl (headDart G R r hne j) : Dart E0 ⊕ Dart (Fin c)) (.inr (j, false)) := by
    simp [attachPairs, List.map_reverse]
  rw [finalSystem, swapChain_left, List.reverse_append, List.map_append, List.prod_append, pairsOf_prod, h]

/-- The right permutation of the final system equals that of the sum system. -/
theorem finalSystem_right : (finalSystem G R r hne).right = (sumSystem G R (c := c)).right :=
  swapChain_right _ _

include hr in
/-- The attachment sends a head dart to its new dart. -/
theorem attach_head (j : Fin c) :
    attachProd G R r hne (.inl (headDart G R r hne j)) = .inr (j, false) :=
  prod_swaps_left (fun j => (Sum.inl (headDart G R r hne j) : Dart E0 ⊕ Dart (Fin c)))
    (fun j => .inr (j, false)) (fun i j h => headDart_injective G R r hr hne (Sum.inl_injective h))
    (fun i j h => by simpa using h) (fun i j => Sum.inl_ne_inr) _ (List.nodup_reverse.mpr (List.nodup_finRange c)) j
    (by simp)

include hr in
/-- The attachment sends a new dart to its head dart. -/
theorem attach_newX (j : Fin c) :
    attachProd G R r hne (.inr (j, false)) = .inl (headDart G R r hne j) :=
  prod_swaps_right (fun j => (Sum.inl (headDart G R r hne j) : Dart E0 ⊕ Dart (Fin c)))
    (fun j => .inr (j, false)) (fun i j h => headDart_injective G R r hr hne (Sum.inl_injective h))
    (fun i j h => by simpa using h) (fun i j => Sum.inl_ne_inr) _ (List.nodup_reverse.mpr (List.nodup_finRange c)) j
    (by simp)

/-- The attachment fixes the other old darts. -/
theorem attach_other (d : Dart E0) (hd : ∀ j, d ≠ headDart G R r hne j) :
    attachProd G R r hne (.inl d) = .inl d :=
  prod_swaps_fix _ _ _ _ (fun j _ => ⟨fun e => hd j (Sum.inl_injective e), Sum.inl_ne_inr⟩)

/-- The attachment fixes the second new darts. -/
theorem attach_newY (j : Fin c) : attachProd G R r hne (.inr (j, true)) = .inr (j, true) :=
  prod_swaps_fix _ _ _ _ (fun i _ => ⟨Sum.inr_ne_inl, fun e => by simp at e⟩)

/-- The root cycle fixes old darts. -/
theorem root_inl (d : Dart E0) : (rootList (E0 := E0) (c := c)).formPerm (.inl d) = .inl d :=
  List.formPerm_apply_of_notMem (by simp [rootList])

/-- The root cycle fixes the first new darts. -/
theorem root_newX (j : Fin c) :
    (rootList (E0 := E0) (c := c)).formPerm (.inr (j, false)) = .inr (j, false) :=
  List.formPerm_apply_of_notMem (by simp [rootList])

/-- The root cycle sends the second new dart at `j` to the image of the next `newY` dart in the
    cyclic order of the `newY` list. -/
theorem root_newY (j : Fin c) :
    (rootList (E0 := E0) (c := c)).formPerm (.inr (j, true)) =
      dartEquiv ((List.ofFn (newY (E0 := E0) (c := c))).formPerm (newY j)) := by
  have hmap : rootList (E0 := E0) (c := c) = (List.ofFn (newY (E0 := E0) (c := c))).map dartEquiv := by
    simp [rootList, List.map_ofFn, Function.comp_def, newY, dartEquiv]
  rw [hmap]
  exact PlanarHom.ListRotationErasure.formPerm_map_apply dartEquiv dartEquiv.injective _ (newY j)

include hw hrw hr in
/-- **The star rows are the final system.** -/
def starIso : (rotationSystem (starRows G R w r hw hrw hr)).Isomorphism (finalSystem G R r hne) where
  pointEquiv := dartEquiv
  left_commutes z := by
    rw [finalSystem_left]
    rcases z with ⟨e | j, b⟩
    · -- an old dart
      let d : Dart E0 := (e, b)
      have hz : ((Sum.inl e : E0 ⊕ Fin c), b) = liftDart d := rfl
      rw [hz]
      change dartEquiv ((starRow G R w r ((starGraph G w r).dartPair (liftDart d)).1).formPerm (liftDart d)) =
        (rootList (E0 := E0) (c := c)).formPerm (attachProd G R r hne (.inl (R.rotation d)))
      rw [host_liftDart]
      have hostRot : (G.dartPair (R.rotation d)).1 = (G.dartPair d).1 := RotationRows.rotation_host R d
      by_cases hv : ∃ j, r j = (G.dartPair d).1
      · obtain ⟨j, hj⟩ := hv
        rw [← hj, starRow_r G R w r hrw hr j]
        have hrow : R.row (r j) = headDart G R r hne j :: (R.row (r j)).tail :=
          (List.cons_head_tail (hne j)).symm
        have rot : R.rotation d = (R.row (r j)).formPerm d := by
          rw [RotationRows.rotation_apply, ← hj]
        conv_lhs => rw [hrow]
        rw [List.map_cons, List.formPerm_cons_cons, ← List.map_cons, ← hrow, Equiv.Perm.mul_apply,
          PlanarHom.ListRotationErasure.formPerm_map_apply liftDart liftDart_injective, ← rot]
        by_cases hh : R.rotation d = headDart G R r hne j
        · rw [hh, Equiv.swap_apply_right, attach_head G R r hr hne j, root_newX]
          rfl
        · have hne' : ∀ i, R.rotation d ≠ headDart G R r hne i := by
            intro i hi
            exact hh (headDart_eq_iff G R r hr hne _ j (by rw [hostRot, hj]) i hi ▸ hi)
          rw [Equiv.swap_apply_of_ne_of_ne (by simp [newX, liftDart])
            (fun e => hh (liftDart_injective e)), attach_other G R r hne _ hne', root_inl]
          rfl
      · simp only [not_exists] at hv
        rw [starRow_other G R w r _ hv (hw d),
          PlanarHom.ListRotationErasure.formPerm_map_apply liftDart liftDart_injective]
        have hne' : ∀ i, R.rotation d ≠ headDart G R r hne i := by
          intro i hi
          exact hv i (by rw [← host_headDart G R r hne i, ← hi, hostRot])
        rw [attach_other G R r hne _ hne', root_inl, ← RotationRows.rotation_apply]
        rfl
    · cases b
      · -- the end at `r j`
        change dartEquiv ((starRow G R w r (r j)).formPerm (newX j)) =
          (rootList (E0 := E0) (c := c)).formPerm (attachProd G R r hne (.inr (j, false)))
        rw [attach_newX G R r hr hne j, root_inl]
        have hrow : R.row (r j) = headDart G R r hne j :: (R.row (r j)).tail :=
          (List.cons_head_tail (hne j)).symm
        have nd := (starRows G R w r hw hrw hr).nodup (r j)
        change (starRow G R w r (r j)).Nodup at nd
        rw [starRow_r G R w r hrw hr j, hrow, List.map_cons] at nd
        rw [starRow_r G R w r hrw hr j, hrow, List.map_cons, List.formPerm_apply_head _ _ _ nd]
        rfl
      · -- the end at `w`
        change dartEquiv ((starRow G R w r w).formPerm (newY j)) =
          (rootList (E0 := E0) (c := c)).formPerm (attachProd G R r hne (.inr (j, true)))
        rw [starRow_w G R w r hw hrw, attach_newY, root_newY]
  right_commutes z := by
    rw [finalSystem_right]
    rcases z with ⟨e | j, b⟩ <;> rfl

/-- The Euler measure of a disjoint sum is the sum of the measures. -/
theorem planarEulerMeasure_sum {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (S : PermutationSystem α) (T : PermutationSystem β) (hα : Even (Fintype.card α))
    (hβ : Even (Fintype.card β)) :
    (PermutationSystem.sum S T).planarEulerMeasure = S.planarEulerMeasure + T.planarEulerMeasure := by
  unfold PermutationSystem.planarEulerMeasure
  rw [PermutationSystem.eulerPotential_sum, Fintype.card_sum]
  obtain ⟨a, ha⟩ := hα; obtain ⟨b', hb⟩ := hβ
  rw [ha, hb]
  push_cast
  omega

variable (plane : (rotationSystem R).planarEulerMeasure = 0)

include hw hrw hr hne hlab hlabr plane in
/-- **Joining components at a new vertex keeps the rows plane.** -/
theorem starRows_plane :
    (rotationSystem (starRows G R w r hw hrw hr)).planarEulerMeasure = 0 := by
  rw [(starIso G R w r hw hrw hr hne).planarEulerMeasure_eq]
  have pot := eulerPotential_swapChain (sumSystem G R (c := c)) (initialLabel G lab)
    (respects_initial G R lab hlab) _ (good_final G R r hr hne lab hlab hlabr)
  have hsum := planarEulerMeasure_sum (rotationSystem R) (edgeSystem c)
    (by simp [Dart, Fintype.card_prod]) (by simp [Dart, Fintype.card_prod])
  rw [plane, edgeSystem_planarEulerMeasure, add_zero] at hsum
  unfold PermutationSystem.planarEulerMeasure at hsum ⊢
  rw [finalSystem, pot]
  exact hsum

end StarMeasure

/-! ### Planarity form -/

section StarPlanar

variable {W E0 : Type} [Fintype W] [Fintype E0] [DecidableEq W] [DecidableEq E0]

/-- **A plane graph stays plane when a vertex without edges is joined to one
vertex of each of several components.** The components are separated by a
labelling constant along the edges, with label `j` at `r j`. -/
theorem starGraph_planar (G : MultiGraph W E0) (plane : G.Planar) (w : W) {c : ℕ} (r : Fin c → W)
    (hw : ∀ e, G.src e ≠ w ∧ G.dst e ≠ w) (hrw : ∀ j, r j ≠ w) (hr : Function.Injective r)
    (hdeg : ∀ j, ∃ e, G.src e = r j ∨ G.dst e = r j)
    (lab : W → ℕ) (hlab : ∀ e, lab (G.src e) = lab (G.dst e)) (hlabr : ∀ j, lab (r j) = j) :
    (starGraph G w r).Planar := by
  obtain ⟨R, hR⟩ := exists_planeRows G plane
  have hw' : ∀ d : Dart E0, (G.dartPair d).1 ≠ w := by
    rintro ⟨e, b⟩; cases b
    · exact (hw e).2
    · exact (hw e).1
  have hne : ∀ j, R.row (r j) ≠ [] := by
    intro j hnil
    obtain ⟨e, he⟩ := hdeg j
    rcases he with he | he
    · have := (R.mem (r j) (e, true)).mpr he
      rw [hnil] at this; simp at this
    · have := (R.mem (r j) (e, false)).mpr he
      rw [hnil] at this; simp at this
  have plane' := starRows_plane G R w r hw' hrw hr hne lab hlab hlabr hR
  obtain ⟨D, _⟩ := SymPlGH.Bridge.RotationWheel.exists_storedRotationRowCuts _ plane'
  exact ⟨D⟩

end StarPlanar

end SymPlGH.StarInsertion
