module

public import SymPlGH.Paper.Census.Interfaces

/-!
# Colour refinement is an invariant of the isomorphism class

Section 50.4. Under an isomorphism of codes, each vertex and its image carry the same colour
after every round of `refineStep`: the multiset of colours at the other ends of the edge
occurrences at a vertex is carried over edge occurrence by edge occurrence. Hence the sorted
colours agree, and so does `refine`.
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement

/-- The colours that the edge occurrence `q` contributes at the vertex `x`. -/
def contrib (col : List ℕ) (x : ℕ) (q : ℕ × ℕ) : List ℕ :=
  (if q.1 = x then [col.getD q.2 0] else []) ++ (if q.2 = x then [col.getD q.1 0] else [])

theorem refineStep_getD (g : GraphCode) (col : List ℕ) {x : ℕ} (hx : x < g.vertices) :
    (refineStep g col).getD x 0 =
      hashList (col.getD x 0 :: (g.edges.flatMap (contrib col x)).insertionSort (· ≤ ·)) := by
  rw [List.getD_eq_getElem _ _ (by simpa [refineStep] using hx)]
  simp only [refineStep, List.getElem_map, List.getElem_range]
  rfl

theorem coe_flatMap_eq_sum {α β : Type} (l : List α) (F : α → List β) :
    ((l.flatMap F : List β) : Multiset β) = ∑ i : Fin l.length, ((F l[(i : ℕ)] : List β) : Multiset β) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, ← Multiset.coe_add, ih]
    show _ = ∑ i : Fin (l.length + 1), ((F (a :: l)[(i : ℕ)] : List β) : Multiset β)
    rw [Fin.sum_univ_succ]
    simp

theorem coe_eq_sum {α : Type} (l : List α) :
    (l : Multiset α) = ∑ i : Fin l.length, ({l[(i : ℕ)]} : Multiset α) := by
  simpa using coe_flatMap_eq_sum l (fun a => [a])

theorem insertionSort_eq_of_coe_eq {l l' : List ℕ} (h : (l : Multiset ℕ) = l') :
    l.insertionSort (· ≤ ·) = l'.insertionSort (· ≤ ·) :=
  List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
    (((List.perm_insertionSort _ _).trans (Multiset.coe_eq_coe.mp h)).trans
      (List.perm_insertionSort _ _).symm)

theorem contrib_map {n m : ℕ} (cg ch : List ℕ) (w : Fin n → Fin m) (hw : Function.Injective w)
    (hc : ∀ y, ch.getD (w y) 0 = cg.getD y 0) (x a b : Fin n) (q : ℕ × ℕ)
    (hq : q = ((w a : ℕ), (w b : ℕ)) ∨ q = ((w b : ℕ), (w a : ℕ))) :
    ((contrib ch (w x) q : List ℕ) : Multiset ℕ) = contrib cg x ((a : ℕ), (b : ℕ)) := by
  have e1 : ∀ y z : Fin n, ((w y : ℕ) = (w z : ℕ)) ↔ ((y : ℕ) = (z : ℕ)) := by
    intro y z
    rw [Fin.val_inj, Fin.val_inj, hw.eq_iff]
  rcases hq with rfl | rfl
  · simp only [contrib, e1, hc]
  · simp only [contrib, e1, hc, ← Multiset.coe_add]
    exact add_comm _ _

/-- An isomorphism carries each edge occurrence to one with the image ends, in some order. -/
theorem iso_ends {g h : GraphCode} {hg : g.Valid} {hh : h.Valid} (v : Fin g.vertices ≃ Fin h.vertices)
    (e : Fin g.edges.length ≃ Fin h.edges.length)
    (he : ∀ x, ((h.toGraph hh).src (e x) = v ((g.toGraph hg).src x) ∧
        (h.toGraph hh).dst (e x) = v ((g.toGraph hg).dst x)) ∨
      ((h.toGraph hh).src (e x) = v ((g.toGraph hg).dst x) ∧
        (h.toGraph hh).dst (e x) = v ((g.toGraph hg).src x)))
    (i : Fin g.edges.length) :
    h.edges[(e i : ℕ)] = (((v ⟨(g.edges[(i : ℕ)]).1, (hg i).1⟩ : Fin h.vertices) : ℕ),
          ((v ⟨(g.edges[(i : ℕ)]).2, (hg i).2⟩ : Fin h.vertices) : ℕ)) ∨
      h.edges[(e i : ℕ)] = (((v ⟨(g.edges[(i : ℕ)]).2, (hg i).2⟩ : Fin h.vertices) : ℕ),
          ((v ⟨(g.edges[(i : ℕ)]).1, (hg i).1⟩ : Fin h.vertices) : ℕ)) := by
  rcases he i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    simp only [GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem] at h1 h2
    exact Prod.ext h1 h2
  · right
    simp only [GraphCode.toGraph, Fin.ext_iff, List.get_eq_getElem] at h1 h2
    exact Prod.ext h1 h2

/-- **Refinement under an isomorphism**: if the vertex bijection carries the colouring `cg` to
`ch`, it carries the colours after `k` rounds from `cg` to those from `ch`. -/
theorem refineFrom_iso {g h : GraphCode} (hg : g.Valid) (v : Fin g.vertices ≃ Fin h.vertices)
    (e : Fin g.edges.length ≃ Fin h.edges.length)
    (hends : ∀ i : Fin g.edges.length,
      h.edges[(e i : ℕ)] = (((v ⟨(g.edges[(i : ℕ)]).1, (hg i).1⟩ : Fin h.vertices) : ℕ),
          ((v ⟨(g.edges[(i : ℕ)]).2, (hg i).2⟩ : Fin h.vertices) : ℕ)) ∨
        h.edges[(e i : ℕ)] = (((v ⟨(g.edges[(i : ℕ)]).2, (hg i).2⟩ : Fin h.vertices) : ℕ),
          ((v ⟨(g.edges[(i : ℕ)]).1, (hg i).1⟩ : Fin h.vertices) : ℕ)))
    (cg ch : List ℕ) (h0 : ∀ x : Fin g.vertices, ch.getD (v x) 0 = cg.getD x 0) :
    ∀ k, ∀ x : Fin g.vertices, (refineFrom h ch k).getD (v x) 0 = (refineFrom g cg k).getD x 0 := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro x
    simp only [refineFrom]
    rw [refineStep_getD h _ (v x).2, refineStep_getD g _ x.2, ih x]
    congr 2
    apply insertionSort_eq_of_coe_eq
    rw [coe_flatMap_eq_sum, coe_flatMap_eq_sum, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact contrib_map _ _ v v.injective ih x _ _ _ (hends i)

theorem length_refineFrom (g : GraphCode) (col : List ℕ) (hc : col.length = g.vertices) :
    ∀ k, (refineFrom g col k).length = g.vertices
  | 0 => hc
  | k + 1 => by simp [refineFrom, refineStep]

/-- Two lists carried to each other by a bijection of the positions sort to the same list. -/
theorem sort_eq_of_equiv {n m : ℕ} (l l' : List ℕ) (hl : l.length = n) (hl' : l'.length = m)
    (v : Fin n ≃ Fin m) (hc : ∀ x : Fin n, l'.getD (v x) 0 = l.getD x 0) :
    l.insertionSort (· ≤ ·) = l'.insertionSort (· ≤ ·) := by
  apply insertionSort_eq_of_coe_eq
  let w : Fin l.length ≃ Fin l'.length := (finCongr hl).trans (v.trans (finCongr hl'.symm))
  rw [coe_eq_sum, coe_eq_sum, ← Equiv.sum_comp w]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hc (finCongr hl i)
  have h1 : ((v (finCongr hl i) : Fin m) : ℕ) < l'.length := by rw [hl']; exact (v _).2
  have h2 : ((finCongr hl i : Fin n) : ℕ) < l.length := i.2
  rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  exact congrArg _ this.symm

theorem getD_range_map (n : ℕ) (f : ℕ → ℕ) {x : ℕ} (hx : x < n) :
    ((List.range n).map f).getD x 0 = f x := by
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp

/-- **Colour refinement is an invariant of the isomorphism class**, plain and with one vertex
marked. -/
theorem refine_invariant (g h : GraphCode) (hg : g.Valid) (hh : h.Valid)
    (hi : MultiGraph.Iso (g.toGraph hg) (h.toGraph hh)) (k : ℕ) :
    refinePlain g k = refinePlain h k ∧ refine g k = refine h k := by
  obtain ⟨v, e, he⟩ := hi
  have hends := iso_ends v e he
  have hV : g.vertices = h.vertices := by simpa using Fintype.card_congr v
  have hE : g.edges.length = h.edges.length := by simpa using Fintype.card_congr e
  constructor
  · have h0 : ∀ x : Fin g.vertices, (List.replicate h.vertices 0).getD (v x) 0 =
        (List.replicate g.vertices 0).getD x 0 := fun x => by
      simp [List.getD_eq_getElem?_getD]
    have hs := sort_eq_of_equiv (refineFrom g (List.replicate g.vertices 0) k)
      (refineFrom h (List.replicate h.vertices 0) k) (length_refineFrom g _ (by simp) k)
      (length_refineFrom h _ (by simp) k) v
      (refineFrom_iso hg v e hends _ _ h0 k)
    simp only [refinePlain]
    rw [hE, hs, hV]
  · simp only [refine]
    -- the hash for the vertex `w` marked
    let F : GraphCode → ℕ → ℕ := fun c w => hashList ((refineFrom c
      ((List.range c.vertices).map fun u => if u = w then 1 else 0) k).insertionSort (· ≤ ·))
    have hF : ∀ w : Fin g.vertices, F h (v w) = F g w := by
      intro w
      simp only [F]
      congr 1
      symm
      refine sort_eq_of_equiv _ _ (length_refineFrom g _ (by simp) k)
        (length_refineFrom h _ (by simp) k) v (refineFrom_iso hg v e hends _ _ (fun x => ?_) k)
      rw [getD_range_map _ _ (v x).2, getD_range_map _ _ x.2]
      simp only [Fin.val_inj, v.injective.eq_iff]
    have := sort_eq_of_equiv ((List.range g.vertices).map (F g))
      ((List.range h.vertices).map (F h)) (by simp) (by simp) v (fun x => by
        rw [getD_range_map _ _ (v x).2, getD_range_map _ _ x.2, hF x])
    simp only [F] at this
    rw [hE, this, hV]

theorem refineInvariant : RefineInvariantStatement :=
  fun g h hg hh hi k => refine_invariant g h hg hh hi k

end SymPlGH.Paper.Census
