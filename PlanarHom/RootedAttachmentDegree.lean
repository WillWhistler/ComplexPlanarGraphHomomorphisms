module

public import PlanarHom.RootedCodeSemantics
public import PlanarHom.GraphDegreeSemantics
public import PlanarHom.PlanarStretchDegree
public import SymPlGH.Problem.ConjugateEdgeOddParity

/-!
# Incidence parity of rooted graph attachments

The root gains the gadget root's degree; private vertices retain their
gadget degrees. The compiled mixed occurrence graph has the same degrees
through its incidence equivalence.
-/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.MultiGraph
variable {V W E F : Type*} [Fintype E] [Fintype F]

private theorem card_filter_sum (p : E ⊕ F → Prop) [DecidablePred p] :
    ((Finset.univ : Finset (E ⊕ F)).filter p).card =
      ((Finset.univ : Finset E).filter (p ∘ Sum.inl)).card +
      ((Finset.univ : Finset F).filter (p ∘ Sum.inr)).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext x
  cases x <;> simp

theorem attachRooted_degree_new (G : MultiGraph V E)
    (H : RootedGraph W F) (r : V) (w : W) :
    (G.attachRooted H r).degree (.inr w) = H.degree (.inr w) := by
  classical
  have hsOld : (Finset.univ.filter
      (fun e : E => (G.attachRooted H r).src (.inl e) = .inr w)).card = 0 := by
    simp [attachRooted]
  have hsNew : (Finset.univ.filter
      (fun f : F => (G.attachRooted H r).src (.inr f) = .inr w)).card =
      (Finset.univ.filter (fun f : F => H.src f = .inr w)).card := by
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change attachRootedVertex r (H.src f) = .inr w ↔ H.src f = .inr w
    cases H.src f <;> simp [attachRootedVertex]
  have hdOld : (Finset.univ.filter
      (fun e : E => (G.attachRooted H r).dst (.inl e) = .inr w)).card = 0 := by
    simp [attachRooted]
  have hdNew : (Finset.univ.filter
      (fun f : F => (G.attachRooted H r).dst (.inr f) = .inr w)).card =
      (Finset.univ.filter (fun f : F => H.dst f = .inr w)).card := by
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change attachRootedVertex r (H.dst f) = .inr w ↔ H.dst f = .inr w
    cases H.dst f <;> simp [attachRootedVertex]
  unfold degree
  rw [card_filter_sum, card_filter_sum]
  simp only [Function.comp_apply]
  rw [hsOld, hsNew, hdOld, hdNew]
  simp only [zero_add]
  apply congrArg₂ Nat.add
  · apply congrArg Finset.card
    ext f
    simp
  · apply congrArg Finset.card
    ext f
    simp

end PlanarHom.MultiGraph

namespace PlanarHom.MultiGraph
variable {V W E F : Type*} [Fintype E] [Fintype F]

theorem attachRooted_degree_old (G : MultiGraph V E)
    (H : RootedGraph W F) (r v : V) :
    (G.attachRooted H r).degree (.inl v) =
      G.degree v + if v = r then H.degree (.inl PUnit.unit) else 0 := by
  classical
  letI : DecidableEq (PUnit ⊕ W) := Classical.decEq _
  have hsOld : (Finset.univ.filter
      (fun e : E => (G.attachRooted H r).src (.inl e) = .inl v)).card =
      (Finset.univ.filter (fun e : E => G.src e = v)).card := by
    congr 1
    ext e
    simp [attachRooted]
  have hdOld : (Finset.univ.filter
      (fun e : E => (G.attachRooted H r).dst (.inl e) = .inl v)).card =
      (Finset.univ.filter (fun e : E => G.dst e = v)).card := by
    congr 1
    ext e
    simp [attachRooted]
  by_cases h : v = r
  · subst v
    have hsNew : (Finset.univ.filter
        (fun f : F => (G.attachRooted H r).src (.inr f) = .inl r)).card =
        (Finset.univ.filter (fun f : F => H.src f = .inl PUnit.unit)).card := by
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change attachRootedVertex r (H.src f) = .inl r ↔
        H.src f = .inl PUnit.unit
      cases H.src f with
      | inl u => cases u; simp [attachRootedVertex]
      | inr _ => simp [attachRootedVertex]
    have hdNew : (Finset.univ.filter
        (fun f : F => (G.attachRooted H r).dst (.inr f) = .inl r)).card =
        (Finset.univ.filter (fun f : F => H.dst f = .inl PUnit.unit)).card := by
      congr 1
      ext f
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change attachRootedVertex r (H.dst f) = .inl r ↔
        H.dst f = .inl PUnit.unit
      cases H.dst f with
      | inl u => cases u; simp [attachRootedVertex]
      | inr _ => simp [attachRootedVertex]
    unfold degree
    rw [card_filter_sum, card_filter_sum]
    simp only [Function.comp_apply]
    rw [hsOld, hdOld, hsNew, hdNew]
    simp only [ite_true]
    omega
  · have hsNew : (Finset.univ.filter
        (fun f : F => (G.attachRooted H r).src (.inr f) = .inl v)).card = 0 := by
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      change attachRootedVertex r (H.src f) ≠ .inl v
      cases H.src f with
      | inl u => cases u; simpa [attachRootedVertex] using (Ne.symm h)
      | inr _ => simp [attachRootedVertex]
    have hdNew : (Finset.univ.filter
        (fun f : F => (G.attachRooted H r).dst (.inr f) = .inl v)).card = 0 := by
      simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro f _
      change attachRootedVertex r (H.dst f) ≠ .inl v
      cases H.dst f with
      | inl u => cases u; simpa [attachRootedVertex] using (Ne.symm h)
      | inr _ => simp [attachRootedVertex]
    unfold degree
    rw [card_filter_sum, card_filter_sum]
    simp only [Function.comp_apply]
    rw [hsOld, hdOld, hsNew, hdNew]
    simp only [ite_eq_right h, add_zero]


/-- Attaching an even rooted graph preserves even degree at every vertex. -/
theorem attachRooted_evenDegree (G : MultiGraph V E)
    (H : RootedGraph W F) (r : V)
    (hG : ∀ v : V, Even (G.degree v))
    (hH : ∀ w : PUnit ⊕ W, Even (H.degree w)) :
    ∀ v : V ⊕ W, Even ((G.attachRooted H r).degree v) := by
  intro v
  cases v with
  | inl old =>
      rw [attachRooted_degree_old]
      split_ifs with h
      · exact (hG old).add (hH (.inl PUnit.unit))
      · exact hG old
  | inr new =>
      rw [attachRooted_degree_new]
      exact hH (.inr new)

end PlanarHom.MultiGraph

namespace PlanarHom.RootedCodeMachines
open PlanarHom.Complexity
open PlanarHom.Complexity.MixedCode
open SymPlGH.ConjugateInterpolation

/-- A compiled attachment of an even rooted graph preserves the even-degree
promise on mixed occurrence words. -/
theorem attach_evenDegree {n m bt ut : ℕ}
    (H : RootedGraph (Fin n) (Fin m)) (selected : Fin bt)
    (g : MixedCode) (hg : g.Valid bt ut) (r : Fin g.vertices)
    (heven : EvenDegree g)
    (hH : ∀ v : PUnit ⊕ Fin n, Even (H.degree v)) :
    EvenDegree (attach H selected.val (r.val, g)) := by
  let target := attach H selected.val (r.val, g)
  have hvalid := attach_valid H selected.val (r.val, g) hg r.isLt selected.isLt
  intro v
  rw [GraphDegreeMachines.degree_toMultiGraph target hvalid v]
  let i := attachIncidenceEquiv H selected.val g hg r selected.isLt
  have hv := PlanarHom.MultiGraph.attachRooted_evenDegree
    (g.toMultiGraph hg) H r
    (by
      intro w
      rw [← GraphDegreeMachines.degree_toMultiGraph g hg w]
      exact heven w) hH (i.vertex.symm v)
  have hi := i.degree_eq (i.vertex.symm v)
  rw [← hi] at hv
  simpa only [Equiv.apply_symm_apply] using hv

end PlanarHom.RootedCodeMachines
