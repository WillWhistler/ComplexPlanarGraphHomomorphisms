module

public import SymPlGH.Problem.Ordered.OrderedBoundaryJoin
public import SymPlGH.Problem.BoundaryGraphValue

/-! Exact one-port contraction of the two joined occurrence graphs. -/

@[expose] public section

noncomputable section

namespace SymPlGH

open PlanarHom PlanarHom.MultiGraph PlanarHom.TwoTerminal
open scoped Classical

variable {a b : ℕ} {V W E F C K : Type} [Fintype V] [Fintype W]
  [Fintype E] [Fintype F] [Fintype C] [CommSemiring K]

/-- Sum the colour at the common root and retain the boundary order
of the physical join. -/
theorem boundaryGraphValue_joinFinal (G : MultiGraph (Fin (a+1) ⊕ V) E)
    (H : MultiGraph (Fin (b+1) ⊕ W) F)
    (A : E → Matrix C C K) (B : F → Matrix C C K) (pins : Fin (a+b) → C) :
    boundaryGraphValue (joinFinalBoundaryGraph G H) (Sum.elim B A) (fun _ => 1) pins =
      ∑ c : C, boundaryGraphValue G A (fun _ => 1)
        (Fin.append (fun i : Fin a => pins (Fin.castAdd b i)) (fun _ : Fin 1 => c)) *
        boundaryGraphValue H B (fun _ => 1)
        (Fin.append (fun i : Fin b => pins (Fin.natAdd a i.rev)) (fun _ : Fin 1 => c)) := by
  let first (c : C) := Fin.append (fun i : Fin a => pins (Fin.castAdd b i)) (fun _ : Fin 1 => c)
  let second (c : C) := Fin.append (fun i : Fin b => pins (Fin.natAdd a i.rev)) (fun _ : Fin 1 => c)
  let colour (root : PUnit → C) (f : V → C) (g : W → C) :=
    Sum.elim pins (Sum.elim root (Sum.elim f g))
  have coloursLeft (root : PUnit → C) (f : V → C) (g : W → C) (v : Fin (a+1) ⊕ V) :
      colour root f g (joinedRootOrder a b V W (Sum.map id Sum.inr (finalRootOrder a V v))) =
        Sum.elim (first (root PUnit.unit)) f v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change colour root f g
          (joinedRootOrder a b V W (Sum.map id Sum.inr
            (Fin.addCases (fun k => .inr (.inl k)) (fun _ => .inl PUnit.unit) (Fin.castAdd 1 j)))) = _
        simp only [Fin.addCases_left,colour,Sum.map,Sum.elim_inl,first,Fin.append_left]
        rfl
      · change colour root f g
          (joinedRootOrder a b V W (Sum.map id Sum.inr
            (Fin.addCases (fun k => .inr (.inl k)) (fun _ => .inl PUnit.unit) (Fin.natAdd a j)))) = _
        simp only [Fin.addCases_right,colour,Sum.map,Sum.elim_inl,first,Fin.append_right]
        rfl
    · rfl
  have coloursRight (root : PUnit → C) (f : V → C) (g : W → C) (v : Fin (b+1) ⊕ W) :
      colour root f g (joinedRootOrder a b V W (Sum.map id Sum.inl (finalRootOrder b W v))) =
        Sum.elim (second (root PUnit.unit)) g v := by
    rcases v with i | v
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · change colour root f g
          (joinedRootOrder a b V W (Sum.map id Sum.inl
            (Fin.addCases (fun k => .inr (.inl k)) (fun _ => .inl PUnit.unit) (Fin.castAdd 1 j)))) = _
        simp only [Fin.addCases_left,colour,Sum.map,Sum.elim_inl,second,Fin.append_left]
        rfl
      · change colour root f g
          (joinedRootOrder a b V W (Sum.map id Sum.inl
            (Fin.addCases (fun k => .inr (.inl k)) (fun _ => .inl PUnit.unit) (Fin.natAdd b j)))) = _
        simp only [Fin.addCases_right,colour,Sum.map,Sum.elim_inl,second,Fin.append_right]
        rfl
    · rfl
  let _ : DecidableEq PUnit := Classical.decEq _
  dsimp only [colour] at coloursLeft coloursRight
  simp only [boundaryGraphValue,Finset.prod_const_one,one_mul,sum_colorings_sum,
    Fintype.prod_sum_type, joinFinalBoundaryGraph, MultiGraph.reindex,Equiv.refl_symm,
    Equiv.refl_apply,RootedGraph.glue,Sum.elim_inl,Sum.elim_inr,
    finalRootGraph,Finset.sum_mul_sum]
  apply Fintype.sum_equiv (Equiv.funUnique PUnit C)
  intro root
  apply Finset.sum_congr (by ext f; simp)
  intro f _
  apply Finset.sum_congr (by ext g; simp)
  intro g _
  rw [mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro e _
    rw [coloursLeft root f g (G.src e),coloursLeft root f g (G.dst e)]
    rfl
  · apply Finset.prod_congr rfl
    intro e _
    rw [coloursRight root f g (H.src e),coloursRight root f g (H.dst e)]
    rfl

end SymPlGH
