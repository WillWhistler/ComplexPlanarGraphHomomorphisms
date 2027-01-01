module

public import SymPlGH.Problem.PhysicalOppositeDiamond
public import PlanarHom.RootedCodeMachines

/-!
# Number a physical diamond around a marked chord

The two new ports are 0 and 1. The previous ports become private
sites 2 and 3, with their declared shore labels. Every original
edge occurrence and mark is shifted together by two.
-/

@[expose] public section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open PlanarHom.Complexity.PairProjectionMachines

private abbrev edgeItemEncoding := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
private abbrev unaryItemEncoding := BitEncoding.nat.prod BitEncoding.nat

/-- The four ambient arms in the occurrence order around the chord. -/
def numberedDiamondArms (period : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(2,0,0)] ++ List.replicate (period-1) (3,0,0) ++
    List.replicate (period-1) (2,1,0) ++ [(3,1,0)]

/-- Shift the endpoints of an edge by two. -/
def shiftDiamondEdge (e : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (e.1+2,e.2.1+2,e.2.2)

/-- Shift a mark by two. -/
def shiftDiamondMark (u : ℕ × ℕ) : ℕ × ℕ :=
  (u.1+2,u.2)

/-- A physical opposite diamond whose internal chord is read
from the previous entire numbered body. -/
def numberedOppositeDiamond (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (g : MixedCode) : MixedCode :=
  ⟨g.vertices+2,numberedDiamondArms period ++ g.edges.map shiftDiamondEdge,
    [(2,ordinaryMarks+oldTag.val),(3,ordinaryMarks+oldTag.val)] ++ g.unaries.map shiftDiamondMark⟩

/-- Two opposite diamonds leave the new boundary on the same
shore as the original chord. -/
def numberedDoubleDiamond (period ordinaryMarks : ℕ) (oldTag : Fin 2) (g : MixedCode) : MixedCode :=
  numberedOppositeDiamond period ordinaryMarks (Fin.rev oldTag)
    (numberedOppositeDiamond period ordinaryMarks oldTag g)

/-- The opposite diamond adds two vertices and `2 * period` edges. -/
theorem numberedOppositeDiamond_counts (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (g : MixedCode) (positive : 0 < period) :
    (numberedOppositeDiamond period ordinaryMarks oldTag g).vertices = g.vertices+2 ∧
    (numberedOppositeDiamond period ordinaryMarks oldTag g).edges.length = g.edges.length+2*period ∧
    (numberedOppositeDiamond period ordinaryMarks oldTag g).unaries.length = g.unaries.length+2 := by
  refine ⟨rfl,?_,?_⟩
  · change (numberedDiamondArms period ++ g.edges.map shiftDiamondEdge).length = _
    simp only [numberedDiamondArms,List.length_append,List.length_map,
      List.length_replicate,List.length_cons,List.length_nil]
    omega
  · simp [numberedOppositeDiamond]

/-- The double diamond adds four vertices and `4 * period` edges. -/
theorem numberedDoubleDiamond_counts (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (g : MixedCode) (positive : 0 < period) :
    (numberedDoubleDiamond period ordinaryMarks oldTag g).vertices = g.vertices+4 ∧
    (numberedDoubleDiamond period ordinaryMarks oldTag g).edges.length = g.edges.length+4*period ∧
    (numberedDoubleDiamond period ordinaryMarks oldTag g).unaries.length = g.unaries.length+4 := by
  obtain ⟨v₁,e₁,u₁⟩ := numberedOppositeDiamond_counts period ordinaryMarks oldTag g positive
  obtain ⟨v₂,e₂,u₂⟩ := numberedOppositeDiamond_counts period ordinaryMarks (Fin.rev oldTag)
    (numberedOppositeDiamond period ordinaryMarks oldTag g) positive
  unfold numberedDoubleDiamond
  rw [v₂,e₂,u₂,v₁,e₁,u₁]
  refine ⟨by omega,by omega,by omega⟩

/-- The numbered opposite diamond is valid for the palette. -/
theorem numberedOppositeDiamond_valid_palette {b : ℕ} (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (g : MixedCode) (ports : 2 ≤ g.vertices) (valid : g.Valid (b+1) (ordinaryMarks+2)) :
    (numberedOppositeDiamond period ordinaryMarks oldTag g).Valid (b+1) (ordinaryMarks+2) := by
  constructor
  · intro e member
    change e ∈ numberedDiamondArms period ++ g.edges.map shiftDiamondEdge at member
    change e.1 < g.vertices+2 ∧ e.2.1 < g.vertices+2 ∧ e.2.2 < b+1
    rcases List.mem_append.mp member with arm | old
    · simp only [numberedDiamondArms,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_replicate] at arm
      rcases arm with ((rfl | ⟨_,rfl⟩) | ⟨_,rfl⟩) | rfl <;> dsimp <;> omega
    · obtain ⟨a,hit,rfl⟩ := List.mem_map.mp old
      obtain ⟨src,dst,binary⟩ := valid.1 a hit
      change a.1+2 < g.vertices+2 ∧ a.2.1+2 < g.vertices+2 ∧ a.2.2 < b+1
      exact ⟨by omega,by omega,binary⟩
  · intro u member
    change u ∈ [(2,ordinaryMarks+oldTag.val),(3,ordinaryMarks+oldTag.val)] ++ g.unaries.map shiftDiamondMark at member
    change u.1 < g.vertices+2 ∧ u.2 < ordinaryMarks+2
    rcases List.mem_append.mp member with labels | old
    · simp only [List.mem_cons,List.mem_nil_iff,or_false] at labels
      have tag := oldTag.isLt
      rcases labels with rfl | rfl <;> omega
    · obtain ⟨a,hit,rfl⟩ := List.mem_map.mp old
      obtain ⟨vertex,unary⟩ := valid.2 a hit
      change a.1+2 < g.vertices+2 ∧ a.2 < ordinaryMarks+2
      exact ⟨by omega,unary⟩

/-- The double diamond code is valid for the extended palette. -/
theorem numberedDoubleDiamond_valid_palette {b : ℕ} (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (g : MixedCode) (ports : 2 ≤ g.vertices) (valid : g.Valid (b+1) (ordinaryMarks+2)) :
    (numberedDoubleDiamond period ordinaryMarks oldTag g).Valid (b+1) (ordinaryMarks+2) :=
  numberedOppositeDiamond_valid_palette period ordinaryMarks (Fin.rev oldTag) _ (by change 2 ≤ g.vertices+2; omega)
    (numberedOppositeDiamond_valid_palette period ordinaryMarks oldTag g ports valid)

private theorem fp_shiftByTwo : FP BitEncoding.nat BitEncoding.nat (fun n => n+2) :=
  ((fp_id BitEncoding.nat).pair (fp_const BitEncoding.nat BitEncoding.nat 2)).comp
    BinaryArithmetic.fp_addition

private theorem fp_shiftDiamondEdge : FP edgeItemEncoding edgeItemEncoding shiftDiamondEdge := by
  have hs := (fp_fst BitEncoding.nat (BitEncoding.nat.prod BitEncoding.nat)).comp fp_shiftByTwo
  have hr := fp_snd BitEncoding.nat (BitEncoding.nat.prod BitEncoding.nat)
  have hd := (hr.comp (fp_fst BitEncoding.nat BitEncoding.nat)).comp fp_shiftByTwo
  have hl := hr.comp (fp_snd BitEncoding.nat BitEncoding.nat)
  exact hs.pair (hd.pair hl)

private theorem fp_shiftDiamondMark : FP unaryItemEncoding unaryItemEncoding shiftDiamondMark :=
  ((fp_fst BitEncoding.nat BitEncoding.nat).comp fp_shiftByTwo).pair (fp_snd BitEncoding.nat BitEncoding.nat)

/-- One half step is a total encoded graph transformation. -/
theorem fp_numberedOppositeDiamond (period ordinaryMarks : ℕ) (oldTag : Fin 2) :
    FP MixedCode.encoding MixedCode.encoding (numberedOppositeDiamond period ordinaryMarks oldTag) := by
  have hv := (MixedCode.fp_vertices.comp (UnaryPolynomialMachines.fp_offset 2)).congr (fun n => Nat.add_comm 2 n.vertices)
  have he := MixedCode.fp_edges.comp (ListMapMachines.fp_map _ _ _ fp_shiftDiamondEdge)
  have hu := MixedCode.fp_unaries.comp (ListMapMachines.fp_map _ _ _ fp_shiftDiamondMark)
  have edges := ((fp_const MixedCode.encoding edgeItemEncoding.list (numberedDiamondArms period)).pair he).comp
    (ListMutationMachines.fp_append edgeItemEncoding)
  have marks := ((fp_const MixedCode.encoding unaryItemEncoding.list
    [(2,ordinaryMarks+oldTag.val),(3,ordinaryMarks+oldTag.val)]).pair hu).comp
    (ListMutationMachines.fp_append unaryItemEncoding)
  exact (hv.pair (edges.pair marks)).transportOutput (fun _ => rfl)

/-- The numbered double diamond is computable in polynomial time. -/
theorem fp_numberedDoubleDiamond (period ordinaryMarks : ℕ) (oldTag : Fin 2) :
    FP MixedCode.encoding MixedCode.encoding (numberedDoubleDiamond period ordinaryMarks oldTag) :=
  (fp_numberedOppositeDiamond period ordinaryMarks oldTag).comp
    (fp_numberedOppositeDiamond period ordinaryMarks (Fin.rev oldTag))

/-- The family obtained by wrapping one original marked chord. -/
def numberedDoubleDiamondIterate (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (n : ℕ) : MixedCode :=
  ((numberedDoubleDiamond period ordinaryMarks oldTag)^[n]) body

/-- After `n` double diamonds, the code has `4 n` more vertices, `4 period n` more edges and `4 n`
    more unaries. -/
theorem numberedDoubleDiamondIterate_counts (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (positive : 0 < period) (n : ℕ) :
    let g := numberedDoubleDiamondIterate period ordinaryMarks oldTag body n
    g.vertices = body.vertices+4*n ∧ g.edges.length = body.edges.length+(4*period)*n ∧
      g.unaries.length = body.unaries.length+4*n := by
  induction n with
  | zero => simp [numberedDoubleDiamondIterate]
  | succ n ih =>
    dsimp only at ih ⊢
    unfold numberedDoubleDiamondIterate at ih ⊢
    rw [Function.iterate_succ_apply']
    obtain ⟨ve,ed,un⟩ := numberedDoubleDiamond_counts period ordinaryMarks oldTag _ positive
    rw [ve,ed,un,ih.1,ih.2.1,ih.2.2]
    refine ⟨by omega,by ring,by omega⟩

/-- The iterated double diamond is valid for the palette. -/
theorem numberedDoubleDiamondIterate_valid_palette {b : ℕ} (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (ports : 2 ≤ body.vertices) (valid : body.Valid (b+1) (ordinaryMarks+2)) (n : ℕ) :
    let g := numberedDoubleDiamondIterate period ordinaryMarks oldTag body n
    2 ≤ g.vertices ∧ g.Valid (b+1) (ordinaryMarks+2) := by
  induction n with
  | zero => exact ⟨ports,valid⟩
  | succ n ih =>
    dsimp only at ih ⊢
    unfold numberedDoubleDiamondIterate at ih ⊢
    rw [Function.iterate_succ_apply']
    refine ⟨?_,numberedDoubleDiamond_valid_palette period ordinaryMarks oldTag _ ih.1 ih.2⟩
    change 2 ≤ _ + 2 + 2
    omega

end SymPlGH.TwoSorted
