module

public import SymPlGH.Problem.DoubleDiamondNumberedCode
public import PlanarHom.RestrictedIterationMachine
public import PlanarHom.ListFlattenMachines

/-!
# Polynomial-time generation of the numbered diamond family

A unary depth pays for successive outer annuli. The original chord
is fixed. Every prefix has linear occurrence counts and vertex
indices bounded by its unary vertex count.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.Complexity PlanarHom.Complexity.MixedCode
open Polynomial

private abbrev edgeItemEncoding := BitEncoding.nat.prod (BitEncoding.nat.prod BitEncoding.nat)
private abbrev unaryItemEncoding := BitEncoding.nat.prod BitEncoding.nat

private theorem listEncoding_length_le {A : Type} (code : Complexity.BitEncoding A) (xs : List A) (limit : ℕ)
    (bound : ∀ x ∈ xs, (code.encode x).length ≤ limit) :
    (code.list.encode xs).length ≤ (6*limit+3)*xs.length+1 := by
  have content : (xs.map (fun x => (code.encode x).length)).sum ≤ limit*xs.length := by
    induction xs with
    | nil => simp
    | cons x tail ih =>
      have head := bound x (List.mem_cons_self)
      have rest := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one]
      omega
  have word := ListFlattenMachines.word_length_le_payload code xs
  rw [ListFlattenMachines.payloadSize_eq] at word
  nlinarith

private theorem mixedEncoding_length_le (g : MixedCode) (labels markCount limit : ℕ)
    (valid : g.Valid labels markCount) (labelBound : labels ≤ limit)
    (vBound : g.vertices ≤ limit) (mark_bound : markCount ≤ limit)
    (eBound : g.edges.length ≤ limit) (uBound : g.unaries.length ≤ limit) :
    (MixedCode.encoding.encode g).length ≤ 140*(limit+1)^2 := by
  have edge (e : ℕ × ℕ × ℕ) (mem : e ∈ g.edges) : (edgeItemEncoding.encode e).length ≤ 6*limit+3 := by
    obtain ⟨a,b,label⟩ := valid.1 e mem
    have src := encodeNat_length_le e.1
    have dst := encodeNat_length_le e.2.1
    have tag := encodeNat_length_le e.2.2
    simp only [edgeItemEncoding,BitEncoding.prod_length]
    omega
  have unary (u : ℕ × ℕ) (mem : u ∈ g.unaries) : (unaryItemEncoding.encode u).length ≤ 3*limit+1 := by
    obtain ⟨a,label⟩ := valid.2 u mem
    have vertex := encodeNat_length_le u.1
    have tag := encodeNat_length_le u.2
    simp only [unaryItemEncoding,BitEncoding.prod_length]
    omega
  have edges := (listEncoding_length_le edgeItemEncoding g.edges (6*limit+3) edge).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ eBound) 1)
  have unaries := (listEncoding_length_le unaryItemEncoding g.unaries (3*limit+1) unary).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ uBound) 1)
  have encoded : (MixedCode.encoding.encode g).length =
      2*g.vertices+2*(edgeItemEncoding.list.encode g.edges).length+(unaryItemEncoding.list.encode g.unaries).length+2 := by
    simp only [MixedCode.encoding,BitEncoding.retract,BitEncoding.prod_length,BitEncoding.unaryNat_length]
    dsimp only [edgeItemEncoding,unaryItemEncoding]
    omega
  rw [encoded]
  nlinarith

/-- Every numbered iterate of a fixed valid marked chord is written
by a polynomial-time TM2 on the unary depth. -/
theorem fp_numberedDoubleDiamondIterate_palette {b : ℕ} (period ordinaryMarks : ℕ) (oldTag : Fin 2)
    (body : MixedCode) (positive : 0 < period) (ports : 2 ≤ body.vertices)
    (valid : body.Valid (b+1) (ordinaryMarks+2)) :
    FP BitEncoding.unaryNat MixedCode.encoding (numberedDoubleDiamondIterate period ordinaryMarks oldTag body) := by
  let K := body.vertices + body.edges.length + body.unaries.length + 4*period + ordinaryMarks + b + 10
  let p : Polynomial ℕ := C (140*(K+1)^2) * (X+1)^2
  let step := numberedDoubleDiamond period ordinaryMarks oldTag
  let writer := Classical.choice (fp_numberedDoubleDiamond period ordinaryMarks oldTag)
  refine ⟨BoundedIterationMachine.fromSeedComputer MixedCode.encoding step body writer p ?_⟩
  intro n i hi
  let g := numberedDoubleDiamondIterate period ordinaryMarks oldTag body i
  let limit := K*(n+1)
  obtain ⟨vertices,edges,unaries⟩ := numberedDoubleDiamondIterate_counts period ordinaryMarks oldTag body positive i
  have bound (fixed grow : ℕ) (base : fixed ≤ K) (rate : grow ≤ K) :
      fixed+grow*i ≤ limit := by
    change _ ≤ K*(n+1)
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm (K*n) K]
    exact Nat.add_le_add base (Nat.mul_le_mul rate hi)
  have leVertices : g.vertices ≤ limit := by
    change g.vertices = _ at vertices
    rw [vertices]
    exact bound _ _ (by dsimp [K]; omega) (by dsimp [K]; omega)
  have leEdges : g.edges.length ≤ limit := by
    change g.edges.length = _ at edges
    rw [edges]
    exact bound _ _ (by dsimp [K]; omega) (by dsimp [K]; omega)
  have leUnaries : g.unaries.length ≤ limit := by
    change g.unaries.length = _ at unaries
    rw [unaries]
    exact bound _ _ (by dsimp [K]; omega) (by dsimp [K]; omega)
  have leMarks : ordinaryMarks+2 ≤ limit := by simpa using bound (ordinaryMarks+2) 0 (by dsimp [K]; omega) (Nat.zero_le K)
  have leLabels : b+1 ≤ limit := by
    simpa only [Nat.zero_mul,Nat.add_zero] using bound (b+1) 0 (by dsimp [K]; omega) (Nat.zero_le K)
  have fits := (numberedDoubleDiamondIterate_valid_palette period ordinaryMarks oldTag body ports valid i).2
  change (MixedCode.encoding.encode g).length ≤ p.eval n
  apply (mixedEncoding_length_le g _ _ limit fits leLabels leVertices leMarks leEdges leUnaries).trans
  have boundLimit : limit+1 ≤ (K+1)*(n+1) := by
    change K*(n+1)+1 ≤ (K+1)*(n+1)
    rw [Nat.add_mul K 1 (n+1),Nat.one_mul]
    omega
  simp only [p,eval_mul,eval_C,eval_pow,eval_add,eval_X,eval_one]
  calc
    _ ≤ 140*((K+1)*(n+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left boundLimit 2)
    _ = _ := by ring

end SymPlGH.TwoSorted
