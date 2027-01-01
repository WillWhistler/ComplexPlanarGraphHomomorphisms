/-
Copied from `planar-homomorphisms-lean/PlanarHom/PottsRandomClusterParallel.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.PottsRandomClusterPolynomial
public import PlanarHom.MixedParallelSemantics
public import PlanarHom.RootedHomogeneousSemantics

/-! Exact arbitrary-rational random-cluster parallel replacement for the actual
numeric occurrence code. Polynomial identity extends the proved finite-color
expansion, so no positive-integer restriction is imposed on the color variable. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.Complexity.MixedCode
open MultiGraph
variable {C : Type} [Fintype C]

theorem unweighted_parallelCode (g : MixedCode) (hg : g.Valid 1 0) (l : ℕ)
    (M : Matrix C C ℚ) :
    ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)).unweighted M=
      (g.toMultiGraph hg).unweighted (fun i j => M i j^l) := by
  change ((g.parallelLabel 0 l).toMultiGraph _).partition M (fun _ => 1)=_
  rw [← evaluate_homogeneous (g.parallelLabel 0 l) (parallelLabel_valid 0 l 1 0 g hg)]
  rw [evaluate_parallelLabel g hg 0 l]
  have hm : (fun (j : Fin 1) i k => if j.val=0 then M i k^l else M i k)=
      fun (_ : Fin 1) i k => M i k^l := by
    funext j i k
    have : j.val=0 := by omega
    simp [this]
  rw [hm]
  exact evaluate_homogeneous g hg (M := Matrix.of (fun i j => M i j ^ l))
    (w := fun _ => (1 : ℚ))

theorem randomCluster_parallelCode_nat (g : MixedCode) (hg : g.Valid 1 0)
    (l q : ℕ) (v : ℚ) :
    ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)).randomCluster q v=
      (g.toMultiGraph hg).randomCluster q ((1+v)^l-1) := by
  let M : Matrix (Fin q) (Fin q) ℚ := fun i j => (if i=j then v else 0)+1
  calc
    _ = ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)).unweighted M := by
      simpa [M] using
        (weighted_randomCluster
          ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)) q v).symm
    _ = (g.toMultiGraph hg).unweighted (fun i j => M i j ^ l) :=
      unweighted_parallelCode g hg l M
    _ = (g.toMultiGraph hg).unweighted
          (fun i j => (if i=j then (1+v)^l-1 else 0)+1) := by
      congr 1
      funext i j
      by_cases h : i=j <;> simp [M,h,add_comm]
    _ = _ := by
      simpa using (weighted_randomCluster (g.toMultiGraph hg) q ((1+v)^l-1))

theorem randomCluster_parallelCode (g : MixedCode) (hg : g.Valid 1 0)
    (l : ℕ) (Q v : ℚ) :
    ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)).randomCluster Q v=
      (g.toMultiGraph hg).randomCluster Q ((1+v)^l-1) := by
  let P := ((g.parallelLabel 0 l).toMultiGraph (parallelLabel_valid 0 l 1 0 g hg)).randomClusterColorPolynomial v
  let R := (g.toMultiGraph hg).randomClusterColorPolynomial ((1+v)^l-1)
  have hpoly : P=R := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℚ))).mono
    intro x hx
    obtain ⟨n,rfl⟩ := hx
    simpa only [P,R,eval_randomClusterColorPolynomial, Set.mem_ofPred_eq] using
      randomCluster_parallelCode_nat g hg l n v
  simpa only [P,R,eval_randomClusterColorPolynomial] using congrArg (Polynomial.eval Q) hpoly
end PlanarHom.Complexity.MixedCode
