/-
Copied from `planar-homomorphisms-lean/PlanarHom/ParallelSourceRowPositions.lean`,
commit `9428e8f8abc4ce6ee4d6e3b484675afdd2330df8` (Apache 2.0).
See `licenses/PlanarHom-Apache-2.0.txt`.
-/

module

public import PlanarHom.ParallelSourceRows

/-! Exact positions in each materialized parallel-copy block. -/

@[expose] public section

noncomputable section
open Classical
namespace PlanarHom.ParallelSource
open MultiGraph MultiGraph.Kasteleyn PlanarityLRRealization
variable {E : Type}

 theorem expand_length (t : ℕ) (xs : List (Dart E)) : (expand t xs).length=xs.length*t := by
  induction xs with
  | nil => simp [expand]
  | cons a xs ih =>
      change (copies t a++expand t xs).length=(xs.length+1)*t
      rw [List.length_append,ih]
      simp [copies,Nat.add_mul,Nat.add_comm]

 theorem block_position_bound {t : ℕ} (xs : List (Dart E)) (i : Fin xs.length) (j : Fin t) :
    i.val*t+j.val<(expand t xs).length := by
  rw [expand_length]
  have hi := i.isLt
  have hj := j.isLt
  nlinarith

 theorem expand_get {t : ℕ} (xs : List (Dart E)) (i : Fin xs.length) (j : Fin t) :
    (expand t xs)[i.val*t+j.val]'(block_position_bound xs i j)=copyDart (xs.get i) j := by
  induction xs with
  | nil => exact i.elim0
  | cons a xs ih =>
      refine Fin.cases ?_ (fun k => ?_) i
      · change (copies t a++expand t xs)[0*t+j.val]'_=copyDart a j
        simpa [copies] using
          (List.getElem_append_left (as := copies t a) (bs := expand t xs)
            (i := j.val) (by simpa [copies] using j.isLt))
      · change (copies t a++expand t xs)[k.succ.val*t+j.val]'_=copyDart (xs.get k) j
        have hidx : (copies t a).length ≤ k.succ.val*t+j.val := by
          simp only [copies,List.length_map,List.length_finRange,Fin.val_succ,Nat.add_mul,Nat.one_mul]
          omega
        have he : k.succ.val*t+j.val-(copies t a).length=k.val*t+j.val := by
          simp only [copies,List.length_map,List.length_finRange,Fin.val_succ,Nat.add_mul,Nat.one_mul]
          omega
        calc
          _ = (expand t xs)[k.succ.val*t+j.val-(copies t a).length]'_ :=
            List.getElem_append_right (as := copies t a) (bs := expand t xs)
              (i := k.succ.val*t+j.val) hidx
          _ = copyDart (xs.get k) j := by simpa only [he] using ih k
end PlanarHom.ParallelSource
