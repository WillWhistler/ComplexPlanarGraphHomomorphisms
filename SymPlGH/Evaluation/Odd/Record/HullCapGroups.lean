module

public import SymPlGH.Evaluation.Odd.Record.HullTreeGroups
public import SymPlGH.Evaluation.Odd.Record.Cap.CapVerticesFold
public import SymPlGH.Evaluation.Odd.Record.Cap.CapStepFacts

/-!
# The groups of a cap system, and the order of the blocks

Lemma 15.18 and Theorem 15.20 (a cap system closes adjacent letters one at a time; a noncrossing cup system on an
interval is a tree of this kind; in the super case one reorders by the symmetry first, the even projection having a
line of definite parity, so that the product is of homogeneous vectors with the prescribed permutation signs).

The positions of the caps of a cap system, the last cap first, form a built family on its word
(`built_capVertices`): the last cap applied closes the first group of the reversed insertions. Reversing the order of a
list of homogeneous blocks with distinct positions changes their product by a constant sign (`blkProd_reverse`): the
Koszul exponent changes by the products of the parities of the pairs of blocks (`invSum_reverse_flatMap`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open HullProduct
open SymPlGH.Evaluation.Odd.Overlap (sgn)

section Caps

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- The `m` numbers after the first `a` of `range (a + m + b)` are `range' a m`. -/
theorem take_drop_range (a m b : ℕ) : ((List.range (a + m + b)).drop a).take m = List.range' a m := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_range, List.length_range']
    omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_range, List.getElem_range']
    omega

/-- **The positions of the caps of a cap system, the last cap first, are a built family on its word.** -/
theorem built_capVertices {w : List (Fin n)} {c : Expr S w []} (hc : IsCapSystem c) :
    ∀ ℓ : Expr.Labels G readers c,
      Built w.length ((capVertices c ℓ (List.range w.length)).reverse.map CapVertex.positions) := by
  induction hc with
  | done => intro ℓ; exact Built.nil
  | @cap l r k hk rest hrest ih =>
    intro ℓ
    rw [CapFold.capVertices_step k hk rest ℓ]
    have hN : ((l ++ S.input k) ++ r).length = l.length + (S.input k).length + r.length := by
      simp only [List.length_append]
    have hN' : ((l ++ []) ++ r).length = l.length + r.length := by simp
    rw [hN, take_drop_range]
    have horig : (List.range (l.length + (S.input k).length + r.length)).take l.length ++
        (List.range (l.length + (S.input k).length + r.length)).drop (l.length + (S.input k).length) =
        (List.range (l.length + r.length)).map (gapMove l.length (S.input k).length) := by
      rw [CapFold.range_take_drop _ l.length (S.input k).length (by omega),
        show l.length + (S.input k).length + r.length - (S.input k).length = l.length + r.length by omega]
      refine List.map_congr_left fun i _ => ?_
      simp only [gapMove]
      split_ifs <;> omega
    rw [horig, CapFold.capVertices_map _ hrest]
    have h1 := ih ℓ.2.2
    rw [hN'] at h1
    have h2 := Built.ins l.length (S.input k).length (by omega) h1
    rw [show l.length + r.length + (S.input k).length = l.length + (S.input k).length + r.length by omega] at h2
    refine (congrArg (Built _) ?_).mpr h2
    simp only [List.reverse_cons, List.map_append, List.map_reverse, List.map_map, List.map_cons, List.map_nil,
      Function.comp_def, CapFold.mapPos]

end Caps

/-! ## Reversing the order of homogeneous blocks -/

/-- The sum of the products of the pairs `i < j` of a list. -/
def pairSum : List (ZMod 2) → ZMod 2
  | [] => 0
  | x :: xs => x * xs.sum + pairSum xs

/-- **The Koszul exponent of the reversed order of blocks** with distinct positions: the products of the parities of
the pairs of blocks are added. -/
theorem invSum_reverse_flatMap (par : ℕ → ZMod 2) : ∀ (bl : List ((List ℕ → ℂ) × List ℕ)),
    (bl.flatMap Prod.snd).Nodup →
      invSum par (bl.reverse.flatMap Prod.snd) =
        invSum par (bl.flatMap Prod.snd) + pairSum (bl.map fun B => (B.2.map par).sum)
  | [], _ => by simp [pairSum]
  | B :: bl, hnd => by
    rw [List.flatMap_cons] at hnd
    obtain ⟨-, hnd', hdisj⟩ := List.nodup_append.mp hnd
    have ih := invSum_reverse_flatMap par bl hnd'
    have hperm : (bl.reverse.flatMap Prod.snd).Perm (bl.flatMap Prod.snd) := (List.reverse_perm bl).flatMap_right _
    have hd : ∀ a ∈ bl.reverse.flatMap Prod.snd, ∀ b ∈ B.2, a ≠ b := fun a ha b hb e =>
      hdisj b hb a (hperm.subset ha) e.symm
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      invSum_swap par _ _ hd, invSum_append_cross, List.flatMap_cons, invSum_append_cross, ih, List.map_cons, pairSum]
    have hcross : (B.2.map fun x => ((bl.reverse.flatMap Prod.snd).map fun y =>
        if y < x then par x * par y else 0).sum).sum =
        (B.2.map fun x => ((bl.flatMap Prod.snd).map fun y => if y < x then par x * par y else 0).sum).sum :=
      congrArg List.sum (List.map_congr_left fun x _ => (hperm.map _).sum_eq)
    have hsum : ((bl.reverse.flatMap Prod.snd).map par).sum = (bl.map fun B => (B.2.map par).sum).sum := by
      rw [(hperm.map par).sum_eq, sum_flatMap_snd]
    rw [hcross, hsum]
    ring

/-- **Reversing the order of homogeneous blocks with distinct positions** changes their product by a constant sign. -/
theorem blkProd_reverse {p : ℕ} (spin : Fin p → ℕ) (parity : Fin p → ℕ → ZMod 2) (U : List (Fin p))
    (bl : List ((List ℕ → ℂ) × List ℕ)) (hnd : (bl.flatMap Prod.snd).Nodup)
    (hhom : ∀ B ∈ bl, HomogAt spin parity U B.2 B.1) :
    ∃ e : ZMod 2, ∀ s : WordIdx spin U, blkProd (wordProfile parity U) bl.reverse (wordIdxNats s) =
      sgn ℂ e * blkProd (wordProfile parity U) bl (wordIdxNats s) := by
  classical
  let eB : (List ℕ → ℂ) × List ℕ → ZMod 2 := fun B =>
    if h : HomogAt spin parity U B.2 B.1 then h.choose else 0
  refine ⟨pairSum (bl.map eB), fun s => ?_⟩
  by_cases hz : ∃ B ∈ bl, B.1 (B.2.map fun q => (wordIdxNats s).getD q 0) = 0
  · obtain ⟨B, hB, h0⟩ := hz
    have hp : ∀ bl' : List ((List ℕ → ℂ) × List ℕ), B ∈ bl' →
        (bl'.map fun B' => B'.1 (B'.2.map fun q => (wordIdxNats s).getD q 0)).prod = 0 := fun bl' hB' =>
      List.prod_eq_zero (List.mem_map.mpr ⟨B, hB', h0⟩)
    unfold blkProd
    rw [hp _ (List.mem_reverse.mpr hB), hp _ hB, mul_zero, mul_zero, mul_zero]
  have hz' : ∀ B ∈ bl, B.1 (B.2.map fun q => (wordIdxNats s).getD q 0) ≠ 0 := fun B hB h0 => hz ⟨B, hB, h0⟩
  have hpar : (bl.map fun B => (B.2.map fun q => wordProfile parity U q ((wordIdxNats s).getD q 0)).sum) =
      bl.map eB := by
    refine List.map_congr_left fun B hB => ?_
    have h := hhom B hB
    simp only [eB, h, ↓reduceDIte]
    exact h.choose_spec s (hz' B hB)
  unfold blkProd
  rw [invSum_reverse_flatMap _ bl hnd, hpar, sgnC_add, List.map_reverse, List.prod_reverse]
  ring

end SymPlGH.Evaluation.Odd.Record
