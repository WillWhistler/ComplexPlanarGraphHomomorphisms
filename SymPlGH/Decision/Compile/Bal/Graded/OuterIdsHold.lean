module

public import SymPlGH.Decision.Compile.Bal.Graded.OuterAct
public import SymPlGH.Decision.Compile.Bal.Graded.IdHolds

@[expose] public section

attribute [local simp] Function.swap

/-!
# The action identities of an outer letter from its checks

Section 43 for the letters outside the shape of a grading part. The
further identities `outerIds` of an outer letter hold at the flat matrices exactly when the letter passes its checks
in the shape with the outer letters appended: with the basis slots the unit columns, the action slots of the
reference of its size and the action slots of the outer letter of the size of the letter, every identity is the flat
form of one check (`outerIds_of_letterChecks`), and conversely (`letterChecks_of_outerIds`, so
`letterChecks_iff_outerIds`). For all outer letters at once this is the outer part of the identities required by a
grading part (`outerIdsAll_of_letterChecks`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open scoped Matrix

variable {s : Shape} {A : ℕ → FM} {g : GPart}

local notation "Pu" => Pushes (s.mat A) s.rows s.cols

/-- An identity holds when its two sides push square matrices of one size with equal square parts. -/
theorem idHolds_of_pushes {a b : List MTok} {n : ℕ} {F G : FM} (ha : Pu a (n, n, F)) (hb : Pu b (n, n, G))
    (h : fmat n F = fmat n G) : IdHolds (s.mat A) s.rows s.cols (a, b) :=
  ⟨n, n, F, G, mres_of_pushes ha, mres_of_pushes hb, (fbox_eq_iff n F G).2 h⟩

/-- **The action identities of an outer letter from its checks** (Section 43): the converse of
`letterChecks_of_outerIds`. -/
theorem outerIds_of_letterChecks {m : ℕ} (hm : m < g.outer.length) (hsz : OuterSizes s g m)
    (hb : BasisCols s A g) (hk : 0 < s.kdim) (hs : ActSizes s)
    (hL : (s.withOuter g.outer).LetterChecks A (s.dims.length + m)) :
    ∀ e ∈ outerIds (ltabOf s g) (s.dims.length + 1 + m), IdHolds (s.mat A) s.rows s.cols e := by
  set n := (s.withOuter g.outer).dim (s.dims.length + m) with hn
  have hd : (g.outer.getD m default).1 = n := (withOuter_dim_outer hm).symm
  have pL : ∀ i < s.kdim, Pu [(0, (ltabOf s g).aL (s.dims.length + 1 + m) i, 0)]
      (n, n, s.mat A ((s.withOuter g.outer).actLIdx (s.dims.length + m + 1) i)) := fun i hi => by
    have h := pushes_outerL (A := A) hm hsz hi
    rw [hd, ← withOuter_actL_outer hm] at h
    exact h
  have pR : ∀ i < s.kdim, Pu [(0, (ltabOf s g).aR (s.dims.length + 1 + m) i, 0)]
      (n, n, s.mat A ((s.withOuter g.outer).actRIdx (s.dims.length + m + 1) i)) := fun i hi => by
    have h := pushes_outerR (A := A) hm hsz hi
    rw [hd, ← withOuter_actR_outer hm] at h
    exact h
  have bL : ∀ i < s.kdim, Boxed n n (s.mat A ((s.withOuter g.outer).actLIdx (s.dims.length + m + 1) i)) :=
    fun i hi => by
      rw [withOuter_actL_outer hm, Shape.mat, (hsz i hi).1, (hsz i hi).2.1, hd]
      exact boxed_fbox _ _ _
  have bR : ∀ i < s.kdim, Boxed n n (s.mat A ((s.withOuter g.outer).actRIdx (s.dims.length + m + 1) i)) :=
    fun i hi => by
      rw [withOuter_actR_outer hm, Shape.mat, (hsz i hi).2.2.1, (hsz i hi).2.2.2, hd]
      exact boxed_fbox _ _ _
  have hdim : (ltabOf s g).dimC (s.dims.length + 1 + m) = n := by rw [ltab_dimC_outer hm, hd]
  have e1 : Pu [(1, (ltabOf s g).dimC (s.dims.length + 1 + m), 0)] (n, n, fid n) := by
    rw [hdim]; exact Pushes.idm n 0
  have hz := Shape.withOuter_actLIdx s g.outer (Nat.zero_le _)
  intro e he
  simp only [outerIds, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_singleton] at he
  rcases he with ((((((⟨i, hi, j, hj, rfl⟩ | rfl) | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) |
    ⟨i, hi, j, hj, rfl⟩)
  · -- the products of the left action
    refine idHolds_of_pushes (Pushes.mul (pL i hi) (pL j hj) rfl 0 0)
      (pushes_sumScal (a := fun l => cstT (ltabOf s g) l i j)
        (b := fun l => [(0, (ltabOf s g).aL (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_cstT hb hk hs hl hi hj) pL bL) ?_
    have h := hL.mulL ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Shape.letL, Shape.cst, Shape.regL, hz] at h
    rw [fmat_fmul, fmat_sum_range]
    simp only [cstN, fmat_fmul]
    exact h
  · -- the unit of the left action
    refine idHolds_of_pushes (pushes_sumScal (a := fun l => traceT (ltabOf s g) [(0, (ltabOf s g).aL 0 l, 0)])
        (b := fun l => [(0, (ltabOf s g).aL (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_traceT hb hk (pushes_ref (g := g) hs hl)) pL bL) e1 ?_
    have h := hL.unitL
    simp only [Shape.letL, Shape.regL, hz] at h
    rw [fmat_sum_range, fmat_fid]
    exact h
  · -- the left action is self-adjoint
    refine idHolds_of_pushes (Pushes.adj (pL i hi) 0 0) (pL i hi) ?_
    rw [fmat_fadj]
    exact hL.saL ⟨i, hi⟩
  · -- the products of the right action
    refine idHolds_of_pushes (Pushes.mul (pR i hi) (pR j hj) rfl 0 0)
      (pushes_sumScal (a := fun l => cstT (ltabOf s g) l j i)
        (b := fun l => [(0, (ltabOf s g).aR (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_cstT hb hk hs hl hj hi) pR bR) ?_
    have h := hL.mulR ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Shape.letR, Shape.cst, Shape.regL, hz] at h
    rw [fmat_fmul, fmat_sum_range]
    simp only [cstN, fmat_fmul]
    exact h
  · -- the unit of the right action
    refine idHolds_of_pushes (pushes_sumScal (a := fun l => traceT (ltabOf s g) [(0, (ltabOf s g).aL 0 l, 0)])
        (b := fun l => [(0, (ltabOf s g).aR (s.dims.length + 1 + m) l, 0)]) hk
        (fun l hl => pushes_traceT hb hk (pushes_ref (g := g) hs hl)) pR bR) e1 ?_
    have h := hL.unitR
    simp only [Shape.letR, Shape.regL, hz] at h
    rw [fmat_sum_range, fmat_fid]
    exact h
  · -- the right action is self-adjoint
    refine idHolds_of_pushes (Pushes.adj (pR i hi) 0 0) (pR i hi) ?_
    rw [fmat_fadj]
    exact hL.saR ⟨i, hi⟩
  · -- the two actions commute
    refine idHolds_of_pushes (Pushes.mul (pL i hi) (pR j hj) rfl 0 0) (Pushes.mul (pR j hj) (pL i hi) rfl 0 0) ?_
    rw [fmat_fmul, fmat_fmul]
    exact hL.comm ⟨i, hi⟩ ⟨j, hj⟩

/-- **The action identities of all outer letters** (the outer part of the identities required by a grading part)
from their checks. -/
theorem outerIdsAll_of_letterChecks (hsz : ∀ m < g.outer.length, OuterSizes s g m) (hb : BasisCols s A g)
    (hk : 0 < s.kdim) (hs : ActSizes s)
    (hL : ∀ m < g.outer.length, (s.withOuter g.outer).LetterChecks A (s.dims.length + m)) :
    ∀ e ∈ (List.range g.outer.length).flatMap (fun m => outerIds (ltabOf s g) (s.dims.length + 1 + m)),
      IdHolds (s.mat A) s.rows s.cols e := by
  intro e he
  obtain ⟨m, hm, he⟩ := List.mem_flatMap.1 he
  have hm' := List.mem_range.1 hm
  exact outerIds_of_letterChecks hm' (hsz m hm') hb hk hs (hL m hm') e he

end SymPlGH.Decision.Compile.Bal.Graded
