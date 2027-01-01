module

public import SymPlGH.Evaluation.Frames.GradedFrameCable
public import SymPlGH.Evaluation.Frames.Frame

/-!
# The frame product in a monoidal graded bank

Lemma 13.19 (the full frame `A` has `n_s` slots of each sort and multiplies slotwise, using the symmetries to
interleave the factors; slot products, units, adjoints and permutations on the full frame are actual).

The codes sit on diagonal families with a code family at every point (`F : G → CodeFamily σ`, the code `s`
on the coordinates `(F α).X s` at `(α, α)`). A cable of diagonal codes passing a diagonal carrier by
members passes it, pointwise by the cabled passage `cablePass`, by a member (`dCablePass_mem`).
The frame product on the slots of sorts `sort` (`CodeFamily.frameMul`, at every point) is a member at the
frame chart (`frameMul_mem`) when the codes are isometric with members as identities, COPY products and
crossings: at `N + 2` slots the tail of the first factor passes slot `0` of the second by the cable of
code crossings, and then slot `0` and the tail multiply.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened
open scoped Kronecker

variable {G : Type} [Fintype G] [DecidableEq G]

namespace MonoidalBank

variable (B : MonoidalBank G)

/-- **The cabled passage of a frame through a diagonal carrier is a member**, pointwise the cabled
passage `cablePass` of the slot passages Lemma 13.19. -/
theorem dCablePass_mem {x : B.Wd} {Y : G → Type} [∀ a, Fintype (Y a)] [∀ a, DecidableEq (Y a)]
    {H : B.Chart x (dIdx Y)} (hH : B.iso H) :
    ∀ {N : ℕ} {C : Fin (N + 1) → G → Type} [∀ i a, Fintype (C i a)] [∀ i a, DecidableEq (C i a)]
    (W : Fin (N + 1) → B.Wd) (χ : ∀ i, B.Chart (W i) (dIdx (C i))) (_iso : ∀ i, B.iso (χ i))
    (_wire : ∀ i, (fun a => (1 : Matrix (C i a) (C i a) ℂ)) ∈ B.DMem (χ i) (χ i))
    (P : ∀ i a, Matrix (Y a × C i a) (C i a × Y a) ℂ)
    (_mem : ∀ i, (fun a => P i a) ∈ B.DMem (B.dprod (χ i) H) (B.dprod H (χ i))),
    (fun a => cablePass (fun i => P i a)) ∈ B.DMem (B.dprod (B.cableChart W χ) H) (B.dprod H (B.cableChart W χ))
  | 0, C, _, _, W, χ, _, _, P, mem => by
    change _ ∈ B.DMem (B.dprod (B.drel (χ 0) _) H) (B.dprod H (B.drel (χ 0) _))
    rw [dprod_drel_left, dprod_drel_right]
    have k := DMem.relabel B (X' := fun a => (∀ i, C i a) × Y a) (Y' := fun a => Y a × ∀ i, C i a)
      (fun a => (slotOneEquiv (fun i => C i a)).prodCongr (Equiv.refl (Y a)))
      (fun a => (Equiv.refl (Y a)).prodCongr (slotOneEquiv (fun i => C i a))) (mem 0)
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext ⟨y, o⟩ ⟨i, z⟩
    simp [cablePass, cableBlocks, slotOneEquiv, passageBlock]
  | N + 1, C, _, _, W, χ, iso, wire, P, mem => by
    set T := B.cableChart (fun i => W i.succ) (fun i => χ i.succ) with hT
    have isoT : B.iso T := B.iso_cableChart _ _ (fun i => iso i.succ)
    have wireT := B.cableChart_wire (fun i => W i.succ) (fun i => χ i.succ) (fun i => wire i.succ)
    have tail := dCablePass_mem hH (fun i => W i.succ) (fun i => χ i.succ) (fun i => iso i.succ)
      (fun i => wire i.succ) (fun i => P i.succ) (fun i => mem i.succ)
    have S1 := DMem.assoc_out' B (DMem.assoc_in' B (DMem.parallel B (wire 0) tail))
    have S2 := (DMem.assoc_out B _ _ _ _ _).mp (DMem.parallel B (mem 0) wireT)
    have S := DMem.series B (B.iso_dprod (B.iso_dprod (iso 0) hH) isoT) S1 S2
    change _ ∈ B.DMem (B.dprod (B.drel (B.dprod (χ 0) T) _) H) (B.dprod H (B.drel (B.dprod (χ 0) T) _))
    rw [dprod_drel_left, dprod_drel_right]
    have k := DMem.relabel B (X' := fun a => (∀ i, C i a) × Y a) (Y' := fun a => Y a × ∀ i, C i a)
      (fun a => ((Fin.consEquiv fun i => C i a).symm).prodCongr (Equiv.refl (Y a)))
      (fun a => (Equiv.refl (Y a)).prodCongr (Fin.consEquiv fun i => C i a).symm) S
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext ⟨y, o⟩ ⟨i, z⟩
    simp only [cablePass, Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Equiv.prodCongr_apply, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, Equiv.coe_refl, Prod.map, Fin.consEquiv_symm_apply, id]
    rw [cableBlocks_succ]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Matrix.mul_apply]
    rw [Finset.sum_eq_single (i 0) (fun b _ hb => by simp [hb]) (by simp)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (Fin.tail o) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [ite_true]
    rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : G → CodeFamily σ) (codeWord : σ → B.Wd)
  (codeChart : ∀ s, B.Chart (codeWord s) (dIdx fun a => (F a).X s))

/-- **The chart of the frame on the slots of sorts `sort`**: the cable of the code charts. -/
abbrev codeCable {N : ℕ} (sort : Fin (N + 1) → σ) :
    B.Chart (B.cableWord fun i => codeWord (sort i)) (dIdx fun a => (F a).Tup sort) :=
  B.cableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))

/-- **The frame product is a member** (Lemma 13.19): at the frame chart, when every code is isometric with its
identity, its COPY product and its crossings with every code members. -/
theorem frameMul_mem (iso : ∀ s, B.iso (codeChart s))
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (mul : ∀ s, (fun a => (copyMatrix ((F a).X s))ᴴ) ∈ B.DMem (B.dprod (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s))) :
    ∀ {N : ℕ} (sort : Fin (N + 1) → σ),
    (fun a => (F a).frameMul sort) ∈
      B.DMem (B.dprod (B.codeCable F codeWord codeChart sort) (B.codeCable F codeWord codeChart sort))
        (B.codeCable F codeWord codeChart sort)
  | 0, sort => by
    change _ ∈ B.DMem (B.dprod (B.drel (codeChart (sort 0)) _) (B.drel (codeChart (sort 0)) _))
      (B.drel (codeChart (sort 0)) _)
    rw [dprod_drel]
    have k := DMem.relabel B (X' := fun a => (F a).Tup sort × (F a).Tup sort) (Y' := fun a => (F a).Tup sort)
      (fun a => (slotOneEquiv (fun i => (F a).X (sort i))).prodCongr (slotOneEquiv (fun i => (F a).X (sort i))))
      (fun a => slotOneEquiv (fun i => (F a).X (sort i))) (mul (sort 0))
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext z ⟨x, y⟩
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, copyMatrix, CodeFamily.frameMul_succ,
      slotOneEquiv]
    rw [Fintype.sum_unique]
    simp only [CodeFamily.headCross, cableBlocks, List.ofFn_zero, List.prod_nil, CodeFamily.frameMul_zero,
      mul_one, Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodUnique_apply,
      Fin.consEquiv_symm_apply]
    by_cases h1 : x 0 = z 0 <;> by_cases h2 : y 0 = z 0 <;> simp [h1, h2]
    · exact fun h => h2 h.symm
  | N + 1, sort => by
    set X0 := codeChart (sort 0)
    set T := B.codeCable F codeWord codeChart (fun i : Fin (N + 1) => sort i.succ) with hT
    have isoT : B.iso T := B.iso_cableChart _ _ (fun i => iso (sort i.succ))
    have wireT := B.cableChart_wire (fun i : Fin (N + 1) => codeWord (sort i.succ))
      (fun i => codeChart (sort i.succ)) (fun i => wire (sort i.succ))
    -- the cable of the tail codes through the code of slot `0`
    have cable := B.dCablePass_mem (iso (sort 0)) (fun i : Fin (N + 1) => codeWord (sort i.succ))
      (fun i => codeChart (sort i.succ)) (fun i => iso (sort i.succ)) (fun i => wire (sort i.succ))
      (fun i a => (F a).cross (sort i.succ) (sort 0)) (fun i => cross (sort i.succ) (sort 0))
    have B1 := DMem.parallel B cable wireT
    have B2 := (DMem.assoc_in B _ _ _ _ _).mp B1
    have B3 := (DMem.assoc_out B _ _ _ _ _).mp B2
    have B4 := DMem.parallel B (wire (sort 0)) B3
    have B5 := DMem.assoc_out' B B4
    have IH := frameMul_mem iso wire mul cross (fun i : Fin (N + 1) => sort i.succ)
    have A4 := DMem.parallel B (mul (sort 0)) IH
    have S := DMem.series B (B.iso_dprod (B.iso_dprod (iso (sort 0)) (iso (sort 0))) (B.iso_dprod isoT isoT))
      B5 A4
    have S2 := DMem.assoc_in' B S
    change _ ∈ B.DMem (B.dprod (B.drel (B.dprod X0 T) _) (B.drel (B.dprod X0 T) _)) (B.drel (B.dprod X0 T) _)
    rw [dprod_drel]
    have k := DMem.relabel B (X' := fun a => (F a).Tup sort × (F a).Tup sort) (Y' := fun a => (F a).Tup sort)
      (fun a => ((Fin.consEquiv fun i => (F a).X (sort i)).symm).prodCongr
        (Fin.consEquiv fun i => (F a).X (sort i)).symm)
      (fun a => (Fin.consEquiv fun i => (F a).X (sort i)).symm) S2
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext z ⟨x, y⟩
    rw [CodeFamily.frameMul_succ]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.conjTranspose_apply, copyMatrix, Equiv.prodCongr_apply, Prod.map,
      Equiv.prodAssoc_apply, Equiv.prodAssoc_symm_apply, id, Fin.consEquiv_symm_apply, cablePass]
    simp only [ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one, star_one, star_zero,
      apply_ite star, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _

end MonoidalBank

end SymPlGH.Evaluation.Frames
