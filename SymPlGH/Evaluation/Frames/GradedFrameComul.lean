module

public import SymPlGH.Evaluation.Frames.GradedFrameThreaded

/-!
# The frame coproduct in a monoidal graded bank

See Lemma 13.19.

The frame coproduct `m^*` is the adjoint of the frame product. Its proof mirrors the product's, step by step in
reverse, with the code coproducts `copyMatrix` and, in place of the cable of crossings of the tail through slot `0`, its
adjoint: the passage of slot `0` through the tail, a line cable of crossings (`cablePass_conjTranspose`, with opposite
crossings inverse, `CodeFamily.opposite`).
* `frameMul_eq_comp`: the frame product at `N + 2` slots as the composite of the product proof (pure matrices).
* `frameComul_mem`: the frame coproduct is a member when the code coproducts and the crossings are.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Opened SymPlGH.Record.Direct
open scoped Kronecker

/-- **The adjoint of a cabled passage is the line cable of the adjoint passages.** -/
theorem cablePass_conjTranspose {Y : Type} [Fintype Y] [DecidableEq Y] :
    ∀ {N : ℕ} {C : Fin (N + 1) → Type} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (P : ∀ i, Matrix (Y × C i) (C i × Y) ℂ), (cablePass P)ᴴ = lineCablePass (fun i => (P i)ᴴ)
  | 0, C, _, _, P => by
    ext ⟨c, y⟩ ⟨y', c'⟩
    simp [cablePass, cableBlocks, lineCablePass, passageBlock, oneSlotEquiv, Matrix.conjTranspose_apply]
  | N + 1, C, _, _, P => by
    have h : cablePass P = (successiveCablePassage (P 0) (cablePass fun i => P i.succ)).submatrix
        ((Equiv.refl Y).prodCongr (Fin.consEquiv C).symm) ((Fin.consEquiv C).symm.prodCongr (Equiv.refl Y)) := by
      rw [cablePass_succ]
      rfl
    rw [h, Matrix.conjTranspose_submatrix]
    change _ = (successiveCarrierPassage ((P 0)ᴴ) (lineCablePass fun i => (P i.succ)ᴴ)).submatrix _ _
    rw [← cablePass_conjTranspose (fun i => P i.succ), successiveCarrierPassage, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose]

namespace CodeFamily

variable {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ)

/-- **The frame product at `N + 2` slots as a composite**: the cable of crossings of the tail through slot `0`, the
COPY product of slot `0` and the product of the tail, reassociated and read on tuples. -/
theorem frameMul_eq_comp {N : ℕ} (sort : Fin (N + 2) → σ) :
    Fm.frameMul sort =
      ((((copyMatrix (Fm.X (sort 0)))ᴴ ⊗ₖ Fm.frameMul (fun i : Fin (N + 1) => sort i.succ)) *
        (((1 : Matrix (Fm.X (sort 0)) (Fm.X (sort 0)) ℂ) ⊗ₖ
          (((cablePass (fun i : Fin (N + 1) => Fm.cross (sort i.succ) (sort 0))) ⊗ₖ
            (1 : Matrix (Fm.Tup fun i : Fin (N + 1) => sort i.succ) (Fm.Tup fun i : Fin (N + 1) => sort i.succ) ℂ)).submatrix
              id (Equiv.prodAssoc _ _ _).symm).submatrix (Equiv.prodAssoc _ _ _).symm id).submatrix
          (Equiv.prodAssoc _ _ _) id)).submatrix id (Equiv.prodAssoc _ _ _)).submatrix
        (Fin.consEquiv fun i => Fm.X (sort i)).symm
        ((Fin.consEquiv fun i => Fm.X (sort i)).symm.prodCongr (Fin.consEquiv fun i => Fm.X (sort i)).symm) := by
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

end CodeFamily

namespace MonoidalBank

variable {G : Type} [Fintype G] [DecidableEq G] (B : MonoidalBank G)
  {σ : Type} [Fintype σ] [DecidableEq σ] (F : G → CodeFamily σ) (codeWord : σ → B.Wd)
  (codeChart : ∀ s, B.Chart (codeWord s) (dIdx fun a => (F a).X s))

/-- **The frame coproduct is a member** (Section 13): at the frame chart, when the codes are isometric with
their identities, COPY coproducts and crossings members. -/
theorem frameComul_mem (iso : ∀ s, B.iso (codeChart s))
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (comul : ∀ s, (fun a => copyMatrix ((F a).X s)) ∈ B.DMem (codeChart s) (B.dprod (codeChart s) (codeChart s)))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s))) :
    ∀ {N : ℕ} (sort : Fin (N + 1) → σ),
    (fun a => ((F a).frameMul sort)ᴴ) ∈
      B.DMem (B.codeCable F codeWord codeChart sort)
        (B.dprod (B.codeCable F codeWord codeChart sort) (B.codeCable F codeWord codeChart sort))
  | 0, sort => by
    change _ ∈ B.DMem (B.drel (codeChart (sort 0)) _)
      (B.dprod (B.drel (codeChart (sort 0)) _) (B.drel (codeChart (sort 0)) _))
    rw [dprod_drel]
    have k := DMem.relabel B (X' := fun a => (F a).Tup sort) (Y' := fun a => (F a).Tup sort × (F a).Tup sort)
      (fun a => slotOneEquiv (fun i => (F a).X (sort i)))
      (fun a => (slotOneEquiv (fun i => (F a).X (sort i))).prodCongr (slotOneEquiv (fun i => (F a).X (sort i))))
      (comul (sort 0))
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    ext ⟨x, y⟩ z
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
    -- slot `0` passes the tail: the adjoint of the cable of crossings
    have cable := B.dLineCable_mem (iso (sort 0)) (fun i : Fin (N + 1) => codeWord (sort i.succ))
      (fun i => codeChart (sort i.succ)) (fun i => iso (sort i.succ)) (fun i => wire (sort i.succ))
      (fun i a => (F a).cross (sort 0) (sort i.succ)) (fun i => cross (sort 0) (sort i.succ))
    have B1 := DMem.parallel B cable wireT
    have B2 := (DMem.assoc_out B _ _ _ _ _).mp B1
    have B3 := (DMem.assoc_in B _ _ _ _ _).mp B2
    have B4 := DMem.parallel B (wire (sort 0)) B3
    have B5 := DMem.assoc_in' B B4
    have IH := frameComul_mem iso wire comul cross (fun i : Fin (N + 1) => sort i.succ)
    have A4 := DMem.parallel B (comul (sort 0)) IH
    have S := DMem.series B (B.iso_dprod (B.iso_dprod (iso (sort 0)) (iso (sort 0))) (B.iso_dprod isoT isoT))
      A4 B5
    have S2 := DMem.assoc_out' B S
    change _ ∈ B.DMem (B.drel (B.dprod X0 T) _) (B.dprod (B.drel (B.dprod X0 T) _) (B.drel (B.dprod X0 T) _))
    rw [dprod_drel]
    have k := DMem.relabel B (X' := fun a => (F a).Tup sort) (Y' := fun a => (F a).Tup sort × (F a).Tup sort)
      (fun a => (Fin.consEquiv fun i => (F a).X (sort i)).symm)
      (fun a => ((Fin.consEquiv fun i => (F a).X (sort i)).symm).prodCongr
        (Fin.consEquiv fun i => (F a).X (sort i)).symm) S2
    refine Set.mem_of_eq_of_mem ?_ k
    funext a
    have hc : lineCablePass (fun i : Fin (N + 1) => (F a).cross (sort 0) (sort i.succ)) =
        (cablePass (fun i : Fin (N + 1) => (F a).cross (sort i.succ) (sort 0)))ᴴ := by
      rw [cablePass_conjTranspose]
      congr 1
      funext i
      exact (F a).opposite (sort i.succ) (sort 0)
    rw [(F a).frameMul_eq_comp sort, hc]
    simp only [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose]

end MonoidalBank

end SymPlGH.Evaluation.Frames
