module

public import SymPlGH.Even.Direct.Even.EvenRouteFrameUnit

/-!
# The product of the frame as a bank member

Theorem 13.16 (the full frame `A` has `n_s` slots of each sort. It is multiplied slotwise, the symmetries
interleaving the factors; slot products, units, adjoints and permutations on the full frame are actual), Lemma 14.35.

The frame product on the slots `0, …, N` is computed in its first slot (`frameMul_succ`): the first
slot of the second factor passes the remaining slots of the first factor by the cabled crossings of
the codes (`headCross`, a cable of code crossings through the code of slot `0`), then the two copies
of slot `0` are multiplied by the COPY product of their code and the remaining slots by the frame
product of the tail. Placed on the concatenated code words at the ordered product of the code charts,
it is therefore a series and parallel composite of the cable of code crossings (`currentCodeMapBank_frameCable`),
the COPY products of the codes and the code wires (`currentCodeMapBank_frameMul`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.TwoSorted.ResiduePalette

open SymPlGH.TwoSorted.MarkedRectangularOperator

variable {l r : ℕ} {P : Presentation l r} (R : ResiduePalette P)
  {n a b c : ℕ} {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype E]
  {u : Fin a → Bool} {v : Fin b → Bool} {w : Fin c → Bool} {word : Fin n → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
  {s : Fin c → R.PortCurrent} {t : Fin n → R.PortCurrent}
  {A : Matrix (Fin a → Fin l ⊕ Fin r) I ℂ} {B : Matrix (Fin b → Fin l ⊕ Fin r) J ℂ}
  {C : Matrix (Fin c → Fin l ⊕ Fin r) K ℂ} {F : Matrix (Fin n → Fin l ⊕ Fin r) E ℂ}

/-- The inverse input reassociation, keeping the same currents. -/
theorem currentCodeMapBank_assocInputLeft {T : Matrix E (I × (J × K)) ℂ}
    (actual : T ∈ R.currentCodeMapBank (Fin.append u (Fin.append v w)) word
      (Fin.append p (Fin.append q s)) t (orderedProductChart A (orderedProductChart B C)) F) :
    T.submatrix id (Equiv.prodAssoc I J K) ∈ R.currentCodeMapBank (Fin.append (Fin.append u v) w) word
      (Fin.append (Fin.append p q) s) t (orderedProductChart (orderedProductChart A B) C) F :=
  R.currentCodeMapBank_recastCuts actual (Nat.add_assoc a b c) rfl (Fin.append_assoc u v w).symm rfl
    (Fin.append_assoc p q s).symm rfl (Equiv.prodAssoc I J K) (Equiv.refl E)
    (orderedProductChart_assocLeft A B C) rfl

end SymPlGH.TwoSorted.ResiduePalette

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Opened
  SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- The COPY product of a finite set: `e_x ⊗ e_y ↦ [x = y] e_x`. -/
def copyProduct (X : Type) [DecidableEq X] : Matrix X (X × X) ℂ :=
  fun z xy => if xy.1 = z ∧ xy.2 = z then 1 else 0

variable {σ : Type} [Fintype σ] [DecidableEq σ] (Fm : CodeFamily σ)
  (codeWord : σ → Word (Letter R)) (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)

/-- **The frame product is a bank member** Theorem 13.16: the frame on the slots `0, …, N` placed at the
ordered product of the code charts, when every code is isometric with its identity a member, its COPY
product is a member at its chart, and the crossing of every two codes is a member at the ordered
products of their charts. -/
theorem currentCodeMapBank_frameMul (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (mul : ∀ s, copyProduct (Fm.X s) ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord s))) (shores (codeWord s))
      (Fin.append (currents (codeWord s)) (currents (codeWord s))) (currents (codeWord s))
      (orderedProductChart (codeChart s) (codeChart s)) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s))) :
    ∀ {N : ℕ} (sort : Fin (N + 1) → σ),
    Fm.frameMul sort ∈ R.currentCodeMapBank
      (Fin.append (shores (frameCableWord (fun i => codeWord (sort i))))
        (shores (frameCableWord (fun i => codeWord (sort i)))))
      (shores (frameCableWord (fun i => codeWord (sort i))))
      (Fin.append (currents (frameCableWord (fun i => codeWord (sort i))))
        (currents (frameCableWord (fun i => codeWord (sort i)))))
      (currents (frameCableWord (fun i => codeWord (sort i))))
      (orderedProductChart (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
        (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i))))
      (frameCableChart (fun i => codeWord (sort i)) (fun i => codeChart (sort i)))
  | 0, sort => by
    let e := oneSlotEquiv (fun i : Fin 1 => Fm.X (sort i))
    have h := R.currentCodeMapBank_recastCuts (mul (sort 0)) rfl rfl rfl rfl rfl rfl
      (e.prodCongr e) e rfl rfl
    refine Set.mem_of_eq_of_mem ?_ h
    ext z ⟨x, y⟩
    simp only [Matrix.submatrix_apply, copyProduct, CodeFamily.frameMul_succ, e, oneSlotEquiv]
    rw [Fintype.sum_unique]
    simp only [CodeFamily.headCross, cableBlocks, List.ofFn_zero, List.prod_nil, CodeFamily.frameMul_zero,
      mul_one, Matrix.one_apply, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.prodUnique_apply]
    change _ = if x 0 = z 0 ∧ y 0 = z 0 then (1 : ℂ) else 0
    by_cases h1 : x 0 = z 0 <;> by_cases h2 : y 0 = z 0 <;> simp [h1, h2]
    exact fun h => h2 h.symm
  | N + 1, sort => by
    let W : Fin (N + 2) → Word (Letter R) := fun i => codeWord (sort i)
    let χ : ∀ i, Matrix (Fin (len (W i)) → Fin q ⊕ Fin q) (Fm.X (sort i)) ℂ := fun i => codeChart (sort i)
    let WT : Word (Letter R) := frameCableWord (fun i : Fin (N + 1) => W i.succ)
    let χT := frameCableChart (fun i : Fin (N + 1) => W i.succ) (fun i => χ i.succ)
    have isoT : χTᴴ * χT = 1 := frameCableChart_isometry _ _ (fun i => iso (sort i.succ))
    have wireT := frameCableChart_wire (R := R) (fun i : Fin (N + 1) => W i.succ) (fun i => χ i.succ)
      (fun i => wire (sort i.succ))
    -- the cable of the tail codes through the code of slot `0`
    have cable := currentCodeMapBank_frameCable (iso (sort 0)) (wire (sort 0)) (fun i : Fin (N + 1) => W i.succ)
      (fun i => χ i.succ) (fun i => iso (sort i.succ)) (fun i => wire (sort i.succ))
      (fun i : Fin (N + 1) => Fm.cross (sort i.succ) (sort 0)) (fun i => cross (sort i.succ) (sort 0))
    have B1 := R.currentCodeMapBank_parallel cable wireT
    have B2 := R.currentCodeMapBank_assocInputRight B1
    have B3 := R.currentCodeMapBank_assocOutputRight B2
    have B4 := R.currentCodeMapBank_parallel (wire (sort 0)) B3
    have B5 := R.currentCodeMapBank_assocOutputLeft B4
    have IH := currentCodeMapBank_frameMul iso wire mul cross (fun i : Fin (N + 1) => sort i.succ)
    have A4 := R.currentCodeMapBank_parallel (mul (sort 0)) IH
    have mid := orderedProductChart_isometry _ _
      (orderedProductChart_isometry _ _ (iso (sort 0)) (iso (sort 0))) (orderedProductChart_isometry _ _ isoT isoT)
    have S := R.currentCodeMapBank_series (by convert mid) B5 A4
    have S2 := R.currentCodeMapBank_assocInputLeft S
    have h := R.currentCodeMapBank_recastCuts
      (u' := Fin.append (shores (frameCableWord W)) (shores (frameCableWord W)))
      (v' := shores (frameCableWord W))
      (p' := Fin.append (currents (frameCableWord W)) (currents (frameCableWord W)))
      (q' := currents (frameCableWord W))
      (A' := orderedProductChart (frameCableChart W χ) (frameCableChart W χ)) (B' := frameCableChart W χ) S2 rfl rfl
      (by rw [shores_frameCableWord_succ]; rfl) (by rw [shores_frameCableWord_succ]; rfl)
      (by rw [currents_frameCableWord_succ]; rfl) (by rw [currents_frameCableWord_succ]; rfl)
      ((Fin.consEquiv fun i => Fm.X (sort i)).symm.prodCongr (Fin.consEquiv fun i => Fm.X (sort i)).symm)
      (Fin.consEquiv fun i => Fm.X (sort i)).symm rfl rfl
    refine Set.mem_of_eq_of_mem ?_ h
    ext z ⟨x, y⟩
    rw [CodeFamily.frameMul_succ]
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, copyProduct, Equiv.prodCongr_apply, Prod.map, Equiv.prodAssoc_apply,
      Equiv.prodAssoc_symm_apply, id, Fin.consEquiv_symm_apply]
    simp only [ite_and, ite_mul, mul_ite, one_mul, zero_mul, mul_zero, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
    first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _

end SymPlGH.Record.Direct
