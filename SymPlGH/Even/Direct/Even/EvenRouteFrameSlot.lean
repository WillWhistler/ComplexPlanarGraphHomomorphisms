module

public import SymPlGH.Even.Direct.Even.EvenRouteFrameProduct
public import SymPlGH.Core.PlacedExchangeCons
public import SymPlGH.Evaluation.Frames.SlotResolutionPassage

/-!
# The slot exchanges of the frame as bank members

Theorem 13.16 (crossings extend to words by cabling. Interchanging disjoint crossings, the braid
relations and inverse cancellations give the permutation laws ... Slot products, units, adjoints and permutations on
the full frame are actual), Lemma 13.27 (`α_g` moving factor `i` to `g_s(i)`).

For every sort sequence `w` of the slots, the frame on `w` is placed on the concatenated code words at the
ordered product of the code charts (`frameCableWord`, `frameCableChart`). The exchange `ρ(π)` of the fused
code, read from the sector of `w` to the sector of `w ∘ π⁻¹`, is a bank member at these charts
(`frameExchange_mem`): an adjacent exchange is the crossing of the two codes at the two slots, the identity
elsewhere (`adjacentExchange_mem`, by induction on the position), products compose through the
intermediate sectors, and adjacent exchanges generate. In particular the slot exchanges of the frame are
bank members (`slotExchange_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker Classical

variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- The sector of a sort sequence read on a fused matrix: entries at the embedded tuples. -/
theorem sector_conj_apply (Fm : CodeFamily σ) {N : ℕ} (w v : Fin N → σ)
    (M : Matrix (Fin N → Fm.Pt) (Fin N → Fm.Pt) ℂ) (x : Fm.Tup v) (y : Fm.Tup w) :
    ((Fm.sectorMat v)ᴴ * M * Fm.sectorMat w) x y = M (Fm.sectorEmb v x) (Fm.sectorEmb w y) := by
  simp [CodeFamily.sectorMat, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype σ] [DecidableEq σ] in
/-- Swapping the first two entries of a cons list exchanges them. -/
theorem swap_zero_cons {m : ℕ} (s t : σ) (r : Fin m → σ) :
    (Fin.cons s (Fin.cons t r : Fin (m + 1) → σ) : Fin (m + 2) → σ) ∘ adjacentSwap (0 : Fin (m + 1)) =
      Fin.cons t (Fin.cons s r : Fin (m + 1) → σ) := by
  funext k
  refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun j => ?_) k) k
  · simp [adjacentSwap]
  · simp [adjacentSwap]
  · have h1 : (j.succ.succ : Fin (m + 2)) ≠ (0 : Fin (m + 1)).castSucc := by
      intro h; simp at h


    have h2 : (j.succ.succ : Fin (m + 2)) ≠ (0 : Fin (m + 1)).succ := by
      intro h; exact Fin.succ_ne_zero _ (Fin.succ_injective _ (by simpa using h))
    simp only [Function.comp_apply, adjacentSwap, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ]

omit [Fintype σ] [DecidableEq σ] in
/-- Swapping at a later position commutes with the head. -/
theorem swap_succ_cons {m : ℕ} (s : σ) (r : Fin (m + 2) → σ) (j : Fin (m + 1)) :
    (Fin.cons s r : Fin (m + 3) → σ) ∘ adjacentSwap j.succ = Fin.cons s (r ∘ adjacentSwap j) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · have h1 : (0 : Fin (m + 3)) ≠ j.succ.castSucc := fun h => Fin.succ_ne_zero _ (by
      rw [← Fin.succ_castSucc] at h; exact h.symm)
    have h2 : (0 : Fin (m + 3)) ≠ j.succ.succ := fun h => Fin.succ_ne_zero _ h.symm
    simp only [Function.comp_apply, adjacentSwap, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_zero]
  · have hs : ∀ a b c : Fin (m + 2), Equiv.swap a.succ b.succ c.succ = (Equiv.swap a b c).succ := by
      intro a b c
      simp only [Equiv.swap_apply_def, Fin.succ_inj]
      split_ifs <;> rfl
    simp only [Function.comp_apply, adjacentSwap]
    rw [← Fin.succ_castSucc, hs, Fin.cons_succ, Fin.cons_succ]
    rfl

/-- **The adjacent exchange at the first two slots, in entries**: the crossing of the two codes, the
identity on the other slots. -/
theorem adjacentZero_apply (Fm : CodeFamily σ) {m : ℕ} (s t : σ) (r : Fin m → σ)
    (x : Fm.Tup (Fin.cons t (Fin.cons s r : Fin (m + 1) → σ) : Fin (m + 2) → σ))
    (y : Fm.Tup (Fin.cons s (Fin.cons t r : Fin (m + 1) → σ) : Fin (m + 2) → σ)) :
    ((Fm.sectorMat (Fin.cons t (Fin.cons s r : Fin (m + 1) → σ) : Fin (m + 2) → σ))ᴴ *
        placedExchange Fm.fR (0 : Fin (m + 1)) *
        Fm.sectorMat (Fin.cons s (Fin.cons t r : Fin (m + 1) → σ) : Fin (m + 2) → σ)) x y =
      if (∀ j : Fin m, x j.succ.succ = y j.succ.succ) then Fm.cross s t (x 0, x 1) (y 0, y 1) else 0 := by
  rw [sector_conj_apply, placedExchange_zero_apply]
  have hc : (∀ j : Fin m, Fm.sectorEmb _ x j.succ.succ = Fm.sectorEmb _ y j.succ.succ) ↔
      ∀ j : Fin m, x j.succ.succ = y j.succ.succ := by
    refine forall_congr' fun j => ?_
    simp only [CodeFamily.sectorEmb, Sigma.mk.injEq]
    exact ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, heq_of_eq h⟩⟩
  have hv : Fm.fR ![Fm.sectorEmb _ x 0, Fm.sectorEmb _ x 1] ![Fm.sectorEmb _ y 0, Fm.sectorEmb _ y 1] =
      Fm.cross s t (x 0, x 1) (y 0, y 1) := by
    rw [CodeFamily.fR_apply]
    exact Fm.fusedCross_mk s t (x 1) (y 0) (x 0) (y 1)
  by_cases h : ∀ j : Fin m, x j.succ.succ = y j.succ.succ
  · rw [ite_eq_left (hc.mpr h), ite_eq_left h]
    exact hv
  · have h' : ¬ ∀ j : Fin m, Fm.sectorEmb _ x j.succ.succ = Fm.sectorEmb _ y j.succ.succ := fun e => h (hc.mp e)
    rw [ite_eq_right h', ite_eq_right h]

/-- **The adjacent exchange at later slots, in entries**: the identity on the first slot with the
exchange on the others. -/
theorem adjacentSucc_apply (Fm : CodeFamily σ) {m : ℕ} (s : σ) (r r' : Fin (m + 2) → σ) (j : Fin (m + 1))
    (x : Fm.Tup (Fin.cons s r' : Fin (m + 3) → σ)) (y : Fm.Tup (Fin.cons s r : Fin (m + 3) → σ)) :
    ((Fm.sectorMat (Fin.cons s r' : Fin (m + 3) → σ))ᴴ * placedExchange Fm.fR j.succ *
        Fm.sectorMat (Fin.cons s r : Fin (m + 3) → σ)) x y =
      if x 0 = y 0 then ((Fm.sectorMat r')ᴴ * placedExchange Fm.fR j * Fm.sectorMat r) (Fin.tail x) (Fin.tail y)
      else 0 := by
  rw [sector_conj_apply, placedExchange_succ_apply]
  have h0 : Fm.sectorEmb _ x 0 = Fm.sectorEmb _ y 0 ↔ x 0 = y 0 := by
    simp only [CodeFamily.sectorEmb, Sigma.mk.injEq]
    exact ⟨fun h => eq_of_heq h.2, fun h => ⟨rfl, heq_of_eq h⟩⟩
  by_cases h : x 0 = y 0
  · rw [ite_eq_left (h0.mpr h), ite_eq_left h]
    exact (sector_conj_apply Fm r r' _ _ _).symm
  · rw [ite_eq_right (fun e => h (h0.mp e)), ite_eq_right h]

section Bank

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}
  (Fm : CodeFamily σ) (codeWord : σ → Word (Letter R))
  (codeChart : ∀ s, Matrix (Fin (len (codeWord s)) → Fin q ⊕ Fin q) (Fm.X s) ℂ)

/-- A map between the frames on two sort sequences is a bank member at the frame charts. -/
def FrameMem {N : ℕ} (w v : Fin (N + 1) → σ) (T : Matrix (Fm.Tup v) (Fm.Tup w) ℂ) : Prop :=
  T ∈ R.currentCodeMapBank (shores (frameCableWord fun i => codeWord (w i)))
    (shores (frameCableWord fun i => codeWord (v i))) (currents (frameCableWord fun i => codeWord (w i)))
    (currents (frameCableWord fun i => codeWord (v i)))
    (frameCableChart (fun i => codeWord (w i)) (fun i => codeChart (w i)))
    (frameCableChart (fun i => codeWord (v i)) (fun i => codeChart (v i)))

variable {Fm codeWord codeChart}

/-- **The identity on the first slot and a member on the others is a member.** -/
theorem frameMem_succ (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    {m : ℕ} (s : σ) (r r' : Fin (m + 1) → σ) (T : Matrix (Fm.Tup r') (Fm.Tup r) ℂ)
    (h : FrameMem Fm codeWord codeChart r r' T) :
    FrameMem Fm codeWord codeChart (Fin.cons s r : Fin (m + 2) → σ) (Fin.cons s r' : Fin (m + 2) → σ)
      (Matrix.of fun x y => if x 0 = y 0 then T (Fin.tail x) (Fin.tail y) else 0) := by
  have p := R.currentCodeMapBank_parallel (wire s) h
  have k := R.currentCodeMapBank_recastCuts
    (u' := shores (frameCableWord fun i => codeWord ((Fin.cons s r : Fin (m + 2) → σ) i)))
    (v' := shores (frameCableWord fun i => codeWord ((Fin.cons s r' : Fin (m + 2) → σ) i)))
    (p' := currents (frameCableWord fun i => codeWord ((Fin.cons s r : Fin (m + 2) → σ) i)))
    (q' := currents (frameCableWord fun i => codeWord ((Fin.cons s r' : Fin (m + 2) → σ) i)))
    (A' := frameCableChart (fun i => codeWord ((Fin.cons s r : Fin (m + 2) → σ) i))
      (fun i => codeChart ((Fin.cons s r : Fin (m + 2) → σ) i)))
    (B' := frameCableChart (fun i => codeWord ((Fin.cons s r' : Fin (m + 2) → σ) i))
      (fun i => codeChart ((Fin.cons s r' : Fin (m + 2) → σ) i)))
    p rfl rfl (by rw [shores_frameCableWord_succ]; rfl) (by rw [shores_frameCableWord_succ]; rfl)
    (by rw [currents_frameCableWord_succ]; rfl) (by rw [currents_frameCableWord_succ]; rfl)
    (Fin.consEquiv fun i => Fm.X ((Fin.cons s r : Fin (m + 2) → σ) i)).symm
    (Fin.consEquiv fun i => Fm.X ((Fin.cons s r' : Fin (m + 2) → σ) i)).symm rfl rfl
  refine Set.mem_of_eq_of_mem ?_ k
  ext x y
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply]
  exact if_congr Iff.rfl rfl rfl

/-- **The crossing of the codes at the first two of two slots is a member.** -/
theorem frameMem_zero_two
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    (s t : σ) (r : Fin 0 → σ) :
    FrameMem Fm codeWord codeChart (Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ)
      (Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ)
      (Matrix.of fun x y => if (∀ j : Fin 0, x j.succ.succ = y j.succ.succ) then Fm.cross s t (x 0, x 1) (y 0, y 1)
        else 0) := by
  have k := R.currentCodeMapBank_recastCuts
    (u' := shores (frameCableWord fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ) i)))
    (v' := shores (frameCableWord fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ) i)))
    (p' := currents (frameCableWord fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ) i)))
    (q' := currents (frameCableWord fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ) i)))
    (A' := frameCableChart (fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ) i))
      (fun i => codeChart ((Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ) i)))
    (B' := frameCableChart (fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ) i))
      (fun i => codeChart ((Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ) i)))
    (cross s t) rfl rfl (by rw [shores_frameCableWord_succ]; rfl) (by rw [shores_frameCableWord_succ]; rfl)
    (by rw [currents_frameCableWord_succ]; rfl) (by rw [currents_frameCableWord_succ]; rfl)
    ((Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (oneSlotEquiv _)))
    ((Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (oneSlotEquiv _))) rfl rfl
  refine Set.mem_of_eq_of_mem ?_ k
  ext x y
  simp [Fin.consEquiv, oneSlotEquiv]
  rfl

/-- **The crossing of the codes at the first two slots, the identity on the others, is a member.** -/
theorem frameMem_zero
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {m : ℕ} (s t : σ) (r : Fin (m + 1) → σ) :
    FrameMem Fm codeWord codeChart (Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ)
      (Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ)
      (Matrix.of fun x y => if (∀ j : Fin (m + 1), x j.succ.succ = y j.succ.succ) then
        Fm.cross s t (x 0, x 1) (y 0, y 1) else 0) := by
  have wr := frameCableChart_wire (R := R) (fun i => codeWord (r i)) (fun i => codeChart (r i))
    (fun i => wire (r i))
  have B1 := R.currentCodeMapBank_parallel (cross s t) wr
  have B2 := R.currentCodeMapBank_assocInputRight B1
  have B3 := R.currentCodeMapBank_assocOutputRight B2
  have k := R.currentCodeMapBank_recastCuts
    (u' := shores (frameCableWord fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    (v' := shores (frameCableWord fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    (p' := currents (frameCableWord fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    (q' := currents (frameCableWord fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    (A' := frameCableChart (fun i => codeWord ((Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i))
      (fun i => codeChart ((Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    (B' := frameCableChart (fun i => codeWord ((Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i))
      (fun i => codeChart ((Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ) i)))
    B3 rfl rfl
    (by rw [shores_frameCableWord_succ, shores_frameCableWord_succ]; rfl)
    (by rw [shores_frameCableWord_succ, shores_frameCableWord_succ]; rfl)
    (by rw [currents_frameCableWord_succ, currents_frameCableWord_succ]; rfl)
    (by rw [currents_frameCableWord_succ, currents_frameCableWord_succ]; rfl)
    ((Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (Fin.consEquiv _).symm))
    ((Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (Fin.consEquiv _).symm)) rfl rfl
  refine Set.mem_of_eq_of_mem ?_ k
  ext x y
  simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]; rfl
  · exact absurd (funext fun j => h1 j) h2
  · exact absurd (fun j => congrFun h2 j) h1
  · rw [mul_zero]

/-- **An adjacent exchange of the fused code, read between the sectors of `w` and `w ∘ (i i+1)`, is a
member**: the crossing of the codes at the slots `i, i + 1`, the identity on the others. -/
theorem adjacentExchange_mem
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s))) :
    ∀ {m : ℕ} (i : Fin (m + 1)) (w : Fin (m + 2) → σ),
      FrameMem Fm codeWord codeChart w (w ∘ adjacentSwap i)
        ((Fm.sectorMat (w ∘ adjacentSwap i))ᴴ * placedExchange Fm.fR i * Fm.sectorMat w)
  | 0, i, w => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain ⟨s, w', rfl⟩ : ∃ s w', w = Fin.cons s w' := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    obtain ⟨t, r, rfl⟩ : ∃ t r, w' = Fin.cons t r := ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
    rw [swap_zero_cons]
    refine Set.mem_of_eq_of_mem ?_ (frameMem_zero_two cross s t r)
    ext x y
    rw [adjacentZero_apply]
    rfl
  | m + 1, i, w => by
    obtain ⟨s, w', rfl⟩ : ∃ s w', w = Fin.cons s w' := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨t, r, rfl⟩ : ∃ t r, w' = Fin.cons t r := ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
      rw [swap_zero_cons]
      refine Set.mem_of_eq_of_mem ?_ (frameMem_zero wire cross s t r)
      ext x y
      rw [adjacentZero_apply]
      rfl
    · rw [swap_succ_cons]
      refine Set.mem_of_eq_of_mem ?_ (frameMem_succ wire s w' (w' ∘ adjacentSwap j) _
        (adjacentExchange_mem wire cross j w'))
      ext x y
      rw [adjacentSucc_apply]
      rfl

/-- The sector of `w` is fixed by its sort projection: `Λ_w J_w = J_w`. -/
theorem sortProjection_sectorMat (Fm : CodeFamily σ) {N : ℕ} (w : Fin N → σ) :
    Fm.sortProjection w * Fm.sectorMat w = Fm.sectorMat w := by
  rw [← Fm.sectorMat_range w, Matrix.mul_assoc, Fm.sectorMat_iso w, Matrix.mul_one]

/-- **The exchange of the fused code by any permutation `π`, read from the sector of `w` to the sector of
`w ∘ π⁻¹`, is a member** (Theorem 13.16: crossings extend to words by cabling, and interchanges of disjoint
crossings, the braid relations and inverse cancellations give the permutation laws). Adjacent
exchanges generate; a product passes through the sector of the intermediate sort sequence. -/
theorem frameExchange_mem
    (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (w v : Fin (m + 2) → σ) (hv : v = fun i => w (π⁻¹ i)) :
    FrameMem Fm codeWord codeChart w v ((Fm.sectorMat v)ᴴ * Fm.fρ m π * Fm.sectorMat w) := by
  let S : Submonoid (Equiv.Perm (Fin (m + 2))) :=
    { carrier := {π | ∀ w v : Fin (m + 2) → σ, v = (fun i => w (π⁻¹ i)) →
        FrameMem Fm codeWord codeChart w v ((Fm.sectorMat v)ᴴ * Fm.fρ m π * Fm.sectorMat w)}
      one_mem' := by
        intro w v hv
        have hv' : v = w := by rw [hv]; rfl
        subst hv'
        rw [map_one, Matrix.mul_one, Fm.sectorMat_iso]
        exact frameCableChart_wire _ _ fun i => wire (v i)
      mul_mem' := by
        intro a b ha hb w v hv
        have hb' := hb w (fun i => w (b⁻¹ i)) rfl
        have ha' := ha (fun i => w (b⁻¹ i)) v (by rw [hv]; funext i; simp [mul_inv_rev, Equiv.Perm.mul_apply])
        have k := R.currentCodeMapBank_series
          (by convert frameCableChart_isometry (R := R) _ _ fun i => iso (w (b⁻¹ i))) hb' ha'
        refine Set.mem_of_eq_of_mem ?_ k
        have hJ : Fm.sectorMat (fun i => w (b⁻¹ i)) * (Fm.sectorMat (fun i => w (b⁻¹ i)))ᴴ * Fm.fρ m b *
            Fm.sectorMat w = Fm.fρ m b * Fm.sectorMat w := by
          rw [Fm.sectorMat_range, ← Fm.fusedExchange_sortProjection, Matrix.mul_assoc,
            sortProjection_sectorMat]
        rw [map_mul]
        calc (Fm.sectorMat v)ᴴ * (Fm.fρ m a * Fm.fρ m b) * Fm.sectorMat w
            = (Fm.sectorMat v)ᴴ * Fm.fρ m a * (Fm.fρ m b * Fm.sectorMat w) := by
              simp only [Matrix.mul_assoc]
          _ = (Fm.sectorMat v)ᴴ * Fm.fρ m a * (Fm.sectorMat (fun i => w (b⁻¹ i)) *
                (Fm.sectorMat (fun i => w (b⁻¹ i)))ᴴ * Fm.fρ m b * Fm.sectorMat w) := by rw [hJ]
          _ = _ := by simp only [Matrix.mul_assoc] }
  have gen : ∀ k : Fin (m + 1), adjacentSwap k ∈ S := by
    intro k w v hv
    have hv' : v = w ∘ adjacentSwap k := by
      rw [hv]; funext i; simp [adjacentSwap, Equiv.swap_inv]
    subst hv'
    rw [physicalExchangeRepresentation_swap]
    exact adjacentExchange_mem wire cross k w
  have top : S = ⊤ := by
    rw [eq_top_iff, ← adjacentSwap_closure (m + 1), Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    exact gen k
  have hπ : π ∈ S := by rw [top]; trivial
  exact hπ w v hv

/-- **The slot exchanges of the frame on `sort` are members** at the frame chart (Lemma 13.27, `α_g` moving factor `i`
to `g_s(i)`; Theorem 13.16: slot products, units, adjoints and permutations on the full frame are actual). -/
theorem slotExchange_mem
    (iso : ∀ s, (codeChart s)ᴴ * codeChart s = 1)
    (wire : ∀ s, (1 : Matrix (Fm.X s) (Fm.X s) ℂ) ∈ R.currentCodeMapBank (shores (codeWord s))
      (shores (codeWord s)) (currents (codeWord s)) (currents (codeWord s)) (codeChart s) (codeChart s))
    (cross : ∀ s t, Fm.cross s t ∈ R.currentCodeMapBank
      (Fin.append (shores (codeWord s)) (shores (codeWord t))) (Fin.append (shores (codeWord t)) (shores (codeWord s)))
      (Fin.append (currents (codeWord s)) (currents (codeWord t)))
      (Fin.append (currents (codeWord t)) (currents (codeWord s)))
      (orderedProductChart (codeChart s) (codeChart t)) (orderedProductChart (codeChart t) (codeChart s)))
    {m : ℕ} (sort : Fin (m + 2) → σ) (g : SlotPerm (Fm.slotCount sort)) :
    FrameMem Fm codeWord codeChart sort sort (Fm.slotExchange sort g) :=
  frameExchange_mem iso wire cross (slotPerm sort g) sort sort (by
    funext i
    have h := sort_slotPerm sort g ((slotPerm sort g)⁻¹ i)
    simpa using h)

end Bank

end SymPlGH.Record.Direct
