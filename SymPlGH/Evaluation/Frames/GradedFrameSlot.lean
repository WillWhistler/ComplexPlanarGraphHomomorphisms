module

public import SymPlGH.Evaluation.Frames.GradedFrameProduct
public import SymPlGH.Even.Direct.Even.EvenRouteFrameSlot

/-!
# The slot exchanges of the frame in a monoidal graded bank

See Lemma 13.19 (crossings extend to words by cabling. Interchanging disjoint crossings, the braid
relations and inverse cancellations give the permutation laws; slot products, units, adjoints and
permutations on the full frame are actual) and Lemma 13.27 (`α_g` moving factor `i` to `g_s(i)`).

For every sort sequence `w` of the slots the frame on `w` is charted by the cable of the code charts
(`codeCable`). The exchange `ρ(π)` of the fused code at every point, read from the sector of `w` to the
sector of `w ∘ π⁻¹`, is a member between these charts (`frameExchange_mem`): an adjacent exchange is the
crossing of the codes at the two slots and the identity elsewhere (`adjacentExchange_mem`, by induction on
the position), products compose through the sector of the intermediate sort sequence, and adjacent
exchanges generate. In particular the slot exchanges are members (`slotExchange_mem`). The entries of the
adjacent exchanges are those of `SymPlGH.Record.Direct.adjacentZero_apply` and `adjacentSucc_apply`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Record.Direct
open scoped Kronecker Classical

variable {G : Type} [Fintype G] [DecidableEq G]

namespace MonoidalBank

variable (B : MonoidalBank G) {σ : Type} [Fintype σ] [DecidableEq σ] (F : G → CodeFamily σ)
  (codeWord : σ → B.Wd) (codeChart : ∀ s, B.Chart (codeWord s) (dIdx fun a => (F a).X s))

/-- A pointwise map between the frames on two sort sequences is a member at the frame charts. -/
def FrameDMem {N : ℕ} (w v : Fin (N + 1) → σ) (T : ∀ a, Matrix ((F a).Tup v) ((F a).Tup w) ℂ) : Prop :=
  T ∈ B.DMem (B.codeCable F codeWord codeChart w) (B.codeCable F codeWord codeChart v)

variable {B F codeWord codeChart}

/-- **The identity on the first slot and a member on the others is a member.** -/
theorem frameDMem_succ
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    {m : ℕ} (s : σ) (r r' : Fin (m + 1) → σ) (T : ∀ a, Matrix ((F a).Tup r') ((F a).Tup r) ℂ)
    (h : B.FrameDMem F codeWord codeChart r r' T) :
    B.FrameDMem F codeWord codeChart (Fin.cons s r : Fin (m + 2) → σ) (Fin.cons s r' : Fin (m + 2) → σ)
      (fun a => Matrix.of fun x y => if x 0 = y 0 then T a (Fin.tail x) (Fin.tail y) else 0) := by
  have p := DMem.parallel B (wire s) h
  have k := DMem.relabel B (X' := fun a => (F a).Tup (Fin.cons s r : Fin (m + 2) → σ))
    (Y' := fun a => (F a).Tup (Fin.cons s r' : Fin (m + 2) → σ))
    (fun a => (Fin.consEquiv fun i => (F a).X ((Fin.cons s r : Fin (m + 2) → σ) i)).symm)
    (fun a => (Fin.consEquiv fun i => (F a).X ((Fin.cons s r' : Fin (m + 2) → σ) i)).symm) p
  refine Set.mem_of_eq_of_mem ?_ k
  funext a
  ext x y
  rw [Matrix.of_apply]
  erw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  rw [ite_mul, one_mul, zero_mul]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

/-- **The crossing of the codes at two slots is a member.** -/
theorem frameDMem_zero_two
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s)))
    (s t : σ) (r : Fin 0 → σ) :
    B.FrameDMem F codeWord codeChart (Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ)
      (Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ)
      (fun a => Matrix.of fun x y => if (∀ j : Fin 0, x j.succ.succ = y j.succ.succ) then
        (F a).cross s t (x 0, x 1) (y 0, y 1) else 0) := by
  have k := DMem.relabel B (X' := fun a => (F a).Tup (Fin.cons s (Fin.cons t r : Fin 1 → σ) : Fin 2 → σ))
    (Y' := fun a => (F a).Tup (Fin.cons t (Fin.cons s r : Fin 1 → σ) : Fin 2 → σ))
    (fun a => (Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (slotOneEquiv _)))
    (fun a => (Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (slotOneEquiv _))) (cross s t)
  change _ ∈ B.DMem (B.drel (B.dprod (codeChart s) (B.drel (codeChart t) _)) _)
    (B.drel (B.dprod (codeChart t) (B.drel (codeChart s) _)) _)
  erw [dprod_drel_right, dprod_drel_right, drel_drel, drel_drel]
  refine Set.mem_of_eq_of_mem ?_ k
  funext a
  ext x y
  simp [Fin.consEquiv, slotOneEquiv]
  rfl

/-- **The crossing of the codes at the first two slots, the identity on the others, is a member.** -/
theorem frameDMem_zero
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s)))
    {m : ℕ} (s t : σ) (r : Fin (m + 1) → σ) :
    B.FrameDMem F codeWord codeChart (Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ)
      (Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ)
      (fun a => Matrix.of fun x y => if (∀ j : Fin (m + 1), x j.succ.succ = y j.succ.succ) then
        (F a).cross s t (x 0, x 1) (y 0, y 1) else 0) := by
  have wr := B.cableChart_wire (fun i => codeWord (r i)) (fun i => codeChart (r i)) (fun i => wire (r i))
  have B3 := (DMem.assoc_out B _ _ _ _ _).mp ((DMem.assoc_in B _ _ _ _ _).mp (DMem.parallel B (cross s t) wr))
  have k := DMem.relabel B
    (X' := fun a => (F a).Tup (Fin.cons s (Fin.cons t r : Fin (m + 2) → σ) : Fin (m + 3) → σ))
    (Y' := fun a => (F a).Tup (Fin.cons t (Fin.cons s r : Fin (m + 2) → σ) : Fin (m + 3) → σ))
    (fun a => (Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (Fin.consEquiv _).symm))
    (fun a => (Fin.consEquiv _).symm.trans ((Equiv.refl _).prodCongr (Fin.consEquiv _).symm)) B3
  change _ ∈ B.DMem (B.drel (B.dprod (codeChart s) (B.drel (B.dprod (codeChart t) _) _)) _)
    (B.drel (B.dprod (codeChart t) (B.drel (B.dprod (codeChart s) _) _)) _)
  erw [dprod_drel_right, dprod_drel_right, drel_drel, drel_drel]
  refine Set.mem_of_eq_of_mem ?_ k
  funext a
  ext x y
  rw [Matrix.of_apply]
  erw [Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  rw [mul_ite, mul_one, mul_zero]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (funext h1) h2
  · exact absurd (fun j => congrFun h2 j) h1
  · rfl

/-- **An adjacent exchange of the fused code, read between the sectors of `w` and `w ∘ (i i+1)`, is a
member**: the crossing of the codes at the slots `i, i + 1`, the identity on the others. -/
theorem adjacentExchange_mem
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s))) :
    ∀ {m : ℕ} (i : Fin (m + 1)) (w : Fin (m + 2) → σ),
      B.FrameDMem F codeWord codeChart w (w ∘ adjacentSwap i)
        (fun a => ((F a).sectorMat (w ∘ adjacentSwap i))ᴴ * placedExchange (F a).fR i * (F a).sectorMat w)
  | 0, i, w => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain ⟨s, w', rfl⟩ : ∃ s w', w = Fin.cons s w' := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    obtain ⟨t, r, rfl⟩ : ∃ t r, w' = Fin.cons t r := ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
    rw [swap_zero_cons]
    refine Set.mem_of_eq_of_mem ?_ (frameDMem_zero_two cross s t r)
    funext a
    ext x y
    rw [adjacentZero_apply]
    rfl
  | m + 1, i, w => by
    obtain ⟨s, w', rfl⟩ : ∃ s w', w = Fin.cons s w' := ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · obtain ⟨t, r, rfl⟩ : ∃ t r, w' = Fin.cons t r := ⟨w' 0, Fin.tail w', (Fin.cons_self_tail w').symm⟩
      rw [swap_zero_cons]
      refine Set.mem_of_eq_of_mem ?_ (frameDMem_zero wire cross s t r)
      funext a
      ext x y
      rw [adjacentZero_apply]
      rfl
    · rw [swap_succ_cons]
      refine Set.mem_of_eq_of_mem ?_ (frameDMem_succ wire s w' (w' ∘ adjacentSwap j) _
        (adjacentExchange_mem wire cross j w'))
      funext a
      ext x y
      rw [adjacentSucc_apply]
      rfl

/-- **The exchange of the fused code by any permutation `π`, read from the sector of `w` to the sector of
`w ∘ π⁻¹`, is a member** (Lemma 13.19): adjacent exchanges generate, and a product passes through the
sector of the intermediate sort sequence. -/
theorem frameExchange_mem (iso : ∀ s, B.iso (codeChart s))
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s)))
    {m : ℕ} (π : Equiv.Perm (Fin (m + 2))) (w v : Fin (m + 2) → σ) (hv : v = fun i => w (π⁻¹ i)) :
    B.FrameDMem F codeWord codeChart w v
      (fun a => ((F a).sectorMat v)ᴴ * (F a).fρ m π * (F a).sectorMat w) := by
  let S : Submonoid (Equiv.Perm (Fin (m + 2))) :=
    { carrier := {π | ∀ w v : Fin (m + 2) → σ, v = (fun i => w (π⁻¹ i)) →
        B.FrameDMem F codeWord codeChart w v (fun a => ((F a).sectorMat v)ᴴ * (F a).fρ m π * (F a).sectorMat w)}
      one_mem' := by
        intro w v hv
        have hv' : v = w := by rw [hv]; rfl
        subst hv'
        refine Set.mem_of_eq_of_mem ?_ (B.cableChart_wire _ _ fun i => wire (v i))
        funext a
        rw [map_one, Matrix.mul_one, (F a).sectorMat_iso]
      mul_mem' := by
        intro a b ha hb w v hv
        have hb' := hb w (fun i => w (b⁻¹ i)) rfl
        have ha' := ha (fun i => w (b⁻¹ i)) v (by rw [hv]; funext i; simp [_root_.mul_inv_rev, Equiv.Perm.mul_apply])
        have k := DMem.series B (B.iso_cableChart _ _ fun i => iso (w (b⁻¹ i))) hb' ha'
        refine Set.mem_of_eq_of_mem ?_ k
        funext p
        have hJ : (F p).sectorMat (fun i => w (b⁻¹ i)) * ((F p).sectorMat (fun i => w (b⁻¹ i)))ᴴ *
            (F p).fρ m b * (F p).sectorMat w = (F p).fρ m b * (F p).sectorMat w := by
          rw [(F p).sectorMat_range, ← (F p).fusedExchange_sortProjection, Matrix.mul_assoc,
            sortProjection_sectorMat]
        rw [map_mul]
        calc ((F p).sectorMat v)ᴴ * ((F p).fρ m a * (F p).fρ m b) * (F p).sectorMat w
            = ((F p).sectorMat v)ᴴ * (F p).fρ m a * ((F p).fρ m b * (F p).sectorMat w) := by
              simp only [Matrix.mul_assoc]
          _ = ((F p).sectorMat v)ᴴ * (F p).fρ m a * ((F p).sectorMat (fun i => w (b⁻¹ i)) *
                ((F p).sectorMat (fun i => w (b⁻¹ i)))ᴴ * (F p).fρ m b * (F p).sectorMat w) := by rw [hJ]
          _ = _ := by simp only [Matrix.mul_assoc] }
  have gen : ∀ k : Fin (m + 1), adjacentSwap k ∈ S := by
    intro k w v hv
    have hv' : v = w ∘ adjacentSwap k := by
      rw [hv]; funext i; simp [adjacentSwap, Equiv.swap_inv]
    subst hv'
    refine Set.mem_of_eq_of_mem ?_ (adjacentExchange_mem wire cross k w)
    funext a
    rw [physicalExchangeRepresentation_swap]
  have top : S = ⊤ := by
    rw [eq_top_iff, ← adjacentSwap_closure (m + 1), Submonoid.closure_le]
    rintro _ ⟨k, rfl⟩
    exact gen k
  have hπ : π ∈ S := by rw [top]; trivial
  exact hπ w v hv

/-- **The slot exchanges of the frame are members** at the frame chart (Lemma 13.27, `α_g` moving factor `i`
to `g_s(i)`; Lemma 13.19). -/
theorem slotExchange_mem (iso : ∀ s, B.iso (codeChart s))
    (wire : ∀ s, (fun a => (1 : Matrix ((F a).X s) ((F a).X s) ℂ)) ∈ B.DMem (codeChart s) (codeChart s))
    (cross : ∀ s t, (fun a => (F a).cross s t) ∈
      B.DMem (B.dprod (codeChart s) (codeChart t)) (B.dprod (codeChart t) (codeChart s)))
    {m : ℕ} (sort : Fin (m + 2) → σ) (g : SlotPerm (slotCount sort)) :
    B.FrameDMem F codeWord codeChart sort sort (fun a => (F a).slotExchange sort g) :=
  frameExchange_mem iso wire cross (slotPerm sort g) sort sort (by
    funext i
    have h := sort_slotPerm sort g ((slotPerm sort g)⁻¹ i)
    simpa using h)

end MonoidalBank

end SymPlGH.Evaluation.Frames
