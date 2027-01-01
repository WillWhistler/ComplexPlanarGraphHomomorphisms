module

public import SymPlGH.Core.RawSlotPointProjection
public import SymPlGH.Evaluation.Frames.FusedLabels
public import SymPlGH.Evaluation.Odd.Structure.OuterCodeFamilyDef

@[expose] public section

attribute [local simp] Function.swap

/-!
# The slot projections of two sorts commute when the mixed passage is literal (Section 13, Theorem 15.11)

Section 13 (the coordinate rule: the frame is the function algebra on the tuples, split by the equality
patterns), Lemma 13.19 (the merges are evaluation at the slots), Theorem 15.11 (the mixed passage of `O_L` and `O_R` is
the literal exchange).

For a code family `F` on two sorts whose mixed passage is the literal exchange (`F.cross false true =
coordinateCodeExchange`), on the fused frame of `m + 2` wires:

* `fR_mixed`, `placed_fR_mixed`: the self-passage of the fused code exchanges two points of different sorts literally;
* `slotPointProj_sector_adj`: on a sector whose last two wires have different sorts, the projection of the wire before
  the last on a point is the literal projection of that wire;
* `slotPointProj_commute_sector`: **the projections of two slots of different sorts on points commute on every
  sector**;
* `outerCodeFamily_cross_literal`: the outer codes cross literally.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd

open Equiv Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames

/-- **The outer codes cross literally** (Section 15). -/
theorem outerCodeFamily_cross_literal {CL CR : Type} [Fintype CL] [DecidableEq CL] [Fintype CR] [DecidableEq CR]
    (VL : Matrix (CL × CL) (CL × CL) ℂ) (VR : Matrix (CR × CR) (CR × CR) ℂ) (hL : SelfPassageLaws VL)
    (hR : SelfPassageLaws VR) :
    (outerCodeFamily VL VR hL hR).cross false true =
      coordinateCodeExchange (D := (outerCodeFamily VL VR hL hR).X false)
        (X := (outerCodeFamily VL VR hL hR).X true) := rfl

/-! ### Elementary identities in a ring -/

section RingAux

variable {A : Type*} [Ring A]

/-- A conjugate by `r` commuting with `w` reduces a commutation on one sector to another. -/
theorem conj_commute_sector (r Pn Pa w Sv Sw : A) (hPa : Pa = r * Pn * r) (hrw : r * w = w * r)
    (hS : r * Sv = Sw * r) (base : Pn * w * Sw = w * Pn * Sw) :
    Pa * w * Sv = w * Pa * Sv := by
  have hS' : Sw * r = r * Sv := hS.symm
  calc Pa * w * Sv = r * Pn * (r * w) * Sv := by rw [hPa]; simp only [mul_assoc]
    _ = r * (Pn * w * (r * Sv)) := by rw [hrw]; simp only [mul_assoc]
    _ = r * (Pn * w * Sw) * r := by rw [hS]; simp only [mul_assoc]
    _ = r * (w * Pn * Sw) * r := by rw [base]
    _ = (r * w) * Pn * (Sw * r) := by simp only [mul_assoc]
    _ = w * (r * Pn * r) * Sv := by rw [hrw, hS']; simp only [mul_assoc]
    _ = w * Pa * Sv := by rw [hPa]

/-- An involution `r` with `r ρa r = t` and `ρa = t r t`, `t` an involution commuting with `w`, commutes with
`ρa w ρa`. -/
theorem conj_commute_involution (r t ρa w : A) (hra : ρa = t * r * t) (hrar : r * ρa * r = t)
    (htw : t * w = w * t) (htt : t * t = 1) (hrr : r * r = 1) :
    r * (ρa * w * ρa) = (ρa * w * ρa) * r := by
  have hPa : ρa * w * ρa = t * (r * w * r) * t := by
    calc ρa * w * ρa = t * r * (t * w) * t * r * t := by rw [hra]; simp only [mul_assoc]
      _ = t * r * w * (t * t) * r * t := by rw [htw]; simp only [mul_assoc]
      _ = t * (r * w * r) * t := by rw [htt]; simp only [mul_one, mul_assoc]
  have hconj : r * (ρa * w * ρa) * r = ρa * w * ρa := by
    calc r * (ρa * w * ρa) * r = r * ρa * (r * r) * w * (r * r) * ρa * r := by
          rw [hrr]; simp only [mul_one, mul_assoc]
      _ = (r * ρa * r) * (r * w * r) * (r * ρa * r) := by simp only [mul_assoc]
      _ = ρa * w * ρa := by rw [hrar, hPa]
  calc r * (ρa * w * ρa) = r * (ρa * w * ρa) * (r * r) := by rw [hrr, mul_one]
    _ = (r * (ρa * w * ρa) * r) * r := by simp only [mul_assoc]
    _ = (ρa * w * ρa) * r := by rw [hconj]

/-- A commutation on a sector moved by an involution commuting with one factor. -/
theorem commute_sector_of_conj (r Pa Pb w Sv Sw : A) (hPb : Pb = r * w * r) (hra : r * Pa = Pa * r)
    (hS : r * Sv = Sw * r) (base : Pa * w * Sw = w * Pa * Sw) :
    Pa * Pb * Sv = Pb * Pa * Sv := by
  have hS' : Sw * r = r * Sv := hS.symm
  calc Pa * Pb * Sv = (Pa * r) * w * (r * Sv) := by rw [hPb]; simp only [mul_assoc]
    _ = r * (Pa * w * Sw) * r := by rw [← hra, hS]; simp only [mul_assoc]
    _ = r * (w * Pa * Sw) * r := by rw [base]
    _ = r * w * (Pa * (Sw * r)) := by simp only [mul_assoc]
    _ = r * w * ((Pa * r) * Sv) := by rw [hS']; simp only [mul_assoc]
    _ = Pb * Pa * Sv := by rw [← hra, hPb]; simp only [mul_assoc]

end RingAux

variable (F : CodeFamily Bool)
  (hlit : F.cross false true = coordinateCodeExchange (D := F.X false) (X := F.X true))

/-! ### The literal mixed passage of the fused code -/

include hlit in
/-- **The self-passage of the fused code exchanges two points of different sorts literally.** -/
theorem fR_mixed (u v : Fin 2 → F.Pt) (h : (v 0).1 ≠ (v 1).1) :
    F.fR u v = if u 0 = v 1 ∧ u 1 = v 0 then 1 else 0 := by
  rw [CodeFamily.fR_apply]
  generalize u 0 = p0 at *
  generalize u 1 = p1 at *
  generalize v 0 = q0 at *
  generalize v 1 = q1 at *
  obtain ⟨s, b⟩ := q0
  obtain ⟨t, z⟩ := q1
  obtain ⟨t', y⟩ := p0
  obtain ⟨s', a⟩ := p1
  by_cases hst : s' = s ∧ t' = t
  · obtain ⟨rfl, rfl⟩ := hst
    rw [F.fusedCross_mk s' t' a b y z]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    cases s' <;> cases t'
    · exact absurd rfl h
    · rw [hlit]
      simp only [coordinateCodeExchange, Matrix.submatrix_apply, Matrix.one_apply, Equiv.prodComm_apply,
        Prod.swap_prod_mk, id, Prod.mk.injEq]
      by_cases h1 : y = z <;> by_cases h2 : a = b <;> simp [h1, h2]
    · rw [F.opposite false true, hlit]
      simp only [coordinateCodeExchange, Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.one_apply,
        Equiv.prodComm_apply, Prod.swap_prod_mk, id, Prod.mk.injEq]
      by_cases h1 : y = z <;> by_cases h2 : a = b <;> simp [h1, h2, eq_comm]
    · exact absurd rfl h
  · rw [F.fusedCross_eq_zero _ _ (by
      rcases not_and_or.mp hst with h' | h'
      exacts [Or.inl (Ne.symm h'), Or.inr (Ne.symm h')])]
    have : ¬ ((⟨t', y⟩ : F.Pt) = ⟨t, z⟩ ∧ (⟨s', a⟩ : F.Pt) = ⟨s, b⟩) := fun e =>
      hst ⟨congrArg Sigma.fst e.2, congrArg Sigma.fst e.1⟩
    rw [ite_eq_right this]

include hlit in
/-- **The placed self-passage exchanges two adjacent points of different sorts literally.** -/
theorem placed_fR_mixed {m : ℕ} (i : Fin (m + 1)) (x y : Fin (m + 2) → F.Pt)
    (h : (y i.castSucc).1 ≠ (y i.succ).1) :
    placedExchange F.fR i x y = if x = y ∘ adjacentSwap i then 1 else 0 := by
  have hf0 : adjacentWirePorts i 0 = i.castSucc := Fin.ext rfl
  have hf1 : adjacentWirePorts i 1 = i.succ := Fin.ext rfl
  have h' : ((y ∘ adjacentWirePorts i) 0).1 ≠ ((y ∘ adjacentWirePorts i) 1).1 := by
    simp only [Function.comp_apply, hf0, hf1]
    exact h
  rw [placedExchange, localizeMatrix_apply, fR_mixed F hlit _ _ h']
  simp only [Function.comp_apply, hf0, hf1]
  have key : x = y ∘ adjacentSwap i ↔
      (EqualOffPorts (adjacentWirePorts i) x y ∧ x i.castSucc = y i.succ ∧ x i.succ = y i.castSucc) := by
    constructor
    · rintro rfl
      refine ⟨fun j hj => ?_, by simp [adjacentSwap], by simp [adjacentSwap]⟩
      have h0 : j ≠ i.castSucc := fun e => hj ⟨0, hf0.trans e.symm⟩
      have h1 : j ≠ i.succ := fun e => hj ⟨1, hf1.trans e.symm⟩
      simp [adjacentSwap, Equiv.swap_apply_of_ne_of_ne h0 h1]
    · rintro ⟨hoff, h0, h1⟩
      funext j
      simp only [Function.comp_apply, adjacentSwap]
      by_cases e0 : j = i.castSucc
      · subst e0
        rw [Equiv.swap_apply_left]
        exact h0
      · by_cases e1 : j = i.succ
        · subst e1
          rw [Equiv.swap_apply_right]
          exact h1
        · rw [Equiv.swap_apply_of_ne_of_ne e0 e1]
          refine hoff j ?_
          rintro ⟨p, hp⟩
          obtain rfl | rfl : p = 0 ∨ p = 1 := by fin_cases p <;> simp
          · exact e0 (hp.symm.trans hf0)
          · exact e1 (hp.symm.trans hf1)
  by_cases hk : x = y ∘ adjacentSwap i
  · rw [ite_eq_left hk, ite_eq_left (key.mp hk).1, ite_eq_left (key.mp hk).2]
  · rw [ite_eq_right hk]
    by_cases ho : EqualOffPorts (adjacentWirePorts i) x y
    · rw [ite_eq_left ho, ite_eq_right (fun e => hk (key.mpr ⟨ho, e⟩))]
    · rw [ite_eq_right ho]

/-! ### Slot projections on sectors -/

/-- The projection of a wire on a point commutes with every sort projection. -/
theorem wirePointProj_commute_sortProjection {N : ℕ} (k : Fin N) (c : F.Pt) (w : Fin N → Bool) :
    Commute (wirePointProj k c) (F.sortProjection w) := by
  unfold Commute SemiconjBy
  rw [wirePointProj, CodeFamily.sortProjection, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  exact mul_comm _ _

local notation "ρ" m => physicalExchangeRepresentation (n := m + 1) F.fR F.fR_square F.fR_braid
local notation "P" m => slotPointProj (n := m) F.fR F.fR_square F.fR_braid

/-- The projection of the last slot is the projection of the last wire. -/
theorem slotPointProj_last (m : ℕ) (c : F.Pt) :
    (P m) (Fin.last (m + 1)) c = wirePointProj (Fin.last (m + 1)) c := by
  unfold slotPointProj
  rw [Equiv.swap_self, ← Equiv.Perm.one_def, map_one, Matrix.one_mul, Matrix.mul_one]

include hlit in
/-- **On a sector whose last two wires have different sorts, the projection of the wire before the last on a point is
the literal projection of that wire.** -/
theorem slotPointProj_sector_adj (m : ℕ) (c : F.Pt) (u : Fin (m + 2) → Bool)
    (hu : u (Fin.last m).castSucc ≠ u (Fin.last (m + 1))) :
    (P m) (Fin.last m).castSucc c * F.sortProjection u =
      wirePointProj (Fin.last m).castSucc c * F.sortProjection u := by
  have e : swap (Fin.last (m + 1)) (Fin.last m).castSucc = adjacentSwap (Fin.last m) := by
    rw [adjacentSwap, Fin.succ_last, Equiv.swap_comm]
  ext x y
  simp only [CodeFamily.sortProjection, mul_diagonal]
  by_cases hy : ∀ i, (y i).1 = u i
  swap
  · simp only [hy, ite_false, mul_zero]
  rw [ite_eq_left hy, mul_one, mul_one]
  have hmix : (y (Fin.last m).castSucc).1 ≠ (y (Fin.last m).succ).1 := by
    rw [hy, hy, Fin.succ_last]
    exact hu
  have hmix' : ((y ∘ adjacentSwap (Fin.last m)) (Fin.last m).castSucc).1 ≠
      ((y ∘ adjacentSwap (Fin.last m)) (Fin.last m).succ).1 := by
    simp only [Function.comp_apply, adjacentSwap, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact hmix.symm
  have hss : (y ∘ adjacentSwap (Fin.last m)) ∘ adjacentSwap (Fin.last m) = y := by
    funext j
    simp [adjacentSwap]
  unfold slotPointProj
  rw [e, physicalExchangeRepresentation_swap, Matrix.mul_apply,
    Finset.sum_eq_single (y ∘ adjacentSwap (Fin.last m))]
  · rw [placed_fR_mixed F hlit _ _ _ hmix, ite_eq_left rfl, mul_one, wirePointProj, mul_diagonal,
      placed_fR_mixed F hlit _ _ _ hmix', hss]
    simp only [wirePointProj, diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      have hL : (x ∘ adjacentSwap (Fin.last m)) (Fin.last (m + 1)) = x (Fin.last m).castSucc := by
        simp [adjacentSwap, ← Fin.succ_last]
      rw [hL]
      simp
    · simp [hxy]
  · intro z _ hz
    rw [placed_fR_mixed F hlit _ _ _ hmix, ite_eq_right hz, mul_zero]
  · intro hn
    exact absurd (Finset.mem_univ _) hn

include hlit in
/-- **A slot of one sort and the last wire of the other sort**: their projections on points commute on the sector. -/
theorem slotPointProj_commute_last (m : ℕ) (a : Fin (m + 2)) (ha : a ≠ Fin.last (m + 1)) (c d : F.Pt)
    (v : Fin (m + 2) → Bool) (hv : v a ≠ v (Fin.last (m + 1))) :
    (P m) a c * wirePointProj (Fin.last (m + 1)) d * F.sortProjection v =
      wirePointProj (Fin.last (m + 1)) d * (P m) a c * F.sortProjection v := by
  have base : ∀ u : Fin (m + 2) → Bool, u (Fin.last m).castSucc ≠ u (Fin.last (m + 1)) →
      (P m) (Fin.last m).castSucc c * wirePointProj (Fin.last (m + 1)) d * F.sortProjection u =
        wirePointProj (Fin.last (m + 1)) d * (P m) (Fin.last m).castSucc c * F.sortProjection u := by
    intro u hu
    have cS := (wirePointProj_commute_sortProjection F (Fin.last (m + 1)) d u).eq
    have cW := (wirePointProj_commute (Fin.last (m + 1)) (Fin.last m).castSucc d c).eq
    have adj := slotPointProj_sector_adj F hlit m c u hu
    calc (P m) (Fin.last m).castSucc c * wirePointProj (Fin.last (m + 1)) d * F.sortProjection u
        = ((P m) (Fin.last m).castSucc c * F.sortProjection u) * wirePointProj (Fin.last (m + 1)) d := by
          rw [Matrix.mul_assoc, cS, ← Matrix.mul_assoc]
      _ = wirePointProj (Fin.last m).castSucc c * (F.sortProjection u * wirePointProj (Fin.last (m + 1)) d) := by
          rw [adj, Matrix.mul_assoc]
      _ = wirePointProj (Fin.last (m + 1)) d * (wirePointProj (Fin.last m).castSucc c * F.sortProjection u) := by
          rw [← cS, ← Matrix.mul_assoc, ← cW, Matrix.mul_assoc]
      _ = _ := by rw [← adj, Matrix.mul_assoc]
  obtain ⟨a', rfl⟩ : ∃ a', Fin.castSucc a' = a := Fin.exists_castSucc_eq.mpr ha
  by_cases hn : a' = Fin.last m
  · subst hn
    exact base v hv
  have hLn : Fin.last (m + 1) ≠ (Fin.last m).castSucc := (Fin.castSucc_lt_last _).ne'
  have hLa : Fin.last (m + 1) ≠ a'.castSucc := ha.symm
  have han : a'.castSucc ≠ (Fin.last m).castSucc := fun e => hn (Fin.castSucc_injective _ e)
  set t := swap (Fin.last m).castSucc a'.castSucc with ht
  have hperm : swap (Fin.last (m + 1)) a'.castSucc = t * swap (Fin.last (m + 1)) (Fin.last m).castSucc * t := by
    rw [ht, Equiv.swap_mul_swap_mul_swap hLn hLa, Equiv.swap_comm]
  have hPa : (P m) a'.castSucc c = (ρ m) t * (P m) (Fin.last m).castSucc c * (ρ m) t := by
    have htw := (exchange_castSucc_commute_last F.fR F.fR_square F.fR_braid (Fin.last m) a' c).eq
    have htt := exchange_swap_mul_self F.fR F.fR_square F.fR_braid (n := m) (Fin.last m).castSucc a'.castSucc
    unfold slotPointProj
    rw [hperm, map_mul, map_mul]
    rw [← ht] at htw htt
    calc (ρ m) t * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) * (ρ m) t *
          wirePointProj (Fin.last (m + 1)) c *
          ((ρ m) t * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) * (ρ m) t)
        = (ρ m) t * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) * ((ρ m) t *
          wirePointProj (Fin.last (m + 1)) c) * (ρ m) t * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) *
          (ρ m) t := by simp only [Matrix.mul_assoc]
      _ = (ρ m) t * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) * wirePointProj (Fin.last (m + 1)) c *
          ((ρ m) t * (ρ m) t) * (ρ m) (swap (Fin.last (m + 1)) (Fin.last m).castSucc) * (ρ m) t := by
          rw [htw]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [htt]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hS := F.fusedExchange_sortProjection m t v
  refine conj_commute_sector ((ρ m) t) ((P m) (Fin.last m).castSucc c) ((P m) a'.castSucc c)
    (wirePointProj (Fin.last (m + 1)) d) (F.sortProjection v) (F.sortProjection fun i => v (t⁻¹ i)) hPa
    (exchange_castSucc_commute_last F.fR F.fR_square F.fR_braid (Fin.last m) a' d).eq hS (base _ ?_)
  rw [ht, Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hLn hLa]
  exact hv

include hlit in
/-- **The projections of two slots of different sorts on points commute on every sector** (Section 15). -/
theorem slotPointProj_commute_sector (m : ℕ) (a b : Fin (m + 2)) (c d : F.Pt) (v : Fin (m + 2) → Bool)
    (hab : v a ≠ v b) :
    (P m) a c * (P m) b d * F.sortProjection v = (P m) b d * (P m) a c * F.sortProjection v := by
  have hne : a ≠ b := fun e => hab (by rw [e])
  by_cases hb : b = Fin.last (m + 1)
  · subst hb
    rw [slotPointProj_last]
    exact slotPointProj_commute_last F hlit m a hne c d v hab
  by_cases ha : a = Fin.last (m + 1)
  · subst ha
    rw [slotPointProj_last]
    exact (slotPointProj_commute_last F hlit m b hb d c v (Ne.symm hab)).symm
  have hLa : Fin.last (m + 1) ≠ a := Ne.symm ha
  have hLb : Fin.last (m + 1) ≠ b := Ne.symm hb
  obtain ⟨a', rfl⟩ : ∃ a', Fin.castSucc a' = a := Fin.exists_castSucc_eq.mpr ha
  obtain ⟨b', rfl⟩ : ∃ b', Fin.castSucc b' = b := Fin.exists_castSucc_eq.mpr hb
  set r := (ρ m) (swap (Fin.last (m + 1)) b'.castSucc) with hr
  set t := swap b'.castSucc a'.castSucc with ht
  have hrr : r * r = 1 := exchange_swap_mul_self F.fR F.fR_square F.fR_braid (n := m) _ _
  have htt : (ρ m) t * (ρ m) t = 1 := exchange_swap_mul_self F.fR F.fR_square F.fR_braid (n := m) _ _
  have htw := (exchange_castSucc_commute_last F.fR F.fR_square F.fR_braid b' a' c).eq
  have hra : (ρ m) (swap (Fin.last (m + 1)) a'.castSucc) = (ρ m) t * r * (ρ m) t := by
    rw [hr, ← map_mul, ← map_mul, ht, Equiv.swap_mul_swap_mul_swap hLb hLa, Equiv.swap_comm]
  have hrar : r * (ρ m) (swap (Fin.last (m + 1)) a'.castSucc) * r = (ρ m) t := by
    have hab' : a'.castSucc ≠ b'.castSucc := hne
    rw [hr, ← map_mul, ← map_mul, ht, Equiv.swap_comm (Fin.last (m + 1)) a'.castSucc,
      Equiv.swap_mul_swap_mul_swap (Ne.symm hLa) hab']
  have hcomm : r * (P m) a'.castSucc c = (P m) a'.castSucc c * r :=
    conj_commute_involution r ((ρ m) t) _ _ hra hrar htw htt hrr
  have hS := F.fusedExchange_sortProjection m (swap (Fin.last (m + 1)) b'.castSucc) v
  rw [← hr] at hS
  have hPb : (P m) b'.castSucc d = r * wirePointProj (Fin.last (m + 1)) d * r := rfl
  refine commute_sector_of_conj r _ _ (wirePointProj (Fin.last (m + 1)) d) (F.sortProjection v) _ hPb hcomm hS
    (slotPointProj_commute_last F hlit m a'.castSucc ha c d _ ?_)
  rw [Equiv.swap_inv, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha hne]
  exact hab
