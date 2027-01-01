module

public import SymPlGH.Paper.Census.Interfaces

/-!
# The two parities of a graph code, by bit masks

A vector of bits on the vertices `0, …, n-1` of a code is the bit mask `m < 2ⁿ` with bit `v`
equal to the bit at `v` (`vecOf`, `maskOf`). The Laplacian and the common cuts of vectors read
off the edge list (`lapB`, `cutB`). The check lists the harmonic masks, the masks of the radical
among them, and tests the two parities on all quadruples and triples (`fourCheck`, `threeCheck`).
Both checks are sound (`fourCutsEvenAt_of_fourCheck`, `threeCutsDivisibleAt_of_threeCheck`).
-/

@[expose] public section

namespace SymPlGH.Paper.Census

open PlanarCounting.Statement SymPlGH.Paper.OrderEight

namespace ParityCheck

/-! ### Masks -/

/-- The bit of the mask `m` at `a`, in `𝔽₂`. -/
def bit (m a : ℕ) : ZMod 2 := if m.testBit a then 1 else 0

/-- The vector of the mask `m` on `n` vertices. -/
def vecOf (n m : ℕ) : Fin n → ZMod 2 := fun v => bit m v

/-- The mask of a vector. -/
def maskOf : {n : ℕ} → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | _ + 1, y => (y 0).val + 2 * maskOf (fun i => y i.succ)

theorem maskOf_lt : ∀ {n : ℕ} (y : Fin n → ZMod 2), maskOf y < 2 ^ n
  | 0, _ => by simp [maskOf]
  | n + 1, y => by
    have h := maskOf_lt (fun i : Fin n => y i.succ)
    have hv : (y 0).val < 2 := ZMod.val_lt _
    simp only [maskOf, pow_succ]
    omega

theorem bit_add_two_mul (b m : ℕ) (hb : b < 2) (i : ℕ) :
    (b + 2 * m).testBit (i + 1) = m.testBit i := by
  rw [Nat.testBit_add_one]
  congr 1
  omega

theorem vecOf_maskOf : ∀ {n : ℕ} (y : Fin n → ZMod 2), vecOf n (maskOf y) = y
  | 0, y => funext fun v => v.elim0
  | n + 1, y => by
    funext v
    have hv : (y 0).val < 2 := ZMod.val_lt _
    refine Fin.cases ?_ (fun i => ?_) v
    · simp only [vecOf, bit, maskOf, Fin.val_zero, Nat.testBit_zero]
      have h : ((y 0).val + 2 * maskOf (fun i : Fin n => y i.succ)) % 2 = (y 0).val := by omega
      rw [h]
      generalize y 0 = a at hv ⊢
      fin_cases a <;> rfl
    · have ih := congrFun (vecOf_maskOf (fun i : Fin n => y i.succ)) i
      simp only [vecOf, bit, maskOf, Fin.val_succ] at ih ⊢
      simp only [bit_add_two_mul _ _ hv]
      exact ih

/-! ### The Laplacian and the cuts from the edge list -/

variable (g : GraphCode)

/-- The Laplacian of the mask `m` at `v`, from the edge list. -/
def lapB (m v : ℕ) : ZMod 2 :=
  (g.edges.map fun e => ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) *
    (bit m e.1 + bit m e.2)).sum

/-- The Laplacian of the mask `m` at `v` in Boolean form: the parity of the cut edge
occurrences with exactly one end at `v`. -/
def lapBool : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], _, _ => false
  | e :: l, m, v => xor (((e.1 == v) != (e.2 == v)) && (m.testBit e.1 != m.testBit e.2)) (lapBool l m v)

/-- The mask `m` is harmonic. -/
def harmB (m : ℕ) : Bool := (List.range g.vertices).all fun v => !lapBool g.edges m v

/-- The number of edge occurrences cut by every mask of the list. -/
def cutB (ms : List ℕ) : ℕ :=
  (g.edges.map fun e => if ms.all (fun m => m.testBit e.1 != m.testBit e.2) then 1 else 0).sum

/-- The harmonic masks. -/
def harmMasks : List ℕ := (List.range (2 ^ g.vertices)).filter (harmB g)

/-- The masks of the radical: harmonic, and paired to zero with every harmonic mask. -/
def radMasks : List ℕ :=
  (harmMasks g).filter fun m => (harmMasks g).all fun r => cutB g [r, m] / 2 % 2 == 0

/-- **The first parity, checked.** -/
def fourCheck : Bool :=
  (harmMasks g).all fun a => (harmMasks g).all fun b => (harmMasks g).all fun c =>
    (harmMasks g).all fun d => cutB g [a, b, c, d] % 2 == 0

/-- **The second parity, checked.** -/
def threeCheck : Bool :=
  (radMasks g).all fun a => (radMasks g).all fun b => (radMasks g).all fun c =>
    cutB g [a, b, c] % 4 == 0

/-! ### Soundness -/

variable {g} (hg : g.Valid)

theorem bit_testBit (m a a' : ℕ) : bit m a ≠ bit m a' ↔ (m.testBit a != m.testBit a') = true := by
  unfold bit
  cases m.testBit a <;> cases m.testBit a' <;> decide

theorem laplacian_vecOf (m : ℕ) (v : Fin g.vertices) :
    laplacian (g.toGraph hg) (vecOf g.vertices m) v = lapB g m v := by
  unfold laplacian ends lapB
  simp only [GraphCode.toGraph, vecOf, Fin.ext_iff, List.get_eq_getElem]
  exact Fin.sum_univ_fun_getElem g.edges (fun e => ((if e.1 = v.val then 1 else 0) +
    (if e.2 = v.val then 1 else 0)) * (bit m e.1 + bit m e.2))

theorem lapB_step (p q s t r : Bool) :
    ((if p then (1 : ZMod 2) else 0) + (if q then 1 else 0)) * ((if s then 1 else 0) +
      (if t then 1 else 0)) + (if r then 1 else 0) =
      if xor ((p != q) && (s != t)) r then 1 else 0 := by
  revert p q s t r; decide

theorem lapB_eq (m v : ℕ) : ∀ l : List (ℕ × ℕ),
    (l.map fun e => ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) *
      (bit m e.1 + bit m e.2)).sum = (if lapBool l m v then 1 else 0 : ZMod 2)
  | [] => rfl
  | e :: l => by
    rw [List.map_cons, List.sum_cons, lapB_eq m v l]
    have h1 : (if e.1 = v then (1 : ZMod 2) else 0) = if (e.1 == v) then 1 else 0 := by
      simp [beq_iff_eq]
    have h2 : (if e.2 = v then (1 : ZMod 2) else 0) = if (e.2 == v) then 1 else 0 := by
      simp [beq_iff_eq]
    rw [h1, h2]
    unfold bit
    exact lapB_step (e.1 == v) (e.2 == v) (m.testBit e.1) (m.testBit e.2) (lapBool l m v)

theorem isHarmonic_vecOf_iff (m : ℕ) :
    IsHarmonic (g.toGraph hg) (vecOf g.vertices m) ↔ harmB g m = true := by
  unfold IsHarmonic harmB
  rw [funext_iff]
  simp only [laplacian_vecOf hg, Pi.zero_apply, List.all_eq_true, List.mem_range, lapB, lapB_eq,
    Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h v hv
    have := h ⟨v, hv⟩
    cases hb : lapBool g.edges m v
    · rfl
    · rw [hb] at this; exact absurd this (by decide)
  · intro h v
    rw [h v v.2]; rfl

theorem cutCount_vecOf {k : ℕ} (ms : List ℕ) (hk : ms.length = k) :
    cutCount (g.toGraph hg) (fun j : Fin k => vecOf g.vertices (ms.getD j 0)) = cutB g ms := by
  unfold cutCount cutB
  rw [Finset.card_filter]
  simp only [GraphCode.toGraph, vecOf, List.get_eq_getElem]
  rw [← Fin.sum_univ_fun_getElem g.edges]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  apply propext
  rw [List.all_eq_true]
  constructor
  · intro h m hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have := h ⟨j, hk ▸ hj⟩
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact (bit_testBit _ _ _).mp this
  · intro h j
    have hj : j.val < ms.length := hk ▸ j.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact (bit_testBit _ _ _).mpr (h _ (List.getElem_mem hj))

theorem mem_harmMasks {y : Fin g.vertices → ZMod 2} (hy : IsHarmonic (g.toGraph hg) y) :
    maskOf y ∈ harmMasks g := by
  unfold harmMasks
  rw [List.mem_filter, List.mem_range]
  refine ⟨maskOf_lt y, ?_⟩
  rw [← isHarmonic_vecOf_iff hg, vecOf_maskOf]
  exact hy

theorem vec4_eq (x y₁ y₂ y₃ : Fin g.vertices → ZMod 2) :
    (![x, y₁, y₂, y₃] : Fin 4 → Fin g.vertices → ZMod 2) =
      fun j : Fin 4 => vecOf g.vertices ([maskOf x, maskOf y₁, maskOf y₂, maskOf y₃].getD j.val 0) := by
  funext j
  fin_cases j <;> simp [vecOf_maskOf]

theorem vec3_eq (y₁ y₂ y₃ : Fin g.vertices → ZMod 2) :
    (![y₁, y₂, y₃] : Fin 3 → Fin g.vertices → ZMod 2) =
      fun j : Fin 3 => vecOf g.vertices ([maskOf y₁, maskOf y₂, maskOf y₃].getD j.val 0) := by
  funext j
  fin_cases j <;> simp [vecOf_maskOf]

theorem vec2_eq (y₁ y₂ : Fin g.vertices → ZMod 2) :
    (![y₁, y₂] : Fin 2 → Fin g.vertices → ZMod 2) =
      fun j : Fin 2 => vecOf g.vertices ([maskOf y₁, maskOf y₂].getD j.val 0) := by
  funext j
  fin_cases j <;> simp [vecOf_maskOf]

/-- **The first parity from the check.** -/
theorem fourCutsEvenAt_of_fourCheck (h : fourCheck g = true) : FourCutsEvenAt (g.toGraph hg) := by
  intro x y₁ y₂ y₃ hx h₁ h₂ h₃
  unfold fourCheck at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  have := h _ (mem_harmMasks hg hx) _ (mem_harmMasks hg h₁) _ (mem_harmMasks hg h₂) _
    (mem_harmMasks hg h₃)
  rw [vec4_eq, cutCount_vecOf hg [maskOf x, maskOf y₁, maskOf y₂, maskOf y₃] (k := 4) rfl]
  exact Nat.even_iff.mpr this

theorem mem_radMasks {y : Fin g.vertices → ZMod 2} (hy : InRadical (g.toGraph hg) y) :
    maskOf y ∈ radMasks g := by
  unfold radMasks
  rw [List.mem_filter]
  refine ⟨mem_harmMasks hg hy.1, ?_⟩
  rw [List.all_eq_true]
  intro r hr
  unfold harmMasks at hr
  rw [List.mem_filter, List.mem_range] at hr
  have hrh : IsHarmonic (g.toGraph hg) (vecOf g.vertices r) := (isHarmonic_vecOf_iff hg r).mpr hr.2
  have hp := hy.2 _ hrh
  unfold cutPairing at hp
  have e : (![vecOf g.vertices r, y] : Fin 2 → Fin g.vertices → ZMod 2) =
      fun j : Fin 2 => vecOf g.vertices ([r, maskOf y].getD j.val 0) := by
    funext j; fin_cases j <;> simp [vecOf_maskOf]
  rw [e, cutCount_vecOf hg [r, maskOf y] (k := 2) rfl] at hp
  rw [beq_iff_eq]
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 2).mp hp)

/-- **The second parity from the check.** -/
theorem threeCutsDivisibleAt_of_threeCheck (h : threeCheck g = true) :
    ThreeCutsDivisibleAt (g.toGraph hg) := by
  intro y₁ y₂ y₃ h₁ h₂ h₃
  unfold threeCheck at h
  simp only [List.all_eq_true, beq_iff_eq] at h
  have := h _ (mem_radMasks hg h₁) _ (mem_radMasks hg h₂) _ (mem_radMasks hg h₃)
  rw [vec3_eq, cutCount_vecOf hg [maskOf y₁, maskOf y₂, maskOf y₃] (k := 3) rfl]
  exact Nat.dvd_of_mod_eq_zero this

end ParityCheck

end SymPlGH.Paper.Census
