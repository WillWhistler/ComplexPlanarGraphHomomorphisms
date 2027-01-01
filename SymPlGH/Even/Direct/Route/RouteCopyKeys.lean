module

public import SymPlGH.Even.Direct.Route.RouteRailKeys

/-!
# The COPY coupons of the even datum are bank members

Theorem 14.1 (COPY of a physical strand, entry `1` exactly when all its legs
carry one colour), Lemma 14.37 and Section 14.

At a rail letter (a letter of the physical strand `A_s`, placed on one port of its shore), the unit state of COPY
(every entry `1`) and the duplication (`e_x ↦ e_x ⊗ e_x`) are bank members at the charts of their words
(`EvenDatumCore.couponMem_copyOne`, `EvenDatumCore.couponMem_copyDup`), given a placed gadget of the unit state of a
strand (a constant on the colours of the shore) and of the duplication of a strand (a nonzero scalar exactly when the
three legs carry one colour of the shore, as the leaf `openedSourceCopy` of three neutral arms). The compression by
the strand coordinates, the indicators of the colours, reads the entries of the gadgets at the strand colours.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Typed SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Matrix Kronecker

variable {l r : ℕ} {P : Presentation l r} in
/-- **A bank member between two words is one between any words with the same shores and currents read as lists.** -/
theorem currentCodeMapBank_recastList (R : ResiduePalette P) {a b : ℕ} {u : Fin a → Bool} {v : Fin b → Bool}
    {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}
    {N : Matrix (Fin b → Fin l ⊕ Fin r) (Fin a → Fin l ⊕ Fin r) ℂ}
    (h : N ∈ R.currentCodeMapBank u v p q 1 1) (lU lV : List Bool) (cU cV : List R.PortCurrent)
    (hX : lU.length = a) (hY : lV.length = b) (hu : ∀ j : Fin lU.length, u (Fin.cast hX j) = lU.getD j.val false)
    (hv : ∀ j : Fin lV.length, v (Fin.cast hY j) = lV.getD j.val false)
    (hp : ∀ j : Fin lU.length, p (Fin.cast hX j) = cU.getD j.val 0)
    (hq : ∀ j : Fin lV.length, q (Fin.cast hY j) = cV.getD j.val 0) :
    N.submatrix ((finCongr hY).arrowCongr (Equiv.refl _)) ((finCongr hX).arrowCongr (Equiv.refl _)) ∈
      R.currentCodeMapBank (fun j : Fin lU.length => lU.getD j.val false) (fun j : Fin lV.length => lV.getD j.val false)
        (fun j : Fin lU.length => cU.getD j.val 0) (fun j : Fin lV.length => cV.getD j.val 0) 1 1 :=
  R.currentCodeMapBank_recastCuts h hX hY (funext hu) (funext hv) (funext hp) (funext hq)
    ((finCongr hX).arrowCongr (Equiv.refl _)) ((finCongr hY).arrowCongr (Equiv.refl _))
    (Matrix.submatrix_one_equiv ((finCongr hX).arrowCongr (Equiv.refl _)))
    (Matrix.submatrix_one_equiv ((finCongr hY).arrowCongr (Equiv.refl _)))

/-- A valid assignment of a one-letter word is one index below its dimension. -/
theorem routeValid_single {dim : ℕ → ℕ} {p : Letter} {o : List ℕ} (h : Valid dim [p] o) : ∃ j, o = [j] ∧ j < dim p.1 := by
  rcases h with _ | ⟨hj, h0⟩
  rcases h0
  exact ⟨_, rfl, hj⟩

/-- The only valid assignment of the empty word is empty. -/
theorem routeValid_nil {dim : ℕ → ℕ} {o : List ℕ} (h : Valid dim [] o) : o = [] := by
  rcases h
  rfl

/-- A sum over functions on the empty type is the value at the empty function. -/
theorem sum_fun_fin_zero {α : Type} [Fintype α] (F : (Fin 0 → α) → ℂ) : ∑ z, F z = F (fun i => i.elim0) :=
  Fintype.sum_eq_single _ (fun _x hx => absurd (funext fun i => i.elim0) hx)

/-- Summing the duplication sum against the Kronecker deltas at `c1`, `c2` and `ci` gives `g c1 c2
    ci`. -/
theorem collapse_dup {α : Type} [Fintype α] [DecidableEq α] (c1 c2 ci : α) (g : α → α → α → ℂ) :
    ∑ x0, (∑ y0, ∑ y1, star ((if y0 = c1 then (1 : ℂ) else 0) * (if y1 = c2 then 1 else 0)) * g y0 y1 x0) *
      (if x0 = ci then 1 else 0) = g c1 c2 ci := by
  rw [Finset.sum_eq_single ci (fun x _ hx => by simp [hx]) (by simp)]
  rw [Finset.sum_eq_single c1 (fun y _ hy => by simp [hy]) (by simp)]
  rw [Finset.sum_eq_single c2 (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- The conjugate of an indicator is the indicator. -/
theorem routeStar_ite {α : Type} [DecidableEq α] (a b : α) : star (if a = b then (1 : ℂ) else 0) = if a = b then 1 else 0 := by
  split_ifs <;> simp

/-- The rail embedding of a strand letter at index `j` and a single colour `c` is one when `c` is
    the strand colour at `j`, and zero otherwise. -/
theorem orEmbed_rail {q : ℕ} (s : Bool) (A : ℕ) (o : Bool) {j : ℕ} (h : j < q) (c : Fin q ⊕ Fin q) :
    orEmbed (fun _ => railEmbed s) (A, o) j [c] = if c = strandColour s ⟨j, h⟩ then 1 else 0 := by
  cases o
  · exact railEmbed_lt s h c
  · change star (railEmbed s j [c].reverse) = _
    rw [List.reverse_singleton, railEmbed_lt s h, routeStar_ite]

section Copy

variable {q : ℕ} {P : Presentation q q} (R₀ : ResiduePalette P) {L : ExactFieldPresentation}
  (ι : P.field.K →+* L.K) (period : ℕ) (ι_emb : ∀ z, L.complexEmbedding (ι z) = P.field.complexEmbedding z)

include ι_emb in
/-- **The unit state of COPY at a rail letter is a bank member at the charts of its words**
(Theorem 14.1): from a placed
gadget of the unit state of the strand, a nonzero constant on the colours of its shore. -/
theorem EvenDatumCore.couponMem_copyOne {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    (A : ℕ) (s : Bool) (hA : A ∈ names) (placedA : (pl (C.nameIdx A)).PlacedAs [s] [0] (railEmbed s))
    (hdim : dimOf A = q)
    (unit : ∃ (G : MarkedRectangularOperator R₀ (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => s) 0 0)
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if shoreSide (y 0) = s then c0 else 0)
    (o : Bool) (k : Fin C.coupons) (hw : C.couponWords k = ([], [(A, o)])) (ht : ∀ o i, C.couponTable k o i = 1) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  obtain ⟨G, c0, hc0, hG⟩ := unit
  have hfV : wordFine (fun _ => [s]) [(A, o)] = [s] := by cases o <;> rfl
  have hcV : wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o)] = [0] := by
    cases o <;> simp [wordCurrent, orCurrent]
  have hY : (wordFine (fun _ => [s]) [(A, o)]).length = 1 := by rw [hfV]; rfl
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  have hN := currentCodeMapBank_recastList (localExt R₀ period ι) hG1 (wordFine (fun _ => [s]) [])
    (wordFine (fun _ => [s]) [(A, o)]) (wordCurrent (localExt R₀ period ι) (fun _ => [0]) [])
    (wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o)]) rfl hY (fun j => j.elim0)
    (fun j => by
      have h0 : j.val = 0 := by have := j.isLt; omega
      rw [h0]
      exact (congrArg (fun l : List Bool => l.getD 0 false) hfV).symm)
    (fun j => j.elim0)
    (fun j => by
      have h0 : j.val = 0 := by have := j.isLt; omega
      rw [h0]
      change R₀.loosenCurrent period 0 = _
      rw [R₀.loosenCurrent_zero]
      exact (congrArg (fun l : List (localExt R₀ period ι).PortCurrent => l.getD 0 0) hcV).symm)
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl (fun _ => [s]) (fun _ => railEmbed s)
    (fun _ => [0]) k [] [(A, o)] (by rw [hw]) (by rw [hw]) (fun a ha => absurd ha List.not_mem_nil)
    (fun a ha => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      exact ⟨hA, placedA⟩) hN (ι c0)⁻¹ (inv_ne_zero ((map_ne_zero ι).mpr hc0)) ?_
  intro o' i ho hi
  obtain ⟨j, rfl, hj⟩ := routeValid_single ho
  have hjq : j < q := hdim ▸ hj
  rw [routeValid_nil hi, ht, sum_colouringCast (rfl : (wordFine (fun _ => [s]) []).length = 0)]
  simp only [sum_colouringCast hY, ofFn_colouringCast_symm, sum_fin_cons]
  simp only [Matrix.submatrix_apply, colouringCast, Equiv.apply_symm_apply, Matrix.map_apply, hG]
  have hw1 : ∀ y0 : Fin q ⊕ Fin q, wordEmbed (fun _ => [s]) (fun _ => railEmbed s) [(A, o)] [j] [y0] =
      if y0 = strandColour s ⟨j, hjq⟩ then 1 else 0 := by
    intro y0
    cases o <;> simp [wordEmbed, orFine, orEmbed_rail s A _ hjq]
  simp only [Fintype.sum_unique, List.ofFn_cons, List.ofFn_zero, hw1, Fin.cons_zero]
  rw [Fintype.sum_eq_single (fun i => i.elim0) (fun x hx => absurd (funext fun i => i.elim0) hx)]
  have hsc : shoreSide (strandColour (q := q) s ⟨j, hjq⟩) = s := by cases s <;> rfl
  have h1 : ∀ x : Fin (wordFine (fun _ => [s]) []).length → Fin q ⊕ Fin q,
      wordEmbed (fun _ => [s]) (fun _ => railEmbed s) [] [] (List.ofFn x) = 1 := fun x => rfl
  simp only [routeStar_ite, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hsc,
    h1, mul_one, map_inv₀, ι_emb, map_one]
  exact (inv_mul_cancel₀ ((map_ne_zero _).mpr hc0)).symm

include ι_emb in
/-- **The duplication of COPY at two rail letters of one strand is a bank member at the charts of its words**
(Section 14): from a placed gadget of the duplication of the strand, a nonzero scalar exactly when the three
legs carry one colour of the shore. -/
theorem EvenDatumCore.couponMem_copyDup {names : List ℕ} {dimOf : ℕ → ℕ}
    (C : EvenDatumCore L.K L.complexEmbedding names dimOf) (f : ℂ → L.K) (conj : L.K →+* L.K)
    (hf : ∀ z ∈ C.complexData.entries, L.complexEmbedding (f z) = z)
    (codePl : ∀ s, PortPlacement (localExt R₀ period ι) (C.family.X s))
    (pl : ∀ i : Fin names.length, PortPlacement (localExt R₀ period ι) (Fin (dimOf names[i])))
    (A : ℕ) (s : Bool) (hA : A ∈ names) (placedA : (pl (C.nameIdx A)).PlacedAs [s] [0] (railEmbed s))
    (hdim : dimOf A = q)
    (dup : ∃ (G : MarkedRectangularOperator R₀ (fun _ : Fin 1 => s)
        (Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s)) 0 (Fin.append (0 : Fin 1 → R₀.PortCurrent) 0))
      (c0 : P.field.K), c0 ≠ 0 ∧ ∀ y x, G.table y x = if y 0 = x 0 ∧ y 1 = x 0 ∧ shoreSide (x 0) = s then c0 else 0)
    (o o' : Bool) (k : Fin C.coupons) (hw : C.couponWords k = ([(A, o)], [(A, o), (A, o')]))
    (ht : ∀ o i, C.couponTable k o i = if o = i ++ i then 1 else 0) :
    C.CouponMem R₀ ι period f conj codePl pl k := by
  obtain ⟨G, c0, hc0, hG⟩ := dup
  have hfU : wordFine (fun _ => [s]) [(A, o)] = [s] := by cases o <;> rfl
  have hfV : wordFine (fun _ => [s]) [(A, o), (A, o')] = [s, s] := by cases o <;> cases o' <;> rfl
  have hcU : wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o)] = [0] := by
    cases o <;> simp [wordCurrent, orCurrent]
  have hcV : wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o), (A, o')] = [0, 0] := by
    cases o <;> cases o' <;> simp [wordCurrent, orCurrent]
  have hX : (wordFine (fun _ => [s]) [(A, o)]).length = 1 := by rw [hfU]; rfl
  have hY : (wordFine (fun _ => [s]) [(A, o), (A, o')]).length = 1 + 1 := by rw [hfV]; rfl
  have hG1 := ResiduePalette.currentCodeMapBank_coefficientExtend ι ι_emb
    (ResiduePalette.currentCodeMapBank_phaseLoosened period (R₀.table_mem G))
  have hN := currentCodeMapBank_recastList (localExt R₀ period ι) hG1 (wordFine (fun _ => [s]) [(A, o)])
    (wordFine (fun _ => [s]) [(A, o), (A, o')]) (wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o)])
    (wordCurrent (localExt R₀ period ι) (fun _ => [0]) [(A, o), (A, o')]) hX hY
    (fun j => by
      have h0 : j.val = 0 := by have := j.isLt; omega
      rw [h0]
      exact (congrArg (fun l : List Bool => l.getD 0 false) hfU).symm)
    (fun j => by
      have hj : j.val < 2 := by have := j.isLt; omega
      rw [congrArg (fun l : List Bool => l.getD j.val false) hfV]
      have hc : ∀ t : Fin (1 + 1), Fin.append (fun _ : Fin 1 => s) (fun _ : Fin 1 => s) t = s :=
        fun t => by fin_cases t <;> rfl
      rw [hc]
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;> simp [h])
    (fun j => by
      have h0 : j.val = 0 := by have := j.isLt; omega
      rw [h0]
      change R₀.loosenCurrent period 0 = _
      rw [R₀.loosenCurrent_zero]
      exact (congrArg (fun l : List (localExt R₀ period ι).PortCurrent => l.getD 0 0) hcU).symm)
    (fun j => by
      have hj : j.val < 2 := by have := j.isLt; omega
      rw [congrArg (fun l : List (localExt R₀ period ι).PortCurrent => l.getD j.val 0) hcV]
      change R₀.loosenCurrent period (Fin.append (0 : Fin 1 → R₀.PortCurrent) 0 (Fin.cast hY j)) = _
      rw [append_zero_currents, Pi.zero_apply, R₀.loosenCurrent_zero]
      rcases (by omega : j.val = 0 ∨ j.val = 1) with h | h <;> simp [h])
  have hpl : ∀ a ∈ [(A, o), (A, o')], a.1 ∈ names ∧ (pl (C.nameIdx a.1)).PlacedAs [s] [0] (railEmbed s) := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨hA, placedA⟩
  refine C.couponMem_of_physical R₀ ι period f conj hf codePl pl (fun _ => [s]) (fun _ => railEmbed s)
    (fun _ => [0]) k [(A, o)] [(A, o), (A, o')] (by rw [hw]) (by rw [hw])
    (fun a ha => hpl a (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ha)))) hpl hN (ι c0)⁻¹
    (inv_ne_zero ((map_ne_zero ι).mpr hc0)) ?_
  intro o2 i hv hu
  obtain ⟨j1, j2, rfl, hj1, hj2⟩ := valid_pair hv
  obtain ⟨i0, rfl, hi0⟩ := routeValid_single hu
  have hq1 : j1 < q := hdim ▸ hj1
  have hq2 : j2 < q := hdim ▸ hj2
  have hq0 : i0 < q := hdim ▸ hi0
  have hwU : ∀ x0 : Fin q ⊕ Fin q, wordEmbed (fun _ => [s]) (fun _ => railEmbed s) [(A, o)] [i0] [x0] =
      if x0 = strandColour s ⟨i0, hq0⟩ then 1 else 0 := by
    intro x0
    cases o <;> simp [wordEmbed, orFine, orEmbed_rail s A _ hq0]
  have hwV : ∀ y0 y1 : Fin q ⊕ Fin q,
      wordEmbed (fun _ => [s]) (fun _ => railEmbed s) [(A, o), (A, o')] [j1, j2] [y0, y1] =
        (if y0 = strandColour s ⟨j1, hq1⟩ then 1 else 0) * (if y1 = strandColour s ⟨j2, hq2⟩ then 1 else 0) := by
    intro y0 y1
    cases o <;> cases o' <;> simp [wordEmbed, orFine, orEmbed_rail s A _ hq1, orEmbed_rail s A _ hq2]
  rw [ht, sum_colouringCast hX]
  simp only [sum_colouringCast hY, ofFn_colouringCast_symm, sum_fin_cons]
  simp only [Matrix.submatrix_apply, colouringCast, Equiv.apply_symm_apply, Matrix.map_apply, hG, sum_fun_fin_zero,
    List.ofFn_cons, List.ofFn_zero, hwU, hwV, Fin.cons_zero, Fin.cons_one, collapse_dup]
  have hsc : shoreSide (strandColour (q := q) s ⟨i0, hq0⟩) = s := by cases s <;> rfl
  have e : ∀ (a : ℕ) (ha : a < q), strandColour s ⟨a, ha⟩ = strandColour s ⟨i0, hq0⟩ ↔ a = i0 :=
    fun a ha => ⟨fun h => by simpa using strandColour_injective s h, fun h => by subst h; rfl⟩
  simp only [e, hsc, and_true, List.cons_append, List.nil_append, List.cons.injEq]
  split_ifs with h
  · rw [map_one, map_inv₀, ι_emb]
    exact (inv_mul_cancel₀ ((map_ne_zero _).mpr hc0)).symm
  · simp

end Copy

end SymPlGH.Record.Direct
