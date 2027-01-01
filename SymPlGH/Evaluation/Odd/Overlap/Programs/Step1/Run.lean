module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Step1.StepAnalysis

/-!
# Alternating updates until both states have full marginals

Theorem 15.22.

Start from the corners of the units of the sites (`cw0`); a pass updates every block of both states in
turn (`pass`). Every update keeps the projected overlap `b^* (⊗ r_{c_i}) a` (`Ov_stepFn`), equal to
`b^* a` at the start (`Ov_cw0`). A pass that does not lower the sum of the corner dimensions changes
nothing, and then no block changes (`foldl_measure`); so after as many passes as that sum every block of
both states has full marginals at its corners (`fixed_iterate`), and the overlap is still `b^* a`
(`run_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Step1

open Matrix Factor Compress ResCorners
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}

section Run

variable {C : ActualCollection L S conj} {spinors : SpinorList L S} (hsp : C.SpinorsActual spinors)
  (c0 : Fin (Kc C).S'.types)

/-- The projected entries are conjugate symmetric. -/
theorem projEntry_symm {w : List (Fin S.types)} (cz : ℕ → Fin (Kc C).S'.types) (x x' : Assignment w) :
    projEntry (D := (Kc C).data) (conj := (Kc C).conjE) cz x x' =
      (Kc C).conjE (projEntry (D := (Kc C).data) (conj := (Kc C).conjE) cz x' x) := by
  simp only [projEntry, map_prod, map_sum, map_mul, (Kc C).laws.involutive]
  refine Finset.prod_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  ring

variable (C spinors) in
/-- The projected overlap `b^* (⊗ r_{c_i}) a` for a corner word. -/
def Ov (raw : RawProductPair S spinors.size) (cw : List (Fin (Kc C).S'.types)) : (Kc C).E.K :=
  ∑ x : Assignment raw.1, ∑ x' : Assignment raw.1,
    (Kc C).conjE (productValue (spinors.map (Kc C).ι) raw.2.2 x) *
      projEntry (D := (Kc C).data) (conj := (Kc C).conjE) (czOf C c0 cw) x x' *
      productValue (spinors.map (Kc C).ι) raw.2.1 x'

variable {raw : RawProductPair S spinors.size} (valid : OverlapValid (spinors.map (Kc C).ι) raw)

include valid in
/-- The blocks of a raw pair fit its word. -/
theorem fit_of_mem {β : Block spinors.size} (hβ : β ∈ raw.2.1 ++ raw.2.2) :
    β.2.map (fun p => raw.1[p]?) = (spinors.sites β.1).map some ∧ β.2.Nodup := by
  rcases List.mem_append.mp hβ with h | h
  · exact ⟨valid.1.1.2 β h, (List.nodup_flatMap.mp valid.1.1.1).1 β h⟩
  · exact ⟨valid.2.1.2 β h, (List.nodup_flatMap.mp valid.2.1.1).1 β h⟩

include valid in
/-- **An update keeps the projected overlap.** -/
theorem Ov_stepFn {cw : List (Fin (Kc C).S'.types)} (hinv : CornerInv C raw.1 cw) {β : Block spinors.size}
    (hβ : β ∈ raw.2.1 ++ raw.2.2) :
    Ov C spinors c0 raw (stepFn C spinors hsp c0 cw β) = Ov C spinors c0 raw cw := by
  rcases List.mem_append.mp hβ with h | h
  · unfold Ov
    simp only [mul_assoc, ← Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [projected_stepFn hsp c0 hinv raw.2.1 valid.1 h x]
  · have e : ∀ cw' : List (Fin (Kc C).S'.types), Ov C spinors c0 raw cw' =
        ∑ x' : Assignment raw.1, (Kc C).conjE (∑ x : Assignment raw.1,
          projEntry (D := (Kc C).data) (conj := (Kc C).conjE) (czOf C c0 cw') x' x *
            productValue (spinors.map (Kc C).ι) raw.2.2 x) *
          productValue (spinors.map (Kc C).ι) raw.2.1 x' := by
      intro cw'
      unfold Ov
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [projEntry_symm (C := C) _ x x', map_mul]
      ring
    rw [e, e, Finset.sum_congr rfl fun x' _ => by rw [projected_stepFn hsp c0 hinv raw.2.2 valid.2 h x']]

/-! ### The corners of the units -/

variable (C) in
/-- The index of the unit among the actual projections of a site. -/
def dUnit (t : Fin S.types) : Fin (pm C t) :=
  Classical.choose (exists_projAt (ActualCollection.withZero C) t (siteUnit_mem_projSet _ t))

/-- The unit point of a site is the site unit. -/
theorem pr_dUnit (t : Fin S.types) : pr C t (dUnit C t) = siteUnit t :=
  Classical.choose_spec (exists_projAt (ActualCollection.withZero C) t (siteUnit_mem_projSet _ t))

variable (C) in
/-- The corner of the unit of a site: the whole site. -/
def uCorner (t : Fin S.types) : Fin (Kc C).S'.types := (Kc C).corner t (dUnit C t)

variable (C) in
/-- The starting corner word: the whole sites. -/
def cw0 (w : List (Fin S.types)) : List (Fin (Kc C).S'.types) := w.map (uCorner C)

/-- The initial corner word satisfies the corner invariant. -/
theorem cw0_inv (w : List (Fin S.types)) : CornerInv C w (cw0 C w) := by
  refine ⟨by simp [cw0], fun p hp hw => ?_⟩
  simp only [cw0, List.getElem_map, uCorner]
  exact base_corner C _ _

/-- The kernel of the unit corner is the Kronecker delta. -/
theorem Kn_uCorner (t : Fin S.types) (s s' : ℕ) (hs : s < S.spin t) (hs' : s' < S.spin t) :
    Kn (Kc C).data (Kc C).conjE (uCorner C t) s s' = if s = s' then 1 else 0 := by
  unfold Kn uCorner
  rw [vv_corner, pr_dUnit, siteEntry_of_lt _ _ _ hs hs']
  simp only [siteUnit, Matrix.of_apply, Fin.mk.injEq]
  split_ifs <;> simp

/-- The overlap at the initial corner word is the overlap of the mapped spinors. -/
theorem Ov_cw0 : Ov C spinors c0 raw (cw0 C raw.1) = overlapValue (spinors.map (Kc C).ι) (Kc C).conjE raw := by
  classical
  unfold Ov overlapValue
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · have : projEntry (D := (Kc C).data) (conj := (Kc C).conjE) (czOf C c0 (cw0 C raw.1)) x x = 1 := by
      rw [projEntry_eq]
      refine Finset.prod_eq_one fun i _ => ?_
      have hi : i.val < (cw0 C raw.1).length := by simp [cw0]
      rw [czOf, List.getElem?_eq_getElem hi, Option.getD_some]
      simp only [cw0, List.getElem_map]
      rw [Kn_uCorner] <;> simp [letterAt]
    rw [this, mul_one]
  · intro x' _ hne
    have : projEntry (D := (Kc C).data) (conj := (Kc C).conjE) (czOf C c0 (cw0 C raw.1)) x x' = 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hne)
      rw [projEntry_eq]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have hi' : i.val < (cw0 C raw.1).length := by simp [cw0]
      rw [czOf, List.getElem?_eq_getElem hi', Option.getD_some]
      simp only [cw0, List.getElem_map]
      rw [Kn_uCorner _ _ _ (by simp [letterAt]) (by simp [letterAt])]
      have : letterAt x i ≠ letterAt x' i := by
        simp only [letterAt, i.2, ↓reduceDIte]
        exact fun h => hi (Fin.ext h)
      simp [this]
    rw [this, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Passes -/

/-- Folding the update over fitting blocks preserves the corner invariant. -/
theorem foldl_inv {w : List (Fin S.types)} :
    ∀ (Lb : List (Block spinors.size)), (∀ β ∈ Lb, β.2.map (fun p => w[p]?) = (spinors.sites β.1).map some ∧ β.2.Nodup) →
      ∀ cw, CornerInv C w cw → CornerInv C w (Lb.foldl (stepFn C spinors hsp c0) cw)
  | [], _, _, h => h
  | β :: Lb, hL, cw, h => by
    rw [List.foldl_cons]
    have hb := hL β List.mem_cons_self
    exact foldl_inv Lb (fun β' h' => hL β' (List.mem_cons_of_mem _ h')) _ (stepFn_inv hsp c0 h β hb.1 hb.2)

include valid in
/-- The updates preserve the overlap. -/
theorem foldl_Ov : ∀ (Lb : List (Block spinors.size)), (∀ β ∈ Lb, β ∈ raw.2.1 ++ raw.2.2) →
    ∀ cw, CornerInv C raw.1 cw →
      Ov C spinors c0 raw (Lb.foldl (stepFn C spinors hsp c0) cw) = Ov C spinors c0 raw cw
  | [], _, _, _ => rfl
  | β :: Lb, hL, cw, h => by
    rw [List.foldl_cons]
    have hb := hL β List.mem_cons_self
    have hf := fit_of_mem valid hb
    rw [foldl_Ov Lb (fun β' h' => hL β' (List.mem_cons_of_mem _ h')) _ (stepFn_inv hsp c0 h β hf.1 hf.2),
      Ov_stepFn hsp c0 valid h hb]

/-- The updates do not increase the corner measure, and leave the word fixed when the measure is
    unchanged. -/
theorem foldl_measure {w : List (Fin S.types)} :
    ∀ (Lb : List (Block spinors.size)), (∀ β ∈ Lb, β.2.map (fun p => w[p]?) = (spinors.sites β.1).map some ∧ β.2.Nodup) →
      ∀ cw, CornerInv C w cw →
        cmeasure C (Lb.foldl (stepFn C spinors hsp c0) cw) ≤ cmeasure C cw ∧
          (cmeasure C (Lb.foldl (stepFn C spinors hsp c0) cw) = cmeasure C cw →
            Lb.foldl (stepFn C spinors hsp c0) cw = cw ∧ ∀ β ∈ Lb, stepFn C spinors hsp c0 cw β = cw)
  | [], _, _, _ => ⟨le_rfl, fun _ => ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩⟩
  | β :: Lb, hL, cw, h => by
    rw [List.foldl_cons]
    have hb := hL β List.mem_cons_self
    have hL' : ∀ β' ∈ Lb, β'.2.map (fun p => w[p]?) = (spinors.sites β'.1).map some ∧ β'.2.Nodup :=
      fun β' h' => hL β' (List.mem_cons_of_mem _ h')
    have hs := measure_stepFn hsp c0 h β hb.1 hb.2
    have ih := foldl_measure Lb hL' _ (stepFn_inv hsp c0 h β hb.1 hb.2)
    refine ⟨ih.1.trans hs.1, fun heq => ?_⟩
    have e1 : cmeasure C (stepFn C spinors hsp c0 cw β) = cmeasure C cw := by
      have := ih.1; have := hs.1; omega
    have hstep := hs.2 e1
    rw [hstep] at ih
    have e2 : cmeasure C (Lb.foldl (stepFn C spinors hsp c0) cw) = cmeasure C cw := by
      rw [hstep] at heq; exact heq
    obtain ⟨h1, h2⟩ := ih.2 e2
    refine ⟨by rw [hstep, h1], fun β' hβ' => ?_⟩
    rcases List.mem_cons.mp hβ' with rfl | h'
    · exact hstep
    · exact h2 β' h'

/-- A word fixed by every update is fixed by the pass. -/
theorem foldl_of_fixed : ∀ (Lb : List (Block spinors.size)) (cw : List (Fin (Kc C).S'.types)),
    (∀ β ∈ Lb, stepFn C spinors hsp c0 cw β = cw) → Lb.foldl (stepFn C spinors hsp c0) cw = cw
  | [], _, _ => rfl
  | β :: Lb, cw, h => by
    rw [List.foldl_cons, h β List.mem_cons_self]
    exact foldl_of_fixed Lb cw fun β' h' => h β' (List.mem_cons_of_mem _ h')

variable (C spinors) in
/-- One pass: every block of both states updated in turn. -/
def pass (raw : RawProductPair S spinors.size) (cw : List (Fin (Kc C).S'.types)) :
    List (Fin (Kc C).S'.types) :=
  (raw.2.1 ++ raw.2.2).foldl (stepFn C spinors hsp c0) cw

/-- No block of either state changes. -/
def Fixed (raw : RawProductPair S spinors.size) (cw : List (Fin (Kc C).S'.types)) : Prop :=
  ∀ β ∈ raw.2.1 ++ raw.2.2, stepFn C spinors hsp c0 cw β = cw

/-- A fixed word is fixed by every iterate of the pass. -/
theorem iterate_of_fixed (cw : List (Fin (Kc C).S'.types)) (h : Fixed hsp c0 raw cw) :
    ∀ k, (pass C spinors hsp c0 raw)^[k] cw = cw
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply]
    have : pass C spinors hsp c0 raw cw = cw := foldl_of_fixed hsp c0 _ cw h
    rw [this]
    exact iterate_of_fixed cw h k

include valid in
/-- **After as many passes as the sum of the corner dimensions, no block changes.** -/
theorem fixed_iterate : ∀ (k : ℕ) (cw : List (Fin (Kc C).S'.types)), CornerInv C raw.1 cw →
    cmeasure C cw ≤ k → Fixed hsp c0 raw ((pass C spinors hsp c0 raw)^[k] cw) := by
  have hfit : ∀ β ∈ raw.2.1 ++ raw.2.2,
      β.2.map (fun p => raw.1[p]?) = (spinors.sites β.1).map some ∧ β.2.Nodup :=
    fun β h => fit_of_mem valid h
  intro k
  induction k with
  | zero =>
    intro cw hinv hm β hβ
    have hs := measure_stepFn hsp c0 hinv β (hfit β hβ).1 (hfit β hβ).2
    exact hs.2 (by have := hs.1; omega)
  | succ k ih =>
    intro cw hinv hm
    by_cases hfix : Fixed hsp c0 raw cw
    · rw [iterate_of_fixed hsp c0 cw hfix]
      exact hfix
    · rw [Function.iterate_succ_apply]
      have hp := foldl_measure hsp c0 _ hfit cw hinv
      have hlt : cmeasure C (pass C spinors hsp c0 raw cw) < cmeasure C cw := by
        rcases lt_or_eq_of_le hp.1 with h | h
        · exact h
        · exact absurd (hp.2 h).2 hfix
      exact ih _ (foldl_inv hsp c0 _ hfit cw hinv) (by omega)

/-- Updating along `k` copies of the block list is the `k`-th iterate of the pass. -/
theorem foldl_replicate (Lb : List (Block spinors.size)) :
    ∀ (k : ℕ) (cw : List (Fin (Kc C).S'.types)),
      ((List.replicate k Lb).flatten).foldl (stepFn C spinors hsp c0) cw =
        (fun c => Lb.foldl (stepFn C spinors hsp c0) c)^[k] cw
  | 0, _ => rfl
  | k + 1, cw => by
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, Function.iterate_succ_apply]
    exact foldl_replicate Lb k _

/-! ### The number of passes -/

variable (S) in
/-- A bound for the dimension of every site. -/
def spinBound : ℕ := ∑ t, S.spin t

/-- Every spin is at most the spin bound. -/
theorem spin_le_spinBound (t : Fin S.types) : S.spin t ≤ spinBound S :=
  Finset.single_le_sum (f := S.spin) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)

/-- The unit corner has the spin of its site. -/
theorem spin_uCorner (t : Fin S.types) : (Kc C).S'.spin (uCorner C t) = S.spin t := by
  have : CharZero L.K := algebraRat.charZero L.K
  apply Nat.cast_injective (R := L.K)
  rw [uCorner, spin_corner, pr_dUnit]
  simp [ResCorners.projMat, siteUnit]

/-- The measure of the initial corner word is at most `|w| ·` the spin bound. -/
theorem cmeasure_cw0 (w : List (Fin S.types)) : cmeasure C (cw0 C w) ≤ w.length * spinBound S := by
  unfold cmeasure cw0
  rw [List.map_map]
  have : ∀ t ∈ w, ((Kc C).S'.spin ∘ uCorner C) t ≤ spinBound S := fun t _ => by
    simp only [Function.comp, spin_uCorner]
    exact spin_le_spinBound t
  calc (w.map ((Kc C).S'.spin ∘ uCorner C)).sum ≤ (w.map fun _ => spinBound S).sum :=
        List.sum_le_sum (by simpa using this)
    _ = w.length * spinBound S := by simp

variable (C spinors) in
/-- **The corner word after all passes.** -/
def runCW (raw : RawProductPair S spinors.size) : List (Fin (Kc C).S'.types) :=
  ((List.replicate (raw.1.length * spinBound S) (raw.2.1 ++ raw.2.2)).flatten).foldl
    (stepFn C spinors hsp c0) (cw0 C raw.1)

include valid in
/-- **The run**: the final corner word lies over the word, keeps the overlap, and no block changes. -/
theorem run_spec : CornerInv C raw.1 (runCW C spinors hsp c0 raw) ∧
    Ov C spinors c0 raw (runCW C spinors hsp c0 raw) = overlapValue (spinors.map (Kc C).ι) (Kc C).conjE raw ∧
    Fixed hsp c0 raw (runCW C spinors hsp c0 raw) := by
  have hfit : ∀ β ∈ raw.2.1 ++ raw.2.2,
      β.2.map (fun p => raw.1[p]?) = (spinors.sites β.1).map some ∧ β.2.Nodup :=
    fun β h => fit_of_mem valid h
  have hmem : ∀ β ∈ (List.replicate (raw.1.length * spinBound S) (raw.2.1 ++ raw.2.2)).flatten,
      β ∈ raw.2.1 ++ raw.2.2 := by
    intro β h
    obtain ⟨l, hl, hβ⟩ := List.mem_flatten.mp h
    rw [List.eq_of_mem_replicate hl] at hβ
    exact hβ
  refine ⟨foldl_inv hsp c0 _ (fun β h => hfit β (hmem β h)) _ (cw0_inv raw.1), ?_, ?_⟩
  · rw [runCW, foldl_Ov hsp c0 valid _ hmem _ (cw0_inv raw.1), Ov_cw0]
  · rw [runCW, foldl_replicate]
    exact fixed_iterate hsp c0 valid _ _ (cw0_inv raw.1) (cmeasure_cw0 raw.1)

end Run

end Step1

end SymPlGH.Evaluation.Odd.Overlap
