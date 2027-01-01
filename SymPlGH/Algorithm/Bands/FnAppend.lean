module

public import SymPlGH.Algorithm.Bands.FnReduce

/-!
# The run steps append only composite nodes

See Lemma 14.34. A power or a whole block of a
function program has one address. A run step on addresses extends the function program by composite nodes alone, each
reading addresses below the extended program (`CompAppend`, `rstepF_compAppend`): the products and powers of addresses
(`fpMulLs_compAppend`, `fpPow_compAppend`), the addresses of the bands under a power and once more under the winner
(`recAddrsL_compAppend`, `newAddrsL_compAppend` and their mirrors), one step and the four runs of a winner. So the nodes
of the program after the reduction are the base nodes of the system and composite nodes of bounded addresses, which
bounds their encodings.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Algorithm.Bands

variable {B : Type}

/-- **A program extended by composite nodes alone**, each reading addresses below the extended program. -/
def CompAppend (fp fp' : List (FnNode B)) : Prop :=
  ∃ e, fp' = fp ++ e ∧ ∀ x ∈ e, ∃ a c, x = .comp a c ∧ a < fp'.length ∧ c < fp'.length

/-- Every function program extends itself by composite nodes. -/
theorem CompAppend.refl (fp : List (FnNode B)) : CompAppend fp fp := ⟨[], by simp, by simp⟩

/-- A composite-node extension of a function program is the program with nodes appended. -/
theorem CompAppend.ext {fp fp' : List (FnNode B)} (h : CompAppend fp fp') : ∃ e, fp' = fp ++ e := by
  obtain ⟨e, he, -⟩ := h
  exact ⟨e, he⟩

/-- A composite-node extension of a function program is at least as long. -/
theorem CompAppend.le {fp fp' : List (FnNode B)} (h : CompAppend fp fp') : fp.length ≤ fp'.length :=
  le_length_of_ext h.ext

/-- Composite-node extension of function programs is transitive. -/
theorem CompAppend.trans {fp fp' fp'' : List (FnNode B)} (h : CompAppend fp fp') (h' : CompAppend fp' fp'') :
    CompAppend fp fp'' := by
  obtain ⟨e, rfl, he⟩ := h
  obtain ⟨e', rfl, he'⟩ := h'
  refine ⟨e ++ e', by simp, fun x hx => ?_⟩
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, c, rfl, ha, hc⟩ := he x hx
    simp only [List.length_append] at ha hc ⊢
    exact ⟨a, c, rfl, by omega, by omega⟩
  · exact he' x hx

/-- Appending one composition node to a function program is a compatible extension. -/
theorem compAppend_snoc (fp : List (FnNode B)) {a c : ℕ} (ha : a ≤ fp.length) (hc : c ≤ fp.length) :
    CompAppend fp (fp ++ [.comp a c]) :=
  ⟨[.comp a c], rfl, fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    simp only [List.length_append, List.length_singleton]
    exact ⟨a, c, rfl, by omega, by omega⟩⟩

/-- The left multiplication step extends the function program compatibly. -/
theorem fpMulL_compAppend {fp : List (FnNode B)} {p : Option ℕ} {y : ℕ} (hp : OptLt p fp.length)
    (hy : y < fp.length) : CompAppend fp (fpMulL fp p y).1 := by
  cases p with
  | none => exact CompAppend.refl fp
  | some p => exact compAppend_snoc fp (hp p rfl).le hy.le

/-- The right multiplication step extends the function program compatibly. -/
theorem fpMulR_compAppend {fp : List (FnNode B)} {y : ℕ} {p : Option ℕ} (hy : y < fp.length)
    (hp : OptLt p fp.length) : CompAppend fp (fpMulR fp y p).1 := by
  cases p with
  | none => exact CompAppend.refl fp
  | some p => exact compAppend_snoc fp hy.le (hp p rfl).le

/-- A sequence of left multiplication steps extends the function program compatibly. -/
theorem fpMulLs_compAppend : ∀ (fp : List (FnNode B)) (xs : List (Option ℕ × ℕ)),
    (∀ x ∈ xs, OptLt x.1 fp.length ∧ x.2 < fp.length) → CompAppend fp (fpMulLs fp xs).1
  | fp, [], _ => CompAppend.refl fp
  | fp, x :: xs, hx => by
      have h1 := fpMulL_compAppend (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2
      have hle := h1.le
      exact h1.trans (fpMulLs_compAppend _ xs fun y hy =>
        ⟨(hx y (List.mem_cons_of_mem _ hy)).1.mono hle, Nat.lt_of_lt_of_le (hx y (List.mem_cons_of_mem _ hy)).2 hle⟩)

/-- A sequence of right multiplication steps extends the function program compatibly. -/
theorem fpMulRs_compAppend : ∀ (fp : List (FnNode B)) (xs : List (ℕ × Option ℕ)),
    (∀ x ∈ xs, x.1 < fp.length ∧ OptLt x.2 fp.length) → CompAppend fp (fpMulRs fp xs).1
  | fp, [], _ => CompAppend.refl fp
  | fp, x :: xs, hx => by
      have h1 := fpMulR_compAppend (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2
      have hle := h1.le
      exact h1.trans (fpMulRs_compAppend _ xs fun y hy =>
        ⟨Nat.lt_of_lt_of_le (hx y (List.mem_cons_of_mem _ hy)).1 hle, (hx y (List.mem_cons_of_mem _ hy)).2.mono hle⟩)

/-- One bit step of the power construction extends the function program compatibly. -/
theorem fpPowBit_compAppend {x : ℕ} {q : List (FnNode B) × Option ℕ} (hx : x < q.1.length)
    (hq : OptLt q.2 q.1.length) (bit : Bool) : CompAppend q.1 (fpPowBit x q bit).1 := by
  obtain ⟨fp, o⟩ := q
  simp only at hx hq
  cases o with
  | none =>
      cases bit
      · exact CompAppend.refl fp
      · exact CompAppend.refl fp
  | some p =>
      have hp : p < fp.length := hq p rfl
      have h1 := compAppend_snoc fp (a := p) (c := p) hp.le hp.le
      cases bit
      · exact h1
      · refine h1.trans ?_
        exact compAppend_snoc _ (by simp only [List.length_append, List.length_singleton]; omega)
          (by simp only [List.length_append, List.length_singleton]; omega)

/-- The bit steps of the power construction together extend the function program compatibly. -/
theorem foldl_fpPowBit_compAppend {x : ℕ} : ∀ (bs : List Bool) (q : List (FnNode B) × Option ℕ), x < q.1.length →
    OptLt q.2 q.1.length → CompAppend q.1 (bs.foldl (fpPowBit x) q).1
  | [], q, _, _ => CompAppend.refl q.1
  | b :: bs, q, hx, hq => by
      rw [List.foldl_cons]
      have h1 := fpPowBit_compAppend hx hq b
      exact h1.trans (foldl_fpPowBit_compAppend bs _ (Nat.lt_of_lt_of_le hx h1.le) (fpPowBit_lt hx hq b))

/-- The power construction extends the function program compatibly. -/
theorem fpPow_compAppend {fp : List (FnNode B)} {x : ℕ} (hx : x < fp.length) (k : ℕ) :
    CompAppend fp (fpPow fp x k).1 :=
  foldl_fpPowBit_compAppend _ (fp, none) hx fun _ h => absurd h (by simp)

/-- Recording the left addresses extends the function program compatibly. -/
theorem recAddrsL_compAppend {S : System ℕ} {fp : List (FnNode B)} (hfn : FnAll S fp) {x : ℕ} (hx : x < fp.length)
    (k : ℕ) (C : List ℕ) : CompAppend fp (recAddrsL S fp x k C).1 := by
  have h1 := fpPow_compAppend hx k
  refine h1.trans (fpMulLs_compAppend _ _ fun y hy => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine ⟨?_, Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (List.mem_range.mp hi)) h1.le⟩
  split_ifs
  · exact fpPow_lt hx k
  · exact fun _ h => absurd h (by simp)

/-- Recording the right addresses extends the function program compatibly. -/
theorem recAddrsR_compAppend {S : System ℕ} {fp : List (FnNode B)} (hfn : FnAll S fp) {x : ℕ} (hx : x < fp.length)
    (k : ℕ) (C : List ℕ) : CompAppend fp (recAddrsR S fp x k C).1 := by
  have h1 := fpPow_compAppend hx k
  refine h1.trans (fpMulRs_compAppend _ _ fun y hy => ?_)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine ⟨Nat.lt_of_lt_of_le (fnAt_lt_of_fnAll hfn (List.mem_range.mp hi)) h1.le, ?_⟩
  split_ifs
  · exact fpPow_lt hx k
  · exact fun _ h => absurd h (by simp)

/-- Creating the new left addresses extends the function program compatibly. -/
theorem newAddrsL_compAppend {S : System ℕ} {x : ℕ} {U : List ℕ} {q : List (FnNode B) × List ℕ} (hq : AddrsLt S q)
    (hx : x < q.1.length) : CompAppend q.1 (newAddrsL S x U q).1 := by
  refine fpMulLs_compAppend _ _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine ⟨?_, hq i (List.mem_range.mp hi)⟩
  split_ifs
  · exact fun p hp => by cases hp; exact hx
  · exact fun _ h => absurd h (by simp)

/-- Creating the new right addresses extends the function program compatibly. -/
theorem newAddrsR_compAppend {S : System ℕ} {x : ℕ} {U : List ℕ} {q : List (FnNode B) × List ℕ} (hq : AddrsLt S q)
    (hx : x < q.1.length) : CompAppend q.1 (newAddrsR S x U q).1 := by
  refine fpMulRs_compAppend _ _ fun y hy => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine ⟨hq i (List.mem_range.mp hi), ?_⟩
  split_ifs
  · exact fun p hp => by cases hp; exact hx
  · exact fun _ h => absurd h (by simp)

/-- A step of the band algorithm extends the function program compatibly. -/
theorem step_compAppend {S S' : System ℕ} {fp fp' : List (FnNode B)} {r : Record} (hS : S.WF) (hfn : FnAll S fp)
    (h : step S fp = some (S', fp', r)) : CompAppend fp fp' := by
  unfold step at h
  split at h
  · rename_i a b ha hb
    have haS : a ∈ S.src := List.mem_of_getLast? ha
    have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
    have hfa := fnAt_lt' hS hfn haS
    have hfb := fnAt_lt' hS hfn hbS
    split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq] at h <;> obtain ⟨-, rfl, -⟩ := h
    · exact CompAppend.refl fp
    all_goals exact compAppend_snoc fp hfa.le hfb.le
  · exact absurd h (by simp)

/-- A positive source run extends the function program compatibly. -/
theorem srcRunPosF_compAppend {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) : CompAppend fp (srcRunPosF S fp a).2.1 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hfa : S.fnAt a < fp.length := fnAt_lt' hS hfn haS
  have h1 := recAddrsL_compAppend hfn hfa (batchK (sufLenC S S.img a) (S.lenOf a)) (afterOf S.img a)
  have hRlt := (recAddrsL_spec (fun (_ : B) (v : Unit) => v) hfn hfa (batchK (sufLenC S S.img a) (S.lenOf a))
    (afterOf S.img a)).1
  exact h1.trans (newAddrsL_compAppend (U := (posSplitC S S.img a).2) hRlt (Nat.lt_of_lt_of_le hfa h1.le))

/-- A negative source run extends the function program compatibly. -/
theorem srcRunNegF_compAppend {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {a : ℕ}
    (ha : S.src.getLast? = some a) : CompAppend fp (srcRunNegF S fp a).2.1 := by
  have haS : a ∈ S.src := List.mem_of_getLast? ha
  have hfa : S.fnAt a < fp.length := fnAt_lt' hS hfn haS
  exact newAddrsL_compAppend (q := bandAddrs S fp) (U := (negSplitC S S.img a).2) (bandAddrs_lt hfn) hfa

/-- A positive image run extends the function program compatibly. -/
theorem imgRunPosF_compAppend {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) : CompAppend fp (imgRunPosF S fp b).2.1 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hfb : S.fnAt b < fp.length := fnAt_lt' hS hfn hbS
  have h1 := recAddrsR_compAppend hfn hfb (batchK (sufLenC S S.src b) (S.lenOf b)) (afterOf S.src b)
  have hRlt := (recAddrsR_spec (fun (_ : B) (v : Unit) => v) hfn hfb (batchK (sufLenC S S.src b) (S.lenOf b))
    (afterOf S.src b)).1
  exact h1.trans (newAddrsR_compAppend (U := (posSplitC S S.src b).2) hRlt (Nat.lt_of_lt_of_le hfb h1.le))

/-- A negative image run extends the function program compatibly. -/
theorem imgRunNegF_compAppend {S : System ℕ} {fp : List (FnNode B)} (hS : S.WF) (hfn : FnAll S fp) {b : ℕ}
    (hb : S.img.getLast? = some b) : CompAppend fp (imgRunNegF S fp b).2.1 := by
  have hbS : b ∈ S.src := hS.mem_img.mp (List.mem_of_getLast? hb)
  have hfb : S.fnAt b < fp.length := fnAt_lt' hS hfn hbS
  exact newAddrsR_compAppend (q := bandAddrs S fp) (U := (negSplitC S S.src b).2) (bandAddrs_lt hfn) hfb

/-- **A run step on addresses extends the program by composite nodes alone.** -/
theorem rstepF_compAppend {S S' : System ℕ} {fp fp' : List (FnNode B)} {R : List (CRecord ℕ)} (hS : S.WF)
    (hfn : FnAll S fp) (h : rstepF S fp = some (S', fp', R)) : CompAppend fp fp' := by
  have hsingle : ∀ x : System ℕ × List (FnNode B) × Record, step S fp = some x →
      (x.1, x.2.1, [recF x.2.2]) = (S', fp', R) → CompAppend fp fp' := by
    intro x hx he
    simp only [Prod.mk.injEq] at he
    obtain ⟨-, rfl, -⟩ := he
    exact step_compAppend hS hfn hx
  unfold rstepF at h
  split at h
  · rename_i a b ha hb
    by_cases h1 : a ≠ b ∧ S.lenOf b < S.lenOf a
    · rw [ite_eq_left h1, Option.some.injEq] at h
      by_cases hra : S.revOf a = true
      · rw [ite_eq_left hra] at h
        have := srcRunNegF_compAppend hS hfn ha
        rw [h] at this
        exact this
      · rw [ite_eq_right hra] at h
        have := srcRunPosF_compAppend hS hfn ha
        rw [h] at this
        exact this
    · rw [ite_eq_right h1] at h
      by_cases h2 : a ≠ b ∧ S.lenOf a < S.lenOf b
      · rw [ite_eq_left h2, Option.some.injEq] at h
        by_cases hrb : S.revOf b = true
        · rw [ite_eq_left hrb] at h
          have := imgRunNegF_compAppend hS hfn hb
          rw [h] at this
          exact this
        · rw [ite_eq_right hrb] at h
          have := imgRunPosF_compAppend hS hfn hb
          rw [h] at this
          exact this
      · rw [ite_eq_right h2] at h
        obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
        exact hsingle x hx he
  · obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp h
    exact hsingle x hx he

end SymPlGH.Algorithm.Bands
