module

public import SymPlGH.Hardness.Sorted.ThreadAtomDrawing

/-!
# Thread: the threaded atoms take values in the exact field

Theorem 28.6: the palette of the finite planar CSP has values in
the exact field `F`. The compressed threaded tensor is a finite sum of
products of entries of `K` and of `conj K`, row weights, fields, block ties
and indicators; so it lies in every subfield of `ℂ` containing the entries
of `K`, their conjugates, the row weights and the fields of the trunks of
`G` (`compT_mem`). With the subfield the range of the complex embedding of
`F`, the atoms are `FValued` (`threadedAtomCross_fValued`,
`threadedAtomPar_fValued`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Hardness.Sorted.Pump

open SymPlGH.Hardness.Sorted.Channel SymPlGH.Hardness.Sorted.Thread
open scoped ComplexConjugate

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]
  {O : OldRows ι} {h : ℕ} {H : History κ R h O.base}

/-- **The compressed threaded tensor lies in the subfield of its data.** -/
theorem compT_mem (S : Subfield ℂ) (hK : ∀ i j, K i j ∈ S) (hKc : ∀ i j, conj (K i j) ∈ S)
    (hw : ∀ r c, O.weight r c ∈ S) (hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es)
    (hfld : ∀ col fld es, Part.trunk col fld es ∈ H.N 0 → ∀ c, fld c ∈ S) (l : Fin k)
    (x y : Fin e → Bool) (xt xb : Lab k e) :
    compT H (outerW R O x y) (outerLo R O l x y) (outerCl R O x y) xt xb ∈ S := by
  have hite : ∀ (P : Prop) [Decidable P], (if P then (1 : ℂ) else 0) ∈ S := by
    intro P _; split_ifs; exacts [S.one_mem, S.zero_mem]
  have hfldh : ∀ p ∈ H.N h, ∀ c, p.fldOf c ∈ S := by
    intro p hp c
    rcases H.part_charge hN0 p hp with ⟨col, fz, e₁, e₂, e₃, e₄, rfl, -⟩ | ⟨col, fld, es, rfl, es₀, hmem, -⟩
    · exact S.one_mem
    · exact hfld col fld es₀ hmem c
  refine S.sum_mem fun ω _ => S.mul_mem (S.prod_mem fun r _ => hw _ _) ?_
  refine S.sum_mem fun yv _ => S.sum_mem fun uv _ => S.mul_mem (S.mul_mem (hite _) ?_) ?_
  · exact S.prod_mem fun m _ => by unfold tie; exact hite _
  · unfold netK
    refine S.list_prod_mem fun z hz => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hz
    rw [partK_eq_edges]
    refine S.sum_mem fun c _ => S.mul_mem (hfldh p hp c) (S.list_prod_mem fun w hw' => ?_)
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw'
    unfold kev sgn
    split_ifs
    exacts [hK _ _, hKc _ _]

end SymPlGH.Hardness.Sorted.Pump
