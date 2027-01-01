module

public import SymPlGH.Decision.Branch.Rel
public import SymPlGH.Decision.Branch.AllEven
public import SymPlGH.Decision.Branch.Choice
public import SymPlGH.Decision.Run.SheetGate
public import SymPlGH.Evaluation.Parity.Export

/-!
# Soundness of the check of the reduction

Lemma 45.1. A passing check `relB c c' ν` at a code `c` of an ordinary
sheet in the all-even branch gives:

* numbers `L'` described by `c'` extending those of `c` (`relB_numbers`);
* the identities `RelFacts` at the entries of the sheet and the array
  `g x α = ν B(x,α)/M(x,x)` (`relB_facts`);
* a sorted sheet denoted by `c'`, with the lift `RelFacts.sortedLift`, whose
  FRT gives FRT of the ordinary sheet by `AllEvenSortedReverse`
  (`relB_sound`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators ComplexConjugate

variable {q : ℕ} {P : Presentation q} {c c' : SheetCode} {ν : NumC}

/-- The entries of the ordinary sheet. -/
abbrev ordD (P : Presentation q) : Fin q → Fin q → ℂ :=
  fun x y => P.field.complexEmbedding (P.interaction.table x y)

/-- **The numbers of a passing certificate**: the descriptions of `c'` describe
an extension `L ++ L₂` of the numbers of `c`, at which the entries of `c` keep
their values, and the passing atoms hold. -/
theorem relB_numbers (hd : Denotes c (.ordinary P)) (h : relB c c' ν = true) :
    ∃ L L₂ : List ℝ, List.Forall₂ Describes c.vars L ∧ List.Forall₂ Describes c'.vars (L ++ L₂) ∧
      (∀ x y : Fin q, NumC.Good (envOf (L ++ L₂)) (c.entry x y) ∧
        ordD P x y = NumC.val (envOf (L ++ L₂)) (c.entry x y)) ∧
      (∀ t ∈ relAtoms c c' ν, Atom.Holds (envOf (L ++ L₂)) t) ∧
      c'.ordinary = false ∧ c'.rows = q ∧ NumC.Good (envOf (L ++ L₂)) ν ∧
      ∀ (x : Fin q) (α : ℕ), α < c'.cols → NumC.Good (envOf (L ++ L₂)) (c'.entry x α) := by
  simp only [relB, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ho, hr⟩, hpre⟩, hν⟩, hgood⟩, hdec⟩ := h
  obtain ⟨L', hL', hat⟩ := decideAt_exists hdec
  obtain ⟨t, ht⟩ := List.prefix_iff_eq_take.2 hpre.symm
  have hL'' := hL'
  rw [← ht] at hL''
  obtain ⟨L₁, L₂, rfl, h1, -⟩ := forall₂_append_left hL''
  obtain ⟨-, hrows, hcols, L, hL, hent⟩ := hd
  change c.rows = q at hrows
  change c.cols = q at hcols
  have hLL : L = L₁ := forall₂_describes_unique hL h1
  subst hLL
  have hlen : L.length = c.vars.length := (List.Forall₂.length_eq hL).symm
  have hpad : ∀ a ∈ padAtoms c, Atom.Holds (envOf (L ++ L₂)) a := fun a ha =>
    hat a (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ha))))))
  refine ⟨L, L₂, hL, hL', fun x y => ?_, hat, ho, hr.trans hrows, (goodB_iff hL' ν).1 hν,
    fun x α hα => ?_⟩
  · have e := entry_congr c hlen hpad (x := x) (y := y) (hrows ▸ x.isLt) (hcols ▸ y.isLt)
    obtain ⟨g, v⟩ := hent x y
    exact ⟨e.2.2 g, v.trans e.1.symm⟩
  · rw [List.all_eq_true] at hgood
    have := hgood x (List.mem_range.2 (by rw [hrows]; exact x.isLt))
    rw [List.all_eq_true] at this
    exact (goodB_iff hL' _).1 (this α (List.mem_range.2 hα))

/-- Sums over `Fin n` and `Fin n'` agree when `n = n'`. -/
theorem sum_fin_cast {n n' : ℕ} (h : n = n') (f : ℕ → ℂ) :
    ∑ i : Fin n, f i = ∑ i : Fin n', f i := by
  subst h; rfl

/-- Atoms of the constant family are atoms of the reduction check. -/
theorem mem_rel_const {t : Atom} (ht : t ∈ famConst c c') : t ∈ relAtoms c c' ν :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))))

/-- Atoms of the row family are atoms of the reduction check. -/
theorem mem_rel_rows {t : Atom} (ht : t ∈ famRows c c' ν) : t ∈ relAtoms c c' ν :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ ht))))

/-- Atoms of the column family are atoms of the reduction check. -/
theorem mem_rel_cols {t : Atom} (ht : t ∈ famCols c c' ν) : t ∈ relAtoms c c' ν :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht)))

/-- Atoms of the sum family are atoms of the reduction check. -/
theorem mem_rel_sums {t : Atom} (ht : t ∈ famSums c c' ν) : t ∈ relAtoms c c' ν :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ht))

/-- Atoms of the triangle family are atoms of the reduction check. -/
theorem mem_rel_tri {t : Atom} (ht : t ∈ famTri c c' ν) : t ∈ relAtoms c c' ν :=
  List.mem_append_left _ (List.mem_append_right _ ht)

/-- Atoms of the torsion family are atoms of the reduction check. -/
theorem mem_rel_tors {t : Atom} (ht : t ∈ famTors c c' ν) : t ∈ relAtoms c c' ν :=
  List.mem_append_right _ ht

/-- **The identities of a passing certificate** (Lemma 45.1), at any ordinary lift of
the denoted sheet. -/
theorem relB_facts (hd : Denotes c (.ordinary P)) (h : relB c c' ν = true)
    (Lf : OrdinaryLift (ordD P)) :
    ∃ L L₂ : List ℝ, List.Forall₂ Describes c'.vars (L ++ L₂) ∧ c'.ordinary = false ∧ c'.rows = q ∧
      NumC.Good (envOf (L ++ L₂)) ν ∧
      (∀ (x : Fin q) (α : ℕ), α < c'.cols → NumC.Good (envOf (L ++ L₂)) (c'.entry x α)) ∧
      (∀ (x : Fin q) (α : ℕ), α < c'.cols → NumC.val (envOf (L ++ L₂)) (gN c c' ν x α) =
        NumC.val (envOf (L ++ L₂)) ν * (NumC.val (envOf (L ++ L₂)) (c'.entry x α) * (ordD P x x)⁻¹)) ∧
      RelFacts (ordD P) (fun x x' => Lf.rowClass x = Lf.rowClass x') c'.cols
        (fun x α => NumC.val (envOf (L ++ L₂)) (gN c c' ν x α)) (Spec.tExp c') := by
  obtain ⟨L, L₂, hL, hL', hM, hat, ho, hr, hν, hB⟩ := relB_numbers hd h
  have hd' := hd
  obtain ⟨-, hrows, hcols, L₀, hL₀, hent⟩ := hd'
  change c.rows = q at hrows
  change c.cols = q at hcols
  have hL₀L : L₀ = L := forall₂_describes_unique hL₀ hL
  subst hL₀L
  set y := envOf (L₀ ++ L₂) with hy
  set n := c'.cols
  -- twins on the code
  have tw : ∀ x x' : Fin q, sameB c.vars c.entry c.rows x x' = true ↔
      Lf.rowClass x = Lf.rowClass x' := by
    intro x x'
    rw [hrows]
    exact sameB_iff (m := q) (k := q) Lf.toPeriodicLift hL₀ (fun x j => hent x j) x x'
  have hD0 : ∀ x : Fin q, ordD P x x ≠ 0 := fun x => Lf.entry_ne_zero x x
  have gM : ∀ x x' : Fin q, NumC.Good y (c.entry x x') := fun x x' => (hM x x').1
  have vM : ∀ x x' : Fin q, NumC.val y (c.entry x x') = ordD P x x' := fun x x' => (hM x x').2.symm
  have gInv : ∀ x : Fin q, NumC.Good y (NumC.inv (c.entry x x)) := fun x =>
    NumC.good_inv y (by rw [vM]; exact hD0 x)
  have gG : ∀ (x : Fin q) (α : ℕ), α < n → NumC.Good y (gN c c' ν x α) := fun x α hα =>
    NumC.good_mul y hν (NumC.good_mul y (hB x α hα) (gInv x))
  have vG : ∀ (x : Fin q) (α : ℕ), NumC.val y (gN c c' ν x α) =
      NumC.val y ν * (NumC.val y (c'.entry x α) * (ordD P x x)⁻¹) := fun x α => by
    simp only [gN, NumC.val_mul, NumC.val_inv, vM]
  have use : ∀ {a b : NumC}, (∀ t ∈ eqAtoms a b, t ∈ relAtoms c c' ν) → NumC.Good y a →
      NumC.Good y b → NumC.val y a = NumC.val y b := fun hsub ga gb =>
    (holds_eqAtoms y ga gb).1 fun t ht => hat t (hsub t ht)
  have xlt : ∀ x : Fin q, (x : ℕ) < c.rows := fun x => hrows ▸ x.isLt
  refine ⟨L₀, L₂, hL', ho, hr, hν, hB, fun x α _ => vG x α, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, torsionExp_pos _, ?_⟩
  · -- twin rows
    intro x x' hcl α
    have hs := (tw x x').2 hcl
    have e := use (a := NumC.mul (c'.entry x α) (c.entry x' x'))
      (b := NumC.mul (c'.entry x' α) (c.entry x x))
      (fun t ht => mem_rel_const (List.mem_flatMap.2 ⟨x, List.mem_range.2 (xlt x),
        List.mem_flatMap.2 ⟨x', List.mem_range.2 (xlt x'), by
          rw [hs, Bool.cond_true]; exact List.mem_flatMap.2 ⟨α, List.mem_range.2 α.isLt, ht⟩⟩⟩))
      (NumC.good_mul y (hB x α α.isLt) (gM x' x')) (NumC.good_mul y (hB x' α α.isLt) (gM x x))
    simp only [NumC.val_mul, vM] at e
    show NumC.val y (gN c c' ν x α) = NumC.val y (gN c c' ν x' α)
    rw [vG, vG]
    have h1 := hD0 x; have h2 := hD0 x'
    field_simp
    linear_combination (NumC.val y ν) * e
  · -- rows
    intro x x'
    have gs : ∀ i < n, NumC.Good y (NumC.mul (gN c c' ν x i) (NumC.conj (gN c c' ν x' i))) :=
      fun i hi => NumC.good_mul y (gG x i hi) (NumC.good_conj y (gG x' i hi))
    have e := use (a := sumR n fun α => NumC.mul (gN c c' ν x α) (NumC.conj (gN c c' ν x' α)))
      (b := indN (sameB c.vars c.entry c.rows x x'))
      (fun t ht => mem_rel_rows (List.mem_flatMap.2 ⟨x, List.mem_range.2 (xlt x),
        List.mem_flatMap.2 ⟨x', List.mem_range.2 (xlt x'), ht⟩⟩))
      (sumR_spec y n _ gs).1 (NumC.good_ofInt y _)
    rw [(sumR_spec y n _ gs).2] at e
    simp only [NumC.val_mul, NumC.val_conj, indN] at e
    rw [e]
    by_cases hc : Lf.rowClass x = Lf.rowClass x'
    · rw [(tw x x').2 hc]; simp [hc]
    · have : sameB c.vars c.entry c.rows x x' = false := by
        cases h' : sameB c.vars c.entry c.rows x x'
        · rfl
        · exact absurd ((tw x x').1 h') hc
      rw [this]; simp [hc]
  · -- columns
    intro α β
    have gs : ∀ i < c.rows, NumC.Good y (NumC.mul (NumC.conj (gN c c' ν i α)) (gN c c' ν i β)) :=
      fun i hi => NumC.good_mul y (NumC.good_conj y (gG ⟨i, hrows ▸ hi⟩ α α.isLt)) (gG ⟨i, hrows ▸ hi⟩ β β.isLt)
    have e := use (a := NumC.mul (NumC.ofInt n)
        (sumR c.rows fun x => NumC.mul (NumC.conj (gN c c' ν x α)) (gN c c' ν x β)))
      (b := NumC.ofInt (bif (α : ℕ) == (β : ℕ) then (c.rows : ℤ) else 0))
      (fun t ht => mem_rel_cols (List.mem_flatMap.2 ⟨α, List.mem_range.2 α.isLt,
        List.mem_flatMap.2 ⟨β, List.mem_range.2 β.isLt, ht⟩⟩))
      (NumC.good_mul y (NumC.good_ofInt y _) (sumR_spec y _ _ gs).1) (NumC.good_ofInt y _)
    rw [NumC.val_mul, (sumR_spec y _ _ gs).2, NumC.val_ofInt, NumC.val_ofInt] at e
    simp only [NumC.val_mul, NumC.val_conj] at e
    rw [sum_fin_cast hrows (fun i => starRingEnd ℂ (NumC.val y (gN c c' ν i α)) *
      NumC.val y (gN c c' ν i β))] at e
    push_cast at e
    show (n : ℂ) * ∑ x : Fin q, _ = _
    rw [e, hrows]
    by_cases hab : α = β
    · subst hab; simp
    · have : ((α : ℕ) == (β : ℕ)) = false := by simpa [Fin.val_inj] using hab
      simp [this, hab]
  · -- sums
    intro α
    have gs : ∀ i < c.rows, NumC.Good y (gN c c' ν i α) :=
      fun i hi => gG ⟨i, hrows ▸ hi⟩ α α.isLt
    have e := use (a := NumC.mul (NumC.ofInt n) (sumR c.rows fun x => gN c c' ν x α))
      (b := NumC.ofInt c.rows)
      (fun t ht => mem_rel_sums (List.mem_flatMap.2 ⟨α, List.mem_range.2 α.isLt, ht⟩))
      (NumC.good_mul y (NumC.good_ofInt y _) (sumR_spec y _ _ gs).1) (NumC.good_ofInt y _)
    rw [NumC.val_mul, (sumR_spec y _ _ gs).2, NumC.val_ofInt, NumC.val_ofInt] at e
    rw [sum_fin_cast hrows (fun i => NumC.val y (gN c c' ν i α))] at e
    rw [hrows] at e
    exact_mod_cast e
  · -- triangle
    intro x x₁ x₂
    have gs : ∀ i < n, NumC.Good y (NumC.mul (NumC.mul (NumC.conj (gN c c' ν x i)) (gN c c' ν x₁ i))
        (gN c c' ν x₂ i)) := fun i hi =>
      NumC.good_mul y (NumC.good_mul y (NumC.good_conj y (gG x i hi)) (gG x₁ i hi)) (gG x₂ i hi)
    have e := use (a := NumC.mul (NumC.mul (c.entry x x₁) (c.entry x x₂)) (NumC.conj (c.entry x₁ x₂)))
      (b := NumC.mul (NumC.mul (NumC.ofInt n)
          (NumC.mul (NumC.mul (c.entry x x) (NumC.conj (c.entry x x))) (c.entry x x)))
        (sumR n fun α => NumC.mul (NumC.mul (NumC.conj (gN c c' ν x α)) (gN c c' ν x₁ α))
          (gN c c' ν x₂ α)))
      (fun t ht => mem_rel_tri (List.mem_flatMap.2 ⟨x, List.mem_range.2 (xlt x),
        List.mem_flatMap.2 ⟨x₁, List.mem_range.2 (xlt x₁),
          List.mem_flatMap.2 ⟨x₂, List.mem_range.2 (xlt x₂), ht⟩⟩⟩))
      (NumC.good_mul y (NumC.good_mul y (gM x x₁) (gM x x₂)) (NumC.good_conj y (gM x₁ x₂)))
      (NumC.good_mul y (NumC.good_mul y (NumC.good_ofInt y _) (NumC.good_mul y
        (NumC.good_mul y (gM x x) (NumC.good_conj y (gM x x))) (gM x x))) (sumR_spec y _ _ gs).1)
    simp only [NumC.val_mul, NumC.val_conj, NumC.val_ofInt, vM, (sumR_spec y _ _ gs).2] at e
    simpa using e
  · -- order test
    intro x α x₀ α₀
    have key : ∀ (x : Fin q) (α : Fin n), NumC.val y (gN c c' ν x α) ^ Spec.tExp c' =
        NumC.val y (gN c c' ν 0 0) ^ Spec.tExp c' := by
      intro x α
      have hq : 0 < q := hrows ▸ (lt_of_le_of_lt (Nat.zero_le _) (xlt x))
      have g0 : NumC.Good y (gN c c' ν 0 0) := gG ⟨0, hq⟩ 0 (lt_of_le_of_lt (Nat.zero_le _) α.isLt)
      have e := use (a := NumC.npow (gN c c' ν x α) (Spec.tExp c'))
        (b := NumC.npow (gN c c' ν 0 0) (Spec.tExp c'))
        (fun t ht => mem_rel_tors (List.mem_flatMap.2 ⟨x, List.mem_range.2 (xlt x),
          List.mem_flatMap.2 ⟨α, List.mem_range.2 α.isLt, ht⟩⟩))
        (NumC.good_npow y (gG x α α.isLt) _) (NumC.good_npow y g0 _)
      simpa only [NumC.val_npow] using e
    exact (key x α).trans (key x₀ α₀).symm

/-- Reduction facts transfer along an equality of the number of columns. -/
theorem relFacts_cast {D : Fin q → Fin q → ℂ} {cls : Fin q → Fin q → Prop} {n n' N : ℕ} (h : n = n')
    (f : Fin q → ℕ → ℂ) (R : RelFacts D cls n (fun x α => f x α) N) :
    RelFacts D cls n' (fun x α => f x α) N := by
  subst h; exact R

/-- **Soundness of the check of the reduction** (Lemma 45.1): at a code of an ordinary
sheet whose normalized lift has order at least two and vanishing odd moments, a
passing check gives a sorted sheet denoted by `c'` whose FRT implies FRT of the
ordinary sheet, given the reverse implication `AllEvenSortedReverse`. -/
theorem relB_sound (rev : AllEvenSortedReverse) (hd : Denotes c (.ordinary P))
    (sheet : (EdgeProblem.ordinary P).IsSheet) (h2 : 2 ≤ (sheetLift P sheet).order)
    (hodd : OddMomentsVanish (sheetLift P sheet)) (h : relB c c' ν = true) :
    c'.ordinary = false ∧ ∃ S' : EdgeProblem, Denotes c' S' ∧ S'.IsSheet ∧
      (S'.FRT → (EdgeProblem.ordinary P).FRT) := by
  set Lf := sheetLift P sheet
  have hdiag : ∀ a, Lf.core a a = 1 := sheetLift_diag P sheet
  obtain ⟨L, L₂, hL', ho, hr, hν, hB, vG, R⟩ := relB_facts hd h Lf
  set y := envOf (L ++ L₂)
  have hn : c'.cols = Lf.order := n_eq_order R
  have R' := relFacts_cast hn (fun x α => NumC.val y (gN c c' ν x α)) R
  set νv := NumC.val y ν
  have hD0 : ∀ x : Fin q, ordD P x x ≠ 0 := fun x => Lf.entry_ne_zero x x
  have hlt : ∀ α : Fin Lf.order, (α : ℕ) < c'.cols := fun α => by rw [hn]; exact α.isLt
  have hνv : νv ≠ 0 := by
    intro h0
    have hq : 0 < q := Lf.toPeriodicLift.rows_pos
    have hz : ∀ α : Fin Lf.order, NumC.val y (gN c c' ν (⟨0, hq⟩ : Fin q) α) = 0 := fun α => by
      rw [vG _ _ (hlt α), h0, zero_mul]
    have := R'.rows ⟨0, hq⟩ ⟨0, hq⟩
    simp [hz] at this
  set g : Fin q → Fin Lf.order → ℂ := fun x α => NumC.val y (gN c c' ν x α)
  set Bv : Fin q → Fin Lf.order → ℂ := fun x α => NumC.val y (c'.entry x α)
  have hBv : ∀ x α, Bv x α = ordD P x x * g x α / νv := by
    intro x α
    simp only [Bv, g]
    rw [vG x α (hlt α)]
    field_simp [hD0 x, hνv]
  obtain ⟨F', -, w, -, hw⟩ := ExactFieldPresentation.exists_extension_of_isAlgebraic
    (SymPlGH.GHStatement.conjugateClosedExactField ∅) (A := Fin q × Fin Lf.order)
    (fun p => Bv p.1 p.2) (fun p => Run.Sheet.isAlgebraic_val hL' _)
  let B' : Fin q → Fin Lf.order → F'.K := fun x α => w (x, α)
  have hemb : (fun x α => F'.complexEmbedding (B' x α)) = fun x α => ordD P x x * g x α / νv := by
    funext x α; rw [← hBv]; exact hw (x, α)
  have sl : PeriodicLift fun x α => F'.complexEmbedding (B' x α) :=
    (congrArg (@PeriodicLift q Lf.order) hemb).mpr (sortedLift R' hdiag νv hνv)
  refine ⟨ho, .sorted F' B', ⟨ho, hr, hn, L ++ L₂, hL', fun x α =>
    ⟨hB x α (hlt α), hw (x, α)⟩⟩, ⟨sl⟩, fun frt => ?_⟩
  refine rev P Lf hdiag h2 hodd (classM Lf g) (Lf.scale / νv) F' B'
    (div_ne_zero Lf.scale_ne_zero hνv) (classM_unitary R') (classM_colsum R')
    (classM_triangle R' hdiag) (fun x α => ?_) ⟨sl⟩ frt
  rw [show F'.complexEmbedding (B' x α) = ordD P x x * g x α / νv from congrFun (congrFun hemb x) α]
  exact sorted_eq R' hdiag νv x α

end SymPlGH.Decision.Branch
