module

public import SymPlGH.Decision.Negative.Formula
public import SymPlGH.Decision.Negative.Witness
public import SymPlGH.Decision.Negative.Completeness
public import SymPlGH.Decision.Run.SheetCode
public import SymPlGH.Assembly.FiniteType
public import SymPlGH.FiniteType.SortedCriterion

/-!
# The witness test at a sheet code

See Lemma 39.6. At a sheet code a candidate is tested by three exact tests of the real
solver: the two table entries at the listed colours are nonzero and their `N`-th powers differ,
`N = torsionExp (degBound c.vars)` (`witnessB`). The table entries are written in the
described variables (`tableN`): in ordinary mode over the `q` colours with the entries of the
code, in sorted mode over the `l + r` colours of both shores (rows first) with the sort check at
the inner vertices and the entries of the code read in either orientation between the shores.

* `witness_sound`: a valid candidate passing the test at a code denoting `S` shows `¬ S.FRT`.
* `witness_complete`: at a code denoting a sheet without FRT some valid candidate passes.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Negative

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic
open SymPlGH.Assembly SymPlGH.FiniteType SymPlGH PlanarHom
open scoped Classical

/-- The edge entries in sorted mode on the colours of both shores, rows first. -/
def sortedEn (c : SheetCode) (a b : ℕ) : NumC :=
  if a < c.rows ∧ c.rows ≤ b then c.entry a (b - c.rows)
  else if c.rows ≤ a ∧ b < c.rows then c.entry b (a - c.rows) else NumC.ofInt 0

/-- The sort check: a colour is a row colour exactly at an inner vertex of sort `false`. -/
def sortedOk (l : ℕ) (sorts : List Bool) (j a : ℕ) : Bool :=
  decide (a < l) == !(sorts.getD j false)

/-- **The table entry of a candidate at a code.** -/
def tableN (c : SheetCode) (cand : Cand) (x y : ℕ) : NumC :=
  if c.ordinary then candN cand c.rows (fun _ _ => true) c.entry x y
  else candN cand (c.rows + c.cols) (sortedOk c.rows cand.sorts) (sortedEn c) x y

/-- The real solver on a conjunction of atoms in the described variables of a code. -/
def decF (c : SheetCode) (as : List Atom) : Bool :=
  decideTokens (describeTokens c.vars (conjCode as))

/-- **The witness test**: both entries nonzero, different `N`-th powers. -/
def witnessB (c : SheetCode) (cand : Cand) : Bool :=
  !decF c (zeroAtoms (tableN c cand cand.cols.1.1 cand.cols.1.2).1) &&
    !decF c (zeroAtoms (tableN c cand cand.cols.2.1 cand.cols.2.2).1) &&
      !decF c (eqAtoms (NumC.npow (tableN c cand cand.cols.1.1 cand.cols.1.2)
        (torsionExp (degBound c.vars)))
        (NumC.npow (tableN c cand cand.cols.2.1 cand.cols.2.2) (torsionExp (degBound c.vars))))

/-- The listed colours are row colours. -/
def colsOk (c : SheetCode) (cand : Cand) : Bool :=
  decide (cand.cols.1.1 < c.rows ∧ cand.cols.1.2 < c.rows ∧ cand.cols.2.1 < c.rows ∧
    cand.cols.2.2 < c.rows)

theorem decF_iff {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
    (as : List Atom) : decF c as = true ↔ ∀ t ∈ as, Atom.Holds (envOf L) t := by
  rw [decF, ← code_conjF, decide_described hL, holds_conjF]

theorem witnessB_iff {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
    (cand : Cand)
    (ga : NumC.Good (envOf L) (tableN c cand cand.cols.1.1 cand.cols.1.2))
    (gb : NumC.Good (envOf L) (tableN c cand cand.cols.2.1 cand.cols.2.2)) :
    witnessB c cand = true ↔
      NumC.val (envOf L) (tableN c cand cand.cols.1.1 cand.cols.1.2) ≠ 0 ∧
      NumC.val (envOf L) (tableN c cand cand.cols.2.1 cand.cols.2.2) ≠ 0 ∧
      NumC.val (envOf L) (tableN c cand cand.cols.1.1 cand.cols.1.2) ^ torsionExp (degBound c.vars) ≠
        NumC.val (envOf L) (tableN c cand cand.cols.2.1 cand.cols.2.2) ^ torsionExp (degBound c.vars) := by
  simp only [witnessB, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, decF_iff hL,
    holds_zeroAtoms_val _ ga, holds_zeroAtoms_val _ gb,
    holds_eqAtoms _ (NumC.good_npow _ ga _) (NumC.good_npow _ gb _), NumC.val_npow, and_assoc]

/-! ### The two modes -/

theorem ordinary_tableN {q : ℕ} (P : SymPlGH.GHStatement.Presentation q) {c : SheetCode}
    (hc : c.ordinary = true) (hrows : c.rows = q) (y : ℕ → ℝ)
    (hentry : ∀ x x' : Fin q, NumC.Good y (c.entry x x') ∧
      P.field.complexEmbedding (P.interaction.table x x') = NumC.val y (c.entry x x'))
    (cand : Cand) (hE : cand.EdgesIn) {x x' : ℕ} (hx : x < q) (hx' : x' < q) :
    NumC.Good y (tableN c cand x x') ∧ NumC.val y (tableN c cand x x') =
      P.field.complexEmbedding (gval cand.innerGraph (Matrix.of P.interaction.table)
        (fun _ _ => 1) ![⟨x, hx⟩, ⟨x', hx'⟩]) := by
  unfold tableN
  simp only [hc, ↓reduceIte, hrows]
  have key := val_candN (Equiv.refl (Fin q)) (Matrix.of P.interaction.table)
    P.field.complexEmbedding y cand hE (fun _ _ => true) c.entry
    (fun a b ha hb => ⟨(hentry ⟨a, ha⟩ ⟨b, hb⟩).1, (hentry ⟨a, ha⟩ ⟨b, hb⟩).2.symm⟩) hx hx'
  simpa using key

/-- The sort of an inner vertex of a candidate. -/
def sortOf (cand : Cand) (j : Fin cand.k) : Fin 2 := if cand.sorts.getD j.val false then 1 else 0

theorem finSum_symm_lt {l r a : ℕ} (ha : a < l) (h : a < l + r) :
    finSumFinEquiv.symm (⟨a, h⟩ : Fin (l + r)) = .inl ⟨a, ha⟩ := by
  rw [show (⟨a, h⟩ : Fin (l + r)) = Fin.castAdd r ⟨a, ha⟩ from rfl,
    finSumFinEquiv_symm_apply_castAdd]

theorem finSum_symm_ge {l r a : ℕ} (ha : l ≤ a) (h : a < l + r) :
    finSumFinEquiv.symm (⟨a, h⟩ : Fin (l + r)) = .inr ⟨a - l, by omega⟩ := by
  rw [show (⟨a, h⟩ : Fin (l + r)) = Fin.natAdd l ⟨a - l, by omega⟩ from Fin.ext (by simp; omega),
    finSumFinEquiv_symm_apply_natAdd]

theorem sorted_tableN {l r : ℕ} (F : PlanarCounting.Statement.ExactFieldPresentation)
    (B : Fin l → Fin r → F.K) {c : SheetCode} (hc : c.ordinary = false) (hrows : c.rows = l)
    (hcols : c.cols = r) (y : ℕ → ℝ)
    (hentry : ∀ (x : Fin l) (x' : Fin r), NumC.Good y (c.entry x x') ∧
      F.complexEmbedding (B x x') = NumC.val y (c.entry x x'))
    (cand : Cand) (hE : cand.EdgesIn) {x x' : ℕ} (hx : x < l) (hx' : x' < l) :
    NumC.Good y (tableN c cand x x') ∧ NumC.val y (tableN c cand x x') =
      F.complexEmbedding (gval cand.innerGraph (doubleTable (Matrix.of B))
        (fun j col => if shoreOf col = sortOf cand j then 1 else 0)
        ![.inl ⟨x, hx⟩, .inl ⟨x', hx'⟩]) := by
  unfold tableN
  simp only [hc, Bool.false_eq_true, ↓reduceIte, hrows, hcols]
  have hen : ∀ a b (ha : a < l + r) (hb : b < l + r),
      NumC.Good y (sortedEn c a b) ∧ NumC.val y (sortedEn c a b) =
        F.complexEmbedding (doubleTable (Matrix.of B) (finSumFinEquiv.symm ⟨a, ha⟩)
          (finSumFinEquiv.symm ⟨b, hb⟩)) := by
    intro a b ha hb
    unfold sortedEn
    rw [hrows]
    by_cases h1 : a < l <;> by_cases h2 : b < l
    · rw [finSum_symm_lt h1, finSum_symm_lt h2]
      simp only [show ¬ (a < l ∧ l ≤ b) by omega, show ¬ (l ≤ a ∧ b < l) by omega, ↓reduceIte]
      exact ⟨NumC.good_ofInt y 0, by simp [doubleTable]⟩
    · rw [finSum_symm_lt h1, finSum_symm_ge (by omega) hb]
      simp only [show (a < l ∧ l ≤ b) by omega]
      have := hentry ⟨a, h1⟩ ⟨b - l, by omega⟩
      exact ⟨this.1, by simp [doubleTable, this.2]⟩
    · rw [finSum_symm_ge (by omega) ha, finSum_symm_lt h2]
      simp only [show ¬ (a < l ∧ l ≤ b) by omega, show (l ≤ a ∧ b < l) by omega, ↓reduceIte]
      have := hentry ⟨b, h2⟩ ⟨a - l, by omega⟩
      exact ⟨this.1, by simp [doubleTable, this.2]⟩
    · rw [finSum_symm_ge (by omega) ha, finSum_symm_ge (by omega) hb]
      simp only [show ¬ (a < l ∧ l ≤ b) by omega, show ¬ (l ≤ a ∧ b < l) by omega, ↓reduceIte]
      exact ⟨NumC.good_ofInt y 0, by simp [doubleTable]⟩
  have key := val_candN finSumFinEquiv.symm (doubleTable (Matrix.of B)) F.complexEmbedding y cand
    hE (sortedOk l cand.sorts) (sortedEn c) hen (show x < l + r by omega) (show x' < l + r by omega)
  rw [finSum_symm_lt hx, finSum_symm_lt hx'] at key
  refine ⟨key.1, key.2.trans ?_⟩
  congr 2
  funext j col
  rcases col with a | b
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_left, Fin.val_castAdd, a.isLt, sortedOk,
      decide_true, shoreOf, Sum.elim_inl, sortOf]
    by_cases hs : cand.sorts.getD j.val false = true <;> simp_all
  · simp only [Equiv.symm_symm, finSumFinEquiv_apply_right, Fin.val_natAdd, sortedOk, shoreOf,
      Sum.elim_inr, sortOf, show ¬ (l + b.val < l) by omega, decide_false]
    by_cases hs : cand.sorts.getD j.val false = true <;> simp_all

end SymPlGH.Decision.Negative
