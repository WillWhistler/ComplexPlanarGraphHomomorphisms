module

public import SymPlGH.Evaluation.Odd.Record.Even.EvenTables
public import SymPlGH.Even.Direct.RecordBankLedgers

/-!
# The tables of the row evaluator from a ledger of the table factors

Lemma 14.37 (the transition tables give the value of each local multilinear map as `0` or `c v'` with `c` a
nonzero number and `v'` a representative; the group of the ledger). At fixed representatives of the
full rows the nonzero factors of the three tables of the row
evaluator (the composite map, the tensor map at a middle block, the root reading) are finitely many
(`evenTableFactors_finite`). When they are values of a ledger, the tables are built by choice
(`EvenTables.ofLedgers`); one faithful scalar ledger in the units of a finite set of primes covers them
together with any further finite list of constants (`exists_evenTables`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker
open SymPlGH.UnitEquation

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

/-- **The nonzero factors of the tables of the row evaluator** at the representatives `rep`. -/
def evenTableFactors (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n : ℕ} (rep : Fin n → M.FullRow) :
    Set L.K :=
  {s | s ≠ 0 ∧
    ((∃ r r' r'' : Fin n, M.compMap hsize (rep r) (fun _ => rep r') = s • rep r'') ∨
      (∃ (c₁ : Fin M.blocks) (r r' r'' : Fin n), M.tensMap hsize c₁ (rep r) (rep r') = s • rep r'') ∨
      (∃ (c : Fin M.blocks) (r : Fin n), M.rootRead hsize c (rep r) = s))}

/-- If `v = s • u` and `u i ≠ 0`, then `s = v i / u i`. -/
theorem fullRow_factor_eq_div {M : MoritaLines R laws} {v u : M.FullRow} {s : L.K} (e : v = s • u)
    {i : M.UnitIdx × (M.UnitIdx × M.UnitIdx)} (hi : u i ≠ 0) : s = v i / u i := by
  rw [e, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The table factors of the row evaluator are finitely many.** -/
theorem evenTableFactors_finite (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {n : ℕ}
    (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0) : (evenTableFactors M hsize rep).Finite := by
  classical
  let f₁ : Fin n × Fin n × Fin n × (M.UnitIdx × (M.UnitIdx × M.UnitIdx)) → L.K :=
    fun p => M.compMap hsize (rep p.1) (fun _ => rep p.2.1) p.2.2.2 / rep p.2.2.1 p.2.2.2
  let f₂ : Fin M.blocks × Fin n × Fin n × Fin n × (M.UnitIdx × (M.UnitIdx × M.UnitIdx)) → L.K :=
    fun p => M.tensMap hsize p.1 (rep p.2.1) (rep p.2.2.1) p.2.2.2.2 / rep p.2.2.2.1 p.2.2.2.2
  let f₃ : Fin M.blocks × Fin n → L.K := fun p => M.rootRead hsize p.1 (rep p.2)
  refine ((Set.finite_range f₁).union ((Set.finite_range f₂).union (Set.finite_range f₃))).subset ?_
  rintro s ⟨_, (⟨r, r', r'', e⟩ | ⟨c₁, r, r', r'', e⟩ | ⟨c, r, e⟩)⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (hrep r'')
    exact Or.inl ⟨⟨r, r', r'', i⟩, (fullRow_factor_eq_div e hi).symm⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp (hrep r'')
    exact Or.inr (Or.inl ⟨⟨c₁, r, r', r'', i⟩, (fullRow_factor_eq_div e hi).symm⟩)
  · exact Or.inr (Or.inr ⟨⟨c, r⟩, e⟩)

section Entry

variable {M : MoritaLines R laws} {Λ : Type} [CommGroup Λ] (val : Λ →* L.Kˣ) {n : ℕ} (rep : Fin n → M.FullRow)

open Classical in
/-- The table entry of a full row: zero, a ledger with a representative, or undefined. -/
def fullEntry (v : M.FullRow)
    (hled : ∀ (s : L.K) (r : Fin n), s ≠ 0 → v = s • rep r → ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    Option (Option (Λ × Fin n)) :=
  if v = 0 then some none
  else if h : ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ v = s • rep r then
    some (some (Classical.choose (hled (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h)).1 (Classical.choose_spec (Classical.choose_spec h)).2),
      Classical.choose (Classical.choose_spec h)))
  else none

/-- A row whose entry is the zero entry is zero. -/
theorem fullEntry_zero (v : M.FullRow) (hled) (h : fullEntry val rep v hled = some none) : v = 0 := by
  by_cases h1 : v = 0
  · exact h1
  · simp only [fullEntry, h1, ↓reduceIte] at h
    split at h <;> simp at h

/-- A row whose entry is the line entry `(g, r)` is the value of `g` times the representative `rep r`. -/
theorem fullEntry_line (v : M.FullRow) (hled) (g : Λ) (r : Fin n)
    (h : fullEntry val rep v hled = some (some (g, r))) : v = ((val g : L.Kˣ) : L.K) • rep r := by
  by_cases h1 : v = 0
  · simp [fullEntry, h1] at h
  · simp only [fullEntry, h1, ↓reduceIte] at h
    by_cases h2 : ∃ (s : L.K) (r : Fin n), s ≠ 0 ∧ v = s • rep r
    · rw [dite_eq_left h2] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hg, hr⟩ := h
      have spec := Classical.choose_spec (Classical.choose_spec h2)
      have gspec := Classical.choose_spec (hled (Classical.choose h2)
        (Classical.choose (Classical.choose_spec h2)) spec.1 spec.2)
      rw [← hg, ← hr, gspec]
      exact spec.2
    · rw [dite_eq_right h2] at h
      simp at h

/-- The entry of a row on one of the lines is defined. -/
theorem fullEntry_defined (v : M.FullRow) (hled) (h : InLines rep v) : fullEntry val rep v hled ≠ none := by
  unfold fullEntry
  split_ifs with h1 h2
  · simp
  · simp
  · rcases h with h | h
    · exact absurd h h1
    · exact absurd h h2

open Classical in
/-- The root entry of a reading: zero or a ledger. -/
def rootLedgerEntry (x : L.K) (hled : x ≠ 0 → ∃ g : Λ, ((val g : L.Kˣ) : L.K) = x) : Option (Option Λ) :=
  if h : x = 0 then some none else some (some (Classical.choose (hled h)))

end Entry

/-- **The tables of the row evaluator from representatives whose table factors are ledgers**
(Lemma 14.37). -/
def EvenTables.ofLedgers (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {Λ : Type} [CommGroup Λ]
    (val : Λ →* L.Kˣ) (n : ℕ) (rep : Fin n → M.FullRow) (hrep : ∀ r, rep r ≠ 0)
    (inBlock outCol : Fin n → Fin M.blocks) (hin : ∀ r q, rep r q ≠ 0 → q.1.1 = inBlock r)
    (hout : ∀ r q, rep r q ≠ 0 → q.2.2.1 = outCol r)
    (hled : ∀ s ∈ evenTableFactors M hsize rep, ∃ g : Λ, ((val g : L.Kˣ) : L.K) = s) :
    EvenTables M hsize Λ val where
  n := n
  rep := rep
  rep_ne := hrep
  inBlock := inBlock
  rep_inBlock := hin
  outCol := outCol
  rep_outCol := hout
  comp r r' := fullEntry val rep (M.compMap hsize (rep r) (fun _ => rep r'))
    (fun s r'' hs e => hled s ⟨hs, Or.inl ⟨r, r', r'', e⟩⟩)
  comp_zero r r' h := fullEntry_zero val rep _ _ h
  comp_line r r' g r'' h := fullEntry_line val rep _ _ g r'' h
  comp_defined r r' h := fullEntry_defined val rep _ _ h
  tens c₁ r r' := fullEntry val rep (M.tensMap hsize c₁ (rep r) (rep r'))
    (fun s r'' hs e => hled s ⟨hs, Or.inr (Or.inl ⟨c₁, r, r', r'', e⟩)⟩)
  tens_zero c₁ r r' h := fullEntry_zero val rep _ _ h
  tens_line c₁ r r' g r'' h := fullEntry_line val rep _ _ g r'' h
  tens_defined c₁ r r' h := fullEntry_defined val rep _ _ h
  root c r := rootLedgerEntry val (M.rootRead hsize c (rep r))
    (fun hs => hled _ ⟨hs, Or.inr (Or.inr ⟨c, r, rfl⟩)⟩)
  root_zero c r h := by
    unfold rootLedgerEntry at h
    split_ifs at h with h1
    · exact h1
    · simp at h
  root_unit c r g h := by
    unfold rootLedgerEntry at h
    split_ifs at h with h1
    · simp at h
    · simp only [Option.some.injEq] at h
      rw [← h]
      exact (Classical.choose_spec (hled _ ⟨h1, Or.inr (Or.inr ⟨c, r, rfl⟩)⟩)).symm
  root_total c r := by
    unfold rootLedgerEntry
    split_ifs <;> simp

/-- The tables built from ledgers have the given representatives. -/
@[simp] theorem EvenTables.ofLedgers_rep (M : MoritaLines R laws) (hsize : ∀ b, 0 < M.size b) {Λ : Type}
    [CommGroup Λ] (val : Λ →* L.Kˣ) (n : ℕ) (rep : Fin n → M.FullRow) (hrep) (inBlock outCol) (hin hout) (hled) :
    (EvenTables.ofLedgers M hsize val n rep hrep inBlock outCol hin hout hled).rep = rep := rfl

/-- **A finite family spans finitely many lines, with representatives from the family.** -/
theorem exists_bank_of_fintype_mem {K ι κ : Type} [Field K] [Fintype ι] (f : ι → κ → K) :
    ∃ (n : ℕ) (rep : Fin n → κ → K), (∀ r, rep r ≠ 0) ∧ (∀ r, ∃ i, rep r = f i) ∧
      ∀ i (μ : K), InRowBank rep (μ • f i) := by
  classical
  let S := Finset.univ.filter (fun i => f i ≠ 0)
  refine ⟨S.card, fun r => f (S.equivFin.symm r).1, fun r => (Finset.mem_filter.mp (S.equivFin.symm r).2).2,
    fun r => ⟨_, rfl⟩, ?_⟩
  intro i μ
  by_cases h : μ • f i = 0
  · exact Or.inl h
  · right
    have hμ : μ ≠ 0 := fun e => h (by rw [e, zero_smul])
    have hf : f i ≠ 0 := fun e => h (by rw [e, smul_zero])
    have hi : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩
    refine ⟨μ, S.equivFin ⟨i, hi⟩, hμ, ?_⟩
    simp

end SymPlGH.Evaluation.Odd.Record
