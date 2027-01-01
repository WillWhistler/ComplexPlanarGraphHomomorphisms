module

public import SymPlGH.Even.Direct.RecordCommonAssembly
public import SymPlGH.Evaluation.Ordinary.Record.FamilyRatio
public import SymPlGH.Evaluation.Summation.Ratios
public import SymPlGH.Complexity.Structured.Finite
public import SymPlGH.Complexity.Structured.Option
public import SymPlGH.Complexity.Structured.OptionTag
public import SymPlGH.Statement.ScalarLedgerPrograms

/-!
# Ratios at the table of an instance (Section 14, the statement `Ratios` after Lemma 14.37)

Let `Π` have finite type and let `z₀` be a tuple of the support of the table `F` of an instance. For every tuple `z`
the quotient `F(z)/F(z₀)` is computed in polynomial time, as an element of the number field written out in its fixed
basis, from the exponents of `F(z)` and of `F(z₀)` that Lemma 14.37 (Entries) gives.

The table of an instance is the record of the even record route at an input (`EvenRecordRoute.record`); its entries
are given by Lemma 14.37 as ledgers (`EvenRecordRoute.entry`, `EvenRecordRoute.entry_eq`): a root of unity of a fixed
finite group and an integer exponent vector over fixed scalars `𝔟₁, …, 𝔟_s` that form a basis modulo the roots of
unity (the faithful ledger embedding), so that eq. (14.torsionfree) holds with these `𝔟_j`.

* `ratio_pow_eq_one`, `exists_ratio_order`: by Lemma 14.35 (Family) and Lemma 12.1(a) the quotient is zero or a root
  of unity whose order divides one fixed integer `n₀`.
* `exponents_eq`: the exponent vectors of `F(z)` and of `F(z₀)` over the `𝔟_j` agree; the differences
  `∑_i m_i e_ij` vanish.
* `quotientProgram`, `quotientProgram_run`: the quotient of two ledgers is the value of the quotient of their roots of
  unity, read from a fixed finite table, whenever the quotient of their values is a root of unity.
* `ratios_entries_program`: a program that returns `F(z)/F(z₀)` from the two answers of Lemma 14.37.
* `instance_ratios_program`: a program that returns `F(z)/F(z₀)` from the instance and the two tuples.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14RatiosInstance

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.UnitEquation SymPlGH.TwoSorted
open SymPlGH.Problem.CaiChen SymPlGH.Evaluation.Summation SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Ledger

open scoped Classical

variable {G : Type} [CommGroup G] [Fintype (CommGroup.torsion G)] {k : ℕ} (F : ExactFieldPresentation)
  (ev : ScalarLedger G k →* F.Kˣ)

/-- The value of a root of unity of the ledger group, written in the field. -/
def phaseValue (t : CommGroup.torsion G) : F.K := (ev (t, 1) : F.K)

/-- The table of the quotient of two ledgers: zero if one of them is absent, and otherwise the value of the quotient
of their roots of unity. -/
def ledgerQuotientTable (a : (Bool × Bool) × (CommGroup.torsion G × CommGroup.torsion G)) : F.K :=
  if a.1.1 && a.1.2 then phaseValue F ev (a.2.1 / a.2.2) else 0

/-- The root of unity of a ledger. -/
def phaseOfProgram : Program (ScalarLedger G k) (CommGroup.torsion G) (scalarLedgerBits G k)
    (finiteTypeBitEncoding (CommGroup.torsion G)) :=
  projectFirst (finiteTypeBitEncoding (CommGroup.torsion G)) (integerVectorEncoding k)

@[simp] theorem phaseOfProgram_run (u : ScalarLedger G k) : (phaseOfProgram (G := G) (k := k)).run u = u.1 := rfl

/-- **The quotient program of two ledgers**: the two presence tags and the two roots of unity are read, and the value
of the quotient of the roots of unity is taken from a fixed finite table. -/
def quotientProgram :
    Program (Option (ScalarLedger G k) × Option (ScalarLedger G k)) F.K
      (prodBitEncoding (optionBitEncoding (scalarLedgerBits G k)) (optionBitEncoding (scalarLedgerBits G k)))
      (SymPlGH.Evaluation.Odd.fieldBits F) :=
  let LB := scalarLedgerBits G k
  let OB := optionBitEncoding LB
  let PB := finiteTypeBitEncoding (CommGroup.torsion G)
  let tags := ((optionIsSome LB).comp (projectFirst OB OB)).fanout ((optionIsSome LB).comp (projectSecond OB OB))
  let phase := fun (side : Program (Option (ScalarLedger G k) × Option (ScalarLedger G k)) (Option (ScalarLedger G k))
      (prodBitEncoding OB OB) OB) =>
    phaseOfProgram.comp ((optionGetD LB 1).comp side)
  let phases := (phase (projectFirst OB OB)).fanout (phase (projectSecond OB OB))
  (ofFiniteDomain (prodBitEncoding (prodBitEncoding boolBitEncoding boolBitEncoding) (prodBitEncoding PB PB))
    (SymPlGH.Evaluation.Odd.fieldBits F) (ledgerQuotientTable F ev)).comp (tags.fanout phases)

theorem quotientProgram_run_eq (a : Option (ScalarLedger G k) × Option (ScalarLedger G k)) :
    (quotientProgram F ev).run a =
      ledgerQuotientTable F ev ((a.1.isSome, a.2.isSome), ((a.1.getD 1).1, (a.2.getD 1).1)) := by
  simp [quotientProgram, ofFiniteDomain_run]

@[simp] theorem quotientProgram_run_none_left (b : Option (ScalarLedger G k)) :
    (quotientProgram F ev).run (none, b) = 0 := by
  rw [quotientProgram_run_eq]; simp [ledgerQuotientTable]

@[simp] theorem quotientProgram_run_none_right (b : Option (ScalarLedger G k)) :
    (quotientProgram F ev).run (b, none) = 0 := by
  rw [quotientProgram_run_eq]; simp [ledgerQuotientTable]

variable {F ev}

omit [Fintype (CommGroup.torsion G)] in
/-- **The exponents agree** (the differences `∑_i m_i e_ij` vanish): if the quotient of the values of two ledgers
under a faithful embedding is a root of unity, their exponent vectors are equal. -/
theorem exponents_eq (faithful : Function.Injective ev) {u u₀ : ScalarLedger G k} {n : ℕ} (hn : 0 < n)
    (hpow : ((ev u : F.K) / (ev u₀ : F.K)) ^ n = 1) : u.2 = u₀.2 := by
  have hunit : (ev (u / u₀)) ^ n = 1 := by
    apply Units.ext
    rw [map_div, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one]
    exact hpow
  have hv : (u / u₀) ^ n = 1 := faithful (by rw [map_pow, hunit, map_one])
  have h2 : (u.2 / u₀.2) ^ n = 1 := by
    have := congrArg Prod.snd hv
    simpa using this
  have hzero : Multiplicative.toAdd (u.2 / u₀.2) = 0 := by
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_pow, toAdd_one] at h3
    funext i
    have h4 := congrFun h3 i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h4
    have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa using (mul_eq_zero.mp h4).resolve_left hn'
  have : u.2 / u₀.2 = 1 := hzero
  exact div_eq_one.mp this

/-- **The quotient of two ledgers** is the value of the quotient of their roots of unity whenever the quotient of
their values is a root of unity. -/
theorem quotientProgram_run (faithful : Function.Injective ev) {u u₀ : ScalarLedger G k} {n : ℕ} (hn : 0 < n)
    (hpow : ((ev u : F.K) / (ev u₀ : F.K)) ^ n = 1) :
    (quotientProgram F ev).run (some u, some u₀) = (ev u : F.K) / (ev u₀ : F.K) := by
  have he := exponents_eq faithful hn hpow
  rw [quotientProgram_run_eq]
  simp only [ledgerQuotientTable, Option.isSome_some, Bool.and_self, ite_true, Option.getD_some, phaseValue]
  have hq : u / u₀ = (u.1 / u₀.1, 1) := by
    apply Prod.ext
    · rfl
    · change u.2 / u₀.2 = 1
      rw [he, div_self']
  rw [← Units.val_div_eq_div_val, ← map_div, hq]

end Ledger

section Instance

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R}
  {period : ℕ} {C : FramedCyclicPresentation D period}

attribute [local instance] EvenRecordRoute.numberField EvenRecordRoute.group EvenRecordRoute.torsion
  EvenRecordRoute.starRing EvenRecordRoute.recordNumberField EvenRecordRoute.ledgerCommGroup
  EvenRecordRoute.ledgerTorsion

/-- The evaluation of the ledgers of the route in the units of its record field. -/
abbrev ledgerEval (route : EvenRecordRoute D C) : ScalarLedger route.ledgerGroup route.ledgerRank →* route.L.Kˣ :=
  (route.units.unit route.L.K).subtype.comp route.ledgerEmbedding

theorem ledgerEval_injective (route : EvenRecordRoute D C) : Function.Injective (ledgerEval route) :=
  Subtype.val_injective.comp route.ledger_faithful

/-- A tuple of the support of the table of an instance is the decoding of a tuple of slot images, at which the block
record is the entry. -/
theorem exists_blocks (route : EvenRecordRoute D C) (x : Input D)
    (z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels) (hz : route.record x z ≠ 0) :
    ∃ t : Fin (∑ j, route.width (route.kindOf x j)) → Fin route.frameLabels,
      blockRecord (fun j => route.width (route.kindOf x j)) (fun j => route.decode (route.kindOf x j))
        (route.record x) t = route.record x z := by
  choose blocks hblocks using route.support x z hz
  exact ⟨expand z blocks hblocks,
    blockRecord_expand (fun j a a' t => route.decode_injective (route.kindOf x j) a a' t) _ z blocks hblocks⟩

/-- The block record of an instance with a nonzero entry is a scaled member of the family (Lemma 14.35). -/
theorem blockRecord_mem (route : EvenRecordRoute D C) (x : Input D)
    {t : Fin (∑ j, route.width (route.kindOf x j)) → Fin route.frameLabels}
    (ht : blockRecord (fun j => route.width (route.kindOf x j)) (fun j => route.decode (route.kindOf x j))
      (route.record x) t ≠ 0) :
    blockRecord (fun j => route.width (route.kindOf x j)) (fun j => route.decode (route.kindOf x j))
      (route.record x) ∈ route.family.scaled.functions (∑ j, route.width (route.kindOf x j)) := by
  rcases route.member x with zero | mem
  · exact absurd (congrFun zero t) ht
  · exact mem

/-- **The quotient of two nonzero entries of the table of an instance is a root of unity** (Lemma 14.35 and
Lemma 12.1(a)). -/
theorem ratio_pow_eq_one (route : EvenRecordRoute D C) (x : Input D)
    (z₀ z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels)
    (h₀ : route.record x z₀ ≠ 0) (h : route.record x z ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ (route.record x z / route.record x z₀) ^ n = 1 := by
  obtain ⟨t₀, ht₀⟩ := exists_blocks route x z₀ h₀
  obtain ⟨t, ht⟩ := exists_blocks route x z h
  have hmem := blockRecord_mem route x (t := t) (by rw [ht]; exact h)
  have := SymPlGH.Evaluation.Ordinary.TypedRecord.ratio_pow_eq_one_scaled route.family
    (route.finite (route.frameLabels * route.frameLabels)) hmem (a := t) (b := t₀)
    (by rw [ht]; exact h) (by rw [ht₀]; exact h₀)
  rw [ht, ht₀] at this
  exact this

/-- **Ratios, the order** (Lemma 14.35 and Lemma 12.1(a)): there is one integer `n₀ > 0` such that, for
every instance and every tuple `z₀` of the support of its table `F`, the quotient `F(z)/F(z₀)` is zero or a root of unity
whose order divides `n₀`. -/
theorem exists_ratio_order (route : EvenRecordRoute D C) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ (x : Input D) (z₀ z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels),
      route.record x z₀ ≠ 0 → route.record x z = 0 ∨ (route.record x z / route.record x z₀) ^ n₀ = 1 := by
  classical
  obtain ⟨ratios, hratios⟩ := exists_finite_scaled_ratios route.family
    (route.finite (route.frameLabels * route.frameLabels))
  let roots := ratios.filter fun ρ : route.L.K => IsOfFinOrder ρ
  refine ⟨∏ ρ ∈ roots, orderOf ρ, Finset.prod_pos fun ρ hρ => (Finset.mem_filter.mp hρ).2.orderOf_pos, ?_⟩
  intro x z₀ z h₀
  by_cases h : route.record x z = 0
  · exact Or.inl h
  right
  obtain ⟨t₀, ht₀⟩ := exists_blocks route x z₀ h₀
  obtain ⟨t, ht⟩ := exists_blocks route x z h
  have hmem := blockRecord_mem route x (t := t₀) (by rw [ht₀]; exact h₀)
  have hin := hratios _ _ hmem t₀ t (by rw [ht₀]; exact h₀)
  rw [ht, ht₀] at hin
  obtain ⟨n, hn, hpow⟩ := ratio_pow_eq_one route x z₀ z h₀ h
  have hfin : IsOfFinOrder (route.record x z / route.record x z₀) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hpow⟩
  have hdvd : orderOf (route.record x z / route.record x z₀) ∣ ∏ ρ ∈ roots, orderOf ρ :=
    Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hin, hfin⟩)
  exact orderOf_dvd_iff_pow_eq_one.mp hdvd

/-- An entry is present exactly where it is nonzero, and then its value is the entry. -/
theorem entry_run_of_ne_zero (route : EvenRecordRoute D C) (x : Input D)
    (z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels) (hz : route.record x z ≠ 0) :
    ∃ u, route.entry.run (x, List.ofFn z) = some u ∧ ((ledgerEval route u : route.L.Kˣ) : route.L.K) =
      route.record x z := by
  have he := route.entry_eq x z
  cases hu : route.entry.run (x, List.ofFn z) with
  | none =>
    rw [hu] at he
    exact absurd he.symm hz
  | some u => exact ⟨u, rfl, by rw [hu] at he; exact he⟩

theorem entry_run_of_eq_zero (route : EvenRecordRoute D C) (x : Input D)
    (z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels) (hz : route.record x z = 0) :
    route.entry.run (x, List.ofFn z) = none := by
  have he := route.entry_eq x z
  cases hu : route.entry.run (x, List.ofFn z) with
  | none => rfl
  | some u =>
    rw [hu] at he
    exact absurd (he.trans hz) (Units.ne_zero _)

/-- **The exponents of Lemma 14.37 at two tuples of the support agree** over the basis `𝔟₁, …, 𝔟_s`: the
differences `∑_i m_i e_ij` vanish. -/
theorem exponents_eq_at (route : EvenRecordRoute D C) (x : Input D)
    (z₀ z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels)
    {u₀ u : ScalarLedger route.ledgerGroup route.ledgerRank}
    (hu₀ : route.entry.run (x, List.ofFn z₀) = some u₀) (hu : route.entry.run (x, List.ofFn z) = some u) :
    u.2 = u₀.2 := by
  have e₀ := route.entry_eq x z₀
  have e := route.entry_eq x z
  rw [hu₀] at e₀
  rw [hu] at e
  have h₀ : route.record x z₀ ≠ 0 := e₀ ▸ Units.ne_zero _
  have h : route.record x z ≠ 0 := e ▸ Units.ne_zero _
  obtain ⟨n, hn, hpow⟩ := ratio_pow_eq_one route x z₀ z h₀ h
  refine exponents_eq (ev := ledgerEval route) (ledgerEval_injective route) hn ?_
  change (probeCoordinateValue _ (some u) / probeCoordinateValue _ (some u₀)) ^ n = 1
  rw [e, e₀]
  exact hpow

/-- **Ratios, from the exponents of Lemma 14.37**: one polynomial-time program that, for every instance `x` and every
two tuples `z`, `z₀`, returns the quotient `F(z)/F(z₀)` written out in the fixed basis of the record field from the
two answers of the entry program of Lemma 14.37 at `z` and at `z₀` (for `z₀` outside the support both sides are
zero). -/
theorem ratios_entries_program (route : EvenRecordRoute D C) :
    ∃ program : Program (Option (ScalarLedger route.ledgerGroup route.ledgerRank) ×
        Option (ScalarLedger route.ledgerGroup route.ledgerRank)) route.L.K
        (prodBitEncoding (optionBitEncoding (scalarLedgerBits route.ledgerGroup route.ledgerRank))
          (optionBitEncoding (scalarLedgerBits route.ledgerGroup route.ledgerRank)))
        (SymPlGH.Evaluation.Odd.fieldBits route.L),
      ∀ (x : Input D) (z₀ z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels),
        program.run (route.entry.run (x, List.ofFn z), route.entry.run (x, List.ofFn z₀)) =
          route.record x z / route.record x z₀ := by
  refine ⟨quotientProgram route.L (ledgerEval route), ?_⟩
  intro x z₀ z
  by_cases h₀ : route.record x z₀ = 0
  · rw [entry_run_of_eq_zero route x z₀ h₀, quotientProgram_run_none_right, h₀, div_zero]
  by_cases h : route.record x z = 0
  · rw [entry_run_of_eq_zero route x z h, quotientProgram_run_none_left, h, zero_div]
  obtain ⟨u₀, hu₀, e₀⟩ := entry_run_of_ne_zero route x z₀ h₀
  obtain ⟨u, hu, e⟩ := entry_run_of_ne_zero route x z h
  obtain ⟨n, hn, hpow⟩ := ratio_pow_eq_one route x z₀ z h₀ h
  rw [hu₀, hu, quotientProgram_run (ledgerEval_injective route) hn (by rw [e, e₀]; exact hpow), e, e₀]

/-- **Ratios** (the statement after Lemma 14.37): let `Π` have finite type. There is one polynomial-time program that,
for every instance `x`, every tuple `z₀` of the support of its table `F` and every tuple `z`, returns the quotient
`F(z)/F(z₀)` written out in the fixed basis of the record field; it runs the entry program of Lemma 14.37 at `z` and
at `z₀` and the quotient program on the two answers. -/
theorem instance_ratios_program (route : EvenRecordRoute D C) :
    ∃ program : Program (Input D × (List (Fin route.labels) × List (Fin route.labels))) route.L.K
        (prodBitEncoding (InputBits D)
          (prodBitEncoding (listBitEncoding (finBitEncoding route.labels))
            (listBitEncoding (finBitEncoding route.labels))))
        (SymPlGH.Evaluation.Odd.fieldBits route.L),
      ∀ (x : Input D) (z₀ z : Fin (route.textArity (route.design.replay.run x).1) → Fin route.labels),
        program.run (x, (List.ofFn z, List.ofFn z₀)) = route.record x z / route.record x z₀ := by
  obtain ⟨quotient, hquotient⟩ := ratios_entries_program route
  let TB := listBitEncoding (finBitEncoding route.labels)
  let IB := prodBitEncoding (InputBits D) (prodBitEncoding TB TB)
  let query := fun (side : Program (List (Fin route.labels) × List (Fin route.labels)) (List (Fin route.labels))
      (prodBitEncoding TB TB) TB) =>
    route.entry.comp ((projectFirst (InputBits D) (prodBitEncoding TB TB)).fanout
      (side.comp (projectSecond (InputBits D) (prodBitEncoding TB TB))))
  refine ⟨quotient.comp ((query (projectFirst TB TB)).fanout (query (projectSecond TB TB))), ?_⟩
  intro x z₀ z
  simp only [Program.comp_run, Program.fanout_run, projectFirst_run, projectSecond_run, query]
  exact hquotient x z₀ z

end Instance

end SymPlGH.Paper.Section14RatiosInstance
