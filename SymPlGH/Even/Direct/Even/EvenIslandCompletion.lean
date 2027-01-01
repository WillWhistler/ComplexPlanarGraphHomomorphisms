module

public import SymPlGH.Even.Direct.Even.EvenIslandCharts
public import SymPlGH.Even.Direct.Table.TableIsland

/-!
# The island completion of the replay table of an even datum

Lemmas 14.13 and 14.22. On a
replay table whose old table, passages, crossing, vacua and charts are those of the coupon table of
`EvenTableInputs` (`EvenTableInputs.TableFit`), the charts of the currents of the vacua, the unnormalised charts
and the unit of the vacua give an island completion of each shore (`EvenTableInputs.islandCompletion`): the vacuum
of a current `M` is fed into the chart of `M`, read on the dual letter, whose element is in the inverse current.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.TwoSorted
open scoped BigOperators

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}

namespace EvenTableInputs

variable {E : EvenTableLetters D DL DR C} {St : Bool → Type} {Cat : Type} [∀ s, Fintype (St s)] [Fintype Cat]
  (I : EvenTableInputs E St Cat)

/-- **A replay table carrying the coupon table of the even datum** (Theorem 14.1): its colours, old table, strand
passages, crossing, vacua, charts and strand letters are those of `EvenTableInputs`. -/
structure TableFit (R : ReplayTable E.K.K) : Prop where
  colours : R.q = q
  dim : R.old.dim = E.dim
  coupon : R.old.coupon = I.tableCoupon
  pass : R.pass = E.pass
  crossing : crossingEntry (q := R.q) R.H = crossingEntry (q := q) E.H
  vacua : ∀ s, R.vacua s = TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s
  charts : ∀ s, R.charts s = TableLabel.chartList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s
  strand : ∀ s, R.L.strand s = E.strandLetter s

variable {I}

/-- A value read at the current of a vacuum number, a default off the vacua. -/
def atVacuum {β : Type} (s : Bool) (f : TableBank DL DR s → β) (d : β) (ω : ℕ) : β :=
  if h : ∃ M : TableBank DL DR s, labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat) = ω then
    f h.choose else d

omit [Nonempty (Fin q)] in
/-- The island completion at the vacuum label of a bank member is its value there. -/
theorem atVacuum_number {β : Type} (s : Bool) (f : TableBank DL DR s → β) (d : β) (M : TableBank DL DR s) :
    atVacuum (St := St) (Cat := Cat) s f d (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = f M := by
  unfold atVacuum
  split
  · rename_i h
    have e := TableLabel.number_injective h.choose_spec
    simp only [TableLabel.vacuum.injEq, heq_eq_eq, true_and] at e
    rw [e]
  · rename_i hn
    exact absurd ⟨M, rfl⟩ hn

/-- Every vacuum of the replay table at a side is the label of a bank member. -/
theorem mem_vacua {R : ReplayTable E.K.K} (fit : I.TableFit R) (s : Bool) (ω : ℕ) (hω : ω ∈ R.vacua s) :
    ∃ M : TableBank DL DR s, ω = labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat) := by
  rw [fit.vacua s] at hω
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ ω).mp hω
  rcases x with ⟨s', M⟩ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals simp only [TableLabel.isVacuum, Bool.false_eq_true] at hx
  simp only [beq_iff_eq] at hx
  subst hx
  exact ⟨M, rfl⟩

omit [Nonempty (Fin q)] in
/-- The chart labels are in the chart list. -/
theorem chart_mem_chartList (s : Bool) (M : TableBank DL DR s) :
    labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat) ∈
      TableLabel.chartList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨.chart s M, by simp [TableLabel.isChart], rfl⟩

omit [Nonempty (Fin q)] in
/-- The raw chart labels are in the chart list. -/
theorem chartRaw_mem_chartList (s : Bool) (M : TableBank DL DR s) :
    labelNumber (.chartRaw s M : TableLabel (TableBank DL DR) St Cat) ∈
      TableLabel.chartList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s :=
  (TableLabel.mem_numbersWhere _ _).mpr ⟨.chartRaw s M, by simp [TableLabel.isChart], rfl⟩

variable (I)

/-- **The island completion of the even table** (Lemmas 14.13, 14.20 and 14.22): the vacuum of a current `M` of the
bank of the shore `s` is completed by the chart of `M` (read on the dual letter, its element in the inverse current
`M^v`), with the scale the inverse of the unit of the vacuum and the unnormalised chart. -/
def islandCompletion (R : ReplayTable E.K.K) (X : R.FoldedExtraction) (fit : I.TableFit R)
    (letter : ∀ s (M : TableBank DL DR s),
      X.vacLetter (labelNumber (.vacuum s M : TableLabel (TableBank DL DR) St Cat)) = E.bankN s M)
    (s : Bool) : R.IslandCompletion X s where
  chart := atVacuum (St := St) (Cat := Cat) s (fun M => labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) 0
  chartMem := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    rw [atVacuum_number, fit.charts s]
    exact chart_mem_chartList s M
  candidateScale := atVacuum (St := St) (Cat := Cat) s (fun M => (E.vacUnit s M)⁻¹) 1
  chartIsometry := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon, fit.dim]
    rw [fit.colours]
    intro t t' ht ht'
    exact I.chart_isometry s M t t' ht ht'
  rowSum := atVacuum (St := St) (Cat := Cat) s (fun M => E.chartRowSum s M) (fun _ => 0)
  rows := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon, fit.dim]
    rw [fit.colours]
    intro t ht x hx
    exact I.chart_rows s M t ht ⟨x, hx⟩
  vac := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, letter, fit.coupon, fit.dim, Units.val_inv_eq_inv_val, inv_inv]
    intro t ht
    exact I.vacuum_rows s M t ht
  columns := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon, fit.dim]
    rw [fit.colours]
    intro t t' ht ht' i hi
    exact I.chart_columns s M t t' ht ht' ⟨i, hi⟩
  own := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon, fit.dim, fit.pass]
    rw [fit.colours]
    intro j i t' t hj hi ht' ht
    exact I.chart_own s M ⟨j, hj⟩ ⟨i, hi⟩ t' t ht' ht
  opposite := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    unfold ChartOpposite
    rw [fit.crossing]
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon, fit.dim, fit.pass]
    rw [fit.colours, fit.dim, letter]
    intro i j a b t hi hj ha hb ht
    exact I.chart_opposite s M ⟨i, hi⟩ ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb⟩ t ht
  chartRaw := atVacuum (St := St) (Cat := Cat) s
    (fun M => labelNumber (.chartRaw s M : TableLabel (TableBank DL DR) St Cat)) 0
  chartRawMem := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    rw [atVacuum_number, fit.charts s]
    exact chartRaw_mem_chartList s M
  chartRawScale := by
    intro ω hω
    obtain ⟨M, rfl⟩ := mem_vacua fit s ω hω
    simp only [atVacuum_number, chartWord, letter, fit.strand, fit.coupon]
    intro t x z
    exact I.tableCoupon_chartRaw s M t x z

end EvenTableInputs

end SymPlGH.Record.Direct
