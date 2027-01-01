module

public import SymPlGH.Even.Direct.ChartActual
public import SymPlGH.Even.Direct.Even.EvenIslandCompletion

/-!
# The charts of the even table are actual

Lemma 14.20 (Section 14), Lemma 14.22
(Lemma 14.22). On a replay table carrying the coupon table of an even datum, with the physical labels of
the table, the chart of every bank current and its unnormalised form are actual at the chart word: the chart is
the bent range projection of the letter of the current (`chart_actual_of_projection`), the letter being actual by
its entrance letter (`EntranceLetter.actualLetter`).

* `EvenTableInputs.chart_actualAt`, `chartRaw_actualAt`.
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

/-- The bank letter is a letter of the table. -/
theorem bankN_lt (s : Bool) (M : TableBank DL DR s) : E.bankN s M < E.letterCount :=
  List.mem_range.mp (E.bankKey_mem s M)

/-- The fine word of a bank letter is the doubled strand. -/
theorem bank_fine (s : Bool) (M : TableBank DL DR s) : E.fine (E.bankN s M) = [s, s] := by
  cases s
  · rw [E.bank_fine_l M]; rfl
  · rw [E.bank_fine_r M]; rfl

/-- The current of a bank letter is zero on both letters. -/
theorem bank_current (s : Bool) (M : TableBank DL DR s) : E.current (E.bankN s M) = [0, 0] := by
  cases s
  · rw [E.bank_current_l M]; rfl
  · rw [E.bank_current_r M]; rfl

/-- The bank coordinate is the embedding at the strand colours. -/
theorem bankCoord_colour (s : Bool) (M : TableBank DL DR s) (t : ℕ) (x z : Fin q) :
    E.bankCoord s M t x z = E.embed (E.bankN s M) t [strandColour s x, strandColour s z] := by
  cases s <;> rfl
/-- The letter of a bank current is actual on a replay table carrying the coupon table. -/
theorem bank_actualLetter (R : ReplayTable E.K.K) (fit : I.TableFit R) (s : Bool) (M : TableBank DL DR s) :
    ActualLetter D.residuePalette E.ι R E.fine E.embed E.current (E.bankN s M) :=
  (E.tableLetter (bankKey DL DR s M)).actualLetter R E.fine E.embed E.current (E.bankN s M)
    (by rw [fit.dim]; exact E.dim_index _) (E.fine_index _) rfl (E.current_index _)
    (fun s' o j i a b => by rw [fit.pass]; exact congrFun (congrFun (congrFun (congrFun
      (E.pass_index s' (bankKey DL DR s M) o) j) i) a) b)


/-- On a replay table carrying the coupon table, a chart label reads the coupon table. -/
theorem alphabet_coupon_chart (R : ReplayTable E.K.K) (fit : I.TableFit R) (s : Bool) {l : ℕ} (hl : l ∈ R.charts s) :
    R.alphabet.coupon l = I.tableCoupon l := by
  obtain ⟨_, hc, hp, hq, hsd, -⟩ := R.chartsApart s l hl
  have hc' : l ≠ R.L.copy := hc
  funext U V o i
  rw [R.alphabet_coupon_physical (hsd false).1 (hsd true).1]
  simp [physicalAlphabet, hc', hp, hq, fit.coupon]

/-- **The chart of a bank current is actual** (Lemma 14.20): on a replay table carrying the
coupon table, with the strand letters off the old letters and distinct, the chart coupon at the chart word is a
nonzero multiple of the compression of the bent range projection of the letter. -/
theorem chart_actualAt (R : ReplayTable E.K.K) (fit : I.TableFit R)
    (hL : R.L = tablePhysicalLabels E.letterCount) (s : Bool) (M : TableBank DL DR s) :
    R.ActualAt D.residuePalette E.ι E.fine E.embed E.current
      (labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat)) ([], E.chartWordOf s M) := by
  have hlt := bankN_lt (E := E) s M
  have hn : E.bankN s M ≠ R.L.strandL ∧ E.bankN s M ≠ R.L.strandR := by
    rw [hL]; simp only [tablePhysicalLabels]; omega
  have hhost : E.bankN s M ≠ R.L.host := by rw [hL]; simp only [tablePhysicalLabels]; omega
  have hLR : R.L.strandL ≠ R.L.strandR := by rw [hL]; simp [tablePhysicalLabels]
  obtain ⟨G, c, hc, hG⟩ := chart_actual_of_projection D.residuePalette E.ι R E.fine E.embed E.current (E.bankN s M) s
    (I.bank_actualLetter R fit s M) (bank_fine (E := E) s M) (bank_current (E := E) s M) hn hLR
  have hw : E.chartWordOf s M = [(E.bankN s M, false), (R.L.strand s, true), (R.L.strand s, false)] := by
    simp [EvenTableLetters.chartWordOf, fit.strand]
  have hmem : labelNumber (.chart s M : TableLabel (TableBank DL DR) St Cat) ∈ R.charts s := by
    rw [fit.charts s]; exact chart_mem_chartList s M
  unfold ReplayTable.ActualAt
  rw [hw]
  refine ⟨G, c, hc, fun o i vo vi => ?_⟩
  cases vi
  obtain ⟨t, z, x, rfl, ht, hz, hx⟩ : ∃ t z x, o = [t, z, x] ∧ t < E.dim (E.bankN s M) ∧ z < q ∧ x < q := by
    rcases vo with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | _⟩⟩⟩
    refine ⟨_, _, _, rfl, ?_, ?_, ?_⟩
    · simpa [ReplayTable.alphabet, physicalAlphabet, hn.1, hn.2, hhost, fit.dim] using h1
    · rw [← fit.colours]
      cases s <;> simpa [ReplayTable.alphabet, physicalAlphabet, PhysicalLabels.strand] using h2
    · rw [← fit.colours]
      cases s <;> simpa [ReplayTable.alphabet, physicalAlphabet, PhysicalLabels.strand] using h3
  rw [I.alphabet_coupon_chart R fit s hmem]
  have e := I.tableCoupon_chart s M t ⟨x, hx⟩ ⟨z, hz⟩
  rw [hw] at e
  change I.tableCoupon _ [] [(E.bankN s M, false), (R.L.strand s, true), (R.L.strand s, false)] [t, z, x] [] = _
  rw [e, bankCoord_colour, hG t (by rw [fit.dim]; exact ht) ⟨z, hz⟩ ⟨x, hx⟩]

end EvenTableInputs

end SymPlGH.Record.Direct
