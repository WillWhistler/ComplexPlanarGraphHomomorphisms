module

public import SymPlGH.Even.Direct.Even.EvenReplayEntries

/-!
# The laws of the old coupons of the replay table of an even datum

See Lemmas 14.13, 14.20 and 14.23. On the coupon table of `EvenTableInputs`:

* every old label other than a vacuum, read as a state of a word of old letters, is natural for both strands
  (`tableCoupon_natural`);
* every vacuum is natural for the strand of the other shore (`tableCoupon_vacuumNatural`);
* every old label has one type, made of old letters, on which it is a nonzero multiple of the compression of an
  actual placed gadget, and its entry is zero off that type (`tableCoupon_actual`, `tableCoupon_typeLetters`,
  `tableCoupon_offType`).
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

/-- The type of a label number of the table: the type of the old label with that number, `([], [])` otherwise. -/
def couponType : ℕ → Word × Word :=
  oldType (St := St) (Cat := Cat) (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR)
    I.catalogue.prod I.catalogue.word

/-- The table coupon of an old label is its old coupon. -/
theorem tableCoupon_old (x : TableLabel (TableBank DL DR) St Cat) (hx : x.IsOld = true) :
    I.tableCoupon (TableLabel.number x) = oldCoupon (bankLetter (period := period) (phasePeriod := phasePeriod) DL DR)
      I.catalogue.prod I.catalogue.word I.catalogue.entry (TableLabel.number x) := by
  rw [I.tableCoupon_number, I.tableEntry_old x hx]
  funext U V o i
  rw [oldCoupon_number _ _ _ _ hx]

/-- **The old coupons are natural for both strands** (for Lemma 14.13): every old label other than a
vacuum, read as a state of a word, is natural for the passage of either strand. -/
theorem tableCoupon_natural :
    ∀ l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat),
      (∀ s, l ∉ TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s) →
      ∀ W : Word, ∀ s, IsNaturalState E.dim q (E.pass s) W (fun y => I.tableCoupon l [] W y []) := by
  intro l hl hv W s
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have hvx : ∀ s, x.isVacuum s = false := by
    intro s'
    by_contra h
    exact hv s' ((TableLabel.mem_numbersWhere _ _).mpr ⟨x, by simpa using h, rfl⟩)
  rw [I.tableCoupon_old x hx]
  exact isNaturalState_oldCoupon _ _ _ _ hx (I.catalogue.natural x hx hvx s) W

/-- **A vacuum is natural for the strand of the other shore** (for Lemma 14.13). -/
theorem tableCoupon_vacuumNatural :
    ∀ s, ∀ l ∈ TableLabel.vacuumList (Bank := TableBank DL DR) (St := St) (Cat := Cat) s, ∀ W : Word,
      IsNaturalState E.dim q (E.pass (!s)) W (fun y => I.tableCoupon l [] W y []) := by
  intro s l hl W
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  rcases x with ⟨s', M⟩ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals try (simp [TableLabel.isVacuum] at hx; done)
  simp only [TableLabel.isVacuum, beq_iff_eq] at hx
  subst hx
  rw [I.tableCoupon_old _ rfl]
  exact isNaturalState_oldCoupon _ _ _ _ rfl (I.catalogue.vacuumNatural s' M) W

/-- **Every old coupon is actual at its type** (Section 14): a nonzero multiple of the compression of an
actual placed gadget. -/
theorem tableCoupon_actual :
    ∀ l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat),
      ∃ (G : MarkedRectangularOperator D.residuePalette (wordFine E.fine (I.couponType l).1).get
          (wordFine E.fine (I.couponType l).2).get
          (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (I.couponType l).1))
          (currentAt D.residuePalette (wordCurrent D.residuePalette E.current (I.couponType l).2)))
        (σ : E.K.K), σ ≠ 0 ∧ ∀ o i, Valid E.dim (I.couponType l).2 o → Valid E.dim (I.couponType l).1 i →
          I.tableCoupon l (I.couponType l).1 (I.couponType l).2 o i =
            σ * compress E.ι E.fine E.embed (I.couponType l).1 (I.couponType l).2 G.table o i := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have ht : I.couponType (TableLabel.number x) = ([], oldWord (bankLetter (period := period)
      (phasePeriod := phasePeriod) DL DR) I.catalogue.prod I.catalogue.word x) := oldType_number _ _ _ hx
  rw [ht]
  obtain ⟨G, σ, hσ, hG⟩ := I.catalogue.actual x hx
  refine ⟨G, σ, hσ, fun o i vo vi => ?_⟩
  cases vi
  rw [I.tableCoupon_old x hx, oldCoupon_number _ _ _ _ hx, ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, rfl⟩), hG o vo]

/-- The type of every old coupon is made of old letters (Theorem 14.1). -/
theorem tableCoupon_typeLetters :
    ∀ l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat),
      (∀ a ∈ (I.couponType l).1, a.1 ∈ E.oldLetters) ∧ ∀ a ∈ (I.couponType l).2, a.1 ∈ E.oldLetters := by
  intro l hl
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  have ht : I.couponType (TableLabel.number x) = ([], oldWord (bankLetter (period := period)
      (phasePeriod := phasePeriod) DL DR) I.catalogue.prod I.catalogue.word x) := oldType_number _ _ _ hx
  rw [ht]
  exact ⟨fun a ha => absurd ha (List.not_mem_nil), I.catalogue.letters x hx⟩

/-- Off its type an old coupon has the entry zero (Theorem 14.1). -/
theorem tableCoupon_offType :
    ∀ l ∈ TableLabel.oldLabelList (Bank := TableBank DL DR) (St := St) (Cat := Cat), ∀ U V : Word,
      (U, V) ≠ I.couponType l → ∀ o i, I.tableCoupon l U V o i = 0 := by
  intro l hl U V off o i
  obtain ⟨x, hx, rfl⟩ := (TableLabel.mem_numbersWhere _ l).mp hl
  rw [I.tableCoupon_old x hx]
  exact oldCoupon_offType _ _ _ _ _ U V off o i

end EvenTableInputs

end SymPlGH.Record.Direct
