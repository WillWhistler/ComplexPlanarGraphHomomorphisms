module

public import SymPlGH.Paper.Section14PlusColourDrop

/-!
# The labelling of the expression with the colour readers replaced is fixed by the tuple and the pinned turns (proof of Lemma 14.36, the root)

The readers at a set `Q` of coordinates of a closed expression are replaced by identities (`dropReads`, `dropLab`).
The coordinates of the slots of these readers (`DropSlot`) are forgotten by `dropLab`:

* `dropLab_eq_of_cons_of_agree`: two consistent labellings with equal codes at the coordinates not fixed by
  consistency and not slots of the replaced readers have the same image (Lemma 13.27: all other selections are forced);
* `twRecord_dropReads_sum`: the record of the expression with the readers replaced is the sum of the records over the
  fibre of `dropLab` (Lemma 15.17: the readers of a letter sum to the identity);
* `dropLab_eq_of_twRecord_ne_zero`: two labellings of the expression with the readers replaced, each the image of a
  labelling agreeing with the tuple and each with a nonzero record, are equal, when every coordinate is a variable of
  the text, a turn pinned by the tuple at the labellings with a nonzero record, fixed by consistency, or a slot of a
  replaced reader;
* `sum_dropAgreesL_twRecord_eq`: so the sum of the records over the images agreeing with the tuple is the record at the
  image of the labelling of the root, and it does not vanish exactly when that record does not vanish.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Evaluation.Odd.Record Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

attribute [local instance] Classical.propDecidable

section Slots

variable {n : ℕ} {S : CouponSignature n} {G : Type} {readers : Fin n → ℕ}

/-- **The coordinates of the slots of the readers replaced by identities** (the coordinates `1` of the readers at the
coordinates of `P`). -/
def DropSlot : (ℕ → Bool) → ∀ {u v : List (Fin n)}, Expr S u v → ℕ → Prop
  | _, _, _, .coupon _, _ => False
  | _, _, _, .id _, _ => False
  | P, _, _, .read _, j => j = 1 ∧ P 1 = true
  | P, _, _, .comp f g, j => (1 ≤ j ∧ j < 1 + Expr.arity f ∧ DropSlot (fun i => P (i + 1)) f (j - 1)) ∨
      (1 + Expr.arity f ≤ j ∧ DropSlot (fun i => P (i + (1 + Expr.arity f))) g (j - 1 - Expr.arity f))
  | P, _, _, .tensor f g, j => (1 ≤ j ∧ j < 1 + Expr.arity f ∧ DropSlot (fun i => P (i + 1)) f (j - 1)) ∨
      (1 + Expr.arity f ≤ j ∧ DropSlot (fun i => P (i + (1 + Expr.arity f))) g (j - 1 - Expr.arity f))

/-- A slot of a replaced reader is a coordinate of `P`. -/
theorem DropSlot.mem : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ), DropSlot P e j → P j = true
  | _, _, _, .coupon _, _, h => h.elim
  | _, _, _, .id _, _, h => h.elim
  | _, _, _, .read _, _, h => by
      obtain ⟨rfl, h⟩ := h
      exact h
  | P, _, _, .comp f g, j, h => by
      rcases h with ⟨h1, -, h⟩ | ⟨h1, h⟩
      · have := DropSlot.mem _ f _ h
        rwa [show j - 1 + 1 = j by omega] at this
      · have := DropSlot.mem _ g _ h
        rwa [show j - 1 - Expr.arity f + (1 + Expr.arity f) = j by omega] at this
  | P, _, _, .tensor f g, j, h => by
      rcases h with ⟨h1, -, h⟩ | ⟨h1, h⟩
      · have := DropSlot.mem _ f _ h
        rwa [show j - 1 + 1 = j by omega] at this
      · have := DropSlot.mem _ g _ h
        rwa [show j - 1 - Expr.arity f + (1 + Expr.arity f) = j by omega] at this

/-- **A reader slot at a coordinate of `P` is a slot of a replaced reader.** -/
theorem dropSlot_of_mem_readSlots : ∀ (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (j : ℕ),
    j ∈ readSlots e → P j = true → DropSlot P e j
  | _, _, _, .coupon _, _, h, _ => absurd h List.not_mem_nil
  | _, _, _, .id _, _, h, _ => absurd h List.not_mem_nil
  | P, _, _, .read _, j, h, hP => by
      have hj : j = 1 := List.mem_singleton.mp h
      subst hj
      exact ⟨rfl, hP⟩
  | P, _, _, .comp f g, j, h, hP => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        have hlt := readSlots_lt f i hi
        refine Or.inl ⟨by omega, by omega, ?_⟩
        rw [show i + 1 - 1 = i by omega]
        exact dropSlot_of_mem_readSlots _ f i hi hP
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        refine Or.inr ⟨by omega, ?_⟩
        rw [show i + (1 + Expr.arity f) - 1 - Expr.arity f = i by omega]
        exact dropSlot_of_mem_readSlots _ g i hi hP
  | P, _, _, .tensor f g, j, h, hP => by
      rcases List.mem_append.mp h with h | h
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        have hlt := readSlots_lt f i hi
        refine Or.inl ⟨by omega, by omega, ?_⟩
        rw [show i + 1 - 1 = i by omega]
        exact dropSlot_of_mem_readSlots _ f i hi hP
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
        refine Or.inr ⟨by omega, ?_⟩
        rw [show i + (1 + Expr.arity f) - 1 - Expr.arity f = i by omega]
        exact dropSlot_of_mem_readSlots _ g i hi hP

/-- The labels of a reader or of the identity on its letter are equal when their lists are equal and, for the reader,
their slots. -/
theorem readOrIdLab_congr {a : Fin n} {ℓ ℓ' : Expr.Labels G readers (Expr.read (S := S) a)} (h1 : ℓ.1 = ℓ'.1) :
    ∀ b : Bool, (b = false → ℓ.2 = ℓ'.2) → readOrIdLab (S := S) b a ℓ = readOrIdLab b a ℓ'
  | true, _ => h1
  | false, h => Prod.ext h1 (h rfl)

end Slots

/-! ## Consistent labellings with the same free codes have the same image -/

namespace LiftedDrop

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H] (T : LiftedLetters R n H)
  {S : CouponSignature n} {laws : R.Laws}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  {A : H → Matrix R.Reg R.Reg L.K} {act : H → R.Perms → R.Perms} {readers : Fin n → ℕ}
  {d : ℕ} (code : R.Perms ↪ Fin d) (hr : ∀ a, readers a ≤ d)

/-- **Consistent labellings with equal codes at the coordinates not fixed by consistency and not slots of the replaced
readers have the same image** (Lemma 13.27: all other selections are forced): when every coordinate is one of the
coordinates `fix`, fixed by consistency, or a slot of a replaced reader. -/
theorem dropLab_eq_of_cons_of_agree :
    ∀ (ρ : H) (P : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (fix : ℕ → Prop),
      (∀ j, j < Expr.arity e → fix j ∨ T.FreeCoord laws mat A ρ e j ∨ DropSlot P e j) →
      ∀ ℓ ℓ' : Expr.Labels R.Perms readers e,
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ →
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers ρ e ℓ' →
        (∀ j, fix j → (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ')[j]?) →
          dropLab P e ℓ = dropLab P e ℓ'
  | ρ, _, _, _, .coupon k, fix, hcov, g, g', hc, hc', hag => by
      change g = g'
      rcases hcov 0 (by simp [Expr.arity]) with hf | ⟨-, hnat⟩ | hd
      · have e0 := hag 0 hf
        simp only [Expr.encode, List.getElem?_cons_zero, Option.some.injEq] at e0
        exact code.injective e0
      · exact (hc hnat).trans (hc' hnat).symm
      · exact hd.elim
  | _, _, _, _, .id _, fix, hcov, g, g', hc, hc', hag => by
      change g = g'
      exact hc.trans hc'.symm
  | _, P, _, _, .read a, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      change readOrIdLab (P 1) a ℓ = readOrIdLab (P 1) a ℓ'
      have h1 : ℓ.1 = ℓ'.1 := hc.trans hc'.symm
      refine readOrIdLab_congr h1 (P 1) fun hb => ?_
      rcases hcov 1 (by simp [Expr.arity]) with hf | hfree | hd
      · have e1 := hag 1 hf
        simp only [Expr.encode, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Expr.readerLetter] at e1
        exact Fin.castLE_injective (hr a) e1
      · exact absurd hfree (by simp [LiftedLetters.FreeCoord])
      · rw [hd.2] at hb
        exact absurd hb (by simp)
  | ρ, P, _, _, .comp (v := v) (w := w) f g, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      have hf : dropLab (fun i => P (i + 1)) f ℓ.2.1 = dropLab (fun i => P (i + 1)) f ℓ'.2.1 := by
        refine dropLab_eq_of_cons_of_agree ρ _ f (fun j => fix (1 + j)) (fun j hj => ?_) ℓ.2.1 ℓ'.2.1 hc.1 hc'.1
          (fun j hj => ?_)
        · rcases hcov (1 + j) (by simp only [Expr.arity]; omega) with h | h | h
          · exact Or.inl h
          · right; left
            simp only [LiftedLetters.FreeCoord] at h
            rcases h with h | ⟨-, -, h⟩ | ⟨h1, -⟩
            · omega
            · simpa using h
            · omega
          · right; right
            simp only [DropSlot] at h
            rcases h with ⟨-, -, h⟩ | ⟨h1, -⟩
            · simpa using h
            · omega
        · have e := hag (1 + j) hj
          by_cases hlt : j < Expr.arity f
          · simp only [Expr.encode] at e
            rw [LiftedLetters.getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
              LiftedLetters.getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at e
            exact e
          · rw [List.getElem?_eq_none (by rw [Expr.length_encode]; omega),
              List.getElem?_eq_none (by rw [Expr.length_encode]; omega)]
      have hg : dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2 =
          dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2 := by
        refine dropLab_eq_of_cons_of_agree ρ _ g (fun j => fix (1 + Expr.arity f + j)) (fun j hj => ?_) ℓ.2.2
          ℓ'.2.2 hc.2.1 hc'.2.1 (fun j hj => ?_)
        · rcases hcov (1 + Expr.arity f + j) (by simp only [Expr.arity]; omega) with h | h | h
          · exact Or.inl h
          · right; left
            simp only [LiftedLetters.FreeCoord] at h
            rcases h with h | ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
          · right; right
            simp only [DropSlot] at h
            rcases h with ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
        · have e := hag (1 + Expr.arity f + j) hj
          simp only [Expr.encode] at e
          have h1 := LiftedLetters.getElem?_cons_append_right (code ℓ.1) (Expr.encode code hr f ℓ.2.1)
            (Expr.encode code hr g ℓ.2.2) j
          have h2 := LiftedLetters.getElem?_cons_append_right (code ℓ'.1) (Expr.encode code hr f ℓ'.2.1)
            (Expr.encode code hr g ℓ'.2.2) j
          rw [Expr.length_encode] at h1 h2
          rw [h1, h2] at e
          exact e
      have htf : Expr.top f ℓ.2.1 = Expr.top f ℓ'.2.1 := by
        rw [← top_dropLab (fun i => P (i + 1)) f ℓ.2.1, ← top_dropLab (fun i => P (i + 1)) f ℓ'.2.1, hf]
      have htg : Expr.top g ℓ.2.2 = Expr.top g ℓ'.2.2 := by
        rw [← top_dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2,
          ← top_dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2, hg]
      have hk : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, htf, htg]
      change (ℓ.1, dropLab (fun i => P (i + 1)) f ℓ.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2) =
        (ℓ'.1, dropLab (fun i => P (i + 1)) f ℓ'.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2)
      rw [hk, hf, hg]
  | ρ, P, _, _, .tensor (u := u) (v := v) (v' := v') f g, fix, hcov, ℓ, ℓ', hc, hc', hag => by
      have hf : dropLab (fun i => P (i + 1)) f ℓ.2.1 = dropLab (fun i => P (i + 1)) f ℓ'.2.1 := by
        refine dropLab_eq_of_cons_of_agree (leftLift T.σ v' ρ) _ f (fun j => fix (1 + j)) (fun j hj => ?_) ℓ.2.1
          ℓ'.2.1 hc.1 hc'.1 (fun j hj => ?_)
        · rcases hcov (1 + j) (by simp only [Expr.arity]; omega) with h | h | h
          · exact Or.inl h
          · right; left
            simp only [LiftedLetters.FreeCoord] at h
            rcases h with h | ⟨-, -, h⟩ | ⟨h1, -⟩
            · omega
            · simpa using h
            · omega
          · right; right
            simp only [DropSlot] at h
            rcases h with ⟨-, -, h⟩ | ⟨h1, -⟩
            · simpa using h
            · omega
        · have e := hag (1 + j) hj
          by_cases hlt : j < Expr.arity f
          · simp only [Expr.encode] at e
            rw [LiftedLetters.getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt),
              LiftedLetters.getElem?_cons_append_left _ _ _ (by rw [Expr.length_encode]; exact hlt)] at e
            exact e
          · rw [List.getElem?_eq_none (by rw [Expr.length_encode]; omega),
              List.getElem?_eq_none (by rw [Expr.length_encode]; omega)]
      have hg : dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2 =
          dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2 := by
        refine dropLab_eq_of_cons_of_agree ρ _ g (fun j => fix (1 + Expr.arity f + j)) (fun j hj => ?_) ℓ.2.2
          ℓ'.2.2 hc.2.1 hc'.2.1 (fun j hj => ?_)
        · rcases hcov (1 + Expr.arity f + j) (by simp only [Expr.arity]; omega) with h | h | h
          · exact Or.inl h
          · right; left
            simp only [LiftedLetters.FreeCoord] at h
            rcases h with h | ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
          · right; right
            simp only [DropSlot] at h
            rcases h with ⟨-, h2, -⟩ | ⟨-, h⟩
            · omega
            · rwa [show 1 + Expr.arity f + j - 1 - Expr.arity f = j by omega] at h
        · have e := hag (1 + Expr.arity f + j) hj
          simp only [Expr.encode] at e
          have h1 := LiftedLetters.getElem?_cons_append_right (code ℓ.1) (Expr.encode code hr f ℓ.2.1)
            (Expr.encode code hr g ℓ.2.2) j
          have h2 := LiftedLetters.getElem?_cons_append_right (code ℓ'.1) (Expr.encode code hr f ℓ'.2.1)
            (Expr.encode code hr g ℓ'.2.2) j
          rw [Expr.length_encode] at h1 h2
          rw [h1, h2] at e
          exact e
      have htf : Expr.top f ℓ.2.1 = Expr.top f ℓ'.2.1 := by
        rw [← top_dropLab (fun i => P (i + 1)) f ℓ.2.1, ← top_dropLab (fun i => P (i + 1)) f ℓ'.2.1, hf]
      have htg : Expr.top g ℓ.2.2 = Expr.top g ℓ'.2.2 := by
        rw [← top_dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2,
          ← top_dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2, hg]
      have hk : ℓ.1 = ℓ'.1 := by rw [hc.2.2, hc'.2.2, htf, htg]
      change (ℓ.1, dropLab (fun i => P (i + 1)) f ℓ.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ.2.2) =
        (ℓ'.1, dropLab (fun i => P (i + 1)) f ℓ'.2.1, dropLab (fun i => P (i + (1 + Expr.arity f))) g ℓ'.2.2)
      rw [hk, hf, hg]

/-! ## The record over a fibre -/

attribute [local instance] SymPlGH.Evaluation.Odd.Record.Expr.labelsFintype

variable (laws mat A readers) in
/-- **The record of the expression with the readers at `Q` replaced is the sum of the records over the fibre of
`dropLab`** (Lemma 15.17: the readers of a letter sum to the identity). -/
theorem twRecord_dropReads_sum (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool)
    (E : Expr S [] []) (μ : Expr.Labels R.Perms readers (dropReads Q E)) :
    twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ =
      ∑ ℓ : Expr.Labels R.Perms readers E,
        if dropLab Q E ℓ = μ then twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ else 0 := by
  unfold twRecord twTerm
  rw [← liftTerm_dropReads_sum (R.regAlgebra laws) T.dim T.σ (T.passage laws) mat (twistedResolution R A) readers
    (T.liftedReader readers hreaders) (fun l a => T.liftedReader_sum laws readers hreaders l a) Q 1 E μ, map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · rfl
  · exact map_zero _

/-- **A labelling of the expression with the readers replaced with a nonzero record is the image of a labelling with
a nonzero record.** -/
theorem exists_lift_of_twRecord_ne_zero (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool)
    (E : Expr S [] []) (μ : Expr.Labels R.Perms readers (dropReads Q E))
    (h : twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ ≠ 0) :
    ∃ ℓ, dropLab Q E ℓ = μ ∧ twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 := by
  rw [twRecord_dropReads_sum T laws mat A readers hreaders Q E μ] at h
  by_contra hn
  exact h (Finset.sum_eq_zero fun ℓ _ => by
    split_ifs with h1
    · by_contra h2
      exact hn ⟨ℓ, h1, h2⟩
    · rfl)

/-! ## Uniqueness and the collapse -/

/-- **Images agreeing with a tuple**: the images under `dropLab` of the labellings agreeing with the tuple at the
coordinates `ps`. -/
def DropAgreesL (Q : ℕ → Bool) (E : Expr S [] []) (ps : List ℕ) (y : List (Fin d))
    (μ : Expr.Labels R.Perms readers (dropReads Q E)) : Prop :=
  ∃ ℓ, dropLab Q E ℓ = μ ∧ Agrees code hr E ℓ ps y

/-- Off `Q`, labellings with the same image have the same codes. -/
theorem getElem?_encode_eq_of_dropLab_eq :
    ∀ (Q : ℕ → Bool) {u v : List (Fin n)} (e : Expr S u v) (ℓ ℓ' : Expr.Labels R.Perms readers e),
      dropLab Q e ℓ = dropLab Q e ℓ' → ∀ j, ¬ DropSlot Q e j →
        (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ')[j]?
  | _, _, _, .coupon _, ℓ, ℓ', h, _, _ => by
      change ℓ = ℓ' at h
      rw [h]
  | _, _, _, .id _, ℓ, ℓ', h, _, _ => by
      change ℓ = ℓ' at h
      rw [h]
  | Q, _, _, .read a, ℓ, ℓ', h, j, hj => by
      change readOrIdLab (Q 1) a ℓ = readOrIdLab (Q 1) a ℓ' at h
      change [code ℓ.1, Expr.readerLetter hr ℓ.2][j]? = [code ℓ'.1, Expr.readerLetter hr ℓ'.2][j]?
      have hj' : j = 1 → Q 1 = false := fun h1 => by
        cases hq : Q 1
        · rfl
        · exact absurd ⟨h1, hq⟩ hj
      revert h hj'
      generalize Q 1 = b
      cases b with
      | true =>
        intro h hj'
        change ℓ.1 = ℓ'.1 at h
        rcases j with _ | _ | j
        · simp [h]
        · exact absurd (hj' rfl) (by simp)
        · simp
      | false =>
        intro h _
        change ℓ = ℓ' at h
        rw [h]
  | Q, _, _, .comp f g, ℓ, ℓ', h, j, hj => by
      change (ℓ.1, dropLab (fun i => Q (i + 1)) f ℓ.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2) =
        (ℓ'.1, dropLab (fun i => Q (i + 1)) f ℓ'.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ'.2.2) at h
      have h1 : ℓ.1 = ℓ'.1 := (Prod.mk.inj h).1
      have hf : dropLab (fun i => Q (i + 1)) f ℓ.2.1 = dropLab (fun i => Q (i + 1)) f ℓ'.2.1 :=
        (Prod.mk.inj (Prod.mk.inj h).2).1
      have hg : dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2 =
          dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ'.2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
      change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[j]? =
        (code ℓ'.1 :: (Expr.encode code hr f ℓ'.2.1 ++ Expr.encode code hr g ℓ'.2.2))[j]?
      rcases j with _ | k
      · simp [h1]
      · simp only [List.getElem?_cons_succ]
        by_cases hk : k < Expr.arity f
        · rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hk),
            List.getElem?_append_left (by rw [Expr.length_encode]; exact hk)]
          refine getElem?_encode_eq_of_dropLab_eq _ f _ _ hf k fun hd => hj (Or.inl ⟨by omega, by omega, ?_⟩)
          simpa using hd
        · rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega),
            List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
            Expr.length_encode]
          refine getElem?_encode_eq_of_dropLab_eq _ g _ _ hg _ fun hd => hj (Or.inr ⟨by omega, ?_⟩)
          rwa [show k + 1 - 1 - Expr.arity f = k - Expr.arity f by omega]
  | Q, _, _, .tensor f g, ℓ, ℓ', h, j, hj => by
      change (ℓ.1, dropLab (fun i => Q (i + 1)) f ℓ.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2) =
        (ℓ'.1, dropLab (fun i => Q (i + 1)) f ℓ'.2.1, dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ'.2.2) at h
      have h1 : ℓ.1 = ℓ'.1 := (Prod.mk.inj h).1
      have hf : dropLab (fun i => Q (i + 1)) f ℓ.2.1 = dropLab (fun i => Q (i + 1)) f ℓ'.2.1 :=
        (Prod.mk.inj (Prod.mk.inj h).2).1
      have hg : dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ.2.2 =
          dropLab (fun i => Q (i + (1 + Expr.arity f))) g ℓ'.2.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
      change (code ℓ.1 :: (Expr.encode code hr f ℓ.2.1 ++ Expr.encode code hr g ℓ.2.2))[j]? =
        (code ℓ'.1 :: (Expr.encode code hr f ℓ'.2.1 ++ Expr.encode code hr g ℓ'.2.2))[j]?
      rcases j with _ | k
      · simp [h1]
      · simp only [List.getElem?_cons_succ]
        by_cases hk : k < Expr.arity f
        · rw [List.getElem?_append_left (by rw [Expr.length_encode]; exact hk),
            List.getElem?_append_left (by rw [Expr.length_encode]; exact hk)]
          refine getElem?_encode_eq_of_dropLab_eq _ f _ _ hf k fun hd => hj (Or.inl ⟨by omega, by omega, ?_⟩)
          simpa using hd
        · rw [List.getElem?_append_right (by rw [Expr.length_encode]; omega),
            List.getElem?_append_right (by rw [Expr.length_encode]; omega), Expr.length_encode,
            Expr.length_encode]
          refine getElem?_encode_eq_of_dropLab_eq _ g _ _ hg _ fun hd => hj (Or.inr ⟨by omega, ?_⟩)
          rwa [show k + 1 - 1 - Expr.arity f = k - Expr.arity f by omega]

/-- **Agreement at coordinates off `Q` is constant on the fibres of `dropLab`.** -/
theorem agrees_of_dropLab_eq (Q : ℕ → Bool) (E : Expr S [] []) {ps : List ℕ} (hQ : ∀ p ∈ ps, Q p = false)
    (y : List (Fin d)) {ℓ ℓ' : Expr.Labels R.Perms readers E} (h : dropLab Q E ℓ = dropLab Q E ℓ')
    (ha : Agrees code hr E ℓ ps y) : Agrees code hr E ℓ' ps y := by
  unfold Agrees at ha ⊢
  refine forall₂_imp_of_mem_left (fun p t hp ht => ?_) ha
  rw [← getElem?_encode_eq_of_dropLab_eq code hr Q E ℓ ℓ' h p fun hd => by
    have := DropSlot.mem Q E p hd; rw [hQ p hp] at this; exact absurd this (by simp)]
  exact ht

variable {code hr} in
/-- Codes agreeing with two lists at the same coordinates agree with each other there. -/
theorem getElem?_eq_of_agrees {u v : List (Fin n)} {e : Expr S u v} {ℓ ℓ' : Expr.Labels R.Perms readers e}
    {ps : List ℕ} {y : List (Fin d)} (h : Agrees code hr e ℓ ps y) (h' : Agrees code hr e ℓ' ps y) :
    ∀ j ∈ ps, (Expr.encode code hr e ℓ)[j]? = (Expr.encode code hr e ℓ')[j]? := fun j hj => by
  obtain ⟨b, hb, hb'⟩ := LiftedLetters.getElem?_eq_of_forall₂ h h' j hj
  rw [hb, hb']

/-- **Two images agreeing with a tuple, with nonzero records, are equal** (Lemma 14.36 at the root, with the colour
readers replaced; Sections 12 and 14): every coordinate of the closed expression is a variable of the text, a turn
coordinate pinned at the labellings agreeing with the tuple with a nonzero record (`hpin`), fixed by consistency, or a
slot of a replaced reader. -/
theorem dropLab_eq_of_twRecord_ne_zero (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps ws : List ℕ)
    (hQ : ∀ p ∈ ps, Q p = false) (y τ : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ j ∈ ws) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        Agrees code hr E ℓ ws τ)
    (μ μ' : Expr.Labels R.Perms readers (dropReads Q E)) (hμ : DropAgreesL code hr Q E ps y μ)
    (hμ' : DropAgreesL code hr Q E ps y μ')
    (h0 : twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ ≠ 0)
    (h0' : twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ' ≠ 0) :
    μ = μ' := by
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E μ h0
  obtain ⟨ℓ', rfl, hℓ'⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E μ' h0'
  obtain ⟨ℓ₁, h1, ha1⟩ := hμ
  obtain ⟨ℓ₂, h2, ha2⟩ := hμ'
  have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1 ha1
  have ha' : Agrees code hr E ℓ' ps y := agrees_of_dropLab_eq code hr Q E hQ y h2 ha2
  have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
  have hc' := (T.cons_of_twRecord_ne_zero hA hT E ℓ' hℓ').1
  refine dropLab_eq_of_cons_of_agree T code hr 1 Q E (fun j => j ∈ ps ∨ j ∈ ws) hcover ℓ ℓ' hc hc' ?_
  rintro j (hj | hj)
  · exact getElem?_eq_of_agrees ha ha' j hj
  · exact getElem?_eq_of_agrees (hpin ℓ hc ha hℓ) (hpin ℓ' hc' ha' hℓ') j hj

/-- **A sum over the points satisfying a predicate of a function vanishing at every other such point is the value at
the point.** -/
theorem sum_ite_eq_of_unique {α M : Type} [Fintype α] [AddCommMonoid M] (p : α → Prop) (f : α → M) (a : α)
    (ha : p a) (huniq : ∀ b, p b → f b ≠ 0 → b = a) : (∑ b, if p b then f b else 0) = f a := by
  rw [Finset.sum_eq_single a (fun b _ hb => by
    split_ifs with hp
    · by_contra hf
      exact hb (huniq b hp hf)
    · rfl) (fun h => absurd (Finset.mem_univ a) h)]
  exact ite_eq_left_iff.mpr fun h => absurd ha h

/-- **The sum of the records over the images agreeing with a tuple is the record at the image of the labelling of the
root** (Lemma 14.36 at the root, with the colour readers replaced): at a consistent labelling of the root agreeing with
the tuple at the variables and with the pinned turns, under the hypotheses of `dropLab_eq_of_twRecord_ne_zero`. -/
theorem sum_dropAgreesL_twRecord_eq (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps ws : List ℕ)
    (hQ : ∀ p ∈ ps, Q p = false) (y τ : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ j ∈ ws) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        Agrees code hr E ℓ ws τ)
    (ℓ₀ : Expr.Labels R.Perms readers E)
    (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀)
    (hy₀ : Agrees code hr E ℓ₀ ps y) (hτ₀ : Agrees code hr E ℓ₀ ws τ) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) =
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) := by
  refine sum_ite_eq_of_unique _ _ _ ⟨ℓ₀, rfl, hy₀⟩ fun μ hμ h0 => ?_
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E μ h0
  obtain ⟨ℓ₁, h1, ha1⟩ := hμ
  have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1 ha1
  have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
  refine dropLab_eq_of_cons_of_agree T code hr 1 Q E (fun j => j ∈ ps ∨ j ∈ ws) hcover ℓ ℓ₀ hc hc₀ ?_
  rintro j (hj | hj)
  · exact getElem?_eq_of_agrees ha hy₀ j hj
  · exact getElem?_eq_of_agrees (hpin ℓ hc ha hℓ) hτ₀ j hj

/-- **The sum of the records over the images agreeing with a tuple does not vanish exactly when the record at the image
of the labelling of the root does not vanish.** -/
theorem sum_dropAgreesL_twRecord_ne_zero_iff (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps ws : List ℕ)
    (hQ : ∀ p ∈ ps, Q p = false) (y τ : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ j ∈ ws) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        Agrees code hr E ℓ ws τ)
    (ℓ₀ : Expr.Labels R.Perms readers E)
    (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀)
    (hy₀ : Agrees code hr E ℓ₀ ps y) (hτ₀ : Agrees code hr E ℓ₀ ws τ) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) ≠ 0 ↔
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) ≠ 0 := by
  rw [sum_dropAgreesL_twRecord_eq T code hr hA hT hreaders Q E ps ws hQ y τ hcover hpin ℓ₀ hc₀ hy₀ hτ₀]

/-- **The sum of the records over the images agreeing with a tuple is the record at the image of the labelling of the
root, with pinned codes** (Lemma 14.36 at the root, with the colour readers replaced): as
`sum_dropAgreesL_twRecord_eq`, the pinned turns given by a predicate `pin` and their codes `val`. -/
theorem sum_dropAgreesL_twRecord_eq_pin (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps : List ℕ)
    (pin : ℕ → Prop) (val : ℕ → Option (Fin d)) (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ pin j) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        ∀ j, pin j → (Expr.encode code hr E ℓ)[j]? = val j)
    (ℓ₀ : Expr.Labels R.Perms readers E)
    (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀)
    (hy₀ : Agrees code hr E ℓ₀ ps y) (hτ₀ : ∀ j, pin j → (Expr.encode code hr E ℓ₀)[j]? = val j) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) =
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) := by
  refine sum_ite_eq_of_unique _ _ _ ⟨ℓ₀, rfl, hy₀⟩ fun μ hμ h0 => ?_
  obtain ⟨ℓ, rfl, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E μ h0
  obtain ⟨ℓ₁, h1, ha1⟩ := hμ
  have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1 ha1
  have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
  refine dropLab_eq_of_cons_of_agree T code hr 1 Q E (fun j => j ∈ ps ∨ pin j) hcover ℓ ℓ₀ hc hc₀ ?_
  rintro j (hj | hj)
  · exact getElem?_eq_of_agrees ha hy₀ j hj
  · rw [hpin ℓ hc ha hℓ j hj, hτ₀ j hj]

/-- **The pinned form of `sum_dropAgreesL_twRecord_ne_zero_iff`.** -/
theorem sum_dropAgreesL_twRecord_ne_zero_iff_pin (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps : List ℕ)
    (pin : ℕ → Prop) (val : ℕ → Option (Fin d)) (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ pin j) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        ∀ j, pin j → (Expr.encode code hr E ℓ)[j]? = val j)
    (ℓ₀ : Expr.Labels R.Perms readers E)
    (hc₀ : R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀)
    (hy₀ : Agrees code hr E ℓ₀ ps y) (hτ₀ : ∀ j, pin j → (Expr.encode code hr E ℓ₀)[j]? = val j) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) ≠ 0 ↔
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) ≠ 0 := by
  rw [sum_dropAgreesL_twRecord_eq_pin T code hr hA hT hreaders Q E ps pin val hQ y hcover hpin ℓ₀ hc₀ hy₀ hτ₀]

/-- **The pinned iff form with the consistency of the labelling of the root read off any consistent labelling agreeing
with the tuple** (the labelling of the root is consistent when some consistent labelling reads the tuple). -/
theorem sum_dropAgreesL_twRecord_ne_zero_iff_pin' (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps : List ℕ)
    (pin : ℕ → Prop) (val : ℕ → Option (Fin d)) (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ pin j) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (hpin : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        ∀ j, pin j → (Expr.encode code hr E ℓ)[j]? = val j)
    (ℓ₀ : Expr.Labels R.Perms readers E)
    (hc₀ : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀)
    (hy₀ : Agrees code hr E ℓ₀ ps y) (hτ₀ : ∀ j, pin j → (Expr.encode code hr E ℓ₀)[j]? = val j) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) ≠ 0 ↔
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) ≠ 0 := by
  constructor
  · intro h
    obtain ⟨μ, -, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hd : DropAgreesL code hr Q E ps y μ
    · rw [if_pos hd] at hμ
      obtain ⟨ℓ, rfl, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E _ hμ
      obtain ⟨ℓ₁, h1, ha1⟩ := hd
      have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1 ha1
      have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
      rwa [sum_dropAgreesL_twRecord_eq_pin T code hr hA hT hreaders Q E ps pin val hQ y hcover hpin ℓ₀
        (hc₀ ℓ hc ha) hy₀ hτ₀] at h
    · rw [if_neg hd] at hμ
      exact absurd rfl hμ
  · intro h
    obtain ⟨ℓ, h1, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E _ h
    have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1.symm hy₀
    have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
    rwa [sum_dropAgreesL_twRecord_eq_pin T code hr hA hT hreaders Q E ps pin val hQ y hcover hpin ℓ₀
      (hc₀ ℓ hc ha) hy₀ hτ₀]

/-- **The sum of the records over the images agreeing with a tuple does not vanish exactly when the record at the image
of the labelling of the root does not vanish** (Lemma 14.36 at the root, with the colour readers replaced): when no
variable is a coordinate of `Q`, every coordinate is a variable, a pinned coordinate, fixed by consistency or the slot
of a replaced reader, the labelling of the root reads the tuple, and every consistent labelling reading the tuple with
a nonzero record makes the labelling of the root consistent and has its codes at the pinned coordinates. -/
theorem sum_dropAgreesL_twRecord_ne_zero_iff_root (hA : TwistLaws R A act) (hT : TwistsLetters A T laws)
    (hreaders : ∀ l a, R.readerCount (T.lo l a) = readers a) (Q : ℕ → Bool) (E : Expr S [] []) (ps : List ℕ)
    (pin : ℕ → Prop) (hQ : ∀ p ∈ ps, Q p = false) (y : List (Fin d))
    (hcover : ∀ j, j < Expr.arity E → (j ∈ ps ∨ pin j) ∨ T.FreeCoord laws mat A 1 E j ∨ DropSlot Q E j)
    (ℓ₀ : Expr.Labels R.Perms readers E) (hy₀ : Agrees code hr E ℓ₀ ps y)
    (hroot : ∀ ℓ, R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ →
      Agrees code hr E ℓ ps y → twRecord R laws T mat A readers (T.liftedReader readers hreaders) E ℓ ≠ 0 →
        R.LiftConsistentNode laws T.dim T.σ (T.passage laws) mat A act readers 1 E ℓ₀ ∧
          ∀ j, pin j → (Expr.encode code hr E ℓ)[j]? = (Expr.encode code hr E ℓ₀)[j]?) :
    (∑ μ : Expr.Labels R.Perms readers (dropReads Q E), if DropAgreesL code hr Q E ps y μ then
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ else 0) ≠ 0 ↔
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) (dropLab Q E ℓ₀) ≠ 0 := by
  -- a contributing image is the image of the labelling of the root
  have huniq : ∀ μ, DropAgreesL code hr Q E ps y μ →
      twRecord R laws T mat A readers (T.liftedReader readers hreaders) (dropReads Q E) μ ≠ 0 →
        μ = dropLab Q E ℓ₀ := fun μ hμ h0 => by
    obtain ⟨ℓ, rfl, hℓ⟩ := exists_lift_of_twRecord_ne_zero T hreaders Q E μ h0
    obtain ⟨ℓ₁, h1, ha1⟩ := hμ
    have ha : Agrees code hr E ℓ ps y := agrees_of_dropLab_eq code hr Q E hQ y h1 ha1
    have hc := (T.cons_of_twRecord_ne_zero hA hT E ℓ hℓ).1
    obtain ⟨hc₀, hp⟩ := hroot ℓ hc ha hℓ
    refine dropLab_eq_of_cons_of_agree T code hr 1 Q E (fun j => j ∈ ps ∨ pin j) hcover ℓ ℓ₀ hc hc₀ ?_
    rintro j (hj | hj)
    · exact getElem?_eq_of_agrees ha hy₀ j hj
    · exact hp j hj
  rw [sum_ite_eq_of_unique _ _ _ ⟨ℓ₀, rfl, hy₀⟩ huniq]

end LiftedDrop

end SymPlGH.Paper.Section14Record
