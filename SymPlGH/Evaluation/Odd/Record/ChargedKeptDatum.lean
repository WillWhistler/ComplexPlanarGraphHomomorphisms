module

public import SymPlGH.Evaluation.Odd.Record.ChargedRoot
public import SymPlGH.Evaluation.Odd.Record.KeptLetters

/-!
# The charged datum read at the letters of charge `±1`

Lemma 15.17 (every physical leg is expanded by bounded words on V and V^v, which replaces every edge
by a word of pairs V^v (x) V and V (x) V^v), Theorem 15.1, Lemmas 13.19, 13.25, 13.27 and 17.24.

The leg expansion keeps only the letters `l(s, ±1)` (`Charged.IsKeptD`): the record datum built from the charged datum
uses its passages, readers, cups and caps at these letters alone, and its coupons. So the laws asked of the charged
datum on a resolved frame are those of the charged datum read at the kept letters
(`chargedResolvedDataK`): every letter is read at its kept proxy (`Charged.keptProxy`: the letter itself when its
charge is `±1`, the letter `l(s, 1)` of its shore otherwise), with the passages, sorts and readers of the proxy, and
the cups and caps of the letters of the other charges zero. Its laws need the readers right linear only at the kept
letters (`chargedResolvedDataK_laws_at`), and follow from the laws of the charged datum when these hold
(`chargedResolvedDataK_laws_of`). Its entries are those of the charged datum together with `0`
(`chargedResolvedDataK_entries`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix SymPlGH.Evaluation.Frames SymPlGH.Even.Record
open SymPlGH.CopyPartition SymPlGH.TwoSorted
open SymPlGH.Evaluation.Odd.Record.ExpansionCoupons ChargedFrame
open scoped Kronecker

namespace Charged

variable (N : ℕ) [NeZero N]

/-- **The kept proxy of a degree letter**: the letter itself when its charge is `±1`, the letter `l(s, 1)` of its
shore otherwise. -/
@[irreducible] def keptProxy (a : Fin (dLetters N)) : Fin (dLetters N) :=
  if IsKeptD N a then a else dletter N (dletterEquiv N a).1 Degree.one

/-- The proxy of a kept letter is the letter. -/
theorem keptProxy_of_kept {a : Fin (dLetters N)} (h : IsKeptD N a) : keptProxy N a = a := by
  unfold keptProxy
  exact ite_eq_left h

/-- The kept proxy of a letter is kept. -/
theorem isKeptD_keptProxy (a : Fin (dLetters N)) : IsKeptD N (keptProxy N a) := by
  unfold keptProxy
  split
  · next h => exact h
  · exact isKeptD_one N _

end Charged

/-- **The right linearity of the opened readers at the letters of a set** (Lemmas 13.19 and 13.23). -/
def _root_.SymPlGH.Even.Record.PointReadersRightOn {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ} {k : ℕ}
    {Fr : ResolvedFrame (SlotPerm slots) k} {letters : ℕ} {dim : Fin letters → ℕ} (Lt : ResolvedLetters Fr letters dim)
    {letterSort : Fin letters → σ} (pts : ∀ a, SortPoints Fr (letterSort a))
    (rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))) (S : Fin letters → Prop) : Prop :=
  ∀ a, S a → ∀ i, pointReaders Fr pts rd a i * rightActThrough Fr.mul (Lt.pass a)ᴴ =
    rightActThrough Fr.mul (Lt.pass a)ᴴ * (pointReaders Fr pts rd a i ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))

/-- Right linear readers are right linear at the letters of every set. -/
theorem _root_.SymPlGH.Even.Record.PointReadersRight.on {σ : Type} [Fintype σ] [DecidableEq σ] {slots : σ → ℕ}
    {k : ℕ} {Fr : ResolvedFrame (SlotPerm slots) k} {letters : ℕ} {dim : Fin letters → ℕ}
    {Lt : ResolvedLetters Fr letters dim} {letterSort : Fin letters → σ} {pts : ∀ a, SortPoints Fr (letterSort a)}
    {rd : ∀ a, ResolvedReader (pts a) (Fin (dim a))} (h : PointReadersRight Lt pts rd) (S : Fin letters → Prop) :
    PointReadersRightOn Lt pts rd S :=
  fun a _ i => h a i

/-- The passage through a word depends only on the passages through its letters. -/
theorem wordC_congr {n : ℕ} {dim : Fin n → ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {𝕜 : Type} [CommRing 𝕜]
    {c c' : ∀ a, Matrix (Fin (dim a) × Λ) (Λ × Fin (dim a)) 𝕜} :
    ∀ (w : List (Fin n)), (∀ b ∈ w, c b = c' b) → wordC c w = wordC c' w
  | [], _ => rfl
  | a :: w, h => by
    have ha := h a List.mem_cons_self
    have hw := wordC_congr w fun b hb => h b (List.mem_cons_of_mem a hb)
    simp only [wordC, ha, hw]

variable (N : ℕ) [NeZero N] {q : ℕ} (Pr : Presentation q q) (Res : ResiduePalette Pr) {σ : Type} [Fintype σ]
  [DecidableEq σ] {slots : σ → ℕ} {k : ℕ} (fields : ∀ s, Fin (shoreFields Pr s).length → Fin q → ℂ)
  (block : Bool → Fin q → Fin q → ℂ) (invRoot : ℂ) (seed : Bool → Fin q → ℂ) (letterSort : Fin (2 * N) → σ)

/-- **The inputs of the charged datum read at the kept letters**: the inputs `chargedResolvedInputs` with the sort and
the readers of every letter those of its kept proxy, and the cups and caps of the letters of the other charges
zero. -/
def chargedResolvedInputsK (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) →
      Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ) :
    ResolvedRecordInputs slots k (Charged.dLetters N) (fun _ => q) (Charged.ddual N) :=
  { chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader with
    letterSort := fun a => letterSort (Charged.chargeOf N (Charged.keptProxy N a))
    reader := fun a => reader (Charged.chargeOf N (Charged.keptProxy N a))
    cup := fun a => if Charged.IsKeptD N a then
      (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader).cup a else 0
    cap := fun a => if Charged.IsKeptD N a then
      (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort reader).cap a else 0 }

/-- **The charged datum read at the kept letters** on a resolved frame, rooted at `h` and read at `e`: the passages of
every letter those of its kept proxy. -/
abbrev chargedResolvedDataK (Fr : ResolvedFrame (SlotPerm slots) k) (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
    (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
    (h e : Fin k → ℂ) : ComplexRecordData :=
  resolvedData Fr (Lt.pullback fun a => Charged.chargeOf N (Charged.keptProxy N a))
    ((chargedResolvedInputsK N Pr Res fields block invRoot seed letterSort reader).withRootReading Fr h e)

section Resolved

variable {Fr : ResolvedFrame (SlotPerm slots) k} (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (pts : ∀ a, SortPoints Fr (letterSort a)) (rd : ∀ a, ResolvedReader (pts a) (Fin q))

/-- **The laws of the charged datum read at the kept letters** (Theorems 15.1 and 14.1,
Lemmas 13.19, 13.23, 13.25, 13.27 and 17.24), rooted at
a central idempotent `h` over the minimal central idempotent `e` at which it is read: the duals of the charged letters
are the mates and the opened readers of the points are right linear at the letters of charge `±1`. -/
theorem chargedResolvedDataK_laws_at (mates : Lt.Mates (Charged.dual N) (fun _ => rfl))
    (right : PointReadersRightOn Lt pts rd (Charged.IsKept N)) (h e : Fin k → ℂ)
    (hhc : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral h)
    (hhi : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod h h = h)
    (hhe : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod h e = e)
    (hc : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral e)
    (hi : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).prod e e = e) (h0 : e ≠ 0)
    (hmin : ∀ z, (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h
      e).IsCentral z → ∃ c : ℂ, (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt
        (pointReaders Fr pts rd) h e).prod z e = c • e) :
    (chargedResolvedDataK N Pr Res fields block invRoot seed letterSort Fr Lt (pointReaders Fr pts rd) h e).Laws := by
  set I := (chargedResolvedInputsK N Pr Res fields block invRoot seed letterSort
    (pointReaders Fr pts rd)).withRootReading Fr h e with hI
  set Ld := Lt.pullback fun a => Charged.chargeOf N (Charged.keptProxy N a)
  set Lc := Lt.pullback (Charged.chargeOf N)
  have rr := ComplexRecordData.rootReadingLaws_at (resolvedReferenceLaws Fr Ld I) hhc hhi hhe hc hi h0 hmin rfl rfl
  have cups := chargedResolvedInputs_cups N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)
  have caps := chargedResolvedInputs_caps N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)
  have mates' : Lc.Mates (Charged.ddual N) (fun _ => rfl) := mates.pullback _ (Charged.chargeOf_ddual N)
  have hpass : ∀ a, Charged.IsKeptD N a → Ld.pass a = Lc.pass a := fun a ha => by
    show Lt.pass (Charged.chargeOf N (Charged.keptProxy N a)) = Lt.pass (Charged.chargeOf N a)
    rw [Charged.keptProxy_of_kept N ha]
  refine resolvedData_laws Fr Ld I (resolvedReader_laws Ld I (fun a => pts (Charged.chargeOf N (Charged.keptProxy N a)))
      (fun a => rd (Charged.chargeOf N (Charged.keptProxy N a)))
      fun a i => right (Charged.chargeOf N (Charged.keptProxy N a)) (Charged.isKeptD_keptProxy N a) i)
    { cup_natural := ?_
      cap_natural := ?_
      root_central := rr.1
      root_idem := rr.2.1
      reading_mul := rr.2.2.1
      reading_unit := rr.2.2.2.1
      reading_star := rr.2.2.2.2.1
      reading_root := rr.2.2.2.2.2 }
  · rintro a ⟨u, ⟨⟩⟩ ⟨⟨y₁, ⟨y₂, ⟨⟩⟩⟩, v⟩
    by_cases ha : Charged.IsKeptD N a
    · have hw : wordC Ld.pass [a, Charged.ddual N a] = wordC Lc.pass [a, Charged.ddual N a] :=
        wordC_congr _ fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hpass b ha
          · rcases List.mem_singleton.mp hb with rfl
            exact hpass _ (Charged.isKeptD_ddual ha)
      have hc' := Lc.cup_natural_apply mates'
        (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)).cup cups a u y₁
        y₂ v
      show ∑ x, wordC Ld.pass [a, Charged.ddual N a] ((y₁, (y₂, ())), v) (u, x) *
          (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cup a else 0) x () =
        ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cup a else 0) (y₁, (y₂, ())) y * wordC Ld.pass [] (y, v) (u, ())
      rw [ite_eq_left ha, hw]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
      exact hc'
    · show ∑ x, wordC Ld.pass [a, Charged.ddual N a] ((y₁, (y₂, ())), v) (u, x) *
          (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cup a else 0) x () =
        ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cup a else 0) (y₁, (y₂, ())) y * wordC Ld.pass [] (y, v) (u, ())
      rw [ite_eq_right ha]
      simp
  · rintro a ⟨u, ⟨z', ⟨z, ⟨⟩⟩⟩⟩ ⟨⟨⟩, v⟩
    by_cases ha : Charged.IsKeptD N a
    · have hw : wordC Ld.pass [Charged.ddual N a, a] = wordC Lc.pass [Charged.ddual N a, a] :=
        wordC_congr _ fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hpass _ (Charged.isKeptD_ddual ha)
          · rcases List.mem_singleton.mp hb with rfl
            exact hpass b ha
      have hc' := Lc.cap_natural_apply mates'
        (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort (pointReaders Fr pts rd)).cap caps a u z'
        z v
      show ∑ x, wordC Ld.pass [] ((), v) (u, x) *
          (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cap a else 0) x (z', (z, ())) =
        ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cap a else 0) () y *
          wordC Ld.pass [Charged.ddual N a, a] (y, v) (u, (z', (z, ())))
      rw [ite_eq_left ha, hw]
      simp only [Fintype.sum_prod_type, Fintype.sum_unique]
      exact hc'
    · show ∑ x, wordC Ld.pass [] ((), v) (u, x) *
          (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cap a else 0) x (z', (z, ())) =
        ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
            (pointReaders Fr pts rd)).cap a else 0) () y *
          wordC Ld.pass [Charged.ddual N a, a] (y, v) (u, (z', (z, ())))
      rw [ite_eq_right ha]
      simp

end Resolved

section Readers

variable {Fr : ResolvedFrame (SlotPerm slots) k} (Lt : ResolvedLetters Fr (2 * N) (fun _ => q))
  (reader : (a : Fin (2 * N)) → Fin (slots (letterSort a)) → Matrix (Fin k × Fin q) (Fin k × Fin q) ℂ)
  (h e : Fin k → ℂ)

/-- **The laws of the charged datum read at the kept letters from those of the charged datum**: every law at a letter
is the law at its kept proxy, the cups and caps of the letters of the other charges being zero. -/
theorem chargedResolvedDataK_laws_of
    (claws : (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).Laws) :
    (chargedResolvedDataK N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).Laws := by
  set Ld := Lt.pullback fun a => Charged.chargeOf N (Charged.keptProxy N a)
  set Lc := Lt.pullback (Charged.chargeOf N)
  have hpass : ∀ a, Charged.IsKeptD N a → Ld.pass a = Lc.pass a := fun a ha => by
    show Lt.pass (Charged.chargeOf N (Charged.keptProxy N a)) = Lt.pass (Charged.chargeOf N a)
    rw [Charged.keptProxy_of_kept N ha]
  exact
  { mul_assoc := claws.mul_assoc
    unit_mul := claws.unit_mul
    mul_unit := claws.mul_unit
    special := claws.special
    frobenius := claws.frobenius
    slotAction_one := claws.slotAction_one
    slotAction_mul := claws.slotAction_mul
    slotAction_unitary := claws.slotAction_unitary
    slotAction_mul_hom := claws.slotAction_mul_hom
    slotAction_unit := claws.slotAction_unit
    pi_orth := claws.pi_orth
    pi_complete := claws.pi_complete
    passage_unitary_left := fun a => claws.passage_unitary_left (Charged.keptProxy N a)
    passage_unitary_right := fun a => claws.passage_unitary_right (Charged.keptProxy N a)
    passage_mul := fun a => claws.passage_mul (Charged.keptProxy N a)
    passage_unit := fun a => claws.passage_unit (Charged.keptProxy N a)
    passage_slotAction := fun a => claws.passage_slotAction (Charged.keptProxy N a)
    reader_left := fun a => claws.reader_left (Charged.keptProxy N a)
    reader_right := fun a => claws.reader_right (Charged.keptProxy N a)
    reader_herm := fun a => claws.reader_herm (Charged.keptProxy N a)
    reader_orth := fun a => claws.reader_orth (Charged.keptProxy N a)
    reader_sum := fun a => claws.reader_sum (Charged.keptProxy N a)
    reader_slotAction := fun a => claws.reader_slotAction (Charged.keptProxy N a)
    cup_natural := fun a p r => by
      by_cases ha : Charged.IsKeptD N a
      · have hw : wordC Ld.pass [a, Charged.ddual N a] = wordC Lc.pass [a, Charged.ddual N a] :=
          wordC_congr _ fun b hb => by
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hpass b ha
            · rcases List.mem_singleton.mp hb with rfl
              exact hpass _ (Charged.isKeptD_ddual ha)
        show ∑ x, wordC Ld.pass [a, Charged.ddual N a] r (p.1, x) *
            (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cup a else 0) x p.2 =
          ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cup a else 0) r.1 y * wordC Ld.pass [] (y, r.2) p
        rw [ite_eq_left ha, hw]
        exact claws.cup_natural a p r
      · show ∑ x, wordC Ld.pass [a, Charged.ddual N a] r (p.1, x) *
            (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cup a else 0) x p.2 =
          ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cup a else 0) r.1 y * wordC Ld.pass [] (y, r.2) p
        rw [ite_eq_right ha]
        exact (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ rfl).trans
          (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left rfl _).symm
    cap_natural := fun a p r => by
      by_cases ha : Charged.IsKeptD N a
      · have hw : wordC Ld.pass [Charged.ddual N a, a] = wordC Lc.pass [Charged.ddual N a, a] :=
          wordC_congr _ fun b hb => by
            rcases List.mem_cons.mp hb with rfl | hb
            · exact hpass _ (Charged.isKeptD_ddual ha)
            · rcases List.mem_singleton.mp hb with rfl
              exact hpass b ha
        show ∑ x, wordC Ld.pass [] r (p.1, x) *
            (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cap a else 0) x p.2 =
          ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cap a else 0) r.1 y * wordC Ld.pass [Charged.ddual N a, a] (y, r.2) p
        rw [ite_eq_left ha, hw]
        exact claws.cap_natural a p r
      · show ∑ x, wordC Ld.pass [] r (p.1, x) *
            (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cap a else 0) x p.2 =
          ∑ y, (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
              reader).cap a else 0) r.1 y * wordC Ld.pass [Charged.ddual N a, a] (y, r.2) p
        rw [ite_eq_right ha]
        exact (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_right _ rfl).trans
          (Finset.sum_eq_zero fun _ _ => mul_eq_zero_of_left rfl _).symm
    root_central := claws.root_central
    root_idem := claws.root_idem
    reading_mul := claws.reading_mul
    reading_unit := claws.reading_unit
    reading_star := claws.reading_star
    reading_root := claws.reading_root }

/-- **The entries of the charged datum read at the kept letters** are entries of the charged datum or `0`. -/
theorem chargedResolvedDataK_entries (z : ℂ)
    (hz : z ∈ (chargedResolvedDataK N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries) :
    z ∈ (chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).entries ∨ z = 0 := by
  set C := chargedResolvedData N Pr Res fields block invRoot seed letterSort Fr Lt reader h e
  unfold ComplexRecordData.entries at hz
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
  rcases hz with ((((((((⟨p, rfl⟩ | ⟨i, rfl⟩) | ⟨p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨a, i, p, rfl⟩) | ⟨c, p, rfl⟩) |
    ⟨a, p, rfl⟩) | ⟨a, p, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · exact Or.inl (C.mul_mem p.1 p.2)
  · exact Or.inl (C.unit_mem i)
  · exact Or.inl (C.slotAction_mem p.1 p.2.1 p.2.2)
  · exact Or.inl (C.passage_mem (Charged.keptProxy N a) p.1 p.2)
  · exact Or.inl (C.reader_mem (Charged.keptProxy N a) i p.1 p.2)
  · exact Or.inl (C.coupon_mem c p.1 p.2)
  · by_cases ha : Charged.IsKeptD N a
    · left
      have e1 : (chargedResolvedDataK N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).cup a p.1 p.2 =
          C.cup a p.1 p.2 := by
        show (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
          reader).cup a else 0) p.1 p.2 = _
        rw [ite_eq_left ha]
        rfl
      rw [e1]
      exact C.cup_mem a p.1 p.2
    · right
      show (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
        reader).cup a else 0) p.1 p.2 = 0
      rw [ite_eq_right ha]
      rfl
  · by_cases ha : Charged.IsKeptD N a
    · left
      have e1 : (chargedResolvedDataK N Pr Res fields block invRoot seed letterSort Fr Lt reader h e).cap a p.1 p.2 =
          C.cap a p.1 p.2 := by
        show (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
          reader).cap a else 0) p.1 p.2 = _
        rw [ite_eq_left ha]
        rfl
      rw [e1]
      exact C.cap_mem a p.1 p.2
    · right
      show (if Charged.IsKeptD N a then (chargedResolvedInputs N Pr Res fields block invRoot seed letterSort
        reader).cap a else 0) p.1 p.2 = 0
      rw [ite_eq_right ha]
      rfl
  · exact Or.inl (C.root_mem i)
  · exact Or.inl (C.reading_mem i)

end Readers

end SymPlGH.Evaluation.Odd.Record
