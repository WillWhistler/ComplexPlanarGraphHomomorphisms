module

public import SymPlGH.Paper.Section17SlotFormRoles
public import SymPlGH.Paper.Section17EntriesQArrays
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCupCodesA

/-!
# Lemma 17.27 for Clifford summands: the caps of the strand programs come first

A strand program of the coded atoms of type Q is the list of moves of the flagged local entries of its kind; the kind
of each move (`0` a crossing, `1` a matrix, `2` a cup, `3` a cap) is that of its entry. So all the caps of the program
come before all its cups (`CapsFirst`) as soon as this holds for the kinds of the entries of its kind
(`KindsCapsFirst`, `capsFirst_labelProg`). The kinds of the pure cup of a letter are cups followed by matrices
(`kindsCapsFirst_pureCupProg`, `kindsCapsFirst_pureCupProgT`); flagging an entry keeps the kinds
(`map_fst_flagAt`); the mirror of a kind, the reverse list with cups and caps exchanged, keeps the property
(`KindsCapsFirst.mirror`); so the table of the kinds of type Q has the property for every kind when the programs of the
coupons and the readers have it (`kindsCapsFirst_qTMA`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17

open SymPlGH.Paper.Section17Slots
open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon
open SymPlGH.Evaluation.Ordinary.TypedRecord.Strand SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp
open SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity.Structured

/-- The mirror of a kind: a cup and a cap exchanged. -/
def mirrorKind (k : Fin 4) : Fin 4 := if k = 2 then 3 else if k = 3 then 2 else k

theorem mirrorKind_ne_two {k : Fin 4} (h : k ≠ 3) : mirrorKind k ≠ 2 := by
  unfold mirrorKind; split_ifs <;> simp_all

theorem mirrorKind_ne_three {k : Fin 4} (h : k ≠ 2) : mirrorKind k ≠ 3 := by
  unfold mirrorKind; split_ifs <;> simp_all

/-- **The mirror of a list whose caps come first**, the reverse list of the mirrored entries, cups and caps
exchanged. -/
theorem kindsCapsFirst_mirror {α : Type} (k : α → Fin 4) (f : α → α) (hf : ∀ a, k (f a) = mirrorKind (k a))
    {l : List α} (h : KindsCapsFirst k l) : KindsCapsFirst k ((l.map f).reverse) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := h
  refine ⟨(l₂.map f).reverse, (l₁.map f).reverse, by simp, ?_, ?_⟩
  · intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rw [hf]
    exact mirrorKind_ne_two (h₂ a' ha')
  · intro a ha
    simp only [List.mem_reverse, List.mem_map] at ha
    obtain ⟨a', ha', rfl⟩ := ha
    rw [hf]
    exact mirrorKind_ne_three (h₁ a' ha')

/-- Flagging an entry keeps the entries. -/
theorem map_fst_flagFrom {α : Type} (p : Option ℕ) : ∀ (i : ℕ) (l : List α), (flagFrom p i l).map Prod.fst = l
  | _, [] => rfl
  | i, e :: l => by simp [flagFrom, map_fst_flagFrom p (i + 1) l]

theorem map_fst_flagAt {α : Type} (p : Option ℕ) (l : List α) : (flagAt p l).map Prod.fst = l :=
  map_fst_flagFrom p 0 l

section Kinds

variable {m R : ℕ} [NeZero R] (adjLetter conjLetter : Fin m → Fin m) (adjTab conjTab : Fin R → Fin R) (idL jL : Fin m)
  {nc nl : ℕ} (progs : Fin nc → List (LocalEntry m R)) (xFlag : Fin nc → Option ℕ) (sw : Fin nl → ℕ)
  (cupFlag : Fin nl → Option ℕ) (a₀ : Fin nl) (κ₀ : Fin R)

theorem mirrorLE_kind (e : LocalEntry m R) :
    (mirrorLE adjLetter conjLetter adjTab conjTab e).1.1 = mirrorKind e.1.1 := by
  unfold mirrorLE mirrorKind
  split_ifs <;> simp_all

/-- **The kinds of the pure cup of a letter**: cups, then matrices. -/
theorem kindsCapsFirst_pureCupProg (k : ℕ) :
    KindsCapsFirst (fun e : LocalEntry m R => e.1.1) (pureCupProg (R := R) idL jL k) := by
  refine ⟨[], _, rfl, by simp, ?_⟩
  intro c hc
  simp only [List.append_eq, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> simp [plainEntry]

theorem kindsCapsFirst_pureCupProgT (k : ℕ) :
    KindsCapsFirst (fun e : LocalEntry m R => e.1.1) (pureCupProgT idL jL κ₀ k) := by
  refine ⟨[], _, rfl, by simp, ?_⟩
  intro c hc
  simp only [List.append_eq, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · simp [plainEntry]
  · unfold cupEntryT
    split_ifs <;> simp [plainEntry]

/-- Flagged entries keep the property of their entries. -/
theorem kindsCapsFirst_flagAt (p : Option ℕ) {l : List (LocalEntry m R)}
    (h : KindsCapsFirst (fun e : LocalEntry m R => e.1.1) l) :
    KindsCapsFirst (fun tb : LocalEntry m R × Bool => tb.1.1.1) (flagAt p l) := by
  obtain ⟨l₁, l₂, hl, h₁, h₂⟩ := h
  have e : (flagAt p l).map Prod.fst = l₁ ++ l₂ := (map_fst_flagAt p l).trans hl
  obtain ⟨L₁, L₂, hL, rfl, rfl⟩ := List.map_eq_append_iff.1 e
  refine ⟨L₁, L₂, hL, fun tb htb => h₁ _ (List.mem_map_of_mem htb), fun tb htb => h₂ _ (List.mem_map_of_mem htb)⟩

/-- **The table of the kinds of type Q has its caps first at every kind** when the programs of the coupons and the
readers have their caps first. -/
theorem kindsCapsFirst_qTMA (hprogs : ∀ c, KindsCapsFirst (fun e : LocalEntry m R => e.1.1) (progs c))
    (o : Bool × Fin (nc + nl)) :
    KindsCapsFirst (fun tb : LocalEntry m R × Bool => tb.1.1.1)
      (qTMA adjLetter conjLetter adjTab conjTab idL jL progs xFlag sw cupFlag a₀ κ₀ o) := by
  have hup : KindsCapsFirst (fun tb : LocalEntry m R × Bool => tb.1.1.1)
      (qTUpA idL jL progs xFlag sw cupFlag a₀ κ₀ o.2) := by
    unfold qTUpA
    split_ifs
    · exact kindsCapsFirst_flagAt _ (kindsCapsFirst_pureCupProgT idL jL κ₀ _)
    · refine Fin.addCases (motive := fun k => KindsCapsFirst (fun tb : LocalEntry m R × Bool => tb.1.1.1)
        (qTUp idL jL progs xFlag sw cupFlag k)) (fun c => ?_) (fun a => ?_) o.2
      · simp only [qTUp, Fin.addCases_left]
        exact kindsCapsFirst_flagAt _ (hprogs c)
      · simp only [qTUp, Fin.addCases_right]
        exact kindsCapsFirst_flagAt _ (kindsCapsFirst_pureCupProg idL jL _)
  unfold qTMA
  split_ifs
  · exact kindsCapsFirst_mirror _ _ (fun tb => mirrorLE_kind adjLetter conjLetter adjTab conjTab tb.1) hup
  · exact hup

end Kinds

section Moves

variable {K : Type} [CommRing K] {sd m : ℕ} [NeZero sd] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)

/-- **The move of a code has the kind of the code.** -/
theorem codeMove_kind (μ : MoveCode m) :
    (IsCupMove (codeMove Tab μ).1 → μ.1 = 2) ∧ (IsCapMove (codeMove Tab μ).1 → μ.1 = 3) := by
  obtain ⟨k, i, a, sh⟩ := μ
  fin_cases k <;> simp [codeMove, MoveCode.decode, SMove.toMove, IsCupMove, IsCapMove]

variable {R D nA nC nJ : ℕ} [NeZero R] [NeZero D]

theorem kind_qCodeInst_instantiateRefL (tab : Fin R → Fin nA → ConfigL D nC → Fin m × ZMod 2)
    (z : List (Fin D) × List (Fin D)) (codeLetter : Fin m → Fin 4 → Fin m) (cs : List (Fin 4))
    (q : RefEntryL m R nA nC × (Bool × ℕ)) : (qCodeInst (instantiateRefL tab z) codeLetter cs q).1 = q.1.1.1 := by
  unfold qCodeInst instantiateRefL
  split_ifs <;> rfl

/-- **The strand program of a coded atom has its caps first** when the kinds of its flagged entries have. -/
theorem labelProg_capsFirst {A : Type} {atomQ : A → List (RefEntryL m R nA nC × Bool)}
    {codeLetter : Fin m → Fin 4 → Fin m}
    {tabP : Program (Fin nJ × (Fin R × Fin nA × ConfigL D nC)) (Fin m × ZMod 2) (cellLAtBits R nA D nC nJ)
      (prodBitEncoding (finBitEncoding m) SymPlGH.Evaluation.Ordinary.TypedRecord.Strand.zBits)}
    {j : Fin nJ} {z : List (Fin D) × List (Fin D)} {L : PlanarCounting.Statement.ExactFieldPresentation}
    {Tab' : Fin m → Matrix (Fin sd) (Fin sd) L.K} (c : A) (k : ZMod 4)
    (h : KindsCapsFirst (fun tb : RefEntryL m R nA nC × Bool => tb.1.1.1) (atomQ c)) :
    CapsFirst (labelProg (L := L) (sd := sd) (Tab := Tab') (codeLetter := codeLetter) (tabP := tabP) (j := j)
      (z := z) (atomQ := atomQ) c k) := by
  refine capsFirst_map _ _ (fun tb => ?_) h
  have hk := codeMove_kind Tab' (qCodeInst (instantiateRefL (tabOfProgramAt tabP j) z) codeLetter [(k : Fin 4)]
    (tb.1, (tb.2, 0)))
  rw [kind_qCodeInst_instantiateRefL] at hk
  exact hk

/-- The flagged entries of a code keep the kinds of the entries of its kind. -/
theorem kindsCapsFirst_qAtomQC {Ld : PlanarCounting.Statement.ExactFieldPresentation} {Tb : TypedRecordTables Ld}
    {N : ℕ} (qT : Bool × Fin ((withReaders Tb.signature).coupons + Tb.letters) → List (LocalEntry m R × Bool))
    (o : QCode (withReaders Tb.signature).coupons Tb.letters (1 + 2 * N))
    (h : KindsCapsFirst (fun tb : LocalEntry m R × Bool => tb.1.1.1) (qT (o.1, o.2.1))) :
    KindsCapsFirst (fun tb : RefEntryL m R ((withReaders Tb.signature).coupons + Tb.letters) (1 + 2 * N) × Bool =>
      tb.1.1.1) (qAtomQC qT o) :=
  kindsCapsFirst_map _ _ h

end Moves

end SymPlGH.Paper.Section17
