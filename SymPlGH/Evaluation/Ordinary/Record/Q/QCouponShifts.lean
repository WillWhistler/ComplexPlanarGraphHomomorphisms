module

public import SymPlGH.Evaluation.Ordinary.Record.Q.QCouponKernels

/-!
# The shifts of the programs and cells of the coded coupons of type Q

See Lemma 17.27.

Every entry of the program of a role read at its tags and of a reader has the shift `0` (`roleProgT_shift`,
`readerLS_shift`), so has every entry of the programs of the coupons and readers over the labelled letters
(`progsLc_shift`) and of their images in any alphabet (`progsLc_map_shift`, the hypothesis `hprog0` of `hH_qTM_zero` at
the coupons). With the shifts of the slots zero, the cells of the labelled table have the shift `0` (`tabLabc_shift`,
the hypothesis `htab0` at the coupon kinds).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs

section Programs

variable {N : ℕ} {W : Type} {L C D : ℕ} (words : W → List (LineLetter N)) (blockC : W → Fin C)

/-- The entries of the line cups have zero shift. -/
theorem lineCupsT_shift : ∀ (pre : FaceSteps N) (ws : List (LineLetter N)),
    ∀ e ∈ lineCupsT (L := L) (C := C) (D := D) pre ws, e.1.1.2.2.2 = 0
  | _, [] => by simp [lineCupsT]
  | pre, b :: ws => by
    intro e he
    simp only [lineCupsT, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · exact lineCupsT_shift (pre ++ [some b]) ws e he
    · rfl

variable (letterOf : CompiledLetter N → Fin L)

/-- **Every entry of the program of a role read at its tags has the shift `0`.** -/
theorem roleProgT_shift (k : CompiledRole N W) :
    ∀ e ∈ roleProgT (D := D) letterOf words blockC k, e.1.1.2.2.2 = 0 := by
  cases k
  case block w =>
    intro e he
    simp only [roleProgT, List.mem_append, List.mem_map] at he
    rcases he with ⟨e', he', rfl⟩ | he
    · simp only [gradeReaders, List.mem_map, List.mem_cons, List.mem_range, List.not_mem_nil, or_false] at he'
      rcases he' with ⟨j, -, rfl⟩ | rfl | rfl <;> rfl
    · exact lineCupsT_shift _ _ e he
  case swap ℓ ℓ' =>
    simp only [roleProgT, List.forall_mem_append, List.forall_mem_map, strandReaders, lineMarks, roleProg,
      List.forall_mem_cons]
    simp [slotE, tabEntry, crossE, plainEntry, -Prod.forall]
  all_goals simp [roleProgT, roleProg, slotE, tabEntry, crossE, plainEntry]

end Programs

section Labelled

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {d nJ : ℕ} [NeZero d]

/-- The entries of the reader programs have zero shift. -/
theorem readerLS_shift (x : Fin T.letters) : ∀ e ∈ readerLS ρ (D := d) x, e.1.2.2.2 = 0 := by
  intro e he
  obtain ⟨_, _, k, rfl⟩ := mem_readerProg he
  rfl

/-- **Every entry of the programs of the coupons and readers over the labelled letters has the shift `0`.** -/
theorem progsLc_shift (c : Fin (withReaders T.signature).coupons) :
    ∀ e ∈ progsLc ρ roleOf (d := d) (nJ := nJ) c, e.1.2.2.2 = 0 := by
  induction c using Fin.addCases with
  | left c' =>
    intro e he
    simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc, List.mem_mapIdx] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hm : (couponLCP ρ roleOf (d := d) c')[i] ∈ couponLCP ρ roleOf (d := d) c' := List.getElem_mem _
    generalize (couponLCP ρ roleOf (d := d) c')[i] = e₀ at hm ⊢
    simp only [couponLCP, couponLSP, List.mem_map] at hm
    obtain ⟨e₁, ⟨⟨e₂, f⟩, h₂, rfl⟩, rfl⟩ := hm
    unfold couponLSPT at h₂
    show e₂.1.2.2.2 = 0
    exact roleProgT_shift (D := d) ρ.words (fun w => ρ.coupon (.block w)) ρ.letter (roleOf c') _ h₂
  | right x =>
    intro e he
    simp only [progsLc, couponsWithReaders, Fin.addCases_right] at he
    unfold readerLLc readerLC at he
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 he
    obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 he₁
    show e₂.1.2.2.2 = 0
    exact readerLS_shift ρ x e₂ h₂

/-- **The programs of the coupons and readers read in any alphabet have the shift `0`** (the hypothesis `hprog0` of
`hH_qTM_zero` at the coupons and readers). -/
theorem progsLc_map_shift {m R : ℕ} (ℓf : Fin (lettersOfL 2 (closedSlots N T) d nJ) → Fin m)
    (κf : Fin (closedSlots N T * posBound ρ roleOf (d := d)) → Fin R) (c : Fin (withReaders T.signature).coupons) :
    ∀ e ∈ (progsLc ρ roleOf (d := d) (nJ := nJ) c).map (mapEntry ℓf κf), e.1.2.2.2 = 0 := by
  intro e he
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  exact progsLc_shift ρ roleOf c e' he'

variable {G : Type} [CommGroup G] [DecidableEq G] {n : ℕ} (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G) (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)

/-- **With the shifts of the slots zero, the cells of the labelled table have the shift `0`** (the hypothesis `htab0`
of `hH_qTM_zero` at the coupon kinds). -/
theorem tabLabc_shift (κ : Fin (closedSlots N T * posBound ρ roleOf (d := d)))
    (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) :
    (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL (fun _ _ _ => 0) plainML σc κ c τL).2 = 0 := by
  unfold tabLabc tabLab cellLc
  split_ifs
  · simp [tabOfL, tabLLc, closedTab, slotTab, tabLetter, frShAt]
  · rfl

end Labelled

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
