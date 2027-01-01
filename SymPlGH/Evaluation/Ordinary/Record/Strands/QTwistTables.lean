module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QBlindTwist
public import SymPlGH.Evaluation.Ordinary.Record.Q.QCarrierFlags

/-!
# The letter tables of a type Q record at a twist

See Lemma 17.27.

The letters at a twist are the sector-blind letters with the letter of every carrier slot restricted to the positions
of the twist (`twFrL`, `twFrRL`); at the slots of a role they are the letters at the twist of `QBlindTwist`
(`frCfg_twFrL`). The labelled table does not see the twist (`tabLabc_tw`): a cell is a letter index and the shift
of its slot. The letter tables at the twist agree with the sector-blind ones off the carrier slots (`TabLc_tw_of_not`).
The carrier slots (`qCar`, the carriers of `TagKeyBlocks`) sit in the programs of the coupons and the readers at their
flagged positions (`couponLSP_qCar`, `readerLS_qCar`), so at every entry that is not flagged the letter tables at a
twist agree with the sector-blind ones (`hfix_qCar`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

/-! ## Lists with a flagged entry -/

section Flags

variable {α : Type}

/-- Forgetting the flags recovers the list. -/
theorem map_fst_flagFrom (p : Option ℕ) : ∀ (i : ℕ) (l : List α), (flagFrom p i l).map Prod.fst = l
  | _, [] => rfl
  | i, e :: l => by simp [flagFrom, map_fst_flagFrom p (i + 1) l]

/-- Entries flagged at no position are unflagged. -/
theorem flagFrom_unflagged (p : Option ℕ) : ∀ (i : ℕ) (l : List α) (tb : α × Bool), tb ∈ flagFrom p i l →
    tb.2 = false → ∃ j, l[j]? = some tb.1 ∧ p ≠ some (i + j)
  | _, [], _, h, _ => by simp [flagFrom] at h
  | i, e :: l, tb, h, hf => by
    simp only [flagFrom, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [decide_eq_false_iff_not] at hf
      exact ⟨0, by simp, by simpa using hf⟩
    · obtain ⟨j, hget, hp⟩ := flagFrom_unflagged p (i + 1) l tb h hf
      exact ⟨j + 1, by simpa using hget, by rwa [show i + (j + 1) = i + 1 + j by omega]⟩

/-- **An entry of a list that is not flagged sits at a position other than the flagged one.** -/
theorem flagAt_unflagged (p : Option ℕ) (l : List α) (tb : α × Bool) (h : tb ∈ flagAt p l) (hf : tb.2 = false) :
    ∃ j, l[j]? = some tb.1 ∧ p ≠ some j := by
  obtain ⟨j, hget, hp⟩ := flagFrom_unflagged p 0 l tb h hf
  exact ⟨j, hget, by simpa using hp⟩

end Flags

/-! ## The moves of a program at a twist -/

section Moves

variable {m : ℕ} {E : Type} {K : Type} [CommRing K] {sd : ℕ} [NeZero sd]

/-- The move of a move code is its decoded move. -/
theorem codeMove_fst_eq (Tab : Fin m → Matrix (Fin sd) (Fin sd) K) (μ : MoveCode m) :
    (codeMove Tab μ).1 = μ.decode.1.toMove (fun _ => Tab μ.2.2.1) := by
  obtain ⟨k, i, a, sh⟩ := μ
  simp only [codeMove, MoveCode.decode]
  split_ifs <;> rfl

end Moves

/-! ## The letters at a twist -/

section Letters

variable {N L C : ℕ} {d : ℕ} {J₀ G : Type} {n : ℕ} {K : Type} [Field K] (isCar : Slot N L C → Bool)

/-- **The letters of the guarded roles at a twist**: at a carrier slot the sector-blind letter restricted to the
positions of the twist, given by the sector of the multiplicity strand (`secF`); the other letters kept. -/
def twFrL (secF : Slot N L C → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2) (τ : Fin 2)
    (frL : Slot N L C → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) K) :
    Slot N L C → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) K :=
  fun s v v₁ v₂ l => if isCar s then secRestrict (secF s v v₁ v₂ l) τ (frL s v v₁ v₂ l) else frL s v v₁ v₂ l

/-- **The reader letters at a twist**: at a carrier slot the sector-blind letter restricted to the positions of the
twist (`secR`); the other letters kept. -/
def twFrRL (secR : Slot N L C → Fin d → G → J₀ → Fin n × Fin n → Fin 2) (τ : Fin 2)
    (frRL : Slot N L C → Fin d → G → J₀ → Matrix (Fin n) (Fin n) K) :
    Slot N L C → Fin d → G → J₀ → Matrix (Fin n) (Fin n) K :=
  fun s v h l => if isCar s then secRestrict (secR s v h l) τ (frRL s v h l) else frRL s v h l

/-- The twisted frame at a letter outside the carrier is the frame. -/
theorem twFrL_of_not (secF : Slot N L C → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2) (τ : Fin 2)
    (frL : Slot N L C → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) K) (s : Slot N L C)
    (hs : isCar s = false) : twFrL isCar secF τ frL s = frL s := by
  funext v v₁ v₂ l
  simp [twFrL, hs]

/-- The twisted reader frame outside the carrier is the frame. -/
theorem twFrRL_of_not (secR : Slot N L C → Fin d → G → J₀ → Fin n × Fin n → Fin 2) (τ : Fin 2)
    (frRL : Slot N L C → Fin d → G → J₀ → Matrix (Fin n) (Fin n) K) (s : Slot N L C) (hs : isCar s = false) :
    twFrRL isCar secR τ frRL s = frRL s := by
  funext v h l
  simp [twFrRL, hs]

end Letters

/-! ## The letters of a role at a twist -/

section RoleLetters

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp}
  {n : ℕ} {d : ℕ} [NeZero d] {J₀ : Type}
  (isCar : Slot N T.letters T.signature.coupons → Bool)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Matrix (Fin n) (Fin n) Lp.K)

end RoleLetters

/-! ## The labelled tables at a twist -/

section Tables

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (isCar : Slot N T.letters T.signature.coupons → Bool)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)

/-- The slot of a closed table. -/
def slotOfClosed (κ : Fin (closedSlots N T)) : Slot N T.letters T.signature.coupons :=
  (Fintype.equivFin _).symm ((Fintype.equivFin (Bool × Bool × Fin (slotCount N T.letters T.signature.coupons))).symm
    κ).2.2

/-- **The letter tables at a twist agree with the sector-blind ones off the carrier slots.** -/
theorem TabLc_tw_of_not (τ : Fin 2) (ℓ : Fin (lettersOfL 2 (closedSlots N T) d nJ))
    (h : ∀ i, ℓ = Fin.natAdd 2 i → isCar (slotOfClosed (kindCfgL.symm i).1) = false) :
    TabLc tagTr lineR trXL eJ crd (twFrL isCar secF τ frL) (twFrRL isCar secR τ frRL) frSh plainML σc ℓ =
      TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc ℓ := by
  induction ℓ using Fin.addCases with
  | left j => simp [TabLc, TabOfL]
  | right i =>
    have hi := h i rfl
    simp only [slotOfClosed] at hi
    simp only [TabLc, TabOfL, Fin.addCases_right, tabLLc, closedTab, slotTab, tabLetter, frAt, frRAt,
      twFrL_of_not isCar secF τ frL _ hi, twFrRL_of_not isCar secR τ frRL _ hi]

end Tables

/-! ## The carrier slots -/

section Carriers

variable {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)

/-- **The carrier slots** (the carriers of `TagKeyBlocks`): the letters of the multiplicity strands of the `X` of a
split, a cup, a cap, an edge, an odd field, an odd leaf and a line exchange, and the readers of the multiplicity
strands of a typed `X`. -/
def qCar : Slot N T.letters T.signature.coupons → Bool
  | .split b j => decide (j.val = if b then 2 else 1)
  | .cup b j => decide (j.val = if b then 3 else 2)
  | .cap b j => decide (j.val = if b then 1 else 2)
  | .edge b j => decide (j.val = if b then 2 else 1)
  | .oddF _ _ j => decide (j.val = 3)
  | .leaf _ _ j => decide (j.val = 1)
  | .exch _ b j => decide (j.val = if b then 2 else 1)
  | .reader x j => decide ((ρ.letter (.odd true) = x ∧ j.val = 2) ∨ (ρ.letter (.odd false) = x ∧ j.val = 1))
  | _ => false

/-- **A carrier slot in the program of a role sits at the carrier position of the role.** -/
theorem roleProg_qCar {D : ℕ} (words : W → List (LineLetter N)) (blockC : W → Fin T.signature.coupons)
    (k : CompiledRole N W) (hk : isPlain k = false) (i : ℕ)
    (e : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons))
    (he : (roleProg (D := D) words blockC k)[i]? = some e) (ht : e.2.1 = true)
    (hc : qCar ρ ((Fintype.equivFin _).symm e.2.2) = true) : carrierPos k = some i := by
  cases k <;> simp only [isPlain, Bool.true_eq_false] at hk <;>
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    simp [roleProg, slotE, tabEntry, crossE, plainEntry, kindOf] at he <;> subst he <;>
    simp_all [qCar, carrierPos] <;> (rename_i o; cases o) <;> simp_all

/-- Odd letters are not line letters. -/
theorem letter_odd_ne_ofLine (b : Bool) (ℓ : LineLetter N) :
    ρ.letter (.odd b) ≠ ρ.letter (CompiledLetter.ofLine ℓ) := fun h => by
  have := ρ.letter_injective h
  simp [CompiledLetter.ofLine] at this

/-- The two odd letters are distinct. -/
theorem letter_odd_true_ne_false : ρ.letter (.odd true) ≠ ρ.letter (.odd false) := fun h => by
  have := ρ.letter_injective h
  simp at this

/-- **No entry of the program of a plain role read at its tags is at a carrier slot.** -/
theorem roleProgP_plain_qCar {D : ℕ} [NeZero D] (blockC : W → Fin T.signature.coupons) (k : CompiledRole N W)
    (hk : isPlain k = true) :
    ∀ e ∈ roleProgP (D := D) ρ.letter ρ.words blockC k, e.2.1 = true →
      qCar ρ ((Fintype.equivFin _).symm e.2.2) = false := by
  intro e he ht
  have hs : ∀ (kd : Fin 4) (pos : ℕ) (s : Slot N T.letters T.signature.coupons), qCar ρ s = false →
      e = slotE (D := D) kd pos s → qCar ρ ((Fintype.equivFin _).symm e.2.2) = false := by
    rintro kd pos s hq rfl
    simpa [slotE, tabEntry, kindOf] using hq
  cases k <;> simp only [isPlain, Bool.false_eq_true] at hk
  · rename_i ℓ ℓ'
    have hP : roleProgP (D := D) ρ.letter ρ.words blockC (.swap ℓ ℓ') =
        strandReaders 0 (ρ.letter (CompiledLetter.ofLine ℓ)) 2 ++
          strandReaders 2 (ρ.letter (CompiledLetter.ofLine ℓ')) 2 ++ roleProg ρ.words blockC (.swap ℓ ℓ') ++
          lineMarks 0 (ρ.letter (CompiledLetter.ofLine ℓ')) ++ lineMarks 2 (ρ.letter (CompiledLetter.ofLine ℓ)) := by
      simp [roleProgP, roleProgT, List.map_map, Function.comp_def]
    rw [hP] at he
    simp only [List.mem_append, strandReaders, lineMarks, roleProg, List.mem_map, List.mem_cons, List.mem_range,
      List.not_mem_nil, or_false] at he
    rcases he with (((⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | he) | he) | he
    all_goals try rcases he with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact hs _ _ _ (by simp [qCar, letter_odd_ne_ofLine]) rfl
      | (simp [crossE, plainEntry] at ht)
  · rename_i w
    rw [roleProgP_block] at he
    simp only [List.mem_append, gradeReaders, roleProg, List.mem_map, List.mem_cons, List.mem_range,
      List.not_mem_nil, or_false, List.mem_reverse] at he
    rcases he with ⟨j, -, rfl⟩ | (rfl | rfl) | ⟨ℓ, -, rfl⟩
    all_goals exact hs _ _ _ (by simp [qCar]) rfl

/-- **A carrier slot in the program of a reader sits at the flagged position of the reader.** -/
theorem readerLS_qCar {D : ℕ} (x : Fin T.letters) (i : ℕ)
    (e : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
      (slotCount N T.letters T.signature.coupons))
    (he : (readerLS ρ (D := D) x)[i]? = some e) (hc : qCar ρ ((Fintype.equivFin _).symm e.2.2) = true) :
    readerFlag ρ x = some i := by
  simp only [readerLS, readerProg, List.getElem?_mapIdx, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨κ, ⟨j, hj, rfl⟩, rfl⟩ := he
  have hji : j.val = i := by
    obtain ⟨h, hget⟩ := List.getElem?_eq_some_iff.1 hj
    rw [← hget]
    simp
  simp only [kindOf, Equiv.symm_apply_apply, qCar, decide_eq_true_eq] at hc
  unfold readerFlag
  rcases hc with ⟨hx, h2⟩ | ⟨hx, h1⟩
  · simp [hx, ← hji, h2]
  · have hne : ρ.letter (.odd true) ≠ x := fun h => letter_odd_true_ne_false ρ (h.trans hx.symm)
    simp [hne, hx, ← hji, h1]

/-! The carrier letters of the roles (the hypothesis `hcar` of `frCfg_twFrL`). -/

end Carriers

/-! ## The letters of the entries off the carrier -/

section Producer

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {nJ : ℕ} (eJ : J₀ ≃ Fin nJ) (x₀ : J₀)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)
  (par : Fin sd → ZMod 2)
  (isCar : Slot N T.letters T.signature.coupons → Bool)
  (secF : Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ → Fin n × Fin n → Fin 2)
  (secR : Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Fin n × Fin n → Fin 2)


/-- `Fin.natAdd` and `Fin.castAdd` have disjoint images. -/
theorem natAdd_ne_castAdd {m k : ℕ} (i : Fin k) (j : Fin m) : Fin.natAdd m i ≠ Fin.castAdd k j := fun h => by
  have := congrArg Fin.val h
  simp at this
  omega

/-- **The letter of a keyed entry in the labelled program** is a letter of a table only when the entry is read from a
table, and that table is a closed table of the slot of the entry. -/
theorem inst_keyE_letter (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) (k : ℕ)
    (e₀ : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) d)
      (slotCount N T.letters T.signature.coupons)) (i : Fin (closedSlots N T * (d * (d * d) * nJ)))
    (hi : (instLocalL (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL
      (keyE ρ roleOf k (mapEntry (toLetterL (N := N) (T := T) (d := d) (nJ := nJ)) id (closeEntry e₀)))).2.2.1 =
        Fin.natAdd 2 i) :
    e₀.2.1 = true ∧ slotOfClosed (kindCfgL.symm i).1 = (Fintype.equivFin _).symm e₀.2.2 := by
  obtain ⟨⟨kd, pos, a, sh⟩, b, κ⟩ := e₀
  cases b
  · simp only [instLocalL, keyE, mapEntry, Bool.false_eq_true, ↓reduceIte, toLetterL, constOfL] at hi
    exact absurd hi.symm (natAdd_ne_castAdd _ _)
  · refine ⟨rfl, ?_⟩
    simp only [instLocalL, keyE, mapEntry, ↓reduceIte] at hi
    unfold tabLabc tabLab cellLc at hi
    split_ifs at hi
    · simp only [tabOfL] at hi
      rw [← (Fin.natAdd_inj 2).1 hi]
      simp [slotOfClosed, closedKind]
    · simp only [zeroLc, constOfL] at hi
      exact absurd hi.symm (natAdd_ne_castAdd _ _)

/-- **A carrier slot in the program of a coupon read at its tags sits at the carrier position of its role.** -/
theorem couponLSP_qCar (c' : Fin T.signature.coupons) (i : ℕ)
    (e : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) d)
      (slotCount N T.letters T.signature.coupons))
    (he : (couponLSP ρ roleOf (d := d) c')[i]? = some e) (ht : e.2.1 = true)
    (hc : qCar ρ ((Fintype.equivFin _).symm e.2.2) = true) : carrierPos (roleOf c') = some i := by
  have e1 : couponLSP ρ roleOf (d := d) c' =
      roleProgP (D := d) ρ.letter ρ.words (fun w => ρ.coupon (.block w)) (roleOf c') := rfl
  rw [e1] at he
  cases hp : isPlain (roleOf c')
  · rw [roleProgP_of_not_plain _ _ _ hp] at he
    exact roleProg_qCar ρ _ _ _ hp i e he ht hc
  · have := roleProgP_plain_qCar ρ (D := d) _ _ hp e (List.mem_of_getElem? he) ht
    rw [hc] at this
    exact Bool.noConfusion this

/-- **The letter tables at a twist agree with the sector-blind ones at the entries off the carriers** (the hypothesis
`hfix` of `qSecProg_flagAt_eq`, `kern_qSecProg_pass`, `kern_qSecProg_fail`) for the carrier slots `qCar`. -/
theorem hfix_qCar (c : Fin (withReaders T.signature).coupons) (τL : ConfigL d (1 + 2 * N)) (τ : Fin 2) :
    ∀ tb ∈ flagAt (xFlagC ρ roleOf c) (progsLc ρ roleOf (d := d) (nJ := nJ) c), tb.2 = false →
      TabLc tagTr lineR trXL eJ crd frL frRL frSh plainML σc
          (instLocalL (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL tb.1).2.2.1 =
        TabLc tagTr lineR trXL eJ crd (twFrL (qCar ρ) secF τ frL) (twFrRL (qCar ρ) secR τ frRL) frSh plainML σc
          (instLocalL (tabLabc ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc) c τL tb.1).2.2.1 := by
  rintro ⟨e, b⟩ htb hf
  obtain ⟨j, hj, hp⟩ := flagAt_unflagged _ _ (e, b) htb hf
  dsimp only at hj ⊢
  refine (TabLc_tw_of_not tagTr lineR trXL eJ crd frL frRL frSh plainML σc (qCar ρ) secF secR τ _ ?_).symm
  intro i hi
  cases hq : qCar ρ (slotOfClosed (kindCfgL.symm i).1)
  · rfl
  exfalso
  induction c using Fin.addCases with
  | left c' =>
    simp only [progsLc, couponsWithReaders, Fin.addCases_left, couponLLc, couponLCP, List.getElem?_mapIdx,
      List.getElem?_map, Option.map_eq_some_iff] at hj
    obtain ⟨e₁, ⟨e₀, h0, rfl⟩, rfl⟩ := hj
    obtain ⟨ht, hs⟩ := inst_keyE_letter ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ τL j e₀ i hi
    rw [hs] at hq
    apply hp
    simp only [xFlagC, couponsWithReaders, Fin.addCases_left]
    exact couponLSP_qCar ρ roleOf c' j e₀ h0 ht hq
  | right x =>
    simp only [progsLc, couponsWithReaders, Fin.addCases_right, readerLLc, readerLC, List.getElem?_map,
      Option.map_eq_some_iff] at hj
    obtain ⟨e₁, ⟨e₀, h0, rfl⟩, rfl⟩ := hj
    obtain ⟨-, hs⟩ := inst_keyE_letter ρ roleOf tagTr lineR trXL eJ x₀ crd frL frRL frSh plainML σc _ τL 0 e₀ i hi
    rw [hs] at hq
    apply hp
    simp only [xFlagC, couponsWithReaders, Fin.addCases_right]
    exact readerLS_qCar ρ x j e₀ h0 hq

end Producer

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
