module

public import SymPlGH.Paper.Section17SlotFormStrands
public import SymPlGH.Evaluation.Ordinary.Record.Strands.PlainPrograms
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledCells
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledKernels
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LabelledEntry

/-!
# Section 17: the arrays of the tensors of the list are strand programs whose caps come first

The program of every tensor of the list (the roles: the vector `𝟙`, the copying tensor, the equalities of a leg, the
cups, caps and turns of an odd wire, the edge, the moment lines, and the readers) closes its inputs before it
creates its outputs: no cap of the program follows a cup. This holds for the programs of the entries
(`roleProg_kinds`, `roleProgT_kinds`, `couponLCP_kinds`, `readerLC_kinds`), whatever matrices the tables put
on the slots, and so for the moves of every atom at every tuple of tags and every label (`atomMovesP_capsFirst`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Section17Slots

open SymPlGH.Evaluation.Ordinary.TypedRecord SymPlGH.Evaluation.Ordinary.TypedRecord.Strand
open SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon

local notation "SMove" => SymPlGH.Evaluation.Ordinary.TypedRecord.Move

/-! ## Kinds of entries -/

/-- **No kind `3` (a cap) after a kind `2` (a cup)**, on a list of kinds of moves. -/
def kindsCF : List (Fin 4) → Bool
  | [] => true
  | x :: xs => if x = 2 then xs.all (· ≠ 3) else kindsCF xs

@[simp] theorem kindsCF_replicate_two : ∀ n : ℕ, kindsCF (List.replicate n 2) = true
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, kindsCF, List.all_replicate]

/-- **The caps of a list of entries come before its cups**, read through the kinds of the entries. -/
def KindsCapsFirst {α : Type} (k : α → Fin 4) (L : List α) : Prop :=
  ∃ L₁ L₂, L = L₁ ++ L₂ ∧ (∀ e ∈ L₁, k e ≠ 2) ∧ ∀ e ∈ L₂, k e ≠ 3

theorem kindsCapsFirst_of {α : Type} (k : α → Fin 4) : ∀ L : List α, kindsCF (L.map k) = true → KindsCapsFirst k L
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: L, h => by
    simp only [List.map_cons, kindsCF] at h
    by_cases ha : k a = 2
    · rw [if_pos ha] at h
      refine ⟨[], a :: L, rfl, by simp, ?_⟩
      intro e he
      simp only [List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq] at h
      rcases List.mem_cons.mp he with rfl | he
      · rw [ha]; decide
      · exact h e he
    · rw [if_neg ha] at h
      obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := kindsCapsFirst_of k L h
      refine ⟨a :: L₁, L₂, rfl, ?_, h₂⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ha
      · exact h₁ e he

theorem kindsCapsFirst_map {α β : Type} (k : β → Fin 4) (f : α → β) {L : List α}
    (h : KindsCapsFirst (k ∘ f) L) : KindsCapsFirst k (L.map f) := by
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := h
  exact ⟨L₁.map f, L₂.map f, by simp, by simpa using h₁, by simpa using h₂⟩

variable {K : Type} [CommRing K] {d : ℕ} [NeZero d]

/-- **A program of moves whose kinds come caps first has its caps first.** -/
theorem capsFirst_map {α : Type} (k : α → Fin 4) (g : α → SMove K d)
    (hg : ∀ e, (IsCupMove (g e) → k e = 2) ∧ (IsCapMove (g e) → k e = 3)) {L : List α}
    (h : KindsCapsFirst k L) : CapsFirst (L.map g) := by
  obtain ⟨L₁, L₂, rfl, h₁, h₂⟩ := h
  refine ⟨L₁.map g, L₂.map g, by simp, ?_, ?_⟩
  · intro m hm hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact h₁ e he ((hg e).1 hc)
  · intro m hm hc
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact h₂ e he ((hg e).2 hc)

/-- **The move of a local entry has the kind of the entry**, whatever its tables. -/
theorem localMove_kind {sd m R D : ℕ} [NeZero sd] [NeZero R] [NeZero D] (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
    (tab : Fin R → Config D → Fin m × ZMod 2) (τ : Config D) (e : LocalEntry m R) :
    (IsCupMove (localMove Tab tab τ e).1 → e.1.1 = 2) ∧ (IsCapMove (localMove Tab tab τ e).1 → e.1.1 = 3) := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  fin_cases k <;> cases b <;>
    simp [localMove, codeMove, instLocal, MoveCode.decode, SMove.toMove, IsCupMove, IsCapMove]

/-! ## The programs of the roles -/

variable {N L C D : ℕ} [NeZero D] {W : Type} (words : W → List (LineLetter N)) (blockC : W → Fin C)

/-- **The program of every role closes its inputs before it creates its outputs.** -/
theorem roleProg_kinds (k : CompiledRole N W) :
    KindsCapsFirst (fun e : LocalEntry (lettersOf 1 (slotCount N L C) D) (slotCount N L C) => e.1.1)
      (roleProg words blockC k) := by
  apply kindsCapsFirst_of
  cases k <;> simp [roleProg, slotE, tabEntry, crossE, plainEntry, kindsCF, List.all_map, Function.comp_def]

variable (letterOf : CompiledLetter N → Fin L)

/-- **The program of every role read at its tags, drawn at its faces, closes its inputs first.** -/
theorem roleProgT_kinds (k : CompiledRole N W) :
    KindsCapsFirst (fun e : FacedEntry N L C D => e.1.1.1) (roleProgT letterOf words blockC k) := by
  apply kindsCapsFirst_of
  have hP : (roleProgT (D := D) letterOf words blockC k).map (fun e => e.1.1.1) =
      (roleProgP (D := D) letterOf words blockC k).map (fun e => e.1.1) := by
    simp [roleProgP, List.map_map, Function.comp_def]
  rw [hP]
  cases k with
  | swap ℓ ℓ' =>
    simp [roleProgP, roleProgT, roleProg, strandReaders, lineMarks, slotE, tabEntry, crossE, plainEntry, kindsCF,
      List.map_map, Function.comp_def, List.all_map]
  | block w =>
    rw [roleProgP_block]
    simp [gradeReaders, roleProg, slotE, tabEntry, kindsCF, List.map_map, Function.comp_def, List.all_map]
  | _ =>
    rw [roleProgP_of_not_plain _ _ _ rfl]
    simp [roleProg, slotE, tabEntry, crossE, plainEntry, kindsCF, List.all_map, Function.comp_def]

/-! ## The programs of the coupons and readers, and the moves of the atoms -/

section Atoms

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n : ℕ} {d : ℕ} [NeZero d] (tagTr : Fin d → G)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀] (lineR : LineLetter N → Equiv.Perm J₀)
    (trXL : Bool → J₀ → J₀ → G)
  {sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd)
  (frL : Ribbon.Slot N T.letters T.signature.coupons → Fin d → Fin d → Fin d → J₀ →
      Matrix (Fin n) (Fin n) Lp.K)
  (frRL : Ribbon.Slot N T.letters T.signature.coupons → Fin d → G → J₀ → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Ribbon.Slot N T.letters T.signature.coupons → Config d → J₀ → ZMod 2)
  (plainML : Ribbon.Slot N T.letters T.signature.coupons → J₀ → Matrix (Fin sd) (Fin sd) Lp.K) (σc : Lp.K →+* Lp.K)

/-- **The program of a coupon read at its tags, drawn at its faces, closes its inputs first.** -/
theorem couponLSPT_kinds (c : Fin T.signature.coupons) :
    KindsCapsFirst (fun e : FacedEntry N T.letters T.signature.coupons d => e.1.1.1) (couponLSPT ρ roleOf c) :=
  roleProgT_kinds _ _ _ (roleOf c)

/-- **The program of a coupon read at its tags, over the closed tables, closes its inputs first.** -/
theorem couponLCP_kinds (c : Fin T.signature.coupons) :
    KindsCapsFirst (fun e : LocalEntry (closedSlotLetters N T d) (closedSlots N T) => e.1.1)
      (couponLCP ρ roleOf (d := d) c) := by
  unfold couponLCP couponLSP
  rw [List.map_map]
  exact kindsCapsFirst_map _ _ (couponLSPT_kinds ρ roleOf c)

/-- **The program of a reader, over the closed tables, has no cup and no cap.** -/
theorem readerLC_kinds (a : Fin T.letters) :
    KindsCapsFirst (fun e : LocalEntry (closedSlotLetters N T d) (closedSlots N T) => e.1.1)
      (readerLC ρ (D := d) a) := by
  refine ⟨readerLC ρ (D := d) a, [], by simp, fun e he => ?_, by simp⟩
  obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
  simp only [readerLS, readerProg, List.mem_mapIdx] at he'
  obtain ⟨i, -, rfl⟩ := he'
  exact (by decide : (1 : Fin 4) ≠ 2)

/-- **The program of a coupon, at any tables, has its caps first.** -/
theorem couponLCP_capsFirst (c : Fin T.signature.coupons)
    (mv : LocalEntry (closedSlotLetters N T d) (closedSlots N T) → SMove Lp.K sd)
    (hmv : ∀ e, (IsCupMove (mv e) → e.1.1 = 2) ∧ (IsCapMove (mv e) → e.1.1 = 3)) :
    CapsFirst ((couponLCP ρ roleOf (d := d) c).map mv) :=
  capsFirst_map _ mv hmv (couponLCP_kinds ρ roleOf c)

/-- **The program of a reader, at any tables, has its caps first.** -/
theorem readerLC_capsFirst (a : Fin T.letters)
    (mv : LocalEntry (closedSlotLetters N T d) (closedSlots N T) → SMove Lp.K sd)
    (hmv : ∀ e, (IsCupMove (mv e) → e.1.1 = 2) ∧ (IsCapMove (mv e) → e.1.1 = 3)) :
    CapsFirst ((readerLC ρ (D := d) a).map mv) :=
  capsFirst_map _ mv hmv (readerLC_kinds ρ a)

/-- **The moves of every atom, at every tuple of tags and every label, have their caps first**, whatever the
tables. -/
theorem atomMovesP_capsFirst {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    CapsFirst (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    simp only [atomMovesP, Fin.addCases_left]
    refine capsFirst_map (fun e : FacedEntry N T.letters T.signature.coupons d => e.1.1.1) _ (fun e => ?_)
      (couponLSPT_kinds ρ roleOf c)
    beta_reduce
    exact localMove_kind _ _ _ (closeEntry e.1)
  | right x =>
    simp only [atomMovesP, Fin.addCases_right]
    refine capsFirst_map (fun e : LocalEntry (closedSlotLetters N T d) (closedSlots N T) => e.1.1) _ (fun e => ?_)
      (readerLC_kinds ρ x)
    beta_reduce
    exact localMove_kind _ _ _ e

/-- **Two moves of one entry at any tables act on the same slots with the same kind.** -/
theorem sameSlot_localMove_entry {sd' m R m' R' D : ℕ} [NeZero sd'] [NeZero R] [NeZero R'] [NeZero D]
    (Tab : Fin m → Matrix (Fin sd) (Fin sd) Lp.K) (tab : Fin R → Config D → Fin m × ZMod 2)
    (Tab' : Fin m' → Matrix (Fin sd') (Fin sd') Lp.K) (tab' : Fin R' → Config D → Fin m' × ZMod 2) (τ τ' : Config D)
    (e : LocalEntry m R) (e' : LocalEntry m' R') (h : e'.1.1 = e.1.1) (h' : e'.1.2.1 = e.1.2.1) :
    SameSlot (localMove Tab tab τ e).1 (localMove Tab' tab' τ' e').1 := by
  obtain ⟨⟨k, p, a, z⟩, b, κ⟩ := e
  obtain ⟨⟨k', p', a', z'⟩, b', κ'⟩ := e'
  simp only at h h'
  rw [h, h']
  fin_cases k <;> cases b <;> cases b' <;>
    simp [localMove, codeMove, instLocal, MoveCode.decode, SMove.toMove, SameSlot]

theorem forall₂_map_same {α β γ : Type} (R : β → γ → Prop) (f : α → β) (g : α → γ) (hfg : ∀ a, R (f a) (g a)) :
    ∀ L : List α, List.Forall₂ R (L.map f) (L.map g)
  | [] => .nil
  | a :: L => .cons (hfg a) (forall₂_map_same R f g hfg L)

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

include hcov in
/-- **The moves of every atom act on the strands of its input and give the strands of its output.** -/
theorem atomMovesP_slotRange {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    InRange (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a)
        (strandLen (sOf ρ) ((withReaders T.signature).input a.1)) ∧
      widthOut (atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a)
          (strandLen (sOf ρ) ((withReaders T.signature).input a.1)) =
        strandLen (sOf ρ) ((withReaders T.signature).output a.1) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    simp only [atomMovesP, Fin.addCases_left]
    try rw [withReaders_input_coupon, withReaders_output_coupon]
    obtain ⟨h1, h2⟩ := couponShape_closedP ρ roleOf crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l)
      (frShAt frSh l) (plainAt plainML l) σc hcov c (refConfig (List.ofFn t, List.ofFn t) r)
    have e : (couponLCP ρ roleOf (d := d) c).map (fun e => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l)
          σc) (refConfig (List.ofFn t, List.ofFn t) r) e).1) =
        (couponLSPT ρ roleOf c).map (fun e : FacedEntry N T.letters T.signature.coupons d => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l)
          σc) (refConfig (List.ofFn t, List.ofFn t) r) (closeEntry e.1)).1) := by
      simp [couponLCP, couponLSP, List.map_map, Function.comp_def]
    rw [e] at h1 h2
    have hs := inRange_widthOut_of_sameSlot _ _ (forall₂_map_same SameSlot
      (fun e : FacedEntry N T.letters T.signature.coupons d => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frAt frL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frRAt frRL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frShAt frSh (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (plainAt plainML (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2)) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frAt frL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frRAt frRL (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (frShAt frSh (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2))
          (plainAt plainML (faceLabel tagTr lineR (refConfig (List.ofFn t, List.ofFn t) r) l e.2)) σc)
        (refConfig (List.ofFn t, List.ofFn t) r) (closeEntry e.1)).1)
      (fun e : FacedEntry N T.letters T.signature.coupons d => (localMove
        (strandTabC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l) σc)
        (strandTabOfC crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l) (plainAt plainML l)
          σc) (refConfig (List.ofFn t, List.ofFn t) r) (closeEntry e.1)).1)
      (fun e => sameSlot_localMove_entry _ _ _ _ _ _ _ _ rfl rfl) (couponLSPT ρ roleOf c))
      (strandLen (sOf ρ) (T.signature.input c))
    exact ⟨hs.1.mpr h1, hs.2.trans h2⟩
  | right x =>
    simp only [atomMovesP, Fin.addCases_right]
    try rw [withReaders_input_reader, withReaders_output_reader]
    rw [strandLen_cons, strandLen_nil, add_zero]
    exact readerShape_closed ρ crd (xTrs tagTr lineR trXL l) (frAt frL l) (frRAt frRL l) (frShAt frSh l)
      (plainAt plainML l) σc x (refConfig (List.ofFn t, List.ofFn t) r)

variable (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfrL : ∀ sl v v₁ v₂ l, HomogMat parI (frL sl v v₁ v₂ l) (frSh sl (v, v₁, v₂) l))
  (hfrRL : ∀ sl (τ : Config d) h l, HomogMat parI (frRL sl τ.1 h l) (frSh sl τ l))
  (hplainL : ∀ (sl : Ribbon.Slot N T.letters T.signature.coupons) (τ : Config d) l, sl.Plain →
    HomogMat par (plainML sl l) (frSh sl τ l))

include hpar hfrL hfrRL hplainL in
/-- **The moves of every atom are homogeneous** when the frames are. -/
theorem atomMovesP_homog {kt : ℕ} (t : Fin kt → Fin d) (l : J₀) (a : RefAtom (withReaders T.signature)) :
    ∀ m ∈ atomMovesP ρ roleOf tagTr lineR trXL crd frL frRL frSh plainML σc t l a, ∃ s, MoveHomog par (m, s) := by
  obtain ⟨i, r⟩ := a
  induction i using Fin.addCases with
  | left c =>
    simp only [atomMovesP, Fin.addCases_left]
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    have hmem : closeEntry e.1 ∈ couponLCP ρ roleOf (d := d) c := by
      simp only [couponLCP, couponLSP, List.map_map]
      exact List.mem_map.2 ⟨e, he, rfl⟩
    exact ⟨_, couponLCP_homog ρ roleOf crd _ _ _ _ _ σc par parI hpar
      (fun sl v v₁ v₂ => hfrL sl v v₁ v₂ _) (fun sl τ h => hfrRL sl τ h _) (fun sl τ hsl => hplainL sl τ _ hsl) c _
      hmem _⟩
  | right x =>
    simp only [atomMovesP, Fin.addCases_right]
    intro m hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
    exact ⟨_, readerLC_homog ρ crd _ _ _ _ _ σc par parI hpar
      (fun sl v v₁ v₂ => hfrL sl v v₁ v₂ l) (fun sl τ h => hfrRL sl τ h l) (fun sl τ hsl => hplainL sl τ l hsl) x e he
      _⟩

end Atoms

end SymPlGH.Paper.Section17Slots
