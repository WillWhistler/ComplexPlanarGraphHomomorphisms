module

public import SymPlGH.Even.Direct.TermRoutePorts

/-!
# The laws of the atoms of a term of the walk

Lemmas 14.36 and 14.37, with the quotient lemma of Lemma 12.4, at the typed
datum, read at the lifts (Lemma 13.25).

A term of the walk at the tuples of the domain, whose pruned terms at any four tuples the fourth of which combines the
first three are keyed jointly (`Par4`), gives the comb of the entries of its atoms at a reference tuple `z₀`, read by
the
readings from `k₀` (`preEntries`). When the labels of those readings at a tuple are the labels of the atoms of the term
at
the tuple and their values the values of the atoms, the slot and the member read at a reading are decoded from its label
(`slotDec`, `memDec`), and then:

* the comb has the laws of the atoms of the term tables (`atomLaws_term`): a letter reads the slot of the letter of the
  term at the tuple, a reference is read at its typed port with the member of the first pair passing the key check,
  its left lift is its left lift from its right lift and its condition passes to the word table at that member;
* the word of every atom at a tuple is the word of the atom of the term there (`termWordOf_term`): a letter at its slot,
  a reference its untyped selected word typed from its left lift (`selWord_den_port`);
* every atom denotes a selected word of line letters when the letters of the term are lines (`atomLine_term`), and the
  words of the atoms together are the untyped selected word of the term typed from its left lift (`flatten_wordsAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef Tok refTok)

/-! ## Decoding the labels -/

section Decode

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {G : Type} [One G] {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r) (pairVal : G → Fin r)
  (hrc : ∀ a, 0 < RT.readerCount a)

open Classical in
/-- **The slot of a letter decoded from a label**: the slot whose code is the label, the first slot if none. -/
def slotDec (v : Fin r) (a : Fin RT.letters) : Fin (RT.readerCount a) :=
  if h : ∃ s, slotVal ⟨a, s⟩ = v then h.choose else ⟨0, hrc a⟩

open Classical in
/-- **The member decoded from a label**: the member whose code is the label, `1` if none. -/
def memDec (v : Fin r) : G := if h : ∃ g, pairVal g = v then h.choose else 1

/-- Decoding a slot value gives the slot, when slot values are injective. -/
theorem slotDec_slotVal (hinj : Function.Injective slotVal) (a : Fin RT.letters) (s : Fin (RT.readerCount a)) :
    slotDec slotVal hrc (slotVal ⟨a, s⟩) a = s := by
  unfold slotDec
  split
  · rename_i h
    exact eq_of_heq (Sigma.mk.inj (hinj h.choose_spec)).2
  · rename_i h
    exact absurd ⟨s, rfl⟩ h

/-- Decoding a pair value gives the member, when pair values are injective. -/
theorem memDec_pairVal (hinj : Function.Injective pairVal) (g : G) : memDec pairVal (pairVal g) = g := by
  unfold memDec
  split
  · rename_i h
    exact hinj h.choose_spec
  · rename_i h
    exact absurd ⟨g, rfl⟩ h

end Decode

/-! ## Lists -/

/-- Pointwise related lists have related entries with default. -/
theorem forall₂_getD_rel {α β : Type} {R : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    {j : ℕ} (hj : j < l₁.length) (d₁ : α) (d₂ : β) : R (l₁.getD j d₁) (l₂.getD j d₂) := by
  have hl := h.length_eq
  rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (hl ▸ hj)]
  exact (List.forall₂_iff_get.mp h).2 j hj (hl ▸ hj)

/-- The term entry at `j` of the pre-entries is the pre-entry of the atom there. -/
theorem termEntry_preEntries {L : ExactFieldPresentation} {RT : RecordDatum L} {H : Type} [Group H] (k : ℕ)
    (as : List (PreAtom RT H)) {j : ℕ} (hj : j < as.length) :
    termEntry (preEntries k as) j = preEntry (as.getD j ((none, 0, false), 1, 1), k + j) := by
  rw [termEntry_eq _ (by rw [length_preEntries]; exact hj), List.getD_eq_getElem _ _ hj]
  simp only [preEntries, List.getElem_mapIdx]

/-! ## The atoms of a term -/

section Atoms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {laws : RT.Laws} {M : MoritaLines RT laws} {H : Type}
  [Group H] [Fintype H] {T : LiftedLetters RT R₀.letters H} (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  (hun : ∀ x, RT.readerCount x = readers (untyped x))
  (st : ℕ × ℕ → H × Fin R₀.letters) (tw : ℕ → H) (P : DecoProgram)
  (Γ : Subgroup (RT.Perms ⋊[actHom hτ.act hτ.mul] H)) {q : ℕ} (hq : RT.slotWidth ≤ q)
  {op : Fin q → Fin q → Fin q → Fin q} (hop : TwistOperation (RT.sortFrame hq Finset.univ) op) {N : ℕ}
  (pv : (Fin N → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H) (D₀ : (Fin N → Fin q) → DecoReading R₀)
  (κ : ℕ → H) (𝔻 : (Fin N → Fin q) → Prop) (tab : List (H × H)) (lens : List ℕ) {r : ℕ}
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r) (gs : List (RT.Perms ⋊[actHom hτ.act hτ.mul] H))
  (reached : H → Fin M.blocks → Prop) (ok : H → Fin M.blocks → Bool) (hrc : ∀ a, 0 < RT.readerCount a)
  (lab : ℕ → (Fin N → Fin q) → Fin r) (rds : List (ℕ × List (Fin r))) (dflt : Fin r)

local notation "PT" => typedDecoProgram T lo tl P
set_option quotPrecheck false in
local notation "DZ" z:max => tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ

/-- **The slot read by a reading at a tuple**, decoded from its label. -/
def slotOfLab (a : Fin RT.letters) (k : ℕ) (z : Fin N → Fin q) : Fin (RT.readerCount a) :=
  slotDec slotVal hrc (lab (rds.getD k (0, [])).1 z) a

/-- **The member read by a reading at a tuple**, decoded from its label. -/
def memOfLab (k : ℕ) (z : Fin N → Fin q) : RT.Perms ⋊[actHom hτ.act hτ.mul] H :=
  memDec pairVal (lab (rds.getD k (0, [])).1 z)

/-- The label of a member read at a reference: the code of the first pair passing the key check. -/
abbrev memLabR : ((ℕ × Bool) × H) × (RT.Perms × H) → Fin r := memLabOf lo tl loT hτ st tw P Γ gs pairVal

/-- **The hypotheses on a term at the tuples of the domain**, with a reference tuple `z₀`, a left lift `λ`, a right lift
`ρ` and a first reading `k₀`: the term has no slot of a duplication, its pruned terms at four tuples the fourth of which
combines the first three are keyed jointly at `λ`, it ends at `ρ` at `z₀`, and the readings from `k₀` have, at every
tuple, the labels of the atoms of the term at the tuple and the values of its atoms. -/
structure TermAt (σ' : (Fin N → Fin q) → DecoSel RT RT.Perms) (z₀ : Fin N → Fin q) (lam ρ : H) (k₀ : ℕ) : Prop where
  dom : 𝔻 z₀
  noDup : ∀ z, 𝔻 z → NoDupRef (σ' z)
  par : ∀ zs : Fin 4 → Fin N → Fin q, (∀ w, 𝔻 (zs w)) → (∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i)) →
    Par4 lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount κ lam
      (fun w => pruneSel PT (σ' (zs w)))
  right : termTokPerm T untyped tab (σ' z₀) * lam = ρ
  lab : ∀ z, 𝔻 z → ∀ j < (atomsFrom T untyped tab lens lam (σ' z₀)).length,
    lab (rds.getD (k₀ + j) (0, [])).1 z =
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
        (σ' z)).getD j dflt
  vals : ∀ j < (atomsFrom T untyped tab lens lam (σ' z₀)).length,
    (rds.getD (k₀ + j) (0, [])).2 =
      atomValues slotVal (gs.map pairVal) ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1,
          1)).1.1

variable (htab : ∀ z : Fin N → Fin q, TabReads T untyped (typedDecoProgram T lo tl P)
    (tdReading (D₀ z) loT untyped hcount (fun h => (pv z h).left) P act κ) tab)
  (hlens : ∀ a, lens.getD a 0 = (typedDecoProgram T lo tl P).len a)

include htab hlens in
/-- **The facts `AtomAt` of the atom `j` at a tuple of the domain**, against the label and the word of the atom of the
term at the tuple. -/
theorem TermAt.atomAt {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) {z : Fin N → Fin q} (hz : 𝔻 z) {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) :
    AtomAt lo tl loT hτ st tw P Γ (fun w => pv (![z₀, z, z, z₀] w)) (fun w => D₀ (![z₀, z, z, z₀] w)) untyped hcount κ
      tab lens hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) 1
      ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1))
      ((labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
          (σ' z)).getD j dflt,
        (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j []) := by
  let zs : Fin 4 → Fin N → Fin q := ![z₀, z, z, z₀]
  have h0 := h.dom
  have hD : ∀ w, 𝔻 (zs w) := fun w => by fin_cases w <;> assumption
  have hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i) := fun i => (hop.malTsev.2 (z₀ i) (z i)).symm
  have hta : ∀ w, TabReads T untyped PT (tdReading ((fun w => D₀ (zs w)) w) loT untyped hcount
      (fun h => ((fun w => pv (zs w)) w h).left) P act κ) tab := fun w => htab (zs w)
  have hF := Par4.forall₂_atomAt lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped
    hcount κ tab lens hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) (h.par zs hD hop3)
    hta hlens 1
  simp only [zs, Matrix.cons_val_one, Matrix.cons_val_zero] at hF
  rw [atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z₀) _ (h.noDup z₀ h.dom),
    labelsFrom_pruneSel lo tl untyped (P := P) tab lens hun slotVal _ hlens (htab z) _ (h.noDup z hz)] at hF
  have hl : (atomsFrom T untyped tab lens lam (σ' z₀)).length =
      ((labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
        (σ' z)).zip (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z)))).length :=
    hF.length_eq
  have hg := forall₂_getD_rel hF hj ((none, 0, false), 1, 1) (dflt, [])
  have hj' := hl ▸ hj
  rw [List.length_zip] at hj'
  have e : ∀ (xs : List (Fin r)) (ys : List (SelWord RT)), j < min xs.length ys.length →
      (xs.zip ys).getD j (dflt, []) = (xs.getD j dflt, ys.getD j []) := fun xs ys h' => by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_zip]; exact h'), List.getElem_zip,
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  rw [e _ _ hj'] at hg
  exact hg

variable (hlo : ∀ x l, loT (tl x l) = T.lo l (lo x))
  (hdual : ∀ x l, tl (dualLetter x) (T.σ (lo x) * l) = dualLetter (tl x l))
  (hmate : ∀ x, T.σ (lo (dualLetter x)) = (T.σ (lo x))⁻¹) (hunlo : ∀ l a, untyped (T.lo l a) = a)
  (hsd : ∀ y, RT.letterSort (loT (dualLetter y)) = RT.letterSort (loT y))

include htab hlens in
/-- **A letter atom at a tuple of the domain**: the letter typed at the left lift of the atom, the right lift after its
untyped letter, its label at the tuple the code of a slot of the letter and its word the letter at that slot. -/
theorem TermAt.letter_data {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) {z : Fin N → Fin q} (hz : 𝔻 z) {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length)
    {a : Fin RT.letters} (ha : ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1 = some
        a) :
    ∃ s : Fin (RT.readerCount a),
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
        (σ' z)).getD j dflt = slotVal ⟨a, s⟩ ∧
      (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j [] = [⟨a, s⟩] ∧
      ∃ u, a = T.lo ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2 u ∧
        ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1 =
          T.σ u * ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2 := by
  rcases h.atomAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
    htab hlens hz hj with ⟨u, s, he, hr, hl, hw⟩ | ⟨he, -⟩
  · rw [ha] at he
    cases Option.some.inj he
    exact ⟨s, hl, hw, u, rfl, hr⟩
  · rw [ha] at he
    exact absurd he (by simp)

include htab hlens hlo hdual hmate hunlo hsd in
/-- **A reference atom at a tuple of the domain**: it sits at the typed copy of a node at the lift of its port read from
its left lift, its right lift is forced by the copy, its label at the tuple is the code of the member read for it, which
passes the key check, and its word is the reference at the port read with that member. -/
theorem TermAt.ref_data [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) (hgs : ∀ g, g ∈ gs) {z : Fin N → Fin q} (hz : 𝔻 z) {j : ℕ}
    (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length)
    (ha : ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1 = none) :
    ∃ (i : ℕ) (kz : RT.Perms) (ν : H),
      ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1 =
        typedAddr i (portLiftAt T lo P i ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1,
            1)).1.2.2
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2) ∧
      ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1 =
        (if ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2 then
          wordPerm T.σ (tabNodeLetters lo P i) * portLiftAt T lo P i
            ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2
            ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2
        else portLiftAt T lo P i ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2) ∧
      MemberOK lo tl loT hτ st tw P Γ
        (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν))
        (canonMem lo tl loT hτ st tw P Γ gs
          (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν))) ∧
      (labelsFrom T readers hreaders untyped hun slotVal (memLabR lo tl loT hτ st tw P Γ pairVal gs) tab lens lam
        (σ' z)).getD j dflt = pairVal (canonMem lo tl loT hτ st tw P Γ gs
          (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν))) ∧
      (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j [] =
        DecoSel.den PT (DZ z) (.ref ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1
          (canonMem lo tl loT hτ st tw P Γ gs
          (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν))).left
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2) := by
  set e := (atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1) with he_def
  rcases h.atomAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
    htab hlens hz hj with ⟨u, s, he, -⟩ | ⟨-, i, ν, kz, xg, hport, -, hright, hxg, hT, hA, hl, hw⟩
  · rw [← he_def, ha] at he
    exact absurd he (by simp)
  rw [← he_def] at hport hright hT hA hl hw
  dsimp only at hl hw
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hw
  rw [portAddrOf_typedAddr lo tl loT hτ P (pv z) (D₀ z) untyped hcount κ hlo hdual hmate hunlo (htab z)] at hport
  rw [tokPermA_typed_mul lo tl loT hτ P (pv z) (D₀ z) untyped hcount κ hlo hdual hmate hunlo (htab z)] at hright
  have hok : MemberOK lo tl loT hτ st tw P Γ (((e.1.2.1, e.1.2.2), e.2.1), (kz, ν)) xg := by
    refine ⟨hxg, ?_, ?_⟩
    · rw [hport, addrNode_typedAddr, addrLift_typedAddr]
      exact (typesPort_iff_tw lo st tw P i e.1.2.2 e.2.2 xg.right).mp hT
    · rw [hport, addrNode_typedAddr, addrLift_typedAddr]
      exact hA
  have hc := canonMem_ok lo tl loT hτ st tw P Γ gs (hgs xg) hok
  refine ⟨i, kz, ν, hport, hright, hc, hl, ?_⟩
  rw [hw]
  have hA' := hc.2.2
  rw [hport, addrNode_typedAddr, addrLift_typedAddr] at hA'
  dsimp only at hA'
  rw [selWord_den_port lo tl loT hτ P (pv z) (D₀ z) untyped hcount κ hun hlo hdual hmate hunlo hsd hA', hport]

omit [Group H] [Fintype H] in
/-- The second component of a pre-entry is the node of its atom. -/
@[simp] theorem preEntry_snd (x : PreAtom RT H × ℕ) : (preEntry x).2 = x.1.2 := rfl

omit [Fintype H] in
/-- An entry of the entries of atoms read from `k₀` is the entry of one of the atoms. -/
theorem mem_preEntries {k₀ : ℕ} {as : List (PreAtom RT H)} {e : TermEntry RT H} (he : e ∈ preEntries k₀ as) :
    ∃ j < as.length, e = preEntry (as.getD j ((none, 0, false), 1, 1), k₀ + j) := by
  rw [preEntries, List.mem_mapIdx] at he
  obtain ⟨j, hj, rfl⟩ := he
  exact ⟨j, hj, by rw [List.getD_eq_getElem _ _ hj]⟩

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The laws of the atoms of the comb of a term** (Lemmas 14.36 and 14.37; `AtomLaws`): a letter reads the slot of
the
letter at the tuple, a reference reads the member of the first pair passing the key check at its typed port, its left
lift is its left lift from its right lift, its condition passes to the word table at that member at the typed copy of
a key node, and the atoms follow one another to the right lift of the term. -/
theorem atomLaws_term [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
    (hok : ∀ l c, ok l c = true → reached l c) :
    AtomLaws ok rds slotVal pairVal 𝔻 (tabNodeLift T.σ (fun y => untyped (loT y)) PT)
      (typedTabOk T lo st tw P Γ reached) (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds) lab
      (TypedKeyN (T := T) (lo := lo) (st := st) (P := P) (M := M)) ρ
      (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))) := by
  classical
  have hch := (atomsFrom_chain lo tl untyped (P := P) tab lens hlens (htab z₀) _ (h.noDup z₀ h.dom) lam).getD
    ((none, 0, false), 1, 1)
  rw [h.right] at hch
  refine ⟨fun e he => ?_, fun e he a k hn z hz => ?_, fun e he i k b hn => ?_, fun j hj => ?_, fun hne => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := mem_preEntries he
    unfold preEntry
    cases (((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1) with
    | none => exact Or.inl ⟨_, _, _, rfl⟩
    | some a => exact Or.inr ⟨_, _, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_preEntries he
    unfold preEntry at hn
    cases hx : (((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1) with
    | none => rw [hx] at hn; exact absurd hn (by simp)
    | some a' =>
        rw [hx] at hn
        simp only [TermNode.letter.injEq] at hn
        obtain ⟨rfl, rfl⟩ := hn
        obtain ⟨s, hl, -, -⟩ := h.letter_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
          slotVal pairVal gs lab rds dflt htab hlens hz hj hx
        have hlab : lab (rds.getD (k₀ + j) (0, [])).1 z = slotVal ⟨a', s⟩ := (h.lab z hz j hj).trans hl
        have hs : slotOfLab slotVal hrc lab rds a' (k₀ + j) z = s := by
          rw [slotOfLab, hlab, slotDec_slotVal slotVal hrc hslot]
        rw [hs, hlab, h.vals j hj, hx]
        exact ⟨List.mem_map.mpr ⟨s, List.mem_finRange s, rfl⟩, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_preEntries he
    unfold preEntry at hn ⊢
    cases hx : (((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1) with
    | some a' => rw [hx] at hn; exact absurd hn (by simp)
    | none =>
        rw [hx] at hn
        simp only [TermNode.ref.injEq] at hn
        obtain ⟨rfl, rfl, rfl⟩ := hn
        have hmem : ∀ z, 𝔻 z → ∃ kz ν, memOfLab hτ pairVal lab rds (k₀ + j) z = canonMem lo tl loT hτ st tw P Γ gs
            (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν)) ∧
            lab (rds.getD (k₀ + j) (0, [])).1 z = pairVal (memOfLab hτ pairVal lab rds (k₀ + j) z) ∧
            MemberOK lo tl loT hτ st tw P Γ
              (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν))
              (memOfLab hτ pairVal lab rds (k₀ + j) z) := by
          intro z hz
          obtain ⟨i', kz, ν, -, -, hc, hl, -⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻
            tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs hz hj hx
          have hlab := (h.lab z hz j hj).trans hl
          have hm : memOfLab hτ pairVal lab rds (k₀ + j) z = canonMem lo tl loT hτ st tw P Γ gs
              (((((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1,
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2),
              ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.1), (kz, ν)) := by
            rw [memOfLab, hlab, memDec_pairVal pairVal hpair]
          exact ⟨kz, ν, hm, by rw [hm]; exact hlab, by rw [hm]; exact hc⟩
        refine ⟨?_, fun z hz => ?_, fun c hc hl z hz => ?_⟩
        · obtain ⟨i', kz, ν, hport, hright, -⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ
            𝔻 tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs h.dom hj hx
          dsimp only
          rw [hport, hright]
          exact (tabNodeLift_port lo tl loT P untyped hlo hdual hmate hunlo i' _ _).symm
        · obtain ⟨kz, ν, -, hlab, -⟩ := hmem z hz
          rw [h.vals j hj, hx]
          exact ⟨List.mem_map_of_mem (hgs _), hlab⟩
        · obtain ⟨i', kz, ν, hport, hright, -⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ
            𝔻 tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs hz hj hx
          obtain ⟨kz', ν', hm, -, hc'⟩ := hmem z hz
          obtain ⟨hL, hS⟩ := hl i' _ hport
          dsimp only at hc ⊢
          rw [hm] at hc' ⊢
          rw [hport] at hc' ⊢
          exact typedTabOk_canonMem lo tl loT hτ st tw P Γ gs reached hc' hright hL hS (hok _ _ hc)
  · rw [length_preEntries] at hj
    rw [termEntry_preEntries _ _ (by omega), termEntry_preEntries _ _ hj]
    exact hch.2.2 j hj
  · have hne' : atomsFrom T untyped tab lens lam (σ' z₀) ≠ [] := fun he => hne (by rw [he]; rfl)
    rw [length_preEntries, termEntry_preEntries _ _ (by
      have := List.length_pos_of_ne_nil hne'; omega)]
    exact (hch.2.1 hne').2

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The word of an atom of the comb at a tuple of the domain is the word of the atom of the term
there** (Lemma 14.37):
a letter at the slot read for it, a reference at its typed port with the member read for it. -/
theorem termWordOf_term [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
    {es : List (TermEntry RT H)} {b : ℕ} (hc : CombIn es b ρ (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))))
    {z : Fin N → Fin q} (hz : 𝔻 z) {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) :
    termWordOf es PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds)
        (b + j) z =
      (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j [] := by
  have he := hc.atom (j := j) (by rw [length_preEntries]; exact hj)
  rw [termEntry_preEntries _ _ hj] at he
  unfold preEntry at he
  cases hx : (((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1) with
  | some a =>
      rw [termWordOf_letter es PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds)
        (memOfLab hτ pairVal lab rds) (a := a) (k := k₀ + j) (by simp only [he, hx]) z]
      obtain ⟨s, hl, hw, -⟩ := h.letter_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens
        slotVal pairVal gs lab rds dflt htab hlens hz hj hx
      rw [hw, slotOfLab, (h.lab z hz j hj).trans hl, slotDec_slotVal slotVal hrc hslot]
  | none =>
      rw [termWordOf_ref es PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds)
        (memOfLab hτ pairVal lab rds)
        (i := ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1) (k := k₀ + j)
        (b := ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2)
        (by simp only [he, hx]) z]
      obtain ⟨i', kz, ν, -, -, -, hl, hw⟩ := h.ref_data lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻
        tab lens slotVal pairVal gs lab rds dflt htab hlens hlo hdual hmate hunlo hsd hgs hz hj hx
      rw [hw, memOfLab, (h.lab z hz j hj).trans hl, memDec_pairVal pairVal hpair]

include htab hlens hunlo in
/-- **The untyped letters of the word of an atom are letters of the term.** -/
theorem letters_wordsAt_sub {σ : DecoSel RT RT.Perms} (hn : NoDupRef σ) (z : Fin N → Fin q) (lam : H) (j : ℕ) :
    ∀ a ∈ TSel.letters (untypeSel readers untyped hun
      ((wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT σ)).getD j [])),
      a ∈ TSel.letters (untypeSel readers untyped hun (DecoSel.den PT (DZ z) σ)) := by
  intro a ha
  set ws := wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT σ) with hws
  have hf := flatten_wordsAt T readers hreaders untyped hun tab lens PT (DZ z) hlens (htab z) _
    (noDupRef_pruneSel PT σ hn) lam
  rw [← hws, den_pruneSel] at hf
  have hu := congrArg (untypeSel readers untyped hun) hf
  rw [untypeSel_selWord T readers hreaders untyped hun hunlo] at hu
  by_cases hj : j < ws.length
  · rw [List.getD_eq_getElem _ _ hj] at ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
    rw [← hu]
    refine List.mem_map_of_mem ?_
    unfold untypeSel at hy ⊢
    rw [List.map_flatten]
    exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (List.getElem_mem hj), hy⟩
  · rw [List.getD_eq_default _ _ (by omega)] at ha
    simp [untypeSel, TSel.letters] at ha

include htab hlens hunlo in
/-- **Every atom of the comb of a term denotes a selected word of line letters** at a tuple of the domain, when the
untyped letters of the term there are lines. -/
theorem atomLine_term {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) {z : Fin N → Fin q} (hz : 𝔻 z)
    (hline : ∀ a ∈ TSel.letters (untypeSel readers untyped hun (DecoSel.den PT (DZ z) (σ' z))), ∀ l,
      M.isLine (T.lo l a))
    {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) :
    AtomLine T readers hreaders M (termEntry (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))) j)
      ((wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j []) := by
  have hsub := letters_wordsAt_sub lo tl loT hτ untyped hcount hun P pv D₀ κ tab lens htab hlens hunlo (h.noDup z hz) z
    lam j
  rw [termEntry_preEntries _ _ hj]
  rcases h.atomAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
    htab hlens hz hj with ⟨u, s, -, hr, -, hw⟩ | ⟨-, i, ν, kz, xg, -, -, hright, -, -, -, -, hw⟩
  · dsimp only at hw
    have hsel : (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).getD j [] =
        T.selWord readers hreaders [⟨u, finCongr (hreaders _ u) s⟩]
          ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).2.2 := by
      rw [hw]
      simp [LiftedLetters.selWord]
    refine ⟨[⟨u, finCongr (hreaders _ u) s⟩], hsel, ?_, fun a ha l => ?_⟩
    · rw [preEntry_snd]
      simpa [TSel.letters] using hr
    · refine hline a ?_ l
      refine hsub a ?_
      rw [hsel, untypeSel_selWord T readers hreaders untyped hun hunlo]
      exact ha
  · dsimp only at hw
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hw
    refine ⟨_, hw, ?_, fun a ha l => ?_⟩
    · rw [preEntry_snd, hright, htab z, selPerm_eq_letters T readers untyped hun]
    · refine hline a ?_ l
      refine hsub a ?_
      rw [hw, untypeSel_selWord T readers hreaders untyped hun hunlo]
      exact ha

omit [Fintype H] in
/-- The untyped letters of the typed word of a word are the word. -/
theorem map_untyped_word (hunlo : ∀ l a, untyped (T.lo l a) = a) :
    ∀ (w : List (Fin R₀.letters)) (l : H), (T.word w l).map untyped = w
  | [], _ => rfl
  | a :: w, l => by
      simp only [LiftedLetters.word, List.map_cons, hunlo, map_untyped_word hunlo w]

omit [Fintype H] in
/-- The letters of a selected word at positions are the word. -/
theorem selectedAt_map_fst (w : List (Fin RT.letters)) (pos : (j : Fin w.length) → Fin (RT.readerCount (w.get j))) :
    (selectedAt w pos).map Sigma.fst = w := by
  simp only [selectedAt, List.map_ofFn]
  exact List.ofFn_getElem

/-- **The port of a reference atom of a term is at the node of a reference of the term.** -/
theorem atomsFrom_refsIn (S : ℕ → Prop) :
    ∀ (l : H) (σ : DecoSel RT RT.Perms), (∀ r ∈ σ.refs, S (addrNode H r.1)) →
      ∀ t ∈ atomsFrom T untyped tab lens l σ, t.1.1 = none → S (addrNode H t.1.2.1)
  | l, .lit s, _, t, ht, hn => by
      simp only [atomsFrom, litPre, List.mem_map] at ht
      obtain ⟨y, -, rfl⟩ := ht
      simp [letterPre] at hn
  | l, .ref a m b, hR, t, ht, _ => by
      simp only [atomsFrom] at ht
      split_ifs at ht
      · rw [List.mem_singleton] at ht
        subst ht
        simp only [portAddrOf, addrNode_typedAddr]
        exact hR (a, m, b) (by simp [DecoSel.refs])
      · simp at ht
  | l, .cat x y, hR, t, ht, hn => by
      simp only [atomsFrom, List.mem_append] at ht
      rcases ht with ht | ht
      · exact atomsFrom_refsIn S l x (fun r hr => hR r (by simp [DecoSel.refs, hr])) t ht hn
      · exact atomsFrom_refsIn S _ y (fun r hr => hR r (by simp [DecoSel.refs, hr])) t ht hn
  | _, .dupRef _ _ _ _, _, t, ht, _ => by simp [atomsFrom] at ht

include htab hlens hlo hdual hmate hunlo in
/-- **The node of a reference atom of a term is a key node**, when the untyped letters of the term at a tuple of the
domain are lines at every lift, the lines are closed under the dual and the references of the term read nodes whose
letters fit the sorts of the start readers of their labels: the untyped letters of the reference are the letters of
its node, read forward or as its dual (`den_typed_true`, `den_typed_false`), and they are letters of the term
(`letters_wordsAt_sub`); the node of the port of a reference atom is the node of a reference of the term
(`atomsFrom_refsIn`). -/
theorem TermAt.ref_key_n {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀ lam ρ k₀)
    (hline : ∀ a ∈ TSel.letters (untypeSel readers untyped hun (DecoSel.den PT (DZ z₀) (σ' z₀))), ∀ l,
      M.isLine (T.lo l a))
    (hdl : ∀ y, (∀ l, M.isLine (T.lo l (lo y))) → ∀ l, M.isLine (T.lo l (lo (dualLetter y))))
    (hsort : ∀ r ∈ (σ' z₀).refs, TabNodeSorts T lo st P (addrNode H r.1))
    {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length) {i k : ℕ} {b : Bool}
    (hr : (termEntry (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))) j).1 = .ref i k b) :
    TypedKeyN (T := T) (lo := lo) (st := st) (P := P) (M := M) i := by
  have hsub := letters_wordsAt_sub lo tl loT hτ untyped hcount hun P pv D₀ κ tab lens htab hlens hunlo
    (h.noDup z₀ h.dom) z₀ lam j
  rw [termEntry_preEntries _ _ hj] at hr
  unfold preEntry at hr
  rcases h.atomAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
    htab hlens h.dom hj with ⟨u, s, he, -⟩ | ⟨hnone, i', ν, kz, xg, hport, -, -, -, -, -, -, hw⟩
  · rw [he] at hr
    cases hr
  rw [hnone] at hr
  simp only [TermNode.ref.injEq] at hr
  obtain ⟨rfl, -, rfl⟩ := hr
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hw
  rw [portAddrOf_typedAddr lo tl loT hτ P (pv z₀) (D₀ z₀) untyped hcount κ hlo hdual hmate hunlo (htab z₀)] at hport
  -- every untyped letter of the reference is a line at every lift
  have hlet : ∀ a ∈ TSel.letters (untypeSel readers untyped hun
      (DecoSel.den PT (DZ z₀) (.ref (typedAddr i' ν) kz
        ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2))), ∀ l,
      M.isLine (T.lo l a) := fun a ha l => hline a (hsub a (by
        rw [hw, untypeSel_selWord T readers hreaders untyped hun hunlo]
        exact ha)) l
  intro i₁ l₁ e
  rw [hport] at e
  obtain ⟨rfl, -⟩ := typedAddr_inj e
  refine ⟨?_, ?_⟩
  swap
  · have hS := atomsFrom_refsIn (T := T) (untyped := untyped) (tab := tab) (lens := lens) _ lam _ hsort _
      (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _) hnone
    rwa [hport, addrNode_typedAddr] at hS
  -- the letters of the node, read in the orientation of the reference
  have hW : ∀ (W : List (Fin R₀.letters)) (l' : H) (pos : (j : Fin (T.word W l').length) →
      Fin (RT.readerCount ((T.word W l').get j))) (g : RT.Perms) (bb : Bool),
      selectedAt (T.word W l') pos = DecoSel.den PT (DZ z₀) (.ref (typedAddr i' ν) g bb) →
      TSel.letters (untypeSel readers untyped hun (DecoSel.den PT (DZ z₀) (.ref (typedAddr i' ν) g bb))) = W := by
    intro W l' pos g bb hp
    rw [← hp, letters_untypeSel]
    show ((selectedAt (T.word W l') pos).map Sigma.fst).map untyped = W
    rw [selectedAt_map_fst]
    exact map_untyped_word untyped hunlo W l'
  intro y hy l
  cases hb : ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.2 with
  | true =>
      rw [hb] at hlet
      obtain ⟨pos, hp⟩ := den_typed_true T lo tl P loT hmate hdual hlo (DZ z₀) rfl i' ν kz
      rw [hW _ _ pos kz true hp] at hlet
      have hy' : ∀ l', M.isLine (T.lo l' (lo y)) := fun l' => hlet _ (List.mem_map_of_mem hy) l'
      exact ⟨hy' l, hdl y hy' l⟩
  | false =>
      rw [hb] at hlet
      obtain ⟨pos, hp⟩ := den_typed_false T lo tl P loT hmate hdual hlo (DZ z₀) rfl i' ν kz
      rw [hW _ _ pos kz false hp] at hlet
      have hd : dualLetter y ∈ WordNode.dualWord ((P.word i').map Prod.fst) := by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        simp only [WordNode.dualWord, List.mem_map, List.mem_reverse]
        exact ⟨t.1, ⟨t, ht, rfl⟩, rfl⟩
      have hy' : ∀ l', M.isLine (T.lo l' (lo (dualLetter y))) := fun l' => hlet _ (List.mem_map_of_mem hd) l'
      have h2 := hdl _ hy'
      simp only [dualLetter, Bool.not_not] at h2
      exact ⟨h2 l, hy' l⟩

include htab hlens hlo hdual hmate hunlo in
/-- **A reference atom sits at a node of the typed program.** -/
theorem TermAt.refNode_lt {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) {j : ℕ} (hj : j < (atomsFrom T untyped tab lens lam (σ' z₀)).length)
    (ha : ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.1 = none) :
    ((atomsFrom T untyped tab lens lam (σ' z₀)).getD j ((none, 0, false), 1, 1)).1.2.1 < (PT).length := by
  rcases h.atomAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
    htab hlens h.dom hj with ⟨u, s, he, -⟩ | ⟨-, i, ν, kz, xg, hport, hlen, -⟩
  · rw [ha] at he
    exact absurd he (by simp)
  rw [hport, portAddrOf_typedAddr lo tl loT hτ P (pv z₀) (D₀ z₀) untyped hcount κ hlo hdual hmate hunlo (htab z₀)]
  rw [hlens, len_typedAddr_deco T lo tl P hmate hdual] at hlen
  refine typedAddr_lt_length_deco (T := T) (lo := lo) (tl := tl) ?_ _
  by_contra hi
  exact hlen (by rw [DecoProgram.len, DecoProgram.word_of_length_le _ (by omega)]; rfl)

include htab hlens in
/-- **The atoms of a term are the same at all tuples of the domain.** -/
theorem TermAt.atoms_eq {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q} {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) {z : Fin N → Fin q} (hz : 𝔻 z) :
    atomsFrom T untyped tab lens lam (σ' z) = atomsFrom T untyped tab lens lam (σ' z₀) := by
  let zs : Fin 4 → Fin N → Fin q := ![z₀, z, z, z₀]
  have h0 := h.dom
  have hD : ∀ w, 𝔻 (zs w) := fun w => by fin_cases w <;> assumption
  have hop3 : ∀ i, zs 3 i = op (zs 0 i) (zs 1 i) (zs 2 i) := fun i => (hop.malTsev.2 (z₀ i) (z i)).symm
  have hta : ∀ w, TabReads T untyped PT (tdReading ((fun w => D₀ (zs w)) w) loT untyped hcount
      (fun h => ((fun w => pv (zs w)) w h).left) P act κ) tab := fun w => htab (zs w)
  have e := Par4.atomsFrom_eq lo tl loT hτ st tw P Γ hq hop (fun w => pv (zs w)) (fun w => D₀ (zs w)) untyped hcount
    κ tab lens (h.par zs hD hop3) hta 1
  simp only [zs, Matrix.cons_val_one, Matrix.cons_val_zero] at e
  rwa [atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z) _ (h.noDup z hz),
    atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z₀) _ (h.noDup z₀ h.dom)] at e

include htab hlens hlo hdual hmate hunlo hsd in
/-- **The root of the comb of a term at a tuple of the domain** (Lemma 14.37): its word is the untyped selected word
of the term typed from its left lift, and its lifts are the right lift and the left lift of the term. -/
theorem termRoot_term [RT.PrincipalReaders] {σ' : (Fin N → Fin q) → DecoSel RT RT.Perms} {z₀ : Fin N → Fin q}
    {lam ρ : H} {k₀ : ℕ}
    (h : TermAt lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt σ'
        z₀
      lam ρ k₀) (hgs : ∀ g, g ∈ gs) (hslot : Function.Injective slotVal) (hpair : Function.Injective pairVal)
    {es : List (TermEntry RT H)} {b : ℕ} (hc : CombIn es b ρ (preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))))
    {z : Fin N → Fin q} (hz : 𝔻 z) :
    termWordOf es PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds) (memOfLab hτ pairVal lab rds)
        (combRoot b (atomsFrom T untyped tab lens lam (σ' z₀)).length) z =
      T.selWord readers hreaders (untypeSel readers untyped hun (DecoSel.den PT (DZ z) (σ' z))) lam ∧
    (termEntry es (combRoot b (atomsFrom T untyped tab lens lam (σ' z₀)).length)).2 = (ρ, lam) := by
  have hch := (atomsFrom_chain lo tl untyped (P := P) tab lens hlens (htab z₀) _ (h.noDup z₀ h.dom) lam).getD
    ((none, 0, false), 1, 1)
  rw [h.right] at hch
  have hflat := flatten_wordsAt T readers hreaders untyped hun tab lens PT (DZ z) hlens (htab z) _
    (noDupRef_pruneSel PT (σ' z) (h.noDup z hz)) lam
  rw [den_pruneSel] at hflat
  have hlen : (wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z))).length =
      (atomsFrom T untyped tab lens lam (σ' z₀)).length := by
    rw [length_wordsAt, atomsFrom_pruneSel lo tl untyped (P := P) tab lens hlens (htab z) _ (h.noDup z hz),
      h.atoms_eq lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs lab rds dflt
        htab hlens hz]
  have hlenE := length_preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀))
  by_cases hne : atomsFrom T untyped tab lens lam (σ' z₀) = []
  · have hw0 : wordsAt T readers hreaders untyped hun tab lens PT (DZ z) lam (pruneSel PT (σ' z)) = [] := by
      rw [← List.length_eq_zero_iff, hlen, hne]; rfl
    rw [hw0, List.flatten_nil] at hflat
    have hc' := hc
    rw [hne] at hc' ⊢
    have he : termEntry es (combRoot b 0) = (.nil, ρ, ρ) := by simpa using termEntry_combRoot_nil hc'
    simp only [List.length_nil]
    rw [← hflat]
    refine ⟨termWordOf_nil _ _ _ _ _ _ (by rw [he]) z, ?_⟩
    rw [he]
    exact Prod.ext rfl ((hch.1 hne).symm ▸ rfl)
  · have hne' : preEntries k₀ (atomsFrom T untyped tab lens lam (σ' z₀)) ≠ [] := fun he =>
      hne (List.eq_nil_of_length_eq_zero (by rw [← hlenE, he]; rfl))
    rw [← hlenE]
    refine ⟨?_, ?_⟩
    · rw [termWordOf_combRoot PT (fun z => DZ z) (fun g => g.left) (slotOfLab slotVal hrc lab rds)
        (memOfLab hτ pairVal lab rds) hc hne' z, ← hflat]
      congr 1
      refine List.ext_getElem (by simp [hlen, hlenE]) fun s h₁ h₂ => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [termWordOf_term lo tl loT hτ untyped hcount hun st tw P Γ hq hop pv D₀ κ 𝔻 tab lens slotVal pairVal gs hrc lab
        rds dflt htab hlens hlo hdual hmate hunlo hsd h hgs hslot hpair hc hz (by simp at h₁; omega),
        List.getD_eq_getElem _ _ h₂]
    · rw [termEntry_combRoot hc hne' (by
        rw [length_preEntries, termEntry_preEntries _ _ (by have := List.length_pos_of_ne_nil hne; omega)]
        exact (hch.2.1 hne).2)]
      rw [termEntry_preEntries _ _ (List.length_pos_of_ne_nil hne), preEntry_snd]
      exact Prod.ext rfl (hch.2.1 hne).1

end Atoms

end SymPlGH.Record.Direct
