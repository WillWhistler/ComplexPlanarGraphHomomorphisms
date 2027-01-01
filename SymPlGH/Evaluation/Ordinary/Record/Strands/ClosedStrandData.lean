module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.RelabelEntries
public import SymPlGH.Evaluation.Ordinary.Record.Strands.StrandWiring
public import SymPlGH.Evaluation.Ordinary.Record.Strands.LetterClosure

/-!
# The strand data over tables closed under adjoint and conjugation

See Lemma 17.27. The witness of
the cap rule reads the reflected template with the adjoint-conjugate and the conjugate of every
letter, so the letters of the strand data are read from the tables of the slots closed under the
two operations (`closedTab`). The programs of the roles and readers read the slot tables
(`couponLS`, `readerLS`); relabelled into the closed tables with both flags off (`closeLetter`,
`closedKind false false`) they have the same moves (`closedLetters_closeLetter`,
`tabOf_closedKind`). So the coupon and reader programs over the closed tables (`couponLC`,
`readerLC`) have the shapes of their words, are homogeneous, have nonzero plain and root coupons
and consistent atoms, from the same facts of the slot tables.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open Strand Matrix SymPlGH.Evaluation.Odd.Record

section Close

variable {K : Type} [CommRing K] {sd : ℕ} (σ : K →+* K) {c R D : ℕ}
  (tabL : Fin R → Config D → Matrix (Fin sd) (Fin sd) K × ZMod 2)

/-- **A letter of the slot tables as a letter of the closed tables**: constants stay, a table letter
becomes the letter of the same table with both flags off. -/
def closeLetter : Fin (lettersOf c R D) → Fin (lettersOf c (closedCount R) D) :=
  Fin.addCases (fun j => Fin.castAdd _ j)
    fun i => Fin.natAdd c (kindCfg (closedKind false false (kindCfg.symm i).1, (kindCfg.symm i).2))

variable (constL : Fin c → Matrix (Fin sd) (Fin sd) K)

/-- The closed table of an original kind is the original table. -/
alias closedTab_closedKind := SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.closedTab_kind

/-- **The closed letter of a letter is the letter.** -/
theorem TabOf_closeLetter (a : Fin (lettersOf c R D)) :
    TabOf constL (closedTab σ tabL) (closeLetter a) = TabOf constL tabL a := by
  induction a using Fin.addCases with
  | left j => simp [TabOf, closeLetter]
  | right i => simp [TabOf, closeLetter, closedTab_closedKind]

/-- **The table of a slot with both flags off reads the closed letter.** -/
theorem tabOf_closedKind (κ : Fin R) (τ : Config D) :
    tabOf (c := c) (closedTab σ tabL) (closedKind false false κ) τ =
      (closeLetter (tabOf (c := c) tabL κ τ).1, (tabOf (c := c) tabL κ τ).2) := by
  simp [tabOf, closeLetter, closedTab_closedKind]

end Close

/-! ## The closed strand data of the compiled roles -/

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W) (roleOf : Fin T.signature.coupons → CompiledRole N W)
  {n sd : ℕ} [NeZero sd] (crd : G × Fin n ↪ Fin sd) {D : ℕ}
  [NeZero D] (trs : SlotKey N → Config D → G × G × G)
  (fr : Slot N T.letters T.signature.coupons → Fin D → Fin D → Fin D → Matrix (Fin n) (Fin n) Lp.K)
  (frR : Slot N T.letters T.signature.coupons → Fin D → G → Matrix (Fin n) (Fin n) Lp.K)
  (frSh : Slot N T.letters T.signature.coupons → Config D → ZMod 2)
  (plainM : Slot N T.letters T.signature.coupons → Matrix (Fin sd) (Fin sd) Lp.K) (σ : Lp.K →+* Lp.K)

/-- The number of closed tables of the slots. -/
abbrev closedSlots (N : ℕ) (T : TypedRecordTables Lp) : ℕ := closedCount (slotCount N T.letters T.signature.coupons)

/-- The number of letters of the closed tables, with the identity constant. -/
abbrev closedSlotLetters (N : ℕ) (T : TypedRecordTables Lp) (D : ℕ) : ℕ := lettersOf 1 (closedSlots N T) D

/-- **The letter table of the closed slot tables.** -/
def strandTabC : Fin (closedSlotLetters N T D) → Matrix (Fin sd) (Fin sd) Lp.K :=
  closedLetters σ (slotTab crd trs fr frR frSh plainM)

/-- **The closed slot tables at configurations.** -/
def strandTabOfC (κ : Fin (closedSlots N T)) (τ : Config D) : Fin (closedSlotLetters N T D) × ZMod 2 :=
  tabOf (c := 1) (closedTab σ (slotTab crd trs fr frR frSh plainM)) κ τ

/-- The entry of a slot program over the closed tables. -/
abbrev closeEntry (e : LocalEntry (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)
    (slotCount N T.letters T.signature.coupons)) : LocalEntry (closedSlotLetters N T D) (closedSlots N T) :=
  mapEntry closeLetter (closedKind false false) e

/-- **The program of a coupon over the closed tables.** -/
def couponLC (c : Fin T.signature.coupons) : List (LocalEntry (closedSlotLetters N T D) (closedSlots N T)) :=
  (couponLS ρ roleOf (D := D) c).map closeEntry

/-- **The program of a reader over the closed tables.** -/
def readerLC (a : Fin T.letters) : List (LocalEntry (closedSlotLetters N T D) (closedSlots N T)) :=
  (readerLS ρ (D := D) a).map closeEntry

/-- The table of a closed letter is the table of the letter. -/
theorem strandTabC_close (a : Fin (lettersOf 1 (slotCount N T.letters T.signature.coupons) D)) :
    strandTabC crd trs fr frR frSh plainM σ (closeLetter
        a) = strandTab crd trs fr frR frSh plainM a := by
  unfold strandTabC closedLetters strandTab
  exact TabOf_closeLetter σ _ _ a

/-- The table of a closed kind is the table of the kind. -/
theorem strandTabOfC_close (κ : Fin (slotCount N T.letters T.signature.coupons)) (τ : Config D) :
    strandTabOfC crd trs fr frR frSh plainM σ (closedKind false false κ) τ =
      (closeLetter (strandTabOf crd trs fr frR frSh plainM κ τ).1,
        (strandTabOf crd trs fr frR frSh plainM κ τ).2) := by
  unfold strandTabOfC strandTabOf
  exact tabOf_closedKind σ _ κ τ

variable (hcov : ∀ c, ρ.coupon (roleOf c) = c)

/-- **The reader programs over the closed tables act on the strands of their letter.** -/
theorem readerShape_closed :
    ReaderShape (sOf ρ) (readerLC ρ (D := D)) (strandTabC crd trs fr frR frSh plainM σ)
      (strandTabOfC crd trs fr frR frSh plainM σ) :=
  readerShape_mapEntry closeLetter (closedKind false false) _ _ _ _
    (strandTabC_close crd trs fr frR frSh plainM σ) (strandTabOfC_close crd trs fr frR frSh plainM σ)
    (sOf ρ) _ (readerShape_strands ρ crd trs fr frR frSh plainM)

variable (par : Fin sd → ZMod 2) (parI : Fin n → ZMod 2) (hpar : ∀ g i, par (crd (g, i)) = parI i)
  (hfr : ∀ sl v v₁ v₂, HomogMat parI (fr sl v v₁ v₂) (frSh sl (v, v₁, v₂)))
  (hfrR : ∀ sl (τ : Config D) h, HomogMat parI (frR sl τ.1 h) (frSh sl τ))
  (hplainH : ∀ (sl : Slot N T.letters T.signature.coupons) (τ : Config D), sl.Plain → HomogMat par (plainM sl) (frSh sl
      τ))

include hpar hfr hfrR hplainH in
/-- **The reader programs over the closed tables are homogeneous.** -/
theorem readerLC_homog (a : Fin T.letters) :
    ∀ e ∈ readerLC ρ (D := D) a, ∀ τ, MoveHomog par (localMove (strandTabC crd trs fr frR frSh plainM σ)
      (strandTabOfC crd trs fr frR frSh plainM σ) τ e) :=
  homog_mapEntry closeLetter (closedKind false false) _ _ _ _
    (strandTabC_close crd trs fr frR frSh plainM σ) (strandTabOfC_close crd trs fr frR frSh plainM
        σ) par _
    (readerLS_homog ρ crd trs fr frR frSh plainM par parI hpar hfr hfrR hplainH a)

variable (hinj : ∀ k, roleOf (ρ.coupon k) = k)
  (hRootNZ : plainM .rootU ≠ 0)
  (hSwapInv : ∀ ℓ ℓ', ∃ B, B * plainM (.swap ℓ ℓ') = 1) (hBlockInv : ∀ c j, ∃ B, B * plainM (.blockA c j) = 1)
  (hLineNZ : ∀ ℓ, plainM (.lineCup ℓ) ≠ 0)

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
