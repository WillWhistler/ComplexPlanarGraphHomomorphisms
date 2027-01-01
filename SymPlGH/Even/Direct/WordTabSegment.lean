module

public import SymPlGH.Even.Direct.WordTabFold
public import SymPlGH.Even.Direct.WordTabQueryP
public import SymPlGH.Evaluation.Odd.Record.LabelSegments

/-!
# The labels of the word tables as a segment of the labels of the support fold

Lemma 14.36 (the readings of the word tables) with the quotient lemma of
Section 12. The readings of the word tables of the typed program form the first segment of the
labels of the support fold (`LabelSegment`): three readings for every node (`rdsWP`, `lenWP`), the labels `tabLab` at
the typed reading of the tuple, read by `queryW`.

* `slotCodeOf`, `pairCodeOf`: the codes of the slots and of the members among `r` labels, under bounds on their
  numbers;
* `wordTabLab`, `wordTabSegment`: **the segment of the labels of the word tables**, from the programs of the typed
  program, of the datum letters, of the start numbers and of the values of the group words at the tuple;
* `wordTabSegment_congruent`: **its labels are label congruences on the domain** (`LabelSegment.Congruent`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct.CompileProg (NB BB)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## The codes of the slots and of the members -/

section Codes

variable {L : ExactFieldPresentation} {RT : RecordDatum L} {G : Type} [Fintype G] {r : ℕ}

/-- **The code of a slot among `r` labels**, when the slots are at most `r`. -/
def slotCodeOf (h : Fintype.card (Σ a : Fin RT.letters, Fin (RT.readerCount a)) ≤ r)
    (s : Σ a : Fin RT.letters, Fin (RT.readerCount a)) : Fin r :=
  Fin.castLE h (Fintype.equivFin _ s)

/-- The slot code is injective. -/
theorem slotCodeOf_injective (h : Fintype.card (Σ a : Fin RT.letters, Fin (RT.readerCount a)) ≤ r) :
    Function.Injective (slotCodeOf (RT := RT) h) :=
  (Fin.castLE_injective h).comp (Fintype.equivFin _).injective

/-- **The code of a member among `r` labels**, when the members are at most `r`. -/
def pairCodeOf (h : Fintype.card G ≤ r) (g : G) : Fin r := Fin.castLE h (Fintype.equivFin G g)

/-- The pair code is injective. -/
theorem pairCodeOf_injective (h : Fintype.card G ≤ r) : Function.Injective (pairCodeOf h) :=
  (Fin.castLE_injective h).comp (Fintype.equivFin G).injective

end Codes

/-! ## The readings of the word tables -/

section Readings

variable {L : ExactFieldPresentation} {R : RecordDatum L} {G : Type} (P : DecoProgram) {r : ℕ}
  (slots : List (Σ a : Fin R.letters, Fin (R.readerCount a))) (gs : List G)
  (slotVal : (Σ a : Fin R.letters, Fin (R.readerCount a)) → Fin r) (pairVal : G → Fin r)

/-- **The labels of the readings of the word tables are below three times the number of the nodes.** -/
theorem label_lt_of_mem_tabReadings {lv : ℕ × List (Fin r)} (h : lv ∈ tabReadings P slots gs slotVal pairVal) :
    lv.1 < 3 * P.length := by
  unfold tabReadings at h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
  rw [label_tabReading]
  have := i.isLt
  omega

end Readings

/-! ## The segment of the word tables -/

section Segment

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  (loT : Letter → Fin RT.letters) {A : H → Matrix RT.Reg RT.Reg L.K} {act : H → RT.Perms → RT.Perms}
  {readers : Fin R₀.letters → ℕ} {hreaders : ∀ l a, RT.readerCount (T.lo l a) = readers a}
  {τ : H → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist T A act readers hreaders τ)
  (untyped : Fin RT.letters → Fin R₀.letters) (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a)
  [Fintype (RT.Perms ⋊[actHom hτ.act hτ.mul] H)] {Context : Type} {bits : BitEncoding Context} {q r : ℕ}
  (arity : Context → ℕ) (PP PTP : Program Context DecoProgram bits decoProgramBits)
  (LTP : Program Letter (Fin RT.letters) (prodBitEncoding NB BB) (finBitEncoding RT.letters))
  (SNP : Program (((Context × (ℕ × ℕ)) × Fin R₀.letters) × List (Fin q)) ℕ
    (prodBitEncoding (prodBitEncoding (prodBitEncoding bits (prodBitEncoding NB NB)) (finBitEncoding R₀.letters))
      (listBitEncoding (finBitEncoding q))) NB)
  {eA : BitEncoding (RT.Perms × H)} (PVP : Program ((Context × ℕ) × List (Fin q)) (RT.Perms × H)
    (labelTupleBits bits q) eA)
  (κ : Context → ℕ → H) (D₀ : ∀ x, (Fin (arity x) → Fin q) → DecoReading R₀)
  (pv : ∀ x, (Fin (arity x) → Fin q) → ℕ → RT.Perms ⋊[actHom hτ.act hτ.mul] H)
  (slotVal : (Σ a : Fin RT.letters, Fin (RT.readerCount a)) → Fin r)
  (ι : RT.Perms × H ≃ RT.Perms ⋊[actHom hτ.act hτ.mul] H) (pairVal : RT.Perms ⋊[actHom hτ.act hτ.mul] H → Fin r)
  (dflt : Fin r)

/-- **The label of the readings of the word tables** at a context, a label and a tuple: `tabLab` of the typed program
at the typed reading of the tuple, with the values of the group words of the decorations. -/
def wordTabLab (x : Context) (ℓ : ℕ) (a : Fin (arity x) → Fin q) : Fin r :=
  tabLab (PTP.run x) slotVal pairVal (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x))
    (fun h' z => pv x z (decoOfAddr H (PP.run x) h')) dflt ℓ a

/-- **The segment of the labels of the word tables** (Lemma 14.36): the readings of the word tables of the typed
program with every slot and every member, their number, their labels at the typed reading and the query program,
when the programs compute the datum letters, the start numbers of the untyped reading and the values of the group
words at every tuple. -/
def wordTabSegment (hLT : ∀ y, LTP.run y = loT y)
    (hSN : ∀ x (z : Fin (arity x) → Fin q) lab a,
      ((D₀ x z).start lab a : ℕ) = SNP.run (((x, lab), a), List.ofFn z) % R₀.readerCount a)
    (hPV : ∀ x (z : Fin (arity x) → Fin q) g, PVP.run ((x, g), List.ofFn z) = ι.symm (pv x z g)) :
    LabelSegment bits q r arity where
  lenP := lenWP PTP
  rdsProgram := rdsWP PTP (Finset.univ : Finset (Σ a : Fin RT.letters, Fin (RT.readerCount a))).toList
    (Finset.univ : Finset (RT.Perms ⋊[actHom hτ.act hτ.mul] H)).toList slotVal pairVal
  lab := wordTabLab loT hτ untyped hcount arity PP PTP κ D₀ pv slotVal pairVal dflt
  queryP := queryW PP PTP LTP SNP PVP untyped slotVal ι pairVal dflt
  read x ℓ a := queryW_run loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x) PP PTP LTP SNP PVP slotVal ι pairVal
    dflt x a rfl hLT (hSN x a) (hPV x a) ℓ
  rds_lt x lv hlv := by
    rw [rdsWP_run] at hlv
    rw [lenWP_run]
    exact label_lt_of_mem_tabReadings _ _ _ _ _ hlv

variable (hq : RT.slotWidth ≤ q) {op : Fin q → Fin q → Fin q → Fin q}
  (hop : TwistOperation (RT.sortFrame hq Finset.univ) op) (D : (x : Context) → (Fin (arity x) → Fin q) → Prop)

/-- **The labels of the segment of the word tables are label congruences on the domain** (Section 12): when the
program computes the typed program, the domain is preserved, the codes are injective, the lists of the values of the
group words commute with the operation with fixed twists, the start slots combine under the operation, and every letter
reads as many slots as the sort of the start reader of its label or has a constant start on the domain. -/
theorem wordTabSegment_congruent (hLT : ∀ y, LTP.run y = loT y)
    (hSN : ∀ x (z : Fin (arity x) → Fin q) lab a,
      ((D₀ x z).start lab a : ℕ) = SNP.run (((x, lab), a), List.ofFn z) % R₀.readerCount a)
    (hPV : ∀ x (z : Fin (arity x) → Fin q) g, PVP.run ((x, g), List.ofFn z) = ι.symm (pv x z g))
    (hPT : ∀ x, PTP.run x = typedDecoProgram T lo tl (PP.run x))
    (hinj : Function.Injective (RT.sortFrame hq Finset.univ).label) (hDp : ∀ x, PreservesRelation op (D x))
    (hslotVal : Function.Injective slotVal) (hpairVal : Function.Injective pairVal) (tw : Context → ℕ → H)
    (hpvr : ∀ x z h, (pv x z h).right = tw x h)
    (hword : ∀ x h (z₁ z₂ z₃ : Fin (arity x) → Fin q), D x z₁ → D x z₂ → D x z₃ →
      hop.Commutes (pairList hτ hq (pv x z₁ h), pairList hτ hq (pv x z₂ h), pairList hτ hq (pv x z₃ h),
        pairList hτ hq (pv x (fun i => op (z₁ i) (z₂ i) (z₃ i)) h)))
    (st : Context → ℕ × ℕ → H × Fin R₀.letters)
    (hstart : ∀ x, StartsCombine hq op (D x) (D₀ x) fun lab => RT.letterSort (T.lo (st x lab).1 (st x lab).2))
    (hsl : ∀ x {i : ℕ} {p : Letter × (ℕ × ℕ)}, (typedDecoProgram T lo tl (PP.run x)).node i = .letter p →
      ∀ b : Bool, R₀.readerCount (untyped (loT (letterAt p b).1)) =
          RT.slots (RT.letterSort (T.lo (st x (letterAt p b).2.1).1 (st x (letterAt p b).2.1).2)) ∨
        ∀ z z', D x z → D x z' → (D₀ x z).start (letterAt p b).2.1 (untyped (loT (letterAt p b).1)) =
          (D₀ x z').start (letterAt p b).2.1 (untyped (loT (letterAt p b).1))) :
    (wordTabSegment loT hτ untyped hcount arity PP PTP LTP SNP PVP κ D₀ pv slotVal ι pairVal dflt hLT hSN hPV).Congruent
      op D := by
  intro x lv _
  show SymPlGH.Core.LabelCongruence op (D x) (fun a => tabLab (PTP.run x) slotVal pairVal
    (typedRd loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x))
    (fun h' z => pv x z (decoOfAddr H (PP.run x) h')) dflt lv.1 a)
  rw [hPT x]
  exact labelCongruence_tabLab_typed loT hτ (PP.run x) untyped hcount (κ x) (D₀ x) (pv x) (D x) hq hop slotVal pairVal
    dflt (st x) hinj (hDp x) hslotVal hpairVal (tw x) (hpvr x) (hword x) (hstart x) (hsl x) lv.1

end Segment

end SymPlGH.Record.Direct
