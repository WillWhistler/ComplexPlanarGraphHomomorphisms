module

public import SymPlGH.Paper.Section14RecordPlusEntryLegNames
public import SymPlGH.Paper.Section14RecordPlusEntryValuesAssembly

/-!
# The value printed at a leg read backwards (Section 14.10, Lemma 14.47; Lemma 14.37)

A member of the oracle whose value at its reader follows the transport of a chain of letters from the reader of a
text variable, from a typed letter of the sort of the start reader of its label, prints the slot of that variable moved
along the chain (`memberVal_eq_transport`): the one-member form of `turnValuesAt_flowTurnsC`. At the leaves of the legs
read backwards (`Record.bwdLegExtras`) this is the name of the leg.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

section Member

variable {L : ExactFieldPresentation} {RT : RecordDatum L} [RT.PrincipalReaders]

/-- **A reader slot read through a value following a transport is the transported slot**: when the slot `i` of the
reader `x` is the value `V` of the slot `is` of the start reader `xs`, and `V` follows `φ` from a typed letter of the
sort of `xs`, then `i` is `φ is`. -/
theorem readerSlot_of_follows {φ : Equiv.Perm ℕ} {V : Equiv.Perm (Σ s, Fin (RT.slots s))} {x xs a a' : Fin RT.letters}
    {i : Fin (RT.readerCount x)} {is : Fin (RT.readerCount xs)}
    (hV : (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) = V ⟨RT.letterSort xs, RT.readerSlot xs is⟩)
    (hsa : RT.letterSort a = RT.letterSort xs) (hf : Follows φ V a a') : (i : ℕ) = φ is := by
  have hf' : Follows φ V xs a' := hf.congr_sort hsa rfl
  have his : (is : ℕ) < RT.slots (RT.letterSort xs) := (RT.readerCount_eq_slots xs) ▸ is.isLt
  obtain ⟨hlt, e⟩ := hf' is his
  have h2 : (⟨RT.letterSort xs, RT.readerSlot xs is⟩ : Σ s, Fin (RT.slots s)) = ⟨RT.letterSort xs, ⟨is, his⟩⟩ :=
    congrArg (Sigma.mk _) (Fin.ext (RT.readerSlot_val xs is))
  rw [h2, e] at hV
  have := congrArg (fun p : Σ s, Fin (RT.slots s) => (p.2 : ℕ)) hV
  simpa using this

/-- **The value printed by a member following a transport** (Lemma 14.47): a member reading the slot `u` of
the reader slot `i` of `x`, the value `V` of the slot `is` of the start reader `xs` that the text tuple names at the
variable `sv`, prints the slot of that variable moved by `φ`, when `V` follows `φ` from a typed letter of the sort of
`xs`. -/
theorem memberVal_eq_transport {d : ℕ} {φ : Equiv.Perm ℕ} {V : Equiv.Perm (Σ s, Fin (RT.slots s))}
    {u : Fin d} {x xs a a' : Fin RT.letters} {i : Fin (RT.readerCount x)} {is : Fin (RT.readerCount xs)}
    {y : List (Fin d)} {sv : ℕ} (hu : u.val = i.val)
    (hV : (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) = V ⟨RT.letterSort xs, RT.readerSlot xs is⟩)
    (hy : (y[sv]?).map Fin.val = some is.val) (hsa : RT.letterSort a = RT.letterSort xs) (hf : Follows φ V a a') :
    u.val = φ (slotVal y sv) := by
  have hsv : slotVal y sv = is := by simp [slotVal, hy]
  rw [hu, hsv]
  exact readerSlot_of_follows hV hsa hf

end Member

section Plus

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record)
  {RT : RecordDatum P.L} [RT.PrincipalReaders] {G : Type} [Group G]
  (TL : LiftedLetters RT P.R.letters G) {act : G → RT.Perms → RT.Perms} {d : ℕ}
  (code : RT.Perms ↪ Fin d) (passes : ℕ → ℕ × Bool → ℕ × Bool → ℕ → Prop)

/-- **The name printed at a leg read backwards** (Lemma 14.47; Lemma 14.37): when the member of the leg `k`
reads the slot `u` through a value `V` that follows, from a typed letter of the sort of the start reader of its label,
the transport of a chain of letters from the reader of the start of the run of the leg to the letter of the leg, the
member prints the slot of the start variable moved along that chain. -/
theorem legPrinter_correct (y : List (Fin d)) (k : ℕ) (u : Fin d)
    (hleg : ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ) (V : Equiv.Perm (Σ s, Fin (RT.slots s)))
      (x xs a a' : Fin RT.letters) (i : Fin (RT.readerCount x)) (is : Fin (RT.readerCount xs)),
      (x₀, (Record.bwdLegLab Cat K r k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s (Record.bwdLegLetter Cat K r k) ∧
      u.val = i.val ∧
      (⟨RT.letterSort x, RT.readerSlot x i⟩ : Σ s, Fin (RT.slots s)) = V ⟨RT.letterSort xs, RT.readerSlot xs is⟩ ∧
      (y[(Record.bwdLegLab Cat K r k).1]?).map Fin.val = some is.val ∧ RT.letterSort a = RT.letterSort xs ∧
      Follows (chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s) V a a') :
    ∃ (s : List (FlowStep × Bool)) (x₀ : ℕ × ℕ),
      (x₀, (Record.bwdLegLab Cat K r k).1) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      LetterChainOK (Record.tws Cat K r) passes (Record.plusD Cat K r) x₀ s (Record.bwdLegLetter Cat K r k) ∧
      u.val = chainTransport TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) 1 (Record.plusD Cat K r) y s (slotVal y (Record.bwdLegLab Cat K r k).1) := by
  obtain ⟨s, x₀, V, x, xs, a, a', i, is, h0, hc, hu, hV, hy, hsa, hf⟩ := hleg
  exact ⟨s, x₀, h0, hc, memberVal_eq_transport hu hV hy hsa hf⟩

end Plus

end SymPlGH.Paper.Section14Record
