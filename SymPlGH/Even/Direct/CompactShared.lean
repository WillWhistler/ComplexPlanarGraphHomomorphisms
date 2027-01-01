module

public import SymPlGH.Even.Direct.CompactOracle
public import SymPlGH.Even.Direct.PositionsExtra
public import SymPlGH.Even.Direct.PositionsShort

/-!
# An output with sharing from the compressed positions

See Lemmas 14.34 and 14.37. The compressed positions of the far words (`PositionsDeco`) give an output with
sharing of the instrumented elimination (`positionsShared_of_positionsDeco`): the standalone nodes are the labelled
program, the extra program with its decorations renamed to the addresses of their group words (`renameDeco`), and one
decoration node per strip carrying the member of the strip, so that the strip reads one node under the unit; the
group words are the unit followed by the compiled terms; every other oracle value is compiled with its references off
the program replaced by the empty word (`guardRefs`), which reads the same selected letters; the carried positions are
those off the rails (`carriedOff`). The compact values read the selected letters of the values exactly, so they read
them off any summed letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Renaming the decorations -/

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## The decorations a program uses -/

/-- The decorations of the decoration nodes of a program. -/
def DecoProgram.decos (Q : DecoProgram) : List ℕ := Q.filterMap fun n => match n with
  | .deco h _ => some h
  | _ => none

/-- The decoration of a decoration node of the program is among its decorations. -/
theorem mem_decos {Q : DecoProgram} {h i : ℕ} (hn : DecoNode.deco h i ∈ Q) : h ∈ Q.decos :=
  List.mem_filterMap.mpr ⟨_, hn, rfl⟩

/-- The node at an address is a node of the program or the empty node. -/
theorem node_mem_or_empty (Q : DecoProgram) (i : ℕ) : Q.node i ∈ Q ∨ Q.node i = .empty := by
  unfold DecoProgram.node
  by_cases hi : i < Q.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact Or.inl (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Or.inr rfl

/-- **Every decoration of a letter of a word of a program is a decoration of one of its decoration nodes.** -/
theorem mem_decos_of_word (Q : DecoProgram) : ∀ i, ∀ t ∈ Q.word i, ∀ h ∈ t.2.2, h ∈ Q.decos := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
      intro t ht h hh
      rw [DecoProgram.word_eq_node] at ht
      have hw : ∀ j, ∀ t ∈ (if j < i then Q.word j else []), ∀ h ∈ t.2.2, h ∈ Q.decos := by
        intro j t ht h hh
        split_ifs at ht with hj
        · exact ih j hj t ht h hh
        · exact absurd ht List.not_mem_nil
      rcases node_mem_or_empty Q i with hmem | hemp
      · generalize hn : Q.node i = n at ht hmem
        cases n with
        | empty => exact absurd ht List.not_mem_nil
        | letter p =>
            simp only [DecoNode.read, List.mem_singleton] at ht
            subst ht
            exact absurd hh List.not_mem_nil
        | cat l r =>
            simp only [DecoNode.read, List.mem_append] at ht
            rcases ht with ht | ht
            · exact hw l t ht h hh
            · exact hw r t ht h hh
        | dual j =>
            simp only [DecoNode.read, List.mem_map, List.mem_reverse] at ht
            obtain ⟨u, hu, rfl⟩ := ht
            exact hw j u hu h hh
        | deco g j =>
            simp only [DecoNode.read, List.mem_map] at ht
            obtain ⟨u, hu, rfl⟩ := ht
            simp only [DecoLetter.decorate, List.mem_cons] at hh
            rcases hh with rfl | hh
            · exact mem_decos hmem
            · exact hw j u hu h hh
      · rw [hemp] at ht
        exact absurd ht List.not_mem_nil

/-- Every decoration of a letter of a decorated word is a decoration of the program. -/
theorem mem_decos_of_decoWordAt (Q : DecoProgram) (i : ℕ) (b : Bool) :
    ∀ t ∈ decoWordAt Q i b, ∀ h ∈ t.2.2, h ∈ Q.decos := by
  intro t ht h hh
  cases b
  · simp only [decoWordAt, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_reverse] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact mem_decos_of_word Q i u hu h hh
  · simp only [decoWordAt, ↓reduceIte] at ht
    exact mem_decos_of_word Q i t ht h hh

end SymPlGH.Record.Direct

namespace SymPlGH.Evaluation.Odd.Record.DecoSel

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Record.Direct (DecoProgram)

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-! ## References off the program -/

end SymPlGH.Evaluation.Odd.Record.DecoSel

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.EvenProg
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Compiling terms after a program -/
/-- **Terms compiled one after the other**: the program and the addresses of the terms. -/
def compileList : List AccTerm → List GroupWordNode → List GroupWordNode × List ℕ
  | [], ws => (ws, [])
  | a :: as, ws =>
    ((compileList as (compileAcc a ws).1).1, (compileAcc a ws).2 :: (compileList as (compileAcc a ws).1).2)


/-- A lookup in a list with its values mapped by their keys. -/
theorem lookup_map_key {α β γ : Type} [BEq α] [LawfulBEq α] (f : α → β → γ) :
    ∀ (l : List (α × β)) (a : α), (l.map fun t => (t.1, f t.1 t.2)).lookup a = (l.lookup a).map (f a)
  | [], _ => rfl
  | (k, v) :: l, a => by
      simp only [List.map_cons, List.lookup]
      cases hak : a == k
      · exact lookup_map_key f l a
      · simp only [beq_iff_eq] at hak
        subst hak
        rfl

/-- A plain program has no decorations. -/
theorem decos_of_plain {Q : DecoProgram} (hQ : Q.Plain) : Q.decos = [] := by
  unfold DecoProgram.decos
  rw [List.filterMap_eq_nil_iff]
  intro n hn
  cases n with
  | deco h i => exact absurd rfl (hQ _ hn h i)
  | _ => rfl

/-- The decorations of a concatenation are the concatenated decorations. -/
theorem decos_append (Q Q' : DecoProgram) : (Q ++ Q').decos = Q.decos ++ Q'.decos := by
  simp [DecoProgram.decos, List.filterMap_append]

/-! ## The output with sharing -/

section Shared

variable {L : ExactFieldPresentation} {R : RecordDatum L}
  (P extra : DecoProgram) (decoWord : ℕ → AccTerm) (stripKey : ℕ → Bool) (sd : ℕ → ℕ × Bool × AccTerm)
  (keys : List ℕ)

variable (turns : List (ℕ × DecoSel R AccTerm)) (carried : List (AccTerm × (ℕ × ℕ × Bool) × ℕ))
  (inp : List (ℕ × DecoSel R AccTerm))
/-- The compiled decoration words after the unit. -/
def decoAddrs : List GroupWordNode × List ℕ := compileList (extra.decos.map decoWord) [.one]

/-- The members of the keys compiled after the decoration words. -/
def memberAddrs : List GroupWordNode × List ℕ :=
  compileList (keys.map fun off => (sd off).2.2) (decoAddrs extra decoWord).1

/-- The address of the member of a key. -/
def keyMemberAt (off : ℕ) : ℕ := (memberAddrs extra decoWord sd keys).2.getD (keys.idxOf off) 0

/-- The node of a key: its strip node decorated by its member, the empty node off the two programs. -/
def keyNode (off : ℕ) : DecoNode :=
  if (sd off).1 < P.length + extra.length then .deco (keyMemberAt extra decoWord sd keys off) (sd off).1 else .empty

/-- Every selection has size at least one. -/
theorem one_le_size {G : Type} : ∀ σ : DecoSel R G, 1 ≤ σ.size
  | .lit _ => le_rfl
  | .ref _ _ _ => le_rfl
  | .cat x _ => by have := one_le_size x; simp only [DecoSel.size]; omega
  | .dupRef _ _ _ _ => le_rfl


end Shared

/-! ## From the compressed positions -/

section Deco

variable {L : ExactFieldPresentation} {R : RecordDatum L} {K : Type} [Field K] [StarRing K]
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K) (Dd : ReplayDeco)
  (hpos : ∀ a, 0 < R.readerCount a) (transportLabel : ℕ) (coreOf : ℕ → Option CoreKind) (rail : Letter → Bool)
  (stripL : ℕ → Bool)

end Deco

end SymPlGH.Record.Direct
