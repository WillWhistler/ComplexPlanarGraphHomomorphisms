module

public import SymPlGH.Paper.Section14PlusC1ArrProgram
public import SymPlGH.Even.Direct.LabelledTextLiftsProgram

/-!
# The members of the family of local matrices for every local label, as a program (proof of Lemma 14.36)

A bank program reads an address, the number of a right lift, a mask of readers and the code of a labelling, and prints
the index of a member of a family of `nb` local matrices. Run at the code of the labelling of every local label
`l < r`, its indices form a map `Fin r → Fin nb` (`c1BankVecP`), read back exactly where every index lies below `nb`
(`c1BankVecP_run`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Record.Direct
open SymPlGH.Record.Direct.CompileProg (NB BB)

attribute [local instance] Classical.propDecidable

variable {A : Type} {eA : BitEncoding A} {d : ℕ}
  (bankQ : Program ((A × ℕ) × (ℕ × List Bool × List (Fin d))) ℕ
    (prodBitEncoding (prodBitEncoding eA NB) (prodBitEncoding NB (prodBitEncoding (listBitEncoding BB)
      (listBitEncoding (finBitEncoding d))))) NB)
  {I : Type} {eI : BitEncoding I} (addrP : Program I (A × ℕ) eI (prodBitEncoding eA NB)) (rhoP : Program I ℕ eI NB)
  (qsP : Program I (List Bool) eI (listBitEncoding BB))
  (codeP : Program (ℕ × I) (List (Fin d)) (prodBitEncoding NB eI) (listBitEncoding (finBitEncoding d)))

variable (r nb : ℕ) [NeZero nb]

/-- The maps of the local labels to the members, as their lists of values. -/
def c1VecTags : List (Fin r → Fin nb) := (Finset.univ : Finset (Fin r → Fin nb)).toList

/-- The list of values of a map of the local labels to the members. -/
def c1VecVal (f : Fin r → Fin nb) : List ℕ := List.ofFn fun l => (f l : ℕ)

omit [NeZero nb] in
theorem c1VecVal_injective : Function.Injective (c1VecVal r nb) := by
  intro f g h
  funext l
  have := congrArg (fun w => w[(l : ℕ)]?) h
  simp only [c1VecVal, List.getElem?_ofFn, l.isLt, dite_true, Option.some.injEq] at this
  exact Fin.ext (by simpa using this)

/-- **The members of the family for every local label**, as a program: the index printed by the bank program at the
code of the labelling of every local label, read as a map. -/
def c1BankVecP : Program I (Fin r → Fin nb) eI (finTypeBits (Fin r → Fin nb)) :=
  let J := prodBitEncoding NB eI
  let one : Program (ℕ × I) ℕ J NB :=
    bankQ.comp ((addrP.comp (projectSecond NB eI)).fanout ((rhoP.comp (projectSecond NB eI)).fanout
      ((qsP.comp (projectSecond NB eI)).fanout codeP)))
  (exactFiniteTagLookupProgram (listBitEncoding NB) (finTypeBits (Fin r → Fin nb)) (c1VecTags r nb) (c1VecVal r nb)
      (fun _ => 0)).comp
    ((mapFramedList one).comp ((attachRetainedToFramedList NB eI).comp
      ((constant eI (listBitEncoding NB) (List.range r)).fanout (Program.identity eI))))

/-- The index printed by the bank program at the local label `l`. -/
def c1BankOne (y : I) (l : ℕ) : ℕ := bankQ.run (addrP.run y, rhoP.run y, qsP.run y, codeP.run (l, y))

/-- **The map printed is the map of the indices printed by the bank program**, where every index lies below `nb`. -/
theorem c1BankVecP_run (y : I) (h : ∀ l : Fin r, c1BankOne bankQ addrP rhoP qsP codeP y l < nb) :
    (c1BankVecP bankQ addrP rhoP qsP codeP r nb).run y =
      fun l => ⟨c1BankOne bankQ addrP rhoP qsP codeP y l, h l⟩ := by
  set f : Fin r → Fin nb := fun l => ⟨c1BankOne bankQ addrP rhoP qsP codeP y l, h l⟩ with hf
  have hlist : ((List.range r).map fun l => c1BankOne bankQ addrP rhoP qsP codeP y l) = c1VecVal r nb f := by
    apply List.ext_getElem (by simp [c1VecVal])
    intro i h1 h2
    simp [c1VecVal, hf]
  have hmem : c1VecVal r nb f ∈ (c1VecTags r nb).map (c1VecVal r nb) :=
    List.mem_map.mpr ⟨f, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩
  have hv := exactFiniteTagLookupProgram_value (listBitEncoding NB) (finTypeBits (Fin r → Fin nb)) (c1VecTags r nb)
    (c1VecVal r nb) (fun _ => 0) _ hmem
  have hrun : (c1BankVecP bankQ addrP rhoP qsP codeP r nb).run y =
      (exactFiniteTagLookupProgram (listBitEncoding NB) (finTypeBits (Fin r → Fin nb)) (c1VecTags r nb)
        (c1VecVal r nb) (fun _ => 0)).run (c1VecVal r nb f) := by
    rw [← hlist]
    simp [c1BankVecP, c1BankOne, Function.comp_def]
  rw [hrun]
  exact c1VecVal_injective r nb hv

end SymPlGH.Paper.Section14Record
