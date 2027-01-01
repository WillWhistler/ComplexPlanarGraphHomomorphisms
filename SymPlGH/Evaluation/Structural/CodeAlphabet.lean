module

public import SymPlGH.Evaluation.Ordinary.StructuralAlphabet
public import SymPlGH.Evaluation.Symmetric.Completion
public import SymPlGH.Evaluation.Structural.CodeOpeningInput

/-!
# The structural alphabet with the code projection

Theorem 17.5 with
the actual projection `P_K` onto the code.

`codeAlphabet D P_K` adds `P_K` on the pair `V V` to the structural alphabet. Its generated maps
contain those of the structural alphabet (`structural_le`). The cabled four-cycle is a passage of
the enlarged alphabet as soon as `P_K` is natural for it on both sides (`codePassage`; the
naturality is Lemma 17.6, Theorem 17.5). The genuine duality is inherited
(`codeDuals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Structural

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix SymPlGH.Evaluation.Ordinary
open SymPlGH.Evaluation.Parity
open scoped Matrix Kronecker

/-- The code projection as a generator on the pair. -/
inductive CodeGen : Word Unit → Word Unit → Type
  | code : CodeGen pair pair

variable {n : ℕ} (D : TriangleData n) (PK : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ)

/-- **The structural alphabet with the code projection** `P_K` on `V V`. -/
def codeAlphabet : Alphabet Unit where
  dim _ := n
  Gen X Y := StructuralGen X Y ⊕ CodeGen X Y
  read
    | .inl g => (structuralAlphabet D).read g
    | .inr .code => PK

/-- The code projection lies in the span of the code alphabet. -/
theorem code_mem : PK ∈ (codeAlphabet D PK).homSpan pair pair :=
  (codeAlphabet D PK).gen_mem (Sum.inr CodeGen.code)

/-- The generated maps of the structural alphabet are generated in the enlarged alphabet. -/
theorem structural_le (X Y : Word Unit) :
    (structuralAlphabet D).homSpan X Y ≤ (codeAlphabet D PK).homSpan X Y :=
  (structuralAlphabet D).homSpan_le (fun X Y => (codeAlphabet D PK).homSpan X Y)
    (fun g => (codeAlphabet D PK).gen_mem (Sum.inl g))
    (fun X => (codeAlphabet D PK).one_mem X)
    (fun X Y Z => (codeAlphabet D PK).read_mem (.assoc X Y Z))
    (fun X => (codeAlphabet D PK).read_mem (.unitL X))
    (fun X => (codeAlphabet D PK).read_mem (.unitR X))
    (fun hg hh => (codeAlphabet D PK).comp_mem hg hh)
    (fun hg hh => (codeAlphabet D PK).tensor_mem hg hh)
    (fun hg => (codeAlphabet D PK).adjoint_mem hg) X Y

/-- Every structural map lies in the span of the code alphabet. -/
theorem structural_mem {X Y : Word Unit} {f : Mat (fun _ : Unit => n) X Y}
    (hf : f ∈ (structuralAlphabet D).homSpan X Y) : f ∈ (codeAlphabet D PK).homSpan X Y :=
  structural_le D PK X Y hf

/-- The letter crossing of the enlarged alphabet: the four-cycle. -/
def codeCross : ∀ ℓ ℓ' : Unit, Mat (codeAlphabet D PK).dim
    (.tensor (.letter ℓ) (.letter ℓ')) (.tensor (.letter ℓ') (.letter ℓ)) :=
  fun _ _ => fourCycle D

/-- **The cabled four-cycle on the enlarged alphabet** (Theorem 17.5): a passage, given the
braid relation in its two naturality forms and the naturality of `P_K` on both sides
(Lemmas 17.4 and 17.6). -/
def codePassage
    (braidRight : PassageNatural (structuralAlphabet D) n (fun ℓ' => structuralCross D () ℓ')
      ((structuralAlphabet D).read StructuralGen.four))
    (braidLeft : NaturalLeft (structuralAlphabet D) (structuralCross D)
      ((structuralAlphabet D).read StructuralGen.four) (.letter ()))
    (codeRight : PassageNatural (codeAlphabet D PK) n (fun ℓ' => codeCross D PK () ℓ')
      (X := pair) (Y := pair) PK)
    (codeLeft : NaturalLeft (codeAlphabet D PK) (codeCross D PK) (X := pair) (X' := pair) PK
      (.letter ())) :
    Passage (codeAlphabet D PK) :=
  passageOfLetters (codeAlphabet D PK) (codeCross D PK)
    (fun ℓ ℓ' => structural_mem D PK (structuralCross_mem D ℓ ℓ'))
    (fun ℓ ℓ' => structuralCross_unitary D ℓ ℓ')
    (fun ℓ _ _ g => by
      cases ℓ
      rcases g with g | g
      · cases g with
        | copy => exact copy_passageNatural D ()
        | unit => exact unit_passageNatural D ()
        | four => exact braidRight
      · cases g
        exact codeRight)
    (fun g ℓ => by
      cases ℓ
      rcases g with g | g
      · cases g with
        | copy => exact copy_naturalLeft D ()
        | unit => exact unit_naturalLeft D ()
        | four => exact braidLeft
      · cases g
        exact codeLeft)

/-- **The genuine duality of the enlarged alphabet**, inherited from the structural alphabet. -/
def codeDuals : LetterDuals (codeAlphabet D PK) where
  dual _ := ()
  pair _ := Equiv.refl (Fin n)
  coev_mem a := structural_mem D PK ((structuralDuals D).coev_mem a)
  ev_mem a := structural_mem D PK ((structuralDuals D).ev_mem a)

end SymPlGH.Evaluation.Structural
