module

public import SymPlGH.Even.Direct.Typed.TypedDecoProgram
public import SymPlGH.Even.Direct.Typed.TypedCoreNodes
public import SymPlGH.Even.Direct.Replay.ReplayOracleStrip
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStrips
public import SymPlGH.Evaluation.Odd.Record.TypedLines
public import SymPlGH.Evaluation.Odd.Record.Even.EvenIslandLifted
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripProbeP

/-!
# The oracle at the typed datum

Lemma 14.37 (the oracle values of the word nodes; the strips of an island, read by reference), at the typed datum of
Lemma 14.24.

The oracle of the even evaluator at the typed datum reads the oracle values of the untyped compiled expression on the
typed decorated program: every value is read from the right lift of its word node (`tdOracle`), an explicit word by its
typed selected word, a reference by the reference to the typed port of its node at its lift with its member, and a
concatenation by its parts, the second from the lift after the letters of the first (`typedSel`). The typed value
reads the typed word of the letters of the untyped one (`letters_den_typedSel`), and has no repeated reference
(`noDupRef_typedSel`).

At a strip of an island the untyped value is the pair of the two runs of a node of the decorated program carrying the
strip word (`CoreStripQ` at the strip-word condition `StripWordAt`, read off the node tables by `strip_turnsOf`,
`strips_turnsOf`); typed, it is the pair of the two runs of one typed node, carrying the typed strip word
(`typedSel_stripPair`). Hence the typed oracle satisfies the condition `tdQ` of the strips at every word node of the
typed expression (`shapesAt_tdQ`, `fitsQ_typed`) and of its island cores (`fitsQ_core`); `tdQ` is the hypothesis
`StripOracleRef` of the strip handle (`stripOracleRef_tdQ`), and gives the letters of the strip values
(`strip_letters_tdQ`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (NoDupRef)
open PlanarCounting.Statement (ExactFieldPresentation)

/-! ## Typed terms -/

section Terms

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)

/-- **The letters of a term** over a decorated program, without its members: those of an explicit word, of the
decorated word of a reference in its orientation, and of the two parts of a concatenation. -/
def decoSelLetters {G : Type} : DecoSel R₀ G → List (Fin R₀.letters)
  | .lit s => s.map Sigma.fst
  | .ref j _ b => ((decoWordAt P j b).map Prod.fst).map lo
  | .cat x y => decoSelLetters x ++ decoSelLetters y
  | .dupRef _ _ _ _ => []

end Terms

/-! ## The strips of the compiled expression -/

section Replay

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ}

variable {K : Type} [Field K] [StarRing K] (isStrip : ℕ → Bool)
  (X : CompressedExpansion R.signature) (NT : NodeTables R.signature) (T : ReplayTable K)
  (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ) (capOf : MacroState → ℕ → CExpr R.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

end Replay

/-! ## The typed oracle -/

section Oracle

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters) (tl : Letter → H → Letter)
  (hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a) (P : DecoProgram)
  (outP : CExpr R₀.signature → H)

/-- **The right lifts of the word nodes of an expression at a right lift**, in the order of the word nodes: a composite
keeps the right lift for its arms, a tensor product reads its first arm at the right lift after the output of the
second, and a word node is read at the right lift (as `typedCExpr`). -/
def wordLiftsC : H → CExpr R₀.signature → List H
  | ρ, .comp f g => wordLiftsC ρ f ++ wordLiftsC ρ g
  | ρ, .tensor f g => wordLiftsC ((outP g)⁻¹ * ρ) f ++ wordLiftsC ρ g
  | ρ, .table _ _ _ => [ρ]
  | ρ, .identity _ => [ρ]
  | ρ, .cup _ => [ρ]
  | ρ, .cap _ => [ρ]
  | _, .occ _ => []
  | _, .read _ => []
  | _, .select _ => []

omit [Fintype H] in
/-- There is one word lift per word. -/
theorem length_wordLiftsC : ∀ (ρ : H) (c : CExpr R₀.signature), (wordLiftsC outP ρ c).length = nWord c
  | ρ, .comp f g => by
      simp only [wordLiftsC, List.length_append, length_wordLiftsC ρ f, length_wordLiftsC ρ g, nWord]
  | ρ, .tensor f g => by
      simp only [wordLiftsC, List.length_append, length_wordLiftsC _ f, length_wordLiftsC ρ g, nWord]
  | _, .table _ _ _ => rfl
  | _, .identity _ => rfl
  | _, .cup _ => rfl
  | _, .cap _ => rfl
  | _, .occ _ => rfl
  | _, .read _ => rfl
  | _, .select _ => rfl

/-- **The untyped oracle of an oracle table**: the listed term with its members read by a map, the empty word off the
list. -/
def tableOracle (turns : List (ℕ × DecoSel R₀ ℕ)) (val : ℕ → RT.Perms) (off : ℕ) : DecoSel R₀ RT.Perms :=
  ((turns.lookup off).getD (.lit [])).map val

/-- **The reading of the typed decorated program** at the typed datum: the datum letters of the typed letters, the
starting slot of a label at a typed letter that of its untyped letter, and the decoration of the copy of a node `i`
of the program `Pd` at a lift `l`, at the typed address `typedAddr i l`, the value of the decoration of `i` in the
permutations of the typed datum read at the twist `l⁻¹ κ i` accumulated above it (Lemmas 14.24 and 14.37).
-/
def tdReading (D₀ : DecoReading R₀) (loT : Letter → Fin RT.letters) (untyped : Fin RT.letters → Fin R₀.letters)
    (hcount : ∀ a, R₀.readerCount (untyped a) = RT.readerCount a) (vals : ℕ → RT.Perms) (Pd : DecoProgram)
    (act : H → RT.Perms → RT.Perms) (κ : ℕ → H) : DecoReading RT where
  lo := loT
  start lab a := Fin.cast (hcount a) (D₀.start lab (untyped a))
  decoVal := typedDecoVal vals Pd act κ

variable (wsT : WordProgram) (PT : DecoProgram) (DT : DecoReading RT) (stripL : ℕ → Bool)
  (stripOfT : ℕ → Word → Word → Option (List (Fin RT.letters)))

end Oracle

/-! ## The typed oracle reads the strips of the typed expression -/

section Shapes

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {P : DecoProgram}
  {outP : CExpr R₀.signature → H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) {wsT : WordProgram} {DT : DecoReading RT} {stripL : ℕ → Bool}
  {stripOfT : ℕ → Word → Word → Option (List (Fin RT.letters))}
  {stripOfB : ℕ → Word → Word → Option (List (Fin R₀.letters))}

variable (outP) in
/-- **A subterm of an expression with its word offset and its right lift**, along the reading of the typed expression:
a composite passes its right lift to both arms, a tensor product passes to its first arm the right lift after the output
of the second, and a second arm starts after the word nodes of the first. -/
inductive SubLiftC : CExpr R₀.signature → H → ℕ → CExpr R₀.signature → H → ℕ → Prop
  | refl (c : CExpr R₀.signature) (ρ : H) (off : ℕ) : SubLiftC c ρ off c ρ off
  | compL {f g J : CExpr R₀.signature} {ρ ρ' : H} {off off' : ℕ} :
      SubLiftC f ρ off J ρ' off' → SubLiftC (.comp f g) ρ off J ρ' off'
  | compR {f g J : CExpr R₀.signature} {ρ ρ' : H} {off off' : ℕ} :
      SubLiftC g ρ (off + nWord f) J ρ' off' → SubLiftC (.comp f g) ρ off J ρ' off'
  | tensorL {f g J : CExpr R₀.signature} {ρ ρ' : H} {off off' : ℕ} :
      SubLiftC f ((outP g)⁻¹ * ρ) off J ρ' off' → SubLiftC (.tensor f g) ρ off J ρ' off'
  | tensorR {f g J : CExpr R₀.signature} {ρ ρ' : H} {off off' : ℕ} :
      SubLiftC g ρ (off + nWord f) J ρ' off' → SubLiftC (.tensor f g) ρ off J ρ' off'

end Shapes

/-! ## The condition at the untyped nodes -/

section Base

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  (T : LiftedLetters RT R₀.letters H) (lo : Letter → Fin R₀.letters)
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) (outP : CExpr R₀.signature → H) (wsT : WordProgram) (PT : DecoProgram)
  (DT : DecoReading RT) (stripL : ℕ → Bool) (stripOfT : ℕ → Word → Word → Option (List (Fin RT.letters)))

end Base

/-! ## The typed oracle of a state -/

section Route

variable {L : ExactFieldPresentation} {R₀ RT : RecordDatum L} {H : Type} [Group H] [Fintype H]
  {T : LiftedLetters RT R₀.letters H} {lo : Letter → Fin R₀.letters} {tl : Letter → H → Letter}
  {hreaders : ∀ l a, RT.readerCount (T.lo l a) = R₀.readerCount a} {outP : CExpr R₀.signature → H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  (I : T.CouponImage mat) (ws : WordProgram) {wsT : WordProgram} {DT : DecoReading RT} {stripL : ℕ → Bool}
  {stripOfT : ℕ → Word → Word → Option (List (Fin RT.letters))}
  {stripOfB : ℕ → Word → Word → Option (List (Fin R₀.letters))}
  {K : Type} [Field K] [StarRing K] (X : CompressedExpansion R₀.signature) (NT : NodeTables R₀.signature)
  (Tb : ReplayTable K) (progOf : MacroState → DecoProgram) (addrOf raOf : MacroState → ℕ → ℕ)
  (capOf : MacroState → ℕ → CExpr R₀.signature)
  (segsOf : MacroState → ℕ → List (ℕ × Bool)) (entOf : MacroState → ℕ × Bool → List Bool)
  (nodePorts : MacroState → MacroVertex → List (List AccTerm))
  (nodeTurns : MacroState → MacroVertex → List (ℕ × DecoSel R₀ AccTerm))
  (nodeCarried : MacroState → MacroVertex → List (AccTerm × (ℕ × ℕ × Bool) × ℕ))

end Route

end SymPlGH.Record.Direct
