module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerLayers
public import SymPlGH.Evaluation.Ordinary.Record.StrandTemplates
public import SymPlGH.Evaluation.Ordinary.Record.FlattenTagged
public import SymPlGH.Evaluation.Ordinary.Record.StrandEval
/-!
# The strand template of the compiled expression

Lemma 17.27: the compiled expression `compiledExpr ρ groups` is the root
coupon followed by layers, each a reader or a role coupon at a position of the current word. Its
tagged strand program at any tag tuple is printed from the layers: the strand program of the
coupon of every role shifted by the layer position, and at the `t`-th reader one tag move whose
letter is read from the tuple at position `t` (`layerTemplate`, `compiledTemplate`).

`compiledTemplate_flattenTS`: for every tuple `z` of the length of the tags, the tags decode
(`decodeTags`, all tag values `Fin d` allowed) and the instantiated template is the tagged
strand program `flattenTS` of the compiled expression at the decoded tags.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record PlanarCounting.Statement
open Strand

variable {N : ℕ} {W : Type} {L : ExactFieldPresentation} {T : TypedRecordTables L}
  (ρ : CompiledRoles T N W)
variable {K : Type} [CommRing K] {sd : ℕ} [NeZero sd] {m R d : ℕ} [NeZero m] [NeZero R] [NeZero d]
  (Tab : Fin m → Matrix (Fin sd) (Fin sd) K)
  (couponT : Fin T.signature.coupons → List (MoveCode m))
  (readerKind : Fin T.letters → Fin R) (tagLetter : Fin R → Fin d → Fin m)

/-! ## Moves of codes -/

/-- The move with parity shift of a code. -/
def codeMove (μ : MoveCode m) : Move K sd × ZMod 2 := (μ.decode.1.toMove Tab, μ.decode.2)

/-- A code shifted by `k` slots. -/
def shiftCode (k : ℕ) (μ : MoveCode m) : MoveCode m := (μ.1, k + μ.2.1, μ.2.2.1, μ.2.2.2)

/-- The strand program of a coupon. -/
def progC (c : Fin T.signature.coupons) : List (Move K sd × ZMod 2) := (couponT c).map (codeMove Tab)

/-! ## Decoding and flattening together -/

/-! ## The layers -/

/-! ## The compiled expression -/

/-- The number of readers among layers. -/
def readCount : List (Layer N W) → ℕ
  | [] => 0
  | ⟨_, .read _⟩ :: rest => readCount rest + 1
  | ⟨_, .role _⟩ :: rest => readCount rest

/-- If the layers run on a word, building the template along them succeeds and gives an expression
    for the result. -/
theorem foldl_buildStep_of_run (w₀ : List (CompiledLetter N)) :
    ∀ (Ls : List (Layer N W)) (w : List (CompiledLetter N))
      (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) (w' : List (CompiledLetter N)),
      runLayers ρ.words w Ls = some w' →
      ∃ e', Ls.foldl (buildStep ρ w₀) (some ⟨w, e⟩) = some ⟨w', e'⟩
  | [], w, e, w', h => by
    simp only [runLayers, Option.some.injEq] at h
    subst h; exact ⟨e, rfl⟩
  | ℓ :: Ls, w, e, w', h => by
    simp only [runLayers] at h
    split_ifs at h with hf
    simp only [List.foldl_cons, buildStep, hf, ↓reduceDIte]
    exact foldl_buildStep_of_run w₀ Ls _ _ w' h

/-! ## The template -/

/-- A move code as a template entry without tag. -/
def liftCode (μ : MoveCode m) : TemplateEntry m R := (μ, (false, false, 0, 0))

/-- The tag entry of a reader of kind `κ` at the slot `pos`, reading position `t` of the tuple. -/
def tagEntry (pos : ℕ) (κ : Fin R) (t : ℕ) : TemplateEntry m R := ((1, pos, 0, 0), (true, false, t, κ))

/-! ## The complete entry of the compiled expression -/

end SymPlGH.Evaluation.Ordinary.TypedRecord
