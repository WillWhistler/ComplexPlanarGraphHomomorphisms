module

public import SymPlGH.Evaluation.Ordinary.Record.Compiler.CompilerRoles
public import SymPlGH.Evaluation.Ordinary.Record.Bridge

/-!
# Layers of the compiled expression, its shape and the compiler

Theorem 17.23 (readers at the half-edges, including both sides of a gate), Lemma 17.26 (a
tree state followed by innermost caps); Theorem 15.20 for the printed form.

The compiled expression is a composite of **layers**, each an operation (a reader or a coupon of
a role) at a position of the current word, beside identities (`Layer`, `Layer.apply`). Built
over fixed record tables through the roles (`CompiledRoles`), a list of layers that fits the
words gives an expression (`buildLayers`); its tokens are those of the layers in order.

* `Group`: a role with readers on every port of the sort `A`, `X` or `Xᵛ` on both sides
  (`Group.guarded`), or a bare role (`Group.plain`, used for line swaps and collected blocks).
* `compiledExpr ρ groups`: the root coupon followed by the layers of the groups, when they fit the
  words from `[A]` to the empty word (otherwise the root followed by the counit).
* `CompiledShape ρ e`: `e` is the root coupon followed by an expression without sources whose
  layers come from groups.
* `TypedCompiler P T ρ`: a program printing the token word of the expression of every nonempty
  connected input, with the factor and its program, and the shape.
* `CompiledValueIdentity P expr scalar`: the record identity `ι(Z(G)) = c(G) · value(e(G))` for
  tables given by their dimensions and matrices.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Odd.Record SymPlGH.Complexity.Structured
open PlanarCounting.Statement SymPlGH.GHStatement

variable {N : ℕ} {W : Type}

/-- An operation of a layer: a reader on one letter or the coupon of a role. -/
inductive LayerOp (N : ℕ) (W : Type) where
  | read (a : CompiledLetter N)
  | role (k : CompiledRole N W)

/-- A layer: an operation at a position of the current word. -/
structure Layer (N : ℕ) (W : Type) where
  pos : ℕ
  op : LayerOp N W

namespace LayerOp

variable (words : W → List (LineLetter N))

/-- The input word of an operation. -/
def input : LayerOp N W → List (CompiledLetter N)
  | read a => [a]
  | role k => k.input

/-- The output word of an operation. -/
def output : LayerOp N W → List (CompiledLetter N)
  | read a => [a]
  | role k => k.output words

end LayerOp

namespace Layer

variable (words : W → List (LineLetter N))

/-- A layer fits a word when its input word sits at its position. -/
def Fits (ℓ : Layer N W) (w : List (CompiledLetter N)) : Prop :=
  ℓ.pos + ℓ.op.input.length ≤ w.length ∧ (w.drop ℓ.pos).take ℓ.op.input.length = ℓ.op.input

instance (ℓ : Layer N W) (w : List (CompiledLetter N)) : Decidable (ℓ.Fits w) := by
  unfold Fits; infer_instance

/-- The word after a layer. -/
def apply (ℓ : Layer N W) (w : List (CompiledLetter N)) : List (CompiledLetter N) :=
  w.take ℓ.pos ++ ℓ.op.output words ++ w.drop (ℓ.pos + ℓ.op.input.length)

/-- A word fitting a layer splits as the part before it, the layer input, and the rest. -/
theorem split_of_fits (ℓ : Layer N W) (w : List (CompiledLetter N)) (h : ℓ.Fits w) :
    w.take ℓ.pos ++ ℓ.op.input ++ w.drop (ℓ.pos + ℓ.op.input.length) = w := by
  obtain ⟨h1, h2⟩ := h
  conv_rhs => rw [← List.take_append_drop ℓ.pos w]
  rw [List.append_assoc]
  congr 1
  conv_rhs => rw [← List.take_append_drop ℓ.op.input.length (w.drop ℓ.pos)]
  rw [h2, List.drop_drop]

end Layer

/-- Run layers on a word (none if a layer does not fit). -/
def runLayers (words : W → List (LineLetter N)) :
    List (CompiledLetter N) → List (Layer N W) → Option (List (CompiledLetter N))
  | w, [] => some w
  | w, ℓ :: rest => if ℓ.Fits w then runLayers words (ℓ.apply words w) rest else none

/-! ## Expressions over fixed tables -/

section Tables

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- Transport of an expression along equalities of its words. -/
def castExpr {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) : Expr T.signature u' v' :=
  hu ▸ hv ▸ e

/-- Casting an expression along equal words does not change its tokens. -/
@[simp] theorem tokens_castExpr {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) : (castExpr hu hv e).tokens = e.tokens := by
  subst hu; subst hv; rfl

/-- Casting an expression preserves having no source coupon. -/
theorem noSource_castExpr {u u' v v' : List (Fin T.letters)} (hu : u = u') (hv : v = v')
    (e : Expr T.signature u v) : NoSource (castExpr hu hv e) ↔ NoSource e := by
  subst hu; subst hv; rfl

/-- The expression of an operation. -/
def opExpr : (op : LayerOp N W) →
    Expr T.signature (op.input.map ρ.letter) ((op.output ρ.words).map ρ.letter)
  | .read a => Expr.read (ρ.letter a)
  | .role k => castExpr (ρ.input_eq k) (ρ.output_eq k) (Expr.coupon (ρ.coupon k))

/-- The expression of an operation beside identities. -/
def layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) :
    Expr T.signature ((l ++ op.input ++ r).map ρ.letter)
      ((l ++ op.output ρ.words ++ r).map ρ.letter) :=
  castExpr (by simp) (by simp)
    (Expr.tensor (Expr.tensor (Expr.id (l.map ρ.letter)) (opExpr ρ op)) (Expr.id (r.map ρ.letter)))

/-- One step of the build. -/
def buildStep (w₀ : List (CompiledLetter N)) :
    Option (Σ w : List (CompiledLetter N), Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) →
      Layer N W →
      Option (Σ w : List (CompiledLetter N), Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))
  | none, _ => none
  | some ⟨w, e⟩, ℓ =>
      if h : ℓ.Fits w then
        some ⟨ℓ.apply ρ.words w, Expr.comp e (castExpr
          (congrArg (List.map ρ.letter) (Layer.split_of_fits ℓ w h)) rfl
          (layerExpr ρ (w.take ℓ.pos) (w.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op))⟩
      else none

/-- **Build the expression of a list of layers** from the word `w₀`. -/
def buildLayers (w₀ : List (CompiledLetter N)) (layers : List (Layer N W)) :
    Option (Σ w : List (CompiledLetter N), Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)) :=
  layers.foldl (buildStep ρ w₀) (some ⟨w₀, Expr.id _⟩)

end Tables

/-! ## Groups of layers and the shape -/

/-- The sort letters among a word (the ports that carry readers). -/
def sortPorts : List (CompiledLetter N) → List (ℕ × CompiledLetter N)
  | w => (w.zipIdx).filterMap fun p =>
      match p.1 with
      | .line _ _ => none
      | a => some (p.2, a)

/-- A group of layers: a role with readers on its sort ports on both sides, or a bare role. -/
inductive Group (N : ℕ) (W : Type) where
  | guarded (pos : ℕ) (k : CompiledRole N W)
  | plain (pos : ℕ) (k : CompiledRole N W)

namespace Group

variable (words : W → List (LineLetter N))

/-- The layers of a group. -/
def layers : Group N W → List (Layer N W)
  | guarded pos k =>
      (sortPorts k.input).map (fun p => ⟨pos + p.1, .read p.2⟩) ++ [⟨pos, .role k⟩] ++
        (sortPorts (k.output words)).map (fun p => ⟨pos + p.1, .read p.2⟩)
  | plain pos k => [⟨pos, .role k⟩]

/-- The role of a group. -/
def role : Group N W → CompiledRole N W
  | guarded _ k => k
  | plain _ k => k

/-- Bare roles are only line swaps and collected blocks; no group is the root. -/
def Admissible : Group N W → Prop
  | guarded _ k => k ≠ .root
  | plain _ k => (∃ ℓ ℓ', k = .swap ℓ ℓ') ∨ (∃ w, k = .block w)

end Group

section Tables

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- The root coupon as an expression from the empty word. -/
def rootExpr : Expr T.signature [] (T.signature.output (ρ.coupon .root)) :=
  castExpr (ρ.input_eq .root) rfl (Expr.coupon (ρ.coupon .root))

/-- The rest after the root: the layers of the groups when they fit from `[A]` to the empty
word, the counit otherwise. -/
def compiledRest (groups : List (Group N W)) :
    Expr T.signature (T.signature.output (ρ.coupon .root)) [] :=
  match buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) with
  | some ⟨[], e⟩ => castExpr (ρ.output_eq .root).symm rfl e
  | _ => castExpr (ρ.output_eq .root).symm rfl
      (opExpr ρ (.role .counit) : Expr T.signature ([CompiledLetter.even].map ρ.letter) [])

/-- **The compiled expression of a list of groups.** -/
def compiledExpr (groups : List (Group N W)) : Expr T.signature [] [] :=
  Expr.comp (rootExpr ρ) (compiledRest ρ groups)

/-- **The shape of the compiled expression**: the root coupon, the only coupon with empty
input, followed by an expression without sources made of the layers of admissible groups (every
port of the sort `A`, `X` or `Xᵛ` of a guarded role carries a reader on each side). -/
def CompiledShape (e : Expr T.signature [] []) : Prop :=
  ∃ (groups : List (Group N W)), (∀ g ∈ groups, g.Admissible) ∧ e = compiledExpr ρ groups ∧
    NoSource (compiledRest ρ groups)

end Tables

/-! ## The compiler and the value identity -/

/-- **The typed parity record compiler** (Section 17) over fixed tables with roles: a program
printing the token word of the compiled expression of every nonempty connected input, the
factor `c` with its program, and the shape. -/
structure TypedCompiler {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation}
    (T : TypedRecordTables L) (ρ : CompiledRoles T N W) where
  /-- The token program. -/
  program : Program NonemptyConnectedPublicGraphInput (List ExprToken)
    nonemptyConnectedPublicGraphBits tokensBits
  /-- The compiled expression. -/
  expr : NonemptyConnectedPublicGraphInput → Expr T.signature [] []
  /-- The tokens read back as the expression. -/
  decode : ∀ G, decodeTokens T.signature (program.run G) = some ⟨[], [], expr G⟩
  /-- The factor `c`. -/
  scalar : NonemptyConnectedPublicGraphInput → L.K
  /-- The factor program. -/
  factor : Program NonemptyConnectedPublicGraphInput L.K nonemptyConnectedPublicGraphBits
    L.toValueCodecPresentation.bitEncoding
  /-- Its correctness. -/
  factor_eq : ∀ G, factor.run G = scalar G
  /-- The shape. -/
  shape : ∀ G, CompiledShape ρ (expr G)

/-- **The record identity of compiled expressions** `expr` with scalars `scalar` for tables with
dimensions `dim` and matrices `mat` over a ring `𝕜` receiving the coefficient field by `ι'` and
the record field by `κ`. -/
def CompiledValueIdentity {q : ℕ} (P : Presentation q) {L : ExactFieldPresentation}
    {T : TypedRecordTables L} (expr : NonemptyConnectedPublicGraphInput → Expr T.signature [] [])
    (scalar : NonemptyConnectedPublicGraphInput → L.K)
    {𝕜 : Type} [CommRing 𝕜] (ι' : P.field.K →+* 𝕜) (κ : L.K →+* 𝕜) (dim : Fin T.letters → ℕ)
    (mat : ∀ k, Matrix (WordIdx dim (T.signature.output k)) (WordIdx dim (T.signature.input k)) 𝕜) :
    Prop :=
  ∀ G, ι' (value P G.val.val) = κ (scalar G) * Expr.value dim mat (expr G) () ()

section Sources

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- An operation that is not the root coupon. -/
def LayerOp.NotRoot : LayerOp N W → Prop
  | .read _ => True
  | .role k => k ≠ .root

/-- The expression of a non-root operation has no source coupon. -/
theorem noSource_opExpr (op : LayerOp N W) (h : op.NotRoot) : NoSource (opExpr ρ op) := by
  cases op with
  | read a => trivial
  | role k =>
    refine (noSource_castExpr _ _ _).mpr ?_
    change T.signature.input (ρ.coupon k) ≠ []
    rw [ρ.input_eq]
    simpa using CompiledRole.input_ne_nil k h

/-- The expression of a layer with a non-root operation has no source coupon. -/
theorem noSource_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) (h : op.NotRoot) :
    NoSource (layerExpr ρ l r op) := by
  exact (noSource_castExpr _ _ _).mpr ⟨⟨trivial, noSource_opExpr ρ op h⟩, trivial⟩

/-- Building along layers with non-root operations creates no source coupon. -/
theorem noSource_buildLayers (w₀ : List (CompiledLetter N)) :
    ∀ (layers : List (Layer N W)) (x : Option (Σ w : List (CompiledLetter N),
      Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter))),
      (∀ ℓ ∈ layers, ℓ.op.NotRoot) → (∀ s, x = some s → NoSource s.2) →
      ∀ s, layers.foldl (buildStep ρ w₀) x = some s → NoSource s.2
  | [], x, _, hx => hx
  | ℓ :: rest, x, hl, hx => by
    refine noSource_buildLayers w₀ rest _ (fun l hl' => hl l (List.mem_cons_of_mem _ hl')) ?_
    intro s hs
    cases x with
    | none => simp [buildStep] at hs
    | some p =>
      obtain ⟨w, e⟩ := p
      simp only [buildStep] at hs
      split_ifs at hs with hf
      · simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨hx _ rfl, (noSource_castExpr _ _ _).mpr
          (noSource_layerExpr ρ _ _ _ (hl ℓ List.mem_cons_self))⟩

/-- The layers of an admissible group have non-root operations. -/
theorem notRoot_of_admissible (g : Group N W) (hg : g.Admissible) :
    ∀ ℓ ∈ g.layers ρ.words, ℓ.op.NotRoot := by
  cases g with
  | guarded pos k =>
    intro ℓ hℓ
    simp only [Group.layers, List.mem_append, List.mem_map, List.mem_singleton] at hℓ
    rcases hℓ with (⟨p, -, rfl⟩ | rfl) | ⟨p, -, rfl⟩
    · trivial
    · exact hg
    · trivial
  | plain pos k =>
    intro ℓ hℓ
    simp only [Group.layers, List.mem_singleton] at hℓ
    subst hℓ
    change k ≠ .root
    rcases hg with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- **The rest after the root has no source** when every group is admissible. -/
theorem noSource_compiledRest (groups : List (Group N W)) (hg : ∀ g ∈ groups, g.Admissible) :
    NoSource (compiledRest ρ groups) := by
  unfold compiledRest
  split
  · next e he =>
    refine (noSource_castExpr _ _ _).mpr ?_
    refine noSource_buildLayers ρ [.even] _ _ ?_ ?_ _ he
    · intro ℓ hℓ
      obtain ⟨g, hgm, hℓg⟩ := List.mem_flatMap.mp hℓ
      exact notRoot_of_admissible ρ g (hg g hgm) ℓ hℓg
    · intro s hs; cases hs; trivial
  · exact (noSource_castExpr _ _ _).mpr (noSource_opExpr ρ _ (by simp [LayerOp.NotRoot]))

end Sources

section Tokens

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- The tokens of an operation. -/
def opTokens : LayerOp N W → List ExprToken
  | .read a => [(2, [(ρ.letter a).val])]
  | .role k => [(0, [(ρ.coupon k).val])]

/-- The tokens of an operation expression are its operation tokens. -/
theorem tokens_opExpr (op : LayerOp N W) : (opExpr ρ op).tokens = opTokens ρ op := by
  cases op with
  | read a => rfl
  | role k => exact tokens_castExpr _ _ _

/-- The tokens of a layer beside the words `l` and `r`. -/
def layerTokens (l r : List (CompiledLetter N)) (op : LayerOp N W) : List ExprToken :=
  [(1, l.map fun a => (ρ.letter a).val)] ++ opTokens ρ op ++ [(4, [])] ++
    [(1, r.map fun a => (ρ.letter a).val)] ++ [(4, [])]

/-- The tokens of a layer expression are the tokens of its operation. -/
theorem tokens_layerExpr (l r : List (CompiledLetter N)) (op : LayerOp N W) :
    (layerExpr ρ l r op).tokens = layerTokens ρ l r op := by
  simp [layerExpr, layerTokens, Expr.tokens, tokens_opExpr, List.map_map, Function.comp_def]

/-- **The tokens of a run of layers**, with the word: each fitting layer appends its tokens and a
composition token. -/
def runTokens : List (CompiledLetter N) × List ExprToken → List (Layer N W) →
    Option (List (CompiledLetter N) × List ExprToken)
  | st, [] => some st
  | st, ℓ :: rest =>
      if ℓ.Fits st.1 then
        runTokens (ℓ.apply ρ.words st.1, st.2 ++
          layerTokens ρ (st.1.take ℓ.pos) (st.1.drop (ℓ.pos + ℓ.op.input.length)) ℓ.op ++
            [(3, [])]) rest
      else none

/-- The tokens of the built expression are the concatenated operation tokens. -/
theorem buildLayers_tokens_aux (w₀ : List (CompiledLetter N)) : ∀ (layers : List (Layer N W))
    (w : List (CompiledLetter N)) (e : Expr T.signature (w₀.map ρ.letter) (w.map ρ.letter)),
    (layers.foldl (buildStep ρ w₀) (some ⟨w, e⟩)).map (fun s => (s.1, s.2.tokens)) =
      runTokens ρ (w, e.tokens) layers
  | [], w, e => rfl
  | ℓ :: rest, w, e => by
    simp only [List.foldl_cons, buildStep, runTokens]
    split_ifs with hf
    · rw [buildLayers_tokens_aux w₀ rest]
      simp only [Expr.tokens]
      erw [tokens_castExpr, tokens_layerExpr]
    · clear hf
      induction rest with
      | nil => rfl
      | cons _ _ ih => simpa [buildStep] using ih

/-- **The tokens of the built expression** are those of `runTokens`. -/
theorem buildLayers_tokens (w₀ : List (CompiledLetter N)) (layers : List (Layer N W)) :
    (buildLayers ρ w₀ layers).map (fun s => (s.1, s.2.tokens)) =
      runTokens ρ (w₀, [(1, w₀.map fun a => (ρ.letter a).val)]) layers := by
  rw [buildLayers, buildLayers_tokens_aux]
  simp only [Expr.tokens, List.map_map]
  rfl

end Tokens

section ExprTokens

variable {L : ExactFieldPresentation} {T : TypedRecordTables L} (ρ : CompiledRoles T N W)

/-- The tokens after the root. -/
def restTokens (groups : List (Group N W)) : List ExprToken :=
  match runTokens ρ ([.even], [(1, [(ρ.letter .even).val])])
      (groups.flatMap (Group.layers ρ.words)) with
  | some ([], tk) => tk
  | _ => [(0, [(ρ.coupon .counit).val])]

/-- **The token word of the compiled expression.** -/
theorem tokens_compiledExpr (groups : List (Group N W)) :
    (compiledExpr ρ groups).tokens =
      [(0, [(ρ.coupon .root).val])] ++ restTokens ρ groups ++ [(3, [])] := by
  have hb := buildLayers_tokens ρ [.even] (groups.flatMap (Group.layers ρ.words))
  have h1 : (rootExpr ρ).tokens = [(0, [(ρ.coupon .root).val])] := tokens_castExpr _ _ _
  have h2 : (compiledRest ρ groups).tokens = restTokens ρ groups := by
    unfold compiledRest restTokens
    simp only [List.map_cons, List.map_nil] at hb
    rw [← hb]
    rcases buildLayers ρ [.even] (groups.flatMap (Group.layers ρ.words)) with _ | ⟨w, e⟩
    · dsimp only [Option.map]
      exact (tokens_castExpr _ _ _).trans (tokens_opExpr ρ _)
    · cases w
      · exact tokens_castExpr _ _ _
      · dsimp only [Option.map]
        exact (tokens_castExpr _ _ _).trans (tokens_opExpr ρ _)
  show (rootExpr ρ).tokens ++ (compiledRest ρ groups).tokens ++ [(3, [])] = _
  rw [h1, h2]

end ExprTokens

end SymPlGH.Evaluation.Ordinary.TypedRecord
