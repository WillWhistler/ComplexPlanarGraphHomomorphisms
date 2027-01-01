module

public import SymPlGH.Even.Direct.Compile.CompileProgram
public import SymPlGH.Even.Direct.Even.EvenRouteCircleCuts

/-!
# The tokens of the compiled caps with the readers of the cuts of the circles

Lemma 14.34 (a chosen start at a cut of a circle), Lemma 14.23 (a start
reader is applied after the stored state, directly on the indicated letter; positions are never expanded).

The compiled cap of a recipe word with the read layers of its cuts (`cutCap`) is printed token by token (`cutCapT`,
`tokens_cutCap`); an owner recipe translated with compiled caps is printed token by token, every cap token replaced by
the tokens of its compiled cap (`transTokC`, `tokens_translateRecipeCut`); the tokens of the cap of the word at `w`
are read off the list of the cuts with the addresses of their pieces (`capTokensT`, `capTokensT_eq`); and the tokens of
a node with compiled caps are those of `nodeExprC` (`nodeTokensTC`, `nodeTokensTC_eq`). The cuts are written at the
addresses of the recipe words read through a table of the addresses of the cuts (`cutTable`, `cutStarts_cutTable`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct.CompileProg

open SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Evaluation.Odd.Record
open SymPlGH.Record.Direct

variable {n : ℕ} {S : CouponSignature n}

/-! ## The tokens of a compiled cap -/

/-- The tokens of the read layer of a cut, the letter given by its value. -/
def cutLayerT (a : ℕ) (A : ℕ) (t : ℕ × ℕ × ℕ) : List CToken :=
  idTok (A, true) :: readPieceT a ((t.1, false), (t.2.1, false), (t.2.2, false)) ++ [tensTok]

/-- The tokens of a cut layer are the cut layer tokens `cutLayerT` of its letter number. -/
theorem tokens_cutLayer (a : Fin n) (A : ℕ) (t : ℕ × ℕ × ℕ) :
    (cutLayer (S := S) a A t).tokens = cutLayerT a.val A t := by
  simp [cutLayer, CExpr.tokens, cutLayerT, tokens_readPiece]

/-- **The tokens of a compiled cap with the read layers of its cuts**: the layers, the cap, one composition per
layer. -/
def cutCapT (letter : ℕ × Bool → ℕ) (A : ℕ) (ts : List (ℕ × ℕ × ℕ)) : List CToken :=
  (ts.map fun t => cutLayerT (letter (t.2.1, false)) A t).flatten ++ capTok (A, false) :: ts.map fun _ => compTok

/-- Appending a constant to a constant list prepends it. -/
theorem map_const_append_singleton {α β : Type} (c : β) (l : List α) :
    l.map (fun _ => c) ++ [c] = c :: l.map fun _ => c := by
  rw [List.map_const', ← List.replicate_succ', List.replicate_succ]

/-- The tokens of a cut cap are the cut cap tokens `cutCapT` built from the letter numbers. -/
theorem tokens_cutCap (letter : ℕ × Bool → Fin n) (A : ℕ) :
    ∀ ts : List (ℕ × ℕ × ℕ), (cutCap (S := S) letter A ts).tokens = cutCapT (fun q => (letter q).val) A ts
  | [] => by simp [cutCap, cutCapT, CExpr.tokens]
  | t :: ts => by
      rw [cutCap, CExpr.tokens, tokens_cutCap letter A ts, tokens_cutLayer]
      simp only [cutCapT, List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append]
      rw [map_const_append_singleton]

/-! ## The tokens of a recipe with compiled caps -/

/-- **The translation of one token of a recipe with compiled caps**: a cap token by the tokens of its compiled cap,
the other tokens as in `transTok`. -/
def transTokC (f : ℕ → ℕ → ℕ → List CToken) (ra : ℕ → ℕ) (capT : ℕ → List CToken) (t : Token) : List CToken :=
  if t.1 = 3 then capT t.2.1 else transTok f ra t

/-- **An owner recipe with compiled caps is translated token by token.** -/
theorem tokens_translateRecipeCut (ra : ℕ → ℕ) (couponOf : ℕ → ℕ → ℕ → CExpr S) (capOf : ℕ → CExpr S) :
    ∀ e : SymPlGH.Record.Direct.Expr, (translateRecipeCut ra couponOf capOf e).tokens =
      e.serialize.flatMap (transTokC (fun l s t => (couponOf l s t).tokens) ra fun w => (capOf w).tokens)
  | .coupon l s t => by simp [translateRecipeCut, Expr.serialize, transTokC, transTok]
  | .identity w => by simp [translateRecipeCut, Expr.serialize, transTokC, transTok, CExpr.tokens]
  | .cup w => by simp [translateRecipeCut, Expr.serialize, transTokC, transTok, CExpr.tokens]
  | .cap w => by simp [translateRecipeCut, Expr.serialize, transTokC]
  | .comp f g => by
    simp only [translateRecipeCut, CExpr.tokens, Expr.serialize, List.flatMap_append,
      tokens_translateRecipeCut ra couponOf capOf f, tokens_translateRecipeCut ra couponOf capOf g]
    simp [transTokC, transTok]
  | .tensor f g => by
    simp only [translateRecipeCut, CExpr.tokens, Expr.serialize, List.flatMap_append,
      tokens_translateRecipeCut ra couponOf capOf f, tokens_translateRecipeCut ra couponOf capOf g]
    simp [transTokC, transTok]

/-! ## The tokens of the cap of a recipe word -/

/-- The pieces of the cuts of the cap word at `w`, from the cuts with the addresses of their pieces. -/
def piecesAt (pieces : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (w : ℕ) : List (ℕ × ℕ × ℕ) :=
  pieces.filterMap fun c => if c.1.1 = w then some c.2 else none

/-- **The tokens of the compiled cap of the recipe word at `w`**, from the cuts with the addresses of their pieces,
the letter of a piece and the bound `L` of the recipe addresses. -/
def capTokensT (letter : ℕ × Bool → ℕ) (L : ℕ) (pieces : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (w : ℕ) : List CToken :=
  (pieces.map fun c => if c.1.1 = w then cutLayerT (letter (c.2.2.1, false)) (min w L) c.2 else []).flatten ++
    capTok (min w L, false) :: (pieces.map fun c => if c.1.1 = w then [compTok] else []).flatten

/-- Flattening the pieces at one address is flattening the pieces of `piecesAt`. -/
theorem flatten_map_ite_eq {β : Type} (f : ℕ × ℕ × ℕ → List β) (w : ℕ) :
    ∀ pieces : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ)),
      (pieces.map fun c => if c.1.1 = w then f c.2 else []).flatten = ((piecesAt pieces w).map f).flatten
  | [] => rfl
  | c :: pieces => by
      have ih := flatten_map_ite_eq f w pieces
      by_cases h : c.1.1 = w
      · simp only [List.map_cons, List.flatten_cons, h, ↓reduceIte, ih, piecesAt, List.filterMap_cons]
      · simp only [List.map_cons, List.flatten_cons, h, ↓reduceIte, List.nil_append, ih, piecesAt,
          List.filterMap_cons]

/-- **The tokens of the cap of a recipe word are those of its compiled cap.** -/
theorem capTokensT_eq (letter : ℕ × Bool → ℕ) (L : ℕ) (pieces : List ((ℕ × ℕ) × (ℕ × ℕ × ℕ))) (w : ℕ) :
    capTokensT letter L pieces w = cutCapT letter (min w L) (piecesAt pieces w) := by
  unfold capTokensT cutCapT
  rw [flatten_map_ite_eq (fun t => cutLayerT (letter (t.2.1, false)) (min w L) t) w pieces,
    flatten_map_ite_eq (fun _ => [compTok]) w pieces]
  congr 2
  induction piecesAt pieces w with
  | nil => rfl
  | cons t ts ih => simp

/-- The pieces of the cuts at `w` in the route are those of `piecesAt`. -/
theorem capPiecesAt_eq (cutsOf : MacroState → List (ℕ × ℕ)) (p : MacroState) (w : ℕ) :
    capPiecesAt cutsOf p w = piecesAt (cutPieces cutsOf p) w := rfl

/-! ## The tokens of a node with compiled caps -/

section Nodes

variable {K : Type} [Field K] [StarRing K]

/-- **The tokens of the expression of a node with compiled caps**, from the windows, the ribbon address table, the
bound `L` of the recipe addresses and the tokens of the compiled caps. -/
def nodeTokensTC (NT : NodeTables S) (T : ReplayTable K) (b : ℕ) (wins : List WInfo) (ws : WordProgram)
    (atb : List (ℕ × ℕ)) (L : ℕ) (capT : ℕ → List CToken) (v : MacroVertex) : List CToken :=
  match v.1 with
  | .inl _ => nodeTokensT NT T b wins ws atb L v
  | .inr recipe => recipe.serialize.flatMap (transTokC (couponTokens NT b wins ws) (fun w => min w L) capT)

/-- **The tokens of the expression of a node with compiled caps are those of `nodeExprC`.** -/
theorem nodeTokensTC_eq {NT : NodeTables S} {b : ℕ} (P : NodeTablePrograms NT b) (hb : 1 ≤ b) (T : ReplayTable K)
    (ws₀ ws : WordProgram) (atb : List (ℕ × ℕ)) (L : ℕ) (capOf : ℕ → CExpr S) (v : MacroVertex) :
    nodeTokensTC NT T b (windowsOf b ws) ws atb L (fun w => (capOf w).tokens) v =
      (nodeExprC NT T ws₀ ws (tableAddr atb) (fun w => min w L) capOf v).tokens := by
  obtain ⟨kind, row⟩ := v
  cases kind with
  | inl l =>
    simp only [nodeTokensTC, nodeExprC]
    exact nodeTokensT_eq P hb T ws₀ ws atb L (.inl l, row)
  | inr recipe =>
    simp only [nodeTokensTC, nodeExprC]
    rw [tokens_translateRecipeCut]
    congr 1
    funext t
    unfold transTokC transTok
    split_ifs <;> first | rfl | exact couponTokens_eq P hb ws _ _ _

end Nodes

/-! ## The addresses of the cuts -/

/-- **The table of the addresses of the cuts**: every cut at its recipe address read at `min w L`. -/
def cutTable (L : ℕ) (cuts : List (ℕ × ℕ)) : List (ℕ × ℕ) := cuts.map fun c => (c.1, min c.1 L)

/-- The table address of a cut is the smaller of its address and `L`. -/
theorem tableAddr_cutTable (L : ℕ) : ∀ (cuts : List (ℕ × ℕ)), ∀ c ∈ cuts, tableAddr (cutTable L cuts) c.1 = min c.1 L
  | [], _, h => absurd h List.not_mem_nil
  | d :: cuts, c, h => by
      unfold tableAddr cutTable
      rw [List.map_cons, List.lookup_cons]
      by_cases hd : c.1 = d.1
      · simp [hd]
      · have hne : (c.1 == d.1) = false := by simpa using hd
        rw [hne]
        rcases List.mem_cons.mp h with rfl | h'
        · exact absurd rfl hd
        · exact tableAddr_cutTable L cuts c h'

/-- The cuts depend on the address map only at the addresses of the starts. -/
theorem cutStarts_congr (z : ℕ) {addr addr' : ℕ → ℕ} :
    ∀ (ps : DecoProgram) (sts : List StrandStart), (∀ s ∈ sts, addr s.1 = addr' s.1) →
      cutStarts z addr ps sts = cutStarts z addr' ps sts
  | _, [], _ => rfl
  | ps, s :: rest, h => by
      simp only [cutStarts]
      rw [h s List.mem_cons_self, cutStarts_congr z _ rest fun s' hs' => h s' (List.mem_cons_of_mem _ hs')]

/-- **The cut writer at the table of the addresses of the cuts is the cut writer of the route.** -/
theorem cutStarts_cutTable (p : MacroState) (cuts : List (ℕ × ℕ)) :
    cutStarts p.1.1.length (tableAddr (cutTable p.1.1.length cuts)) (drawingProg p) cuts =
      cutStarts p.1.1.length (drawingRa p) (drawingProg p) cuts :=
  cutStarts_congr _ _ _ fun s hs => tableAddr_cutTable _ cuts s hs

end SymPlGH.Record.Direct.CompileProg
