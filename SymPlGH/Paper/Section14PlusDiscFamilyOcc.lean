module

public import SymPlGH.Paper.Section14PlusDiscFamilyStep
public import SymPlGH.Paper.Section14RecordPlusDecoProgramLocal
public import SymPlGH.Paper.Section14RecordPlusDecoProgramEvents
public import SymPlGH.Paper.Section14RecordPlusDecoRunLegsD
public import SymPlGH.Complexity.EncodingTransport

/-!
# The local tensors of the expansion with their legs, as compressed expressions (Lemma 14.36)

A compressed expression is encoded by its tokens (`compressBits`), so a program printing the tokens of an expression
is a program computing the expression, with the same code (`ofTokensP`, `ofTokensOptP`), and conversely
(`toTokensP`). With a program `legP` for the pieces at the legs of the local tensors of a record, the local tensors of
the catalogue with their legs are programs (`occAtP`, `occSelAtP`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Complexity SymPlGH.Complexity.Structured
open SymPlGH.Record.Direct.CompileProg (TB RB PB)

variable {P : PlusData} {X : Type} {eX : BitEncoding X}

/-! ## Expressions and their tokens -/

/-- **The tokens of the expression a program computes.** -/
def toTokensP (p : Program X (CExpr P.R.signature) eX compressBits) : Program X (List CToken) eX TB where
  run x := (p.run x).tokens
  outputSize := PolynomialOutputSize.transport_encoding id _ (fun _ => rfl) (fun _ => compressBits_encode _)
    p.outputSize
  polytime := PolytimeComputable.transport_encoding id _ (fun _ => rfl) (fun _ => compressBits_encode _) p.polytime

@[simp] theorem toTokensP_run (p : Program X (CExpr P.R.signature) eX compressBits) (x : X) :
    (toTokensP p).run x = (p.run x).tokens := rfl

/-- **The expression whose tokens a program prints.** -/
def ofTokensP (tp : Program X (List CToken) eX TB) (f : X → CExpr P.R.signature) (h : ∀ x, tp.run x = (f x).tokens) :
    Program X (CExpr P.R.signature) eX compressBits where
  run := f
  outputSize := PolynomialOutputSize.transport_encoding id f (fun _ => rfl)
    (fun x => by rw [compressBits_encode]; exact congrArg _ (h x)) tp.outputSize
  polytime := PolytimeComputable.transport_encoding id f (fun _ => rfl)
    (fun x => by rw [compressBits_encode]; exact congrArg _ (h x)) tp.polytime

@[simp] theorem ofTokensP_run (tp : Program X (List CToken) eX TB) (f : X → CExpr P.R.signature)
    (h : ∀ x, tp.run x = (f x).tokens) (x : X) : (ofTokensP tp f h).run x = f x := rfl

theorem optionTokens_encode (o : Option (CExpr P.R.signature)) :
    (optionBitEncoding TB).encode (o.map CExpr.tokens) = (optionBitEncoding compressBits).encode o := by
  cases o <;> rfl

/-- **The expression, if any, whose tokens a program prints.** -/
def ofTokensOptP (tp : Program X (Option (List CToken)) eX (optionBitEncoding TB))
    (f : X → Option (CExpr P.R.signature)) (h : ∀ x, tp.run x = (f x).map CExpr.tokens) :
    Program X (Option (CExpr P.R.signature)) eX (optionBitEncoding compressBits) where
  run := f
  outputSize := PolynomialOutputSize.transport_encoding id f (fun _ => rfl)
    (fun x => by rw [← optionTokens_encode]; exact congrArg _ (h x)) tp.outputSize
  polytime := PolytimeComputable.transport_encoding id f (fun _ => rfl)
    (fun x => by rw [← optionTokens_encode]; exact congrArg _ (h x)) tp.polytime

@[simp] theorem ofTokensOptP_run (tp : Program X (Option (List CToken)) eX (optionBitEncoding TB))
    (f : X → Option (CExpr P.R.signature)) (h : ∀ x, tp.run x = (f x).map CExpr.tokens) (x : X) :
    (ofTokensOptP tp f h).run x = f x := rfl

/-! ## The local tensors with their legs -/

variable {Cat : PlusCatalogue P} (CP : Cat.Programs)
  (legP : Program ((ℕ × (ℕ × (ℕ × Letter))) × Record) (CExpr P.R.signature) LegCtxB compressBits)
  (legOf : Record → ℕ → ℕ → ℕ → Letter → CExpr P.R.signature)
  (hleg : ∀ r i j o a, legP.run ((i, (j, (o, a))), r) = legOf r i j o a)
  (ws : Program X WordProgram eX programBits) (rP : Program X Record eX recordData)
  (iP jP : Program X ℕ eX NB)

/-- The tokens of the pieces at the legs of the local tensor `j` of the node `i`. -/
def legTokAtP : Program ((ℕ × Letter) × X) (List CToken) (prodBitEncoding (prodBitEncoding NB PB) eX) TB :=
  toTokensP (legP.comp (((iP.comp (projectSecond _ eX)).fanout ((jP.comp (projectSecond _ eX)).fanout
    (projectFirst _ eX))).fanout (rP.comp (projectSecond _ eX))))

include hleg in
@[simp] theorem legTokAtP_run (o : ℕ) (a : Letter) (x : X) :
    (legTokAtP legP rP iP jP).run ((o, a), x) = (legOf (rP.run x) (iP.run x) (jP.run x) o a).tokens := by
  simp [legTokAtP, hleg]

include hleg in
theorem occAtTP_legs (k : Program X (Option ℕ) eX (optionBitEncoding NB))
    (kf : X → Option (Fin P.R.signature.coupons)) (hk : ∀ x, k.run x = (kf x).map Fin.val)
    (u v : Program X Word eX WB) (x : X) :
    (occAtTP CP ws (legTokAtP legP rP iP jP) k u v).run x =
      (Cat.occAt (ws.run x) (legOf (rP.run x)) (iP.run x) (jP.run x) (kf x) (u.run x) (v.run x)).map CExpr.tokens := by
  rw [occAtTP_run, hk, tokens_occAt]
  simp only [legTokAtP_run legP legOf hleg]

/-- **A local tensor of the catalogue, if it has it, with the pieces at its legs**, as a compressed expression. -/
def occAtP (k : Program X (Option ℕ) eX (optionBitEncoding NB)) (kf : X → Option (Fin P.R.signature.coupons))
    (hk : ∀ x, k.run x = (kf x).map Fin.val) (u v : Program X Word eX WB) :
    Program X (Option (CExpr P.R.signature)) eX (optionBitEncoding compressBits) :=
  ofTokensOptP (occAtTP CP ws (legTokAtP legP rP iP jP) k u v)
    (fun x => Cat.occAt (ws.run x) (legOf (rP.run x)) (iP.run x) (jP.run x) (kf x) (u.run x) (v.run x))
    (occAtTP_legs CP legP legOf hleg ws rP iP jP k kf hk u v)

@[simp] theorem occAtP_run (k : Program X (Option ℕ) eX (optionBitEncoding NB))
    (kf : X → Option (Fin P.R.signature.coupons)) (hk : ∀ x, k.run x = (kf x).map Fin.val)
    (u v : Program X Word eX WB) (x : X) :
    (occAtP CP legP legOf hleg ws rP iP jP k kf hk u v).run x =
      Cat.occAt (ws.run x) (legOf (rP.run x)) (iP.run x) (jP.run x) (kf x) (u.run x) (v.run x) := rfl

/-- **A local tensor whose outputs start runs, with its legs**, as a compressed expression. -/
def occSelAtP (k : Program X (Option ℕ) eX (optionBitEncoding NB)) (kf : X → Option (Fin P.R.signature.coupons))
    (hk : ∀ x, k.run x = (kf x).map Fin.val) (u v : Program X Word eX WB) :
    Program X (Option (CExpr P.R.signature)) eX (optionBitEncoding compressBits) :=
  occAtP CP legP legOf hleg ws rP iP jP k kf hk u v

@[simp] theorem occSelAtP_run (k : Program X (Option ℕ) eX (optionBitEncoding NB))
    (kf : X → Option (Fin P.R.signature.coupons)) (hk : ∀ x, k.run x = (kf x).map Fin.val)
    (u v : Program X Word eX WB) (x : X) :
    (occSelAtP CP legP legOf hleg ws rP iP jP k kf hk u v).run x =
      Cat.occSelAt (ws.run x) (legOf (rP.run x)) (iP.run x) (jP.run x) (kf x) (u.run x) (v.run x) := rfl

end SymPlGH.Paper.Section14Record
