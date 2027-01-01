module

public import SymPlGH.Evaluation.Frames.FrameWordDecode
public import SymPlGH.Decision.Compile.Bal.LeafCanon
public import SymPlGH.Decision.Compile.Bal.OrdPal.OddEnc
public import SymPlGH.Decision.Compile.Bal.OrdPal.FramePalHosts
public import SymPlGH.Decision.Compile.Bal.OrdinaryFrame
public import SymPlGH.Decision.Bounded.Interval
public import SymPlGH.Decision.Compile.Bal.OrdPal.RowTable

/-!
# The leaf states at the frame of the mixed replica

Section 43 (the leaves of the table are values of row expressions: joins, bends at the cup of `A`,
encoded palette entries; in the scalar initial opening all row expressions
are actual states on `A` words up to scale, since joins are tensor products and the last row inserts a state between
the outputs of a coordinate cup; the tested palette in the ambient of the frame), with
`J_W = η' ⊗ 1_W` in merged coordinates.

* **Numbers.** For a numbering of the letter, the coordinates of a word in one letter are numbered row-major along
  its tree (`treeNum`); the coherence diagrams onto right-nested words keep the numbers (`matE_canonD`).
* **Literal values.** The literal value of a leaf expression (`ordLeafVal`: encoded palette entries, tensor products
  for joins, `(1 ⊗ u ⊗ 1)` at the cup of `A` for bends, scalar multiples, in the shapes of the values of the rows) is
  the flat matrix of its value at palette states and a cup with these literal values (`matE_leafEval`), and so the
  flat matrix of a generated column of every word equal to the right-nested power of `A` (`leaf_col_of_eq`).
* **The palette.** `J` on the letters `X` and the identity on the letters `A`, read at the row-major numbers of the
  host word, is the encoding of the literal word (`legJ_treeNum`), so the flat matrices of the encoded literal slots
  are the encoded primitive states (`matE_palSlotEnc`). In the frame ambient of a tuple lift these slots and the cup
  of `A` are generated (`frame_palette`).
* **The tower.** The summand under `L^(n+2)` is the summand under `L` times the summand under `L^(n+1)`
  (`towerWordSum_succ_succ`, over an abstract base); when `A` is the summand of `L`, the word of `L^n` is the
  right-nested power of `A` (`word_towerWordSum_of_one`) and `towerWordNum` numbers its coordinates row-major
  (`towerWordNum_canon`).
* **The leaf states** (`frame_leaf_states`, `replica_leaf_states`): at the frame of the mixed replica the literal value
  of every leaf expression is the flat matrix of a generated column of the word `A^n` of its letters.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

variable (pf : PeriodFn)

open CategoryTheory MonoidalCategory Matrix Idempotents
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Fibres
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Diagram SymPlGH.Decision.Replica
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Fine
open SymPlGH.Evaluation.Odd.Detectors SymPlGH.MatrixEnvelope
open SymPlGH.CompactOpening SymPlGH.ComplexDagger OrderedCoordinateMatrix
open SymPlGH.Evaluation.Ordinary hiding wlen
open SymPlGH.Evaluation.Frames SymPlGH.FiniteType SymPlGH.Decision.ReplicaDatum
open SymPlGH.Evaluation.Frames.CodeOpeningCoordinates (PhysicalRule copyCoordinates)
open PlanarHom SymPlGH SymPlGH.GHStatement
open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.Evaluation.Structural SymPlGH.Evaluation.Parity
open SymPlGH.Decision.Bounded SymPlGH.Decision.RealTest
open scoped Matrix Kronecker

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear
attribute [local instance] Corner.monoidal

universe u v

section Numbers

variable {dim : Unit → ℕ} {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA)

/-- **The row-major number of a coordinate of a word in one letter**, for a numbering `e` of the letter. -/
def treeNum : (W : Word Unit) → Word.Index dim W ≃ Fin (qA ^ wlen W)
  | .empty => finOneEquiv.symm.trans (finCongr (pow_zero qA).symm)
  | .letter () => e.trans (finCongr (pow_one qA).symm)
  | .tensor U V => ((treeNum U).prodCongr (treeNum V)).trans
      (finProdFinEquiv.trans (finCongr (pow_add qA (wlen U) (wlen V)).symm))

/-- The tree numbering of a coordinate of a tensor word is lexicographic: `(x, y)` gets `treeNum V
    y + q^|V| · treeNum U x`. -/
theorem treeNum_tensor (U V : Word Unit) (x : Word.Index dim U) (y : Word.Index dim V) :
    (treeNum e (.tensor U V) (x, y) : ℕ) = treeNum e V y + qA ^ wlen V * treeNum e U x :=
  finProdFinEquiv_apply_val ((treeNum e U) x, (treeNum e V) y)

/-- The coordinate of the empty word has number `0`. -/
theorem treeNum_empty (x : Word.Index dim (.empty : Word Unit)) : (treeNum e .empty x : ℕ) = 0 :=
  Fin.val_eq_zero (finOneEquiv.symm x)

/-- The coordinate of a letter is numbered by `e`. -/
theorem treeNum_letter (x : Word.Index dim (.letter () : Word Unit)) : (treeNum e (.letter ()) x : ℕ) = e x :=
  rfl

/-- The coordinates of the coherence diagram from two right-nested words to the right-nested word on their
letters. -/
def appendDE : (l₁ l₂ : List Unit) →
    Word.Index dim (.tensor (canonL l₁) (canonL l₂)) ≃ Word.Index dim (canonL (l₁ ++ l₂))
  | [], l₂ => Equiv.uniqueProd (Word.Index dim (canonL l₂)) Unit
  | [a], [] => Equiv.prodUnique (Word.Index dim (canonL [a])) Unit
  | [_], _ :: _ => Equiv.refl _
  | _ :: b :: l₁, l₂ => (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) (appendDE (b :: l₁) l₂))

/-- The coordinates of the coherence diagram from a word to the right-nested word on its letters. -/
def canonDE : (W : Word Unit) → Word.Index dim W ≃ Word.Index dim (canonL (wlistL W))
  | .empty => Equiv.refl _
  | .letter _ => Equiv.refl _
  | .tensor U V => (Equiv.prodCongr (canonDE U) (canonDE V)).trans (appendDE (dim := dim) (wlistL U) (wlistL V))

/-- **The coherence onto right-nested words keeps the row-major numbers.** -/
theorem treeNum_appendDE : ∀ (l₁ l₂ : List Unit) (a : Word.Index dim (canonL l₁)) (b : Word.Index dim (canonL l₂)),
    (treeNum e (canonL (l₁ ++ l₂)) (appendDE (dim := dim) l₁ l₂ (a, b)) : ℕ) =
      treeNum e (canonL l₂) b + qA ^ wlen (canonL l₂) * treeNum e (canonL l₁) a
  | [], l₂, a, b => by
    show (treeNum e (canonL l₂) b : ℕ) = _
    rw [show (treeNum e (canonL []) a : ℕ) = 0 from treeNum_empty e a, mul_zero, add_zero]
  | [()], [], a, b => by
    show (treeNum e (canonL [()]) a : ℕ) = _
    have h0 : qA ^ wlen (canonL ([] : List Unit)) = 1 := by rw [wlen_canonL, List.length_nil, pow_zero]
    rw [show (treeNum e (canonL []) b : ℕ) = 0 from treeNum_empty e b, h0, one_mul, zero_add]
  | [()], () :: l₂, a, b => treeNum_tensor e (.letter ()) (canonL (() :: l₂)) a b
  | () :: () :: l₁, l₂, (x, r), b => by
    have ih := treeNum_appendDE (() :: l₁) l₂ r b
    show (treeNum e (.tensor (.letter ()) (canonL ((() :: l₁) ++ l₂)))
        (x, appendDE (dim := dim) (() :: l₁) l₂ (r, b)) : ℕ) =
      treeNum e (canonL l₂) b + qA ^ wlen (canonL l₂) * treeNum e (.tensor (.letter ()) (canonL (() :: l₁))) (x, r)
    have hlen : wlen (canonL ((() :: l₁) ++ l₂)) = wlen (canonL (() :: l₁)) + wlen (canonL l₂) := by
      rw [wlen_canonL, wlen_canonL, wlen_canonL, List.length_append]
    rw [treeNum_tensor, treeNum_tensor, ih, hlen, pow_add]
    ring

/-- Renumbering a coordinate onto the right-nested word keeps its tree number. -/
theorem treeNum_canonDE : ∀ (W : Word Unit) (x : Word.Index dim W),
    (treeNum e (canonL (wlistL W)) (canonDE (dim := dim) W x) : ℕ) = treeNum e W x
  | .empty, _ => rfl
  | .letter (), _ => rfl
  | .tensor U V, (x, y) => by
    have h := treeNum_appendDE e (wlistL U) (wlistL V) (canonDE (dim := dim) U x) (canonDE (dim := dim) V y)
    rw [treeNum_canonDE U x, treeNum_canonDE V y] at h
    have hw : qA ^ wlen (canonL (wlistL V)) = qA ^ wlen V := by rw [wlen_canonL, length_wlistL]
    rw [hw] at h
    exact h.trans (treeNum_tensor e U V x y).symm

end Numbers

section Diagrams

variable (F : Alphabet Unit)

/-- The reading of the append identification of two lists is the matrix of the append equivalence. -/
theorem read'_appendD : ∀ l₁ l₂ : List Unit,
    F.read' (appendD (G := F.Gen) l₁ l₂) = ofEquiv (appendDE (dim := F.dim) l₁ l₂)
  | [], _ => rfl
  | [_], [] => rfl
  | [_], _ :: _ => (ofEquiv_refl).symm
  | a :: b :: l₁, l₂ => by
    have ih := read'_appendD (b :: l₁) l₂
    show ((1 : Matrix (Word.Index F.dim (.letter a)) (Word.Index F.dim (.letter a)) ℂ) ⊗ₖ
        F.read' (appendD (G := F.Gen) (b :: l₁) l₂)) *
        ofEquiv (Equiv.prodAssoc (Word.Index F.dim (.letter a)) (Word.Index F.dim (canonL (b :: l₁)))
          (Word.Index F.dim (canonL l₂))) = ofEquiv (appendDE (dim := F.dim) (a :: b :: l₁) l₂)
    rw [ih, ← ofEquiv_refl, ofEquiv_prod, ofEquiv_trans]
    rfl

/-- The reading of the map onto the right-nested word is the identity reading. -/
theorem read'_canonD : ∀ W : Word Unit, F.read' (canonD (G := F.Gen) W) = ofEquiv (canonDE (dim := F.dim) W)
  | .empty => (ofEquiv_refl).symm
  | .letter _ => (ofEquiv_refl).symm
  | .tensor U V => by
    show F.read' (appendD (G := F.Gen) (wlistL U) (wlistL V)) *
        (F.read' (canonD (G := F.Gen) U) ⊗ₖ F.read' (canonD (G := F.Gen) V)) =
      ofEquiv (canonDE (dim := F.dim) (.tensor U V))
    rw [read'_canonD U, read'_canonD V, read'_appendD, ofEquiv_prod, ofEquiv_trans]
    rfl

variable {qA : ℕ} (e : Fin (F.dim ()) ≃ Fin qA)

/-- **The flat matrix of a column carried to the right-nested word on its letters** is the flat matrix of the
column, in the row-major numbers. -/
theorem matE_canonD {W : Word Unit} (ψ : Word.Mat F.dim .empty W) :
    matE (treeNum e (canonL (wlistL W))) finOneEquiv.symm (F.read' (canonD (G := F.Gen) W) * ψ) =
      matE (treeNum e W) finOneEquiv.symm ψ := by
  rw [read'_canonD]
  exact matE_ofEquiv_mul _ _ _ _ _ fun x => treeNum_canonDE e W x

end Diagrams

/-! ### Words equal to right-nested powers -/

/-- The coordinates of two equal words. -/
def eqIdx {Λ : Type} (dim : Λ → ℕ) {W W' : Word Λ} (h : W = W') : Word.Index dim W ≃ Word.Index dim W' :=
  Equiv.cast (congrArg (Word.Index dim) h)

/-- A generated column carried to an equal word is generated. -/
theorem eqIdx_col_mem {Λ : Type} (F : Alphabet Λ) {W W' : Word Λ} (h : W = W') {ψ : Word.Mat F.dim .empty W'}
    (hψ : ψ ∈ F.homSpan .empty W') : ofEquiv (eqIdx F.dim h).symm * ψ ∈ F.homSpan .empty W := by
  subst h
  rw [show (eqIdx F.dim (rfl : W = W)).symm = Equiv.refl _ from rfl, ofEquiv_refl, Matrix.one_mul]
  exact hψ

/-! ### Literal values of leaf expressions -/

section Literal

variable (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)

/-- **The literal value of a leaf expression** (Section 43), in the shapes of the values of the rows: the empty
state, the palette leaf (`leafPrim`: an encoded primitive state or the bent self-pairing of `X`), the tensor product
of a join, `(1 ⊗ u ⊗ 1)` applied to the cup
of `A` (the palette entry `12`) for a bend, a scalar multiple. -/
def ordLeafValAt : LeafExpr → FM
  | .unit => fid 1
  | .pal k => leafPrimAt pf c Lv J k
  | .join a b => fkron (qOfAt pf c ^ wlen (a.word pw)) 1 (qOfAt pf c ^ wlen (b.word pw)) 1 (ordLeafValAt a) (ordLeafValAt b)
  | .bend a => fmul (qOfAt pf c * qOfAt pf c ^ wlen (a.word pw) * qOfAt pf c) (qOfAt pf c * 1 * qOfAt pf c) 1
      (fkron (qOfAt pf c * qOfAt pf c ^ wlen (a.word pw)) (qOfAt pf c * 1) (qOfAt pf c) (qOfAt pf c)
        (fkron (qOfAt pf c) (qOfAt pf c) (qOfAt pf c ^ wlen (a.word pw)) 1 (fid (qOfAt pf c)) (ordLeafValAt a)) (fid (qOfAt pf c)))
      (palValAt pf c Lv 12)
  | .smul s a => s • ordLeafValAt a

/-- `ordLeafValAt` at the period of the procedure. -/
abbrev ordLeafVal := @ordLeafValAt codePeriod

variable {F : Alphabet Unit} (e : Fin (F.dim ()) ≃ Fin (qOfAt pf c)) {pv : ∀ k, Word.Mat F.dim .empty (pw k)}
  {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))}

/-- The numbers of the coordinates of the empty word are those of the unit. -/
theorem treeNum_empty_val {dim : Unit → ℕ} {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) (x : Word.Index dim .empty) :
    (treeNum e .empty x : ℕ) = (finOneEquiv.symm x : Fin 1) :=
  (treeNum_empty e x).trans (Fin.val_eq_zero _).symm

/-- **The flat matrix of a bent value** (`LeafExpr.bend`): `(1 ⊗ v ⊗ 1)` applied to the cup of `A`, for the flat
matrix `V` of the value `v`. -/
theorem matE_bend_evalAt
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (a : LeafExpr) {V : FM} (ha : matE (treeNum e (a.word pw)) finOneEquiv.symm (a.eval pw pv cup) = V) :
    matE (treeNum e ((LeafExpr.bend a).word pw)) finOneEquiv.symm ((LeafExpr.bend a).eval pw pv cup) =
      fmul (qOfAt pf c * qOfAt pf c ^ wlen (a.word pw) * qOfAt pf c) (qOfAt pf c * 1 * qOfAt pf c) 1
        (fkron (qOfAt pf c * qOfAt pf c ^ wlen (a.word pw)) (qOfAt pf c * 1) (qOfAt pf c) (qOfAt pf c)
          (fkron (qOfAt pf c) (qOfAt pf c) (qOfAt pf c ^ wlen (a.word pw)) 1 (fid (qOfAt pf c)) V) (fid (qOfAt pf c))) (palValAt pf c Lv 12) := by
  have hcup' : matE (treeNum e (.tensor (.tensor (.letter ()) .empty) (.letter ()))) finOneEquiv.symm
      (((ofEquiv (Equiv.prodUnique (Word.Index F.dim (.letter ())) Unit))ᴴ ⊗ₖ
        (1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ)) * cup) = palValAt pf c Lv 12 := by
    rw [ofEquiv_adj, ← ofEquiv_refl, ofEquiv_prod]
    refine (matE_ofEquiv_mul _ (treeNum e (.tensor (.letter ()) (.letter ()))) _ _ _ fun y => ?_).trans hcup
    obtain ⟨y₁, y₂⟩ := y
    show (treeNum e (.tensor (.tensor (.letter ()) .empty) (.letter ())) ((y₁, ()), y₂) : ℕ) = _
    rw [treeNum_tensor, treeNum_tensor, treeNum_tensor, treeNum_empty,
      show qOfAt pf c ^ wlen (Word.empty : Word Unit) = 1 from pow_zero _, zero_add, one_mul]
  have hin : matE (treeNum e (.tensor (.letter ()) (a.word pw))) (treeNum e (.tensor (.letter ()) .empty))
      ((1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ) ⊗ₖ a.eval pw pv cup) =
      fkron (qOfAt pf c ^ wlen (Word.letter () : Word Unit)) (qOfAt pf c ^ wlen (Word.letter () : Word Unit))
        (qOfAt pf c ^ wlen (a.word pw)) (qOfAt pf c ^ wlen (Word.empty : Word Unit))
        (fid (qOfAt pf c ^ wlen (Word.letter () : Word Unit))) V := by
    rw [matE_kron (treeNum e (.letter ())) (treeNum e (.letter ())) (treeNum e (a.word pw)) (treeNum e .empty) _ _
      (fun y y' => treeNum_tensor e _ _ y y') (fun x x' => treeNum_tensor e _ _ x x') (pow_add _ _ _)
      (pow_add _ _ _), matE_one, matE_congr_right _ _ finOneEquiv.symm _ (treeNum_empty_val e), ha]
  show matE (treeNum e (.tensor (.tensor (.letter ()) (a.word pw)) (.letter ()))) finOneEquiv.symm
      ((((1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ) ⊗ₖ a.eval pw pv cup) ⊗ₖ
        (1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ)) *
      (((ofEquiv (Equiv.prodUnique (Word.Index F.dim (.letter ())) Unit))ᴴ ⊗ₖ
        (1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ)) * cup)) = _
  rw [matE_mul (treeNum e _) (treeNum e (.tensor (.tensor (.letter ()) .empty) (.letter ()))) finOneEquiv.symm,
    hcup', matE_kron (treeNum e (.tensor (.letter ()) (a.word pw))) (treeNum e (.tensor (.letter ()) .empty))
      (treeNum e (.letter ())) (treeNum e (.letter ())) _ _ (fun y y' => treeNum_tensor e _ _ y y')
      (fun x x' => treeNum_tensor e _ _ x x') (pow_add _ _ _) (pow_add _ _ _), hin, matE_one]
  have h1 : qOfAt pf c ^ wlen (Word.tensor (.tensor (.letter ()) (a.word pw)) (.letter ())) =
      qOfAt pf c * qOfAt pf c ^ wlen (a.word pw) * qOfAt pf c := by
    rw [show wlen (Word.tensor (.tensor (.letter ()) (a.word pw)) (.letter ())) = 1 + wlen (a.word pw) + 1 from rfl]
    ring
  have h2 : qOfAt pf c ^ wlen (Word.tensor (.tensor (.letter ()) (.empty : Word Unit)) (.letter ())) =
      qOfAt pf c * 1 * qOfAt pf c := by
    rw [show wlen (Word.tensor (.tensor (.letter ()) (.empty : Word Unit)) (.letter ())) = 2 from rfl]
    ring
  have h3 : qOfAt pf c ^ wlen (Word.tensor (.letter ()) (a.word pw)) = qOfAt pf c * qOfAt pf c ^ wlen (a.word pw) := by
    rw [show wlen (Word.tensor (.letter ()) (a.word pw)) = 1 + wlen (a.word pw) from rfl]
    ring
  have h4 : qOfAt pf c ^ wlen (Word.tensor (.letter ()) (.empty : Word Unit)) = qOfAt pf c * 1 := by
    rw [show wlen (Word.tensor (.letter ()) (.empty : Word Unit)) = 1 from rfl]
    ring
  have h5 : qOfAt pf c ^ wlen (Word.letter () : Word Unit) = qOfAt pf c := pow_one _
  have h6 : qOfAt pf c ^ wlen (Word.empty : Word Unit) = 1 := pow_zero _
  rw [h1, h2, h3, h4, h5, h6]

/-- **The flat matrix of the value of a leaf expression is its literal value** when the palette states and the cup
have the literal values of the palette, in the row-major numbers of the letters. -/
theorem matE_leafEvalAt
    (hpv : ∀ k, matE (treeNum e (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12) :
    ∀ x : LeafExpr, matE (treeNum e (x.word pw)) finOneEquiv.symm (x.eval pw pv cup) = ordLeafValAt pf c Lv J pw x
  | .unit => (matE_congr_left _ finOneEquiv.symm _ _ (treeNum_empty_val e)).trans (matE_one _)
  | .pal k => hpv k
  | .join a b => by
    have ha := matE_leafEvalAt hpv hcup a
    have hb := matE_leafEvalAt hpv hcup b
    show matE (treeNum e (.tensor (a.word pw) (b.word pw))) finOneEquiv.symm
        ((a.eval pw pv cup ⊗ₖ b.eval pw pv cup) * (ofEquiv (Equiv.uniqueProd Unit Unit))ᴴ) =
      fkron (qOfAt pf c ^ wlen (a.word pw)) 1 (qOfAt pf c ^ wlen (b.word pw)) 1 (ordLeafValAt pf c Lv J pw a)
        (ordLeafValAt pf c Lv J pw b)
    rw [ofEquiv_adj, matE_mul_ofEquiv _ _ _ ((finOneEquiv.symm.prodCongr finOneEquiv.symm).trans finProdFinEquiv) _
      fun _ => rfl]
    rw [matE_kron (treeNum e (a.word pw)) finOneEquiv.symm (treeNum e (b.word pw)) finOneEquiv.symm _ _
      (fun y y' => treeNum_tensor e _ _ y y') (fun x x' => finProdFinEquiv_apply_val (finOneEquiv.symm x,
        finOneEquiv.symm x')) (pow_add _ _ _) rfl, ha, hb]
  | .bend a => matE_bend_evalAt pf c Lv pw e hcup a (matE_leafEvalAt hpv hcup a)
  | .smul s a => by
    have ha := matE_leafEvalAt hpv hcup a
    show matE (treeNum e (a.word pw)) finOneEquiv.symm (s • a.eval pw pv cup) = s • ordLeafValAt pf c Lv J pw a
    rw [matE_smul, ha]

/-- The coordinates of equal words, composed. -/
theorem eqIdx_symm_trans {Λ : Type} (dim : Λ → ℕ) {A B C : Word Λ} (h : A = B) (h' : B = C) (y : Word.Index dim C) :
    eqIdx dim h ((eqIdx dim (h.trans h')).symm y) = (eqIdx dim h').symm y := by
  subst h h'
  rfl

/-- The row-major numbers of the coordinates of equal words. -/
theorem treeNum_eqIdx {dim : Unit → ℕ} {qA : ℕ} (e : Fin (dim ()) ≃ Fin qA) {W W' : Word Unit} (h : W = W')
    (y : Word.Index dim W') : (treeNum e W ((eqIdx dim h).symm y) : ℕ) = treeNum e W' y := by
  subst h
  rfl

/-- **The literal value of a leaf expression is the flat matrix of a generated column of every word equal to the
right-nested power of `A` on as many letters**, numbered row-major: the value carried to the right-nested word on its
letters (`nestedEval`), and then to the equal word. -/
theorem leaf_col_of_eqAt (hpal : ∀ k, pv k ∈ F.homSpan .empty (pw k))
    (hcupm : cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum e (pw k)) finOneEquiv.symm (pv k) = leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (x : LeafExpr) {W' : Word Unit} (h : W' = canonL (List.replicate (wlen (x.word pw)) ())) {r : ℕ}
    (N : Word.Index F.dim W' ≃ Fin r)
    (hN : ∀ y, (N y : ℕ) = treeNum e (canonL (List.replicate (wlen (x.word pw)) ())) (eqIdx F.dim h y)) :
    ∃ v ∈ F.homSpan .empty W', ordLeafValAt pf c Lv J pw x = matE N finOneEquiv.symm v := by
  have h2 : canonL (List.replicate (wlen (x.word pw)) ()) = canonL (wlistL (x.word pw)) := by
    rw [canonL_wlistL_unit, length_wlistL]
  refine ⟨ofEquiv (eqIdx F.dim (h.trans h2)).symm * x.nestedEval pw pv cup,
    eqIdx_col_mem F (h.trans h2) (LeafExpr.nestedEval_mem hpal hcupm x), ?_⟩
  rw [matE_ofEquiv_mul _ (treeNum e (canonL (wlistL (x.word pw)))) N _ _ fun y => ?_]
  · exact ((matE_canonD F e (x.eval pw pv cup)).trans (matE_leafEvalAt pf c Lv J pw e hpv hcup x)).symm
  · rw [hN, eqIdx_symm_trans F.dim h h2, treeNum_eqIdx e h2]

/-! ### The self-pairing of `X` as a state -/

/-- **The leaf expression of the nested coordinate cup of `n` letters**: the unit bent `n` times. -/
def bendN : ℕ → LeafExpr
  | 0 => .unit
  | n + 1 => .bend (bendN n)

/-- The word of the `n`-th bend has `2 n` letters. -/
theorem wlen_bendN : ∀ n, wlen ((bendN n).word pw) = n + n
  | 0 => rfl
  | n + 1 => by
    show 1 + wlen ((bendN n).word pw) + 1 = n + 1 + (n + 1)
    rw [wlen_bendN n]
    omega

/-- **The flat matrix of the nested coordinate cup** is `nestFM` of the cup of `A`. -/
theorem matE_eval_bendNAt
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12) :
    ∀ n, matE (treeNum e ((bendN n).word pw)) finOneEquiv.symm ((bendN n).eval pw pv cup) =
      nestFM (qOfAt pf c) (palValAt pf c Lv 12) n
  | 0 => ((matE_congr_left _ finOneEquiv.symm _ _ (treeNum_empty_val e)).trans (matE_one _)).trans
    (by simp [nestFM])
  | n + 1 => by
    refine (matE_bend_evalAt pf c Lv pw e hcup (bendN n) (matE_eval_bendNAt hcup n)).trans ?_
    rw [wlen_bendN]
    show _ = fmul (qOfAt pf c ^ (1 + (n + n) + 1)) (qOfAt pf c ^ (1 + 0 + 1)) (qOfAt pf c ^ 0)
      (fkron (qOfAt pf c ^ (1 + (n + n))) (qOfAt pf c ^ (1 + 0)) (qOfAt pf c ^ 1) (qOfAt pf c ^ 1)
        (fkron (qOfAt pf c ^ 1) (qOfAt pf c ^ 1) (qOfAt pf c ^ (n + n)) (qOfAt pf c ^ 0) (fid (qOfAt pf c ^ 1))
          (nestFM (qOfAt pf c) (palValAt pf c Lv 12) n)) (fid (qOfAt pf c ^ 1))) (palValAt pf c Lv 12)
    simp only [pow_add, pow_one, pow_zero, mul_one]

end Literal

section SelfPairing

variable {F : Alphabet Unit}

variable (F) in
/-- **The self-pairing of `X` bent through the carrier, as a state** on a word `W` of four letters
(for Theorem 43.9):
`(1 ⊗ w^†) cup_4` for the state `w` of the encoded cup of `X` on `W`, with the nested coordinate cup `bendN 4` of the
cup of `A` carried to `W W`. -/
def capXState (cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))) {W : Word Unit}
    (h : canonL (wlistL (.tensor W W)) = canonL (wlistL ((bendN 4).word fun _ => .empty)))
    (w : Word.Mat F.dim .empty W) : Word.Mat F.dim .empty W :=
  ofEquiv (Equiv.prodUnique (Word.Index F.dim W) Unit) *
    (((1 : Matrix (Word.Index F.dim W) (Word.Index F.dim W) ℂ) ⊗ₖ wᴴ) *
      ((F.read' (canonD (G := F.Gen) (.tensor W W)))ᴴ *
        (ofEquiv (eqIdx F.dim h).symm *
          (bendN 4).nestedEval (fun _ => .empty) (fun _ => (0 : Word.Mat F.dim .empty .empty)) cup)))

/-- **The bent self-pairing is generated** when the cup of `A` and the encoded cup of `X` are. -/
theorem capXState_mem {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))} {W : Word Unit}
    (h : canonL (wlistL (.tensor W W)) = canonL (wlistL ((bendN 4).word fun _ => .empty)))
    {w : Word.Mat F.dim .empty W} (hcup : cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hw : w ∈ F.homSpan .empty W) : capXState F cup h w ∈ F.homSpan .empty W := by
  have h0 := LeafExpr.nestedEval_mem (pw := fun _ => (.empty : Word Unit))
    (pv := fun _ => (0 : Word.Mat F.dim .empty .empty)) (fun _ => Submodule.zero_mem _) hcup (bendN 4)
  have h1 := eqIdx_col_mem F h h0
  have h2 := F.comp_mem h1 (F.adjoint_mem (F.read_mem (canonD (G := F.Gen) (.tensor W W))))
  have h3 := F.comp_mem h2 (F.tensor_mem (F.one_mem W) (F.adjoint_mem hw))
  exact F.comp_mem h3 (F.read_mem (.unitR W))

/-- **The flat matrix of the bent self-pairing is the value of the row `capX`.** -/
theorem matE_capXStateAt {c : SheetCode} {Lv : List ℝ} {J : FM} (e : Fin (F.dim ()) ≃ Fin (qOfAt pf c))
    {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))} {W : Word Unit} (hW : wlen W = 4)
    (h : canonL (wlistL (.tensor W W)) = canonL (wlistL ((bendN 4).word fun _ => .empty)))
    {w : Word.Mat F.dim .empty W}
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12)
    (hw : matE (treeNum e W) finOneEquiv.symm w = encValAt pf c Lv J 14) :
    matE (treeNum e W) finOneEquiv.symm (capXState F cup h w) =
      capXRow (qOfAt pf c) (palValAt pf c Lv 12) (encValAt pf c Lv J 14) := by
  -- the nested cup
  have hN0 := (matE_canonD F e ((bendN 4).eval (fun _ => (.empty : Word Unit))
    (fun _ => (0 : Word.Mat F.dim .empty .empty)) cup)).trans
      (matE_eval_bendNAt pf c Lv (fun _ => (.empty : Word Unit)) e (pv := fun _ => 0) hcup 4)
  have hN1 : matE (treeNum e (canonL (wlistL (.tensor W W)))) finOneEquiv.symm
      (ofEquiv (eqIdx F.dim h).symm * (bendN 4).nestedEval (fun _ => .empty)
        (fun _ => (0 : Word.Mat F.dim .empty .empty)) cup) = nestFM (qOfAt pf c) (palValAt pf c Lv 12) 4 :=
    (matE_ofEquiv_mul _ (treeNum e _) (treeNum e _) _ _ fun y => treeNum_eqIdx e h y).trans hN0
  have hN2 : matE (treeNum e (.tensor W W)) finOneEquiv.symm
      ((F.read' (canonD (G := F.Gen) (.tensor W W)))ᴴ * (ofEquiv (eqIdx F.dim h).symm *
        (bendN 4).nestedEval (fun _ => .empty) (fun _ => (0 : Word.Mat F.dim .empty .empty)) cup)) =
      nestFM (qOfAt pf c) (palValAt pf c Lv 12) 4 := by
    rw [read'_canonD, ofEquiv_adj]
    refine (matE_ofEquiv_mul _ (treeNum e _) (treeNum e _) _ _ fun y => ?_).trans hN1
    have := treeNum_canonDE e (.tensor W W) ((canonDE (dim := F.dim) (.tensor W W)).symm y)
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  -- the adjoint of the encoded cup of `X` beside the identity
  have hK : matE (treeNum e (.tensor W .empty)) (treeNum e (.tensor W W))
      ((1 : Matrix (Word.Index F.dim W) (Word.Index F.dim W) ℂ) ⊗ₖ wᴴ) =
      fkron (qOfAt pf c ^ wlen W) (qOfAt pf c ^ wlen W) (qOfAt pf c ^ wlen (Word.empty : Word Unit)) (qOfAt pf c ^ wlen W)
        (fid (qOfAt pf c ^ wlen W)) (fadj (qOfAt pf c ^ wlen W) (qOfAt pf c ^ wlen (Word.empty : Word Unit))
          (encValAt pf c Lv J 14)) := by
    rw [matE_kron (treeNum e W) (treeNum e W) (treeNum e .empty) (treeNum e W) _ _
      (fun y y' => treeNum_tensor e _ _ y y') (fun x x' => treeNum_tensor e _ _ x x') (pow_add _ _ _)
      (pow_add _ _ _), matE_one, matE_conjTranspose, ← hw,
      matE_congr_right _ (treeNum e .empty) finOneEquiv.symm _ (treeNum_empty_val e)]
  unfold capXState
  rw [matE_ofEquiv_mul _ (treeNum e (.tensor W .empty)) (treeNum e W) _ _ fun y => ?_]
  · rw [matE_mul (treeNum e _) (treeNum e (.tensor W W)) finOneEquiv.symm, hK, hN2]
    have h4 : qOfAt pf c ^ wlen W = qOfAt pf c ^ 4 := by rw [hW]
    have h40 : qOfAt pf c ^ wlen (Word.tensor W (.empty : Word Unit)) = qOfAt pf c ^ (4 + 0) := by
      rw [show wlen (Word.tensor W (.empty : Word Unit)) = wlen W + 0 from rfl, hW]
    have h44 : qOfAt pf c ^ wlen (Word.tensor W W) = qOfAt pf c ^ (4 + 4) := by
      rw [show wlen (Word.tensor W W) = wlen W + wlen W from rfl, hW]
    have h0 : qOfAt pf c ^ wlen (Word.empty : Word Unit) = qOfAt pf c ^ 0 := rfl
    rw [h40, h44, h4, h0]
    rfl
  · obtain ⟨x, u⟩ := y
    show (treeNum e W x : ℕ) = treeNum e (.tensor W .empty) (x, u)
    rw [treeNum_tensor, treeNum_empty, zero_add,
      show qOfAt pf c ^ wlen (Word.empty : Word Unit) = 1 from pow_zero _, one_mul]

/-- **A family of words extended at the index `N`** by the word `W`. -/
def extWord (pw : ℕ → Word Unit) (N : ℕ) (W : Word Unit) (k : ℕ) : Word Unit := if k = N then W else pw k

/-- **A family of states extended at the index `N`** by the state `τ`. -/
def extState {pw : ℕ → Word Unit} (pv : ∀ k, Word.Mat F.dim .empty (pw k)) (N : ℕ) {W : Word Unit}
    (τ : Word.Mat F.dim .empty W) (k : ℕ) : Word.Mat F.dim .empty (extWord pw N W k) :=
  if h : k = N then cast (by rw [extWord, ite_eq_left h]) τ else cast (by rw [extWord, ite_eq_right h]) (pv k)

/-- The extended word family at `N` is `W`. -/
theorem extWord_eq {pw : ℕ → Word Unit} {N : ℕ} {W : Word Unit} : extWord pw N W N = W := ite_eq_left rfl

/-- The extended word family at `k ≠ N` is the original family. -/
theorem extWord_ne {pw : ℕ → Word Unit} {N k : ℕ} {W : Word Unit} (h : k ≠ N) : extWord pw N W k = pw k :=
  ite_eq_right h

/-- The extended state family at `N` is `τ`. -/
theorem extState_heq_eq {pw : ℕ → Word Unit} (pv : ∀ k, Word.Mat F.dim .empty (pw k)) (N : ℕ) {W : Word Unit}
    (τ : Word.Mat F.dim .empty W) : HEq (extState pv N τ N) τ := by
  unfold extState
  rw [dite_eq_left rfl]
  exact cast_heq _ _

/-- The extended state family at `k ≠ N` is the original family. -/
theorem extState_heq_ne {pw : ℕ → Word Unit} (pv : ∀ k, Word.Mat F.dim .empty (pw k)) {N k : ℕ} (hk : k ≠ N)
    {W : Word Unit} (τ : Word.Mat F.dim .empty W) : HEq (extState pv N τ k) (pv k) := by
  unfold extState
  rw [dite_eq_right hk]
  exact cast_heq _ _

/-- A generated state carried to an equal word is generated. -/
theorem homSpan_of_heq {W W' : Word Unit} (hW : W' = W) {M : Word.Mat F.dim .empty W}
    {M' : Word.Mat F.dim .empty W'} (e : HEq M' M) (hM : M ∈ F.homSpan .empty W) : M' ∈ F.homSpan .empty W' := by
  subst hW
  rw [eq_of_heq e]
  exact hM

/-- The flat matrix of a state carried to an equal word. -/
theorem matE_of_heq {qA : ℕ} (e : Fin (F.dim ()) ≃ Fin qA) {W W' : Word Unit} (hW : W' = W)
    {M : Word.Mat F.dim .empty W} {M' : Word.Mat F.dim .empty W'} (h : HEq M' M) :
    matE (treeNum e W') finOneEquiv.symm M' = matE (treeNum e W) finOneEquiv.symm M := by
  subst hW
  rw [eq_of_heq h]

/-- The host word of a sign list has as many letters as its encoded codes. -/
theorem wlen_hostWord_wR : ∀ ss : List Bool, wlen (hostWord (wR ss)) = (encCodes 0 ss).length
  | [] => rfl
  | false :: ss => by
    show 1 + wlen (hostWord (wR ss)) = ([0] ++ encCodes 0 ss).length
    rw [wlen_hostWord_wR ss, List.length_append]
    simp
  | true :: ss => by
    show 1 + 1 + wlen (hostWord (wR ss)) = ([0, 0] ++ encCodes 0 ss).length
    rw [wlen_hostWord_wR ss, List.length_append]
    simp

/-- **The words of the palette leaves** (for Theorem 43.9): the host words of the palette entries, and the
right-nested word of four letters at `np c`. -/
def palLeafWordAt (c : SheetCode) : ℕ → Word Unit :=
  extWord (fun k => hostWord (wR (palSS k))) (npAt pf c) (canonL (List.replicate 4 ()))

/-- `palLeafWordAt` at the period of the procedure. -/
abbrev palLeafWord := @palLeafWordAt codePeriod

/-- The palette leaf word of `k` has length `leafLen c k`. -/
theorem wlen_palLeafWordAt (c : SheetCode) {k : ℕ} (hk : k < npAt pf c + 1) : wlen (palLeafWordAt pf c k) = leafLenAt pf c k := by
  unfold palLeafWordAt
  by_cases hkn : k = npAt pf c
  · subst hkn
    rw [extWord_eq, wlen_canonL, List.length_replicate, leafLen_npAt]
  · have hk' : k < npAt pf c := by omega
    rw [extWord_ne hkn, wlen_hostWord_wR, leafLen_ltAt pf hk']
    congr 2
    rw [palSorts, srcSA_eq, tgtSA_eq]

/-- `wlen_palLeafWordAt` at the period of the procedure. -/
theorem wlen_palLeafWord (c : SheetCode) {k : ℕ} (hk : k < np c + 1) : wlen (palLeafWord c k) = leafLen c k :=
  wlen_palLeafWordAt codePeriod (c := c) (k := k) (hk := hk)

/-- The encoded cup of `X` (the palette state `14`) carried to the right-nested word of its four letters. -/
def capXCarry (pv₀ : ∀ k, Word.Mat F.dim .empty (hostWord (wR (palSS k)))) :
    Word.Mat F.dim .empty (canonL (List.replicate 4 ())) :=
  ofEquiv (eqIdx F.dim (show canonL (List.replicate 4 ()) = canonL (wlistL (hostWord (wR (palSS 14)))) from rfl)).symm *
    (F.read' (canonD (G := F.Gen) (hostWord (wR (palSS 14)))) * pv₀ 14)

variable (F) in
/-- **The palette leaves** (for Theorem 43.9): the palette states, and the bent self-pairing of `X` at `np c`. -/
def palLeafStateAt (c : SheetCode) (pv₀ : ∀ k, Word.Mat F.dim .empty (hostWord (wR (palSS k))))
    (cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))) :
    ∀ k, Word.Mat F.dim .empty (palLeafWordAt pf c k) :=
  extState pv₀ (npAt pf c) (capXState F cup rfl (capXCarry pv₀))

/-- `palLeafStateAt` at the period of the procedure. -/
abbrev palLeafState := @palLeafStateAt codePeriod

/-- **The palette leaves are generated** when the palette states and the cup of `A` are. -/
theorem palLeafState_memAt {c : SheetCode} {pv₀ : ∀ k, Word.Mat F.dim .empty (hostWord (wR (palSS k)))}
    {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpv₀ : ∀ k, pv₀ k ∈ F.homSpan .empty (hostWord (wR (palSS k))))
    (hcup : cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ()))) (k : ℕ) :
    palLeafStateAt pf F c pv₀ cup k ∈ F.homSpan .empty (palLeafWordAt pf c k) := by
  by_cases hk : k = npAt pf c
  · subst hk
    refine homSpan_of_heq extWord_eq (extState_heq_eq _ _ _) (capXState_mem rfl hcup ?_)
    exact eqIdx_col_mem F rfl (F.comp_mem (hpv₀ 14) (F.read_mem _))
  · exact homSpan_of_heq (extWord_ne hk) (extState_heq_ne _ hk _) (hpv₀ k)

/-- **The flat matrices of the palette leaves are their literal values** (`leafPrim`) when the palette states and the
cup of `A` have the literal values of the palette. -/
theorem matE_palLeafStateAt {c : SheetCode} {Lv : List ℝ} {J : FM} (e : Fin (F.dim ()) ≃ Fin (qOfAt pf c))
    {pv₀ : ∀ k, Word.Mat F.dim .empty (hostWord (wR (palSS k)))}
    {cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpv₀ : ∀ k, matE (treeNum e (hostWord (wR (palSS k)))) finOneEquiv.symm (pv₀ k) =
      if k < npAt pf c then encValAt pf c Lv J k else 0)
    (hcup : matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup = palValAt pf c Lv 12) (k : ℕ) :
    matE (treeNum e (palLeafWordAt pf c k)) finOneEquiv.symm (palLeafStateAt pf F c pv₀ cup k) = leafPrimAt pf c Lv J k := by
  unfold palLeafStateAt palLeafWordAt
  by_cases hk : k = npAt pf c
  · subst hk
    rw [matE_of_heq e extWord_eq (extState_heq_eq _ _ _), leafPrim_npAt]
    refine matE_capXStateAt pf e (by rw [wlen_canonL, List.length_replicate]) rfl hcup ?_
    have h14 : 14 < npAt pf c := by unfold npAt; omega
    unfold capXCarry
    rw [matE_ofEquiv_mul _ (treeNum e _) (treeNum e _) _ _ fun y => treeNum_eqIdx e _ y, matE_canonD, hpv₀ 14,
      ite_eq_left h14]
  · rw [matE_of_heq e (extWord_ne hk) (extState_heq_ne _ hk _), hpv₀ k]
    unfold leafPrimAt
    by_cases hlt : k < npAt pf c
    · rw [ite_eq_left hlt, ite_eq_left hlt]
    · rw [ite_eq_right hlt, ite_eq_right hlt, ite_eq_right hk]

end SelfPairing

/-! ### The palette at the frame -/

section Palette

variable {n : ℕ} (T : TriangleData n) (φ : Fin n → ℂ) {Col : Type} [Fintype Col] [DecidableEq Col] [ColNum Col]
  [Nonempty Col] (E : Col ≃ Fin n) (Γ : Col → ℂ)

/-- The carrier word of the word of a list of sorts has as many letters as its host word. -/
theorem wsize_carW_host (q : ℕ) : ∀ ss : List Bool,
    SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) =
      q ^ wlen (hostWord (wR ss))
  | [] => rfl
  | false :: ss => by
    show q * SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) =
      q ^ (1 + wlen (hostWord (wR ss)))
    rw [wsize_carW_host q ss, pow_add, pow_one]
  | true :: ss => by
    show q * q * SymPlGH.Decision.Diagram.wsize (sz1 q) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) =
      q ^ (1 + 1 + wlen (hostWord (wR ss)))
    rw [wsize_carW_host q ss]
    ring

/-- The quotient and the remainder of a row-major number of a pair. -/
theorem pairNum_div_mod {a b r : ℕ} (hb : b < r) : (b + r * a) / r = a ∧ (b + r * a) % r = b := by
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) hb
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- The row-major number of a pair is below the product of the sizes. -/
theorem pairNum_lt {a b r R : ℕ} (hb : b < r) (ha : a < R) : b + r * a < R * r :=
  calc b + r * a < r + r * a := Nat.add_lt_add_right hb _
    _ = r * (a + 1) := by ring
    _ ≤ r * R := Nat.mul_le_mul_left _ ha
    _ = R * r := Nat.mul_comm _ _

/-- The flat number of a colour list of one colour is the number of the colour. -/
theorem idx_singleton (y : Col) : idx [y] = (ColNum.num y : ℕ) := by
  show (ColNum.num y : ℕ) * Fintype.card Col ^ 0 + 0 = _
  ring

/-- The flat number of a colour list of two colours. -/
theorem idx_pair (a b : Col) : idx [a, b] = (ColNum.num b : ℕ) + Fintype.card Col * ColNum.num a := by
  show (ColNum.num a : ℕ) * Fintype.card Col ^ 1 + ((ColNum.num b : ℕ) * Fintype.card Col ^ 0 + 0) = _
  ring

variable {q : ℕ} (hq : Fintype.card Col = q) (e : Fin n ≃ Fin q) (he : ∀ y, (e (E y) : ℕ) = ColNum.num y)

include he in
/-- The identity on a letter `A`, read at the number of a class and at the number of a colour: the encoding of the
letter (the relabelling `E`). -/
theorem legJ_letter_false (h : Fin n) (y : Col) :
    legJ q (oddEncJ T φ E Γ) (.letter (sortL false)) (e h) (ColNum.num y) = litEnc T φ E Γ false h y := by
  have key : ((e h : ℕ) = ColNum.num y) ↔ y = E.symm h := by
    rw [← he, Fin.val_inj, e.injective.eq_iff, Equiv.eq_symm_apply, eq_comm]
  rw [litEnc_false]
  show (if (e h : ℕ) = ColNum.num y ∧ (e h : ℕ) < q then (1 : ℂ) else 0) = _
  by_cases hy : y = E.symm h
  · rw [ite_eq_left ⟨key.2 hy, (e h).isLt⟩, ite_eq_left hy]
  · rw [ite_eq_right fun hc => hy (key.1 hc.1), ite_eq_right hy]

include hq he in
/-- `J` on a letter `X`, read at the row-major number of a pair of classes and at the number of a colour: the encoding
of the letter (`oddEncJ_apply`). -/
theorem legJ_letter_true (h₁ h₂ : Fin n) (y : Col) :
    legJ q (oddEncJ T φ E Γ) (.letter (sortL true)) ((e h₂ : ℕ) + q * e h₁) (ColNum.num y) =
      litEnc T φ E Γ true (h₁, h₂) y := by
  subst hq
  have h1 := he (E.symm h₁)
  have h2 := he (E.symm h₂)
  rw [Equiv.apply_symm_apply] at h1 h2
  show oddEncJ T φ E Γ ((e h₂ : ℕ) + Fintype.card Col * e h₁) (ColNum.num y) = _
  rw [h1, h2, ← idx_pair, ← idx_singleton, oddEncJ_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simp [litEnc, chart]

include hq he in
/-- **`J` on every letter `X` and the identity on every letter `A`, read at the row-major numbers of the host word and
of the colour lists, is the encoding of the literal word** (`litEncW`). -/
theorem legJ_treeNum : ∀ (ss : List Bool) (h : Word.Index (cdim n) (hostWord (wR ss))) (ys : List Col),
    ys.length = ss.length →
      legJ q (oddEncJ T φ E Γ) (SymPlGH.Decision.Diagram.wT sortL ss)
          (treeNum (dim := cdim n) e (hostWord (wR ss)) h) (idx ys) =
        litEncW T φ E Γ ss h ys
  | [], h, [], _ => by
    show fid 1 (treeNum (dim := cdim n) e .empty h : ℕ) 0 = 1
    rw [treeNum_empty]
    exact ite_eq_left ⟨rfl, Nat.one_pos⟩
  | s :: ss, (h₁, h'), y :: ys, hl => by
    have hl' : ys.length = ss.length := Nat.succ.inj hl
    have ih := legJ_treeNum ss h' ys hl'
    subst hq
    have hR : (treeNum (dim := cdim n) e (hostWord (wR ss)) h' : ℕ) <
        SymPlGH.Decision.Diagram.wsize (sz1 (Fintype.card Col)) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) := by
      rw [wsize_carW_host]
      exact (treeNum (dim := cdim n) e (hostWord (wR ss)) h').isLt
    have hC : idx ys <
        SymPlGH.Decision.Diagram.wsize (sz2 (Fintype.card Col)) (SymPlGH.Decision.Diagram.wT sortL ss) := by
      rw [SymPlGH.Decision.Diagram.wsize_wT (fun _ => rfl), ← hl']
      exact idx_lt ys
    have hrow := pairNum_div_mod (a := (treeNum (dim := cdim n) e (hostWord (.letter s)) h₁ : ℕ)) hR
    have hcol := pairNum_div_mod (a := (ColNum.num y : ℕ)) hC
    have hidx : idx (y :: ys) = idx ys +
        SymPlGH.Decision.Diagram.wsize (sz2 (Fintype.card Col)) (SymPlGH.Decision.Diagram.wT sortL ss) *
          ColNum.num y := by
      rw [SymPlGH.Decision.Diagram.wsize_wT (fun _ => rfl), ← hl']
      show (ColNum.num y : ℕ) * Fintype.card Col ^ ys.length + idx ys = _
      ring
    have htree : (treeNum (dim := cdim n) e (hostWord (wR (s :: ss))) (h₁, h') : ℕ) =
        treeNum (dim := cdim n) e (hostWord (wR ss)) h' +
          SymPlGH.Decision.Diagram.wsize (sz1 (Fintype.card Col)) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) *
            treeNum (dim := cdim n) e (hostWord (.letter s)) h₁ := by
      rw [wsize_carW_host]
      exact treeNum_tensor e (hostWord (.letter s)) (hostWord (wR ss)) h₁ h'
    have hletter : legJ (Fintype.card Col) (oddEncJ T φ E Γ) (.letter (sortL s))
        (treeNum (dim := cdim n) e (hostWord (.letter s)) h₁) (ColNum.num y) = litEnc T φ E Γ s h₁ y := by
      cases s
      · exact legJ_letter_false T φ E Γ e he h₁ y
      · obtain ⟨h₁₁, h₁₂⟩ := h₁
        have hp : (treeNum (dim := cdim n) e (hostWord (.letter true)) (h₁₁, h₁₂) : ℕ) =
            (e h₁₂ : ℕ) + Fintype.card Col * e h₁₁ := by
          show (treeNum (dim := cdim n) e (.tensor (.letter ()) (.letter ())) (h₁₁, h₁₂) : ℕ) = _
          rw [treeNum_tensor, treeNum_letter, treeNum_letter,
            show Fintype.card Col ^ wlen (Word.letter () : Word Unit) = Fintype.card Col from pow_one _]
        rw [hp]
        exact legJ_letter_true T φ E Γ rfl e he h₁₁ h₁₂ y
    have hbr : (treeNum (dim := cdim n) e (hostWord (wR ss)) h' : ℕ) +
        SymPlGH.Decision.Diagram.wsize (sz1 (Fintype.card Col)) (carW (SymPlGH.Decision.Diagram.wT sortL ss)) *
          treeNum (dim := cdim n) e (hostWord (.letter s)) h₁ <
        SymPlGH.Decision.Diagram.wsize (sz1 (Fintype.card Col))
          (carW (SymPlGH.Decision.Diagram.wT sortL (s :: ss))) := by
      rw [← htree, wsize_carW_host]
      exact (treeNum (dim := cdim n) e (hostWord (wR (s :: ss))) (h₁, h')).isLt
    show fkron _ _ _ _ (legJ (Fintype.card Col) (oddEncJ T φ E Γ) (.letter (sortL s)))
        (legJ (Fintype.card Col) (oddEncJ T φ E Γ) (SymPlGH.Decision.Diagram.wT sortL ss)) _ _ =
      litEnc T φ E Γ s h₁ y * litEncW T φ E Γ ss h' ys
    rw [htree, hidx, fkron, ite_eq_left ⟨hbr, pairNum_lt hC (ColNum.num y).isLt⟩, hrow.1, hrow.2, hcol.1, hcol.2,
      hletter, ih]
  | [], _, _ :: _, hl => absurd hl (by simp)
  | _ :: _, _, [], hl => absurd hl (by simp)

end Palette

section Slots

variable {qb : ℕ} {D : Fin qb → Fin qb → ℂ} (Lf : OrdinaryLift D) {c : SheetCode} {Lv : List ℝ}
  (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = qb) (hc : c.cols = qb)
  (he : ∀ x y : Fin qb, NumC.Good (envOf Lv) (c.entry x y) ∧ D x y = NumC.val (envOf Lv) (c.entry x y))

/-- **The flat matrix of an encoded literal slot of the palette, in the row-major numbers of its host word, is the
encoded primitive state of the palette entry** (`J` on the letters `X`, the identity on the letters `A`, applied to
the literal slot), for a numbering of the classes by the flat numbers of their tuples (`legJ_treeNum`). -/
theorem matE_palSlotEncAt [NeZero (nCls c)] {q' : ℕ} {D' : Fin q' → Fin q' → ℂ} (Lr : OrdinaryLift D')
    (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order)) (T : TriangleData Lr.order) (φ : Fin Lr.order → ℂ)
    (e : Fin Lr.order ≃ Fin (qOfAt pf c))
    (hE : ∀ y, (e (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y) (i : ℕ) :
    matE (treeNum (dim := cdim Lr.order) e (hostWord (wR (palSS i)))) finOneEquiv.symm
        (palSlotEncAt pf Lf hL hr hc he Lr dc T φ i) =
      encValAt pf c Lv (oddEncJ T φ (tupleClassEquiv Lf hL hr hc he Lr dc)
        (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) i := by
  have hq : Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) = qOfAt pf c := by simp [qOfAt]
  have hss : palSorts i = palSS i := by rw [palSorts, srcSA_eq, tgtSA_eq]
  have hR : SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (palW i)) =
      qOfAt pf c ^ wlen (hostWord (wR (palSS i))) := by
    show SymPlGH.Decision.Diagram.wsize (sz1 (qOfAt pf c)) (carW (SymPlGH.Decision.Diagram.wT sortL (palSorts i))) = _
    rw [hss]
    exact wsize_carW_host (qOfAt pf c) (palSS i)
  have hC : SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (palW i) =
      Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI i := by
    show SymPlGH.Decision.Diagram.wsize (sz2 (qOfAt pf c)) (SymPlGH.Decision.Diagram.wT sortL (palSorts i)) = _
    rw [SymPlGH.Decision.Diagram.wsize_wT (Col := Fin (ordDegAt pf c) → Fin (nCls c)) (fun _ => hq.symm), hss,
      length_palSS]
  have hP : (palStateAt pf c i).1 = Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI i := by
    rw [hq]
    show nCls c ^ (ordDegAt pf c * lenI i) = (nCls c ^ ordDegAt pf c) ^ lenI i
    rw [pow_mul]
  refine Boxed.ext (boxed_matE _ _ _) ((boxed_fmul _ _ _ _ _).mono hR rfl) fun r hrr j hj => ?_
  obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
  rw [matE_apply _ _ _ _ _ hrr hj, encValAt, fmul, ite_eq_left ⟨hR ▸ hrr, hj⟩, hC, palSlotEncAt, lsum]
  set h := (treeNum (dim := cdim Lr.order) e (hostWord (wR (palSS i)))).symm ⟨r, hrr⟩ with hh
  have hrh : r = (treeNum (dim := cdim Lr.order) e (hostWord (wR (palSS i))) h : ℕ) := by
    rw [hh, Equiv.apply_symm_apply]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < Fintype.card (Fin (ordDegAt pf c) → Fin (nCls c)) ^ lenI i := Finset.mem_range.mp hk
  have hdec := idx_dec (C := Fin (ordDegAt pf c) → Fin (nCls c)) hk'
  have hlen : (dec (C := Fin (ordDegAt pf c) → Fin (nCls c)) (lenI i) k).length = (palSS i).length := by
    rw [length_dec, length_palSS]
  have hJ := legJ_treeNum T φ (tupleClassEquiv Lf hL hr hc he Lr dc)
    (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t) hq e hE (palSS i) h _ hlen
  rw [hdec, ← hrh] at hJ
  rw [hdec, palValAt, litVal, ite_eq_left ⟨hP ▸ hk', Nat.one_pos⟩,
    show palW i = SymPlGH.Decision.Diagram.wT sortL (palSS i) by rw [palW, hss], hJ]

/-- **The encoded primitive state of the palette entry `12`, the cup of `A`, is the entry**: its word has no letter
`X`. -/
theorem encVal_twelveAt (c : SheetCode) (Lv : List ℝ) (J : FM) : encValAt pf c Lv J 12 = palValAt pf c Lv 12 := by
  show fmul (qOfAt pf c * (qOfAt pf c * 1)) (qOfAt pf c * (qOfAt pf c * 1)) 1
      (fkron (qOfAt pf c) (qOfAt pf c) (qOfAt pf c * 1) (qOfAt pf c * 1) (fid (qOfAt pf c))
        (fkron (qOfAt pf c) (qOfAt pf c) 1 1 (fid (qOfAt pf c)) (fid 1))) (palValAt pf c Lv 12) = palValAt pf c Lv 12
  rw [fkron_one_right (boxed_fid _), mul_one, fkron_fid,
    fmul_fid_left (show Boxed (qOfAt pf c * qOfAt pf c) 1 (palValAt pf c Lv 12) from
      (boxed_litVal _ _ _ _).mono (palState_twelveAt pf c) rfl)]

variable (hdiag : ∀ a, Lf.core a a = 1)

/-- **The flat matrix of a state on `A (A I)` carried to `A A` by the right unitor** is its flat matrix, in the
row-major numbers. -/
theorem matE_unitR_cup {F : Alphabet Unit} {qA : ℕ} (e : Fin (F.dim ()) ≃ Fin qA)
    (ψ : Word.Mat F.dim .empty (.tensor (.letter ()) (.tensor (.letter ()) .empty))) :
    matE (treeNum e (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm
        (F.read' (.tensor (.id (.letter ())) (.unitR (.letter ()))) * ψ) =
      matE (treeNum e (.tensor (.letter ()) (.tensor (.letter ()) .empty))) finOneEquiv.symm ψ := by
  show matE _ _ (((1 : Matrix (Word.Index F.dim (.letter ())) (Word.Index F.dim (.letter ())) ℂ) ⊗ₖ
    ofEquiv (Equiv.prodUnique (Word.Index F.dim (.letter ())) Unit)) * ψ) = _
  rw [← ofEquiv_refl, ofEquiv_prod]
  refine matE_ofEquiv_mul _ _ _ _ _ fun y => ?_
  obtain ⟨y₁, y₂, u⟩ := y
  show (treeNum e (.tensor (.letter ()) (.letter ())) (y₁, y₂) : ℕ) =
    treeNum e (.tensor (.letter ()) (.tensor (.letter ()) .empty)) (y₁, y₂, u)
  rw [treeNum_tensor, treeNum_tensor, treeNum_tensor, treeNum_empty,
    show qA ^ wlen (Word.empty : Word Unit) = 1 from pow_zero _, one_mul, zero_add]
  rfl

include hdiag in
/-- **The palette states and the cup of `A` at an alphabet equal to the alphabet of the frame ambient of a tuple lift**
(Section 43): the encoded literal slots of the palette (`palSlotEnc`, generated by `palSlotEnc_mem` with the hosts of
the frame ambient) and the cup (the entry `12` after the right unitor) are generated, and for a numbering of the
letter by the flat numbers of the class tuples their flat matrices are the encoded primitive states of the palette and
the entry `12`. -/
theorem frame_paletteAt [NeZero (nCls c)] {Q : ℕ} {Kf : Type} [Field Kf] {ι : Kf →+* ℂ}
    {Mq : Matrix (Fin Q) (Fin Q) Kf} (Lr : OrdinaryLift fun x y => ι (Mq x y)) (hdiagr : ∀ a, Lr.core a a = 1)
    (frt : OrdinaryFRT Mq) (dq : Fin Q ≃ (Fin (ordDegAt pf c) → Fin qb))
    (dc : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc (Lr.rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, Lr.rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, Lr.core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    {r₀ : ℕ} (hW₀ : ∃ a, liftMoment Lr a r₀ ≠ 0)
    {F : Alphabet Unit} (hF : F = frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀))
    {T₀ : Word Unit} (hT : T₀ = .letter ()) (e1 : Word.Index F.dim T₀ ≃ Fin (qOfAt pf c))
    {J : Fin Lr.order ≃ (Fin (ordDegAt pf c) → Fin (nCls c))}
    (J₁ : Word.Index F.dim T₀ ≃ (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    (hJE : ∀ y, J (tupleClassEquiv Lf hL hr hc he Lr dc y) = y) :
    ∃ (pv : ∀ k, Word.Mat F.dim .empty (palLeafWordAt pf c k))
      (cup : Word.Mat F.dim .empty (.tensor (.letter ()) (.letter ()))),
      (∀ k, pv k ∈ F.homSpan .empty (palLeafWordAt pf c k)) ∧
      cup ∈ F.homSpan .empty (.tensor (.letter ()) (.letter ())) ∧
      (∀ k, matE (treeNum ((eqIdx F.dim hT).symm.trans e1) (palLeafWordAt pf c k)) finOneEquiv.symm (pv k) =
        leafPrimAt pf c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
          (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) k) ∧
      matE (treeNum ((eqIdx F.dim hT).symm.trans e1) (.tensor (.letter ()) (.letter ()))) finOneEquiv.symm cup =
        palValAt pf c Lv 12 := by
  subst hF hT
  obtain rfl : J₁ = J := eq_of_heq hJ₁
  have h12 : 12 < npAt pf c := by unfold npAt; omega
  have hE : ∀ y, (((eqIdx (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).dim rfl).symm.trans e1)
      (tupleClassEquiv Lf hL hr hc he Lr dc y) : ℕ) = ColNum.num y := fun y =>
    (hJ _).trans ((congrArg (fun f : Fin (ordDegAt pf c) → Fin (nCls c) => tupleIdx (nCls c) (List.ofFn fun t => (f t : ℕ)))
      (hJE y)).trans (replicaNum_val (Nat.pos_of_neZero _) y).symm)
  have hpv : ∀ k, matE (treeNum ((eqIdx (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).dim rfl).symm.trans e1)
        (hostWord (wR (palSS k)))) finOneEquiv.symm
        (if k < npAt pf c then palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) k
          else 0) =
      if k < npAt pf c then encValAt pf c Lv (oddEncJ (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀)
        (tupleClassEquiv Lf hL hr hc he Lr dc) (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) k else 0 := by
    intro k
    by_cases hk : k < npAt pf c
    · exact (congrArg (matE _ finOneEquiv.symm) (ite_eq_left hk)).trans
        ((matE_palSlotEncAt pf Lf hL hr hc he Lr dc _ _ _ hE k).trans (ite_eq_left hk).symm)
    · exact (congrArg (matE _ finOneEquiv.symm) (ite_eq_right hk)).trans
        ((matE_zero _ _).trans (ite_eq_right hk).symm)
  have hmem := palSlotEnc_memAt pf Lf hL hr hc he hdiag Lr dq dc hcls hph hcore rfl (framePalHosts Lr hdiagr frt hW₀)
    (fun k _ hp => frame_oddWeight_mem Lr hdiagr frt r₀ _ hp)
    (fun k _ hp => frame_evenWeight_mem Lr hdiagr frt r₀ _ hp)
  have hmem₀ : ∀ k, (if k < npAt pf c then palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr)
      (probeRefPhi Lr r₀) k else 0) ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty
        (hostWord (wR (palSS k))) := by
    intro k
    by_cases hk : k < npAt pf c
    · exact (congrArg (· ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty
        (hostWord (wR (palSS k)))) (ite_eq_left hk)).mpr (hmem k hk)
    · exact (congrArg (· ∈ (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty
        (hostWord (wR (palSS k)))) (ite_eq_right hk)).mpr (Submodule.zero_mem _)
  have hcupm : (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).read'
      (.tensor (.id (.letter ())) (.unitR (.letter ()))) *
      (show Word.Mat (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).dim .empty
        (.tensor (.letter ()) (.tensor (.letter ()) .empty)) from
        palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) 12) ∈
      (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).homSpan .empty (.tensor (.letter ()) (.letter ())) :=
    (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).comp_mem (hmem 12 h12)
      ((frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).read_mem _)
  have hcupv := (matE_unitR_cup ((eqIdx (frameAlph Lr hdiagr frt r₀ (probeRefNorm Lr r₀)).dim rfl).symm.trans e1)
    (palSlotEncAt pf Lf hL hr hc he Lr dc (triangleDataOfLift Lr hdiagr) (probeRefPhi Lr r₀) 12)).trans
      ((matE_palSlotEncAt pf Lf hL hr hc he Lr dc _ _ _ hE 12).trans (encVal_twelveAt pf c Lv _))
  exact ⟨_, _, palLeafState_memAt pf hmem₀ hcupm, hcupm, matE_palLeafStateAt pf _ hpv hcupv, hcupv⟩

end Slots

/-- The numbers of a numbering followed by a renumbering of the same numbers. -/
theorem val_trans_finCongr {α : Type*} {a b : ℕ} (f : α ≃ Fin a) (h : a = b) (y : α) :
    ((f.trans (finCongr h)) y : ℕ) = f y :=
  rfl

/-! ### The tower of the summand `A` -/

section Powers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {Z : DetectorPassage (Envelope.monoidalDagger d)}
  {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger Z)} {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

omit [Fintype κ] in
/-- The summand under the empty word is the unit. -/
theorem towerWordSum_zero : towerWordSum Xs gens o L idxL (.inr iA) 0 = 𝟙_ C :=
  rfl

omit [Fintype κ] in
/-- **The summand under `L^(n+2)` is the summand under `L` times the summand under `L^(n+1)`.** -/
theorem towerWordSum_succ_succ (n : ℕ) :
    towerWordSum Xs gens o L idxL (.inr iA) (n + 2) =
      towerWordSum Xs gens o L idxL (.inr iA) 1 ⊗ towerWordSum Xs gens o L idxL (.inr iA) (n + 1) :=
  rfl

variable {β : C → Type} [∀ X, Fintype (β X)] [∀ X, DecidableEq (β X)] (eβ : ∀ X Y : C, β (X ⊗ Y) ≃ β X × β Y)
  (e0 : Unit ≃ β (𝟙_ C)) {q : ℕ} (e1 : β (towerWordSum Xs gens o L idxL (.inr iA) 1) ≃ Fin q)

/-- **The number of a coordinate of `L^(n+2)`**: the number of the rest plus `q^(n+1)` times the number of its first
letter, along the square of the summands. -/
theorem towerWordNum_succ_succ (c n : ℕ) (x : β (towerWordSum Xs gens o L idxL (.inr iA) (n + 2))) :
    (towerWordNum L idxL eβ e0 c e1 (n + 2) x : ℕ) =
      towerWordNum L idxL eβ e0 c e1 (n + 1) (eβ _ _ (Equiv.cast (congrArg β
          (towerWordSum_succ_succ (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA) n)) x)).2 +
        repSz q (n + 1) c * e1 (eβ _ _ (Equiv.cast (congrArg β
          (towerWordSum_succ_succ (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA) n)) x)).1 :=
  finProdFinEquiv_apply_val _

end Powers

section CastTensor

variable {U : FrameCat.Input}

/-- **The coordinates of an object equal to a tensor product of two objects**, carried to the tensor product of words
equal to their words: the two components of the cast coordinates. -/
theorem eqIdx_cast_tensor {Y Y₁ Y₂ : FrameCat U} (h : Y = Y₁ ⊗ Y₂) {A B : Word Unit} (ha : FrameCat.word Y₁ = A)
    (hb : FrameCat.word Y₂ = B) (x : Word.Index U.F₁.dim (FrameCat.word Y)) :
    eqIdx U.F₁.dim ((congrArg FrameCat.word h).trans (congrArg₂ Word.tensor ha hb)) x =
      (eqIdx U.F₁.dim ha
          (Equiv.cast (congrArg (fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) h) x).1,
        eqIdx U.F₁.dim hb
          (Equiv.cast (congrArg (fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) h) x).2) := by
  subst h ha hb
  rfl

end CastTensor

section FrameTower

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

omit [Fintype κ] in
/-- The word of the summand under `L^(n+2)` is the word of the summand under `L` times the word of the summand under
`L^(n+1)`. -/
theorem word_towerWordSum_succ_succ (n : ℕ) :
    FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) (n + 2)) =
      .tensor (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1))
        (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) (n + 1))) :=
  congrArg FrameCat.word (towerWordSum_succ_succ (C := FrameCat U) (Xs := Xs) (gens := gens) (o := o) L idxL
    (iA := iA) n)

omit [Fintype κ] in
/-- **The word of `L^n` is the right-nested power of `A`** when `A` is the summand of `L`. -/
theorem word_towerWordSum_of_one (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ()) :
    ∀ n, FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) n) = canonL (List.replicate n ())
  | 0 => congrArg FrameCat.word (towerWordSum_zero (C := FrameCat U) (Xs := Xs) (gens := gens) (o := o) L idxL
      (iA := iA))
  | 1 => hA
  | n + 2 => (word_towerWordSum_succ_succ L idxL n).trans
      (congrArg₂ Word.tensor hA (word_towerWordSum_of_one hA (n + 1)))

/-- The number of the coordinate of `L^0`. -/
theorem towerWordNum_canon_zero (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 0))) :
    (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 0 x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 0 ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA 0) x) :=
  (Fin.val_eq_zero _).trans (treeNum_empty _ _).symm

/-- The numbers of the coordinates of `L`. -/
theorem towerWordNum_canon_one (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1))) :
    (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 1 x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate 1 ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA 1) x) := by
  show (e1 x : ℕ) = ((eqIdx U.F₁.dim hA).symm.trans e1 (eqIdx U.F₁.dim hA x) : ℕ)
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The numbers of the coordinates of `L^(n+2)` from those of `L^(n+1)`. -/
theorem towerWordNum_canon_step (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) (n : ℕ)
    (ih : ∀ (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) (n + 1)))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (n + 1) x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (n + 1) ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA (n + 1)) x))
    (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) (n + 2)))) :
    (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (n + 2) x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (n + 2) ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA (n + 2)) x) := by
  have hs := towerWordNum_succ_succ (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
    (fun _ _ => Equiv.refl _) (Equiv.refl Unit) e1 cA n x
  rw [Equiv.refl_apply] at hs
  have key := eqIdx_cast_tensor (towerWordSum_succ_succ (C := FrameCat U) (Xs := Xs) (gens := gens) (o := o) L idxL
    (iA := iA) n) hA (word_towerWordSum_of_one L idxL hA (n + 1)) x
  generalize Equiv.cast (congrArg (fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X))
    (towerWordSum_succ_succ (C := FrameCat U) (Xs := Xs) (gens := gens) (o := o) L idxL (iA := iA) n)) x = z
    at hs key
  have hsz : repSz qA (n + 1) cA = qA ^ wlen (canonL (List.replicate (n + 1) ())) := by
    rw [repSz_pow, wlen_canonL, List.length_replicate]
  have hlet : (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.letter ()) (eqIdx U.F₁.dim hA z.1) : ℕ) = e1 z.1 := by
    rw [treeNum_letter, Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hs, ih, hsz, ← hlet, show eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA (n + 2)) x = _ from key]
  exact (treeNum_tensor _ (.letter ()) (canonL (List.replicate (n + 1) ())) _ _).symm

/-- The numbers of the coordinates of `L^m` from those of `L^m'` for `m = m'`. -/
theorem towerWordNum_canon_of_eq (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) {m m' : ℕ} (hm : m = m')
    (h : ∀ (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) m'))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 m' x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m' ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA m') x)) :
    ∀ (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) m))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 m x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA m) x) := by
  subst hm
  exact h

/-- The numbers of the coordinates of `L^(n+1)`. -/
theorem towerWordNum_canon_succ (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) (n : ℕ) :
    ∀ (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) (n + 1)))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (n + 1) x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate (n + 1) ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA (n + 1)) x) :=
  Nat.rec (motive := fun n => ∀ m, m = n + 1 → ∀
      (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) m))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 m x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA m) x))
    (fun _ hm => towerWordNum_canon_of_eq L idxL hA e1 cA (m' := 1) (hm.trans rfl)
      (towerWordNum_canon_one L idxL hA e1 cA))
    (fun n ih _ hm => towerWordNum_canon_of_eq L idxL hA e1 cA (m' := n + 2) (hm.trans rfl)
      (towerWordNum_canon_step L idxL hA e1 cA n (ih (n + 1) rfl)))
    n (n + 1) rfl

/-- **The numbers of the coordinates of `L^n`** at the frame (`towerWordNum` with the identity product charts): the
row-major numbers of the right-nested power of `A` at the coordinates carried along the word of `L^n`. -/
theorem towerWordNum_canon (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    {qA : ℕ} (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin qA)
    (cA : ℕ) (n : ℕ) :
    ∀ (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) n))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 n x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate n ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA n) x) :=
  Nat.rec (motive := fun n => ∀ m, m = n → ∀
      (x : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) m))),
      (towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 m x : ℕ) =
        treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (canonL (List.replicate m ()))
          (eqIdx U.F₁.dim (word_towerWordSum_of_one L idxL hA m) x))
    (fun _ hm => towerWordNum_canon_of_eq L idxL hA e1 cA (m' := 0) hm (towerWordNum_canon_zero L idxL hA e1 cA))
    (fun n _ _ hm => towerWordNum_canon_of_eq L idxL hA e1 cA (m' := n + 1) hm
      (towerWordNum_canon_succ L idxL hA e1 cA n))
    n n rfl

/-- **The literal values of the leaf expressions are the flat matrices of generated columns of the words `A^n` of the
frame** (for Theorem 43.9), for palette states and a cup of the frame ambient whose flat matrices, in the row-major
numbers of the letter numbered by `e1`, are the encoded primitive states of the palette and the entry `12`
(`leaf_col_of_eq` along the word of `L^n`, `towerWordNum_canon`). -/
theorem frame_leaf_statesAt (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (c : SheetCode) (Lv : List ℝ) (J : FM) (pw : ℕ → Word Unit)
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c)) (cA : ℕ)
    {pv : ∀ k, Word.Mat U.alph.dim .empty (pw k)}
    {cup : Word.Mat U.alph.dim .empty (.tensor (.letter ()) (.letter ()))}
    (hpal : ∀ k, pv k ∈ U.alph.homSpan .empty (pw k))
    (hcupm : cup ∈ U.alph.homSpan .empty (.tensor (.letter ()) (.letter ())))
    (hpv : ∀ k, matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (pw k)) finOneEquiv.symm (pv k) =
      leafPrimAt pf c Lv J k)
    (hcup : matE (treeNum ((eqIdx U.F₁.dim hA).symm.trans e1) (.tensor (.letter ()) (.letter ())))
      finOneEquiv.symm cup = palValAt pf c Lv 12) (x : LeafExpr) :
    ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (wlen (x.word pw))),
      ordLeafValAt pf c Lv J pw x =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (wlen (x.word pw))).trans
          (finCongr (repSz_pow (qOfAt pf c) (wlen (x.word pw)) cA))) finOneEquiv.symm v :=
  leaf_col_of_eqAt pf c Lv J pw (F := U.alph) ((eqIdx U.F₁.dim hA).symm.trans e1) hpal hcupm hpv hcup x
    (word_towerWordSum_of_one L idxL hA _) _ fun y =>
      (val_trans_finCongr _ _ y).trans (towerWordNum_canon L idxL hA e1 cA _ y)

end FrameTower

/-! ### The leaf states at the frame of the mixed replica -/

section Replica

variable {U : FrameCat.Input}
  {S : Word Unit} {Ξ : Type} {Xs : Ξ → DetectorPassage (natRangeDagger (FrameCat.envDetector U S))}
  {gens : Set (NaturalCat Xs)}
  {o : 𝟙_ (NaturalComponent Xs gens) ⟶ 𝟙_ (NaturalComponent Xs gens)} [Fact (UnitProj (tcDagger Xs gens) o)]
  (L : TargetRanges (Corner.dagger (d := tcDagger Xs gens) (o := o))) (idxL : (towerSum Xs gens o L).ι)
  {κ : Type} [Fintype κ] {iA : κ}

/-- **The leaf states at the frame of the mixed replica** (Section 43): at the frame input of the mixed
replica of a lift with the reference odd residue `r₀`, with `A` the summand of `L` and its coordinates numbered by the
flat numbers of their class tuples, the class chart `J` inverse to the tuple classes, and the tuple lift of the
replica over the lift of the code, the literal value of every leaf expression with the encoding `J` of `X`
(`oddEncJ`) is the flat matrix of a generated column of the word `A^n` of its letters (`frame_palette`,
`frame_leaf_states`). -/
theorem replica_leaf_statesAt {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {Ms : Matrix (Fin q) (Fin q) K}
    {Lf : OrdinaryLift fun x y => ι (Ms x y)} {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
    {frt : OrdinaryFRT Ms} {R : Lf.ReplicaDigits} {x₀ : Fin (copyCoordinates (replicaKin Lf hdiag scale frt R)).k}
    {Dr : PhysicalRule (replicaKin Lf hdiag scale frt R) _ x₀} {hlin : Dr.IsLinear} {r₀ : ℕ}
    (hU : U = replicaFrameInput Lf hdiag scale frt R Dr hlin r₀ (probeRefNorm (Lf.replicaMat R) r₀))
    {c : SheetCode} {Lv : List ℝ} (hL : List.Forall₂ Describes c.vars Lv) (hr : c.rows = q) (hc : c.cols = q)
    (he : ∀ x y : Fin q, NumC.Good (envOf Lv) (c.entry x y) ∧ ι (Ms x y) = NumC.val (envOf Lv) (c.entry x y))
    [NeZero (nCls c)] (dq : Fin (q ^ R.d) ≃ (Fin (ordDegAt pf c) → Fin q))
    (dc : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin Lf.order))
    (hcls : ∀ x, dc ((Lf.replicaMat R).rowClass x) = fun t => Lf.rowClass (dq x t))
    (hph : ∀ x, (Lf.replicaMat R).rowPhase x = ∏ t, Lf.rowPhase (dq x t) ^ ordExpAt pf c t)
    (hcore : ∀ a b, (Lf.replicaMat R).core a b = ∏ t, Lf.core (dc a t) (dc b t) ^ ordExpAt pf c t)
    (hW₀ : ∃ a, liftMoment (Lf.replicaMat R) a r₀ ≠ 0)
    (hA : FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1) = .letter ())
    (e1 : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃ Fin (qOfAt pf c))
    {J : Fin (Lf.replicaMat R).order ≃ (Fin (ordDegAt pf c) → Fin (nCls c))}
    (J₁ : Word.Index U.F₁.dim (FrameCat.word (towerWordSum Xs gens o L idxL (.inr iA) 1)) ≃
      (Fin (ordDegAt pf c) → Fin (nCls c))) (hJ₁ : HEq J₁ J)
    (hJ : ∀ x, (e1 x : ℕ) = tupleIdx (nCls c) (List.ofFn fun t => (J₁ x t : ℕ)))
    (hJE : ∀ y, J (tupleClassEquiv Lf hL hr hc he (Lf.replicaMat R) dc y) = y) (cA : ℕ) (x : LeafExpr) :
    ∃ v ∈ FrameCat.genCols (towerWordSum Xs gens o L idxL (.inr iA) (wlen (x.word (palLeafWordAt pf c)))),
      ordLeafValAt pf c Lv (oddEncJ (triangleDataOfLift (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag))
          (probeRefPhi (Lf.replicaMat R) r₀) (tupleClassEquiv Lf hL hr hc he (Lf.replicaMat R) dc)
          (repGauge Lf hr fun t : Fin (ordDegAt pf c) => ordExpAt pf c t)) (palLeafWordAt pf c) x =
        matE ((towerWordNum (β := fun X : FrameCat U => Word.Index U.F₁.dim (FrameCat.word X)) L idxL
          (fun _ _ => Equiv.refl _) (Equiv.refl Unit) cA e1 (wlen (x.word (palLeafWordAt pf c)))).trans
          (finCongr (repSz_pow (qOfAt pf c) (wlen (x.word (palLeafWordAt pf c))) cA))) finOneEquiv.symm v := by
  have hF : U.alph = frameAlph (Lf.replicaMat R) (Lf.replicaMat_core_diag R hdiag) (R.frt frt) r₀
      (probeRefNorm (Lf.replicaMat R) r₀) := by
    subst hU
    rfl
  obtain ⟨pv, cup, hpal, hcupm, hpv, hcup⟩ := frame_paletteAt pf Lf hL hr hc he hdiag (Lf.replicaMat R)
    (Lf.replicaMat_core_diag R hdiag) (R.frt frt) dq dc hcls hph hcore hW₀ hF hA e1 J₁ hJ₁ hJ hJE
  exact frame_leaf_statesAt pf L idxL hA c Lv _ _ e1 cA hpal hcupm hpv hcup x

end Replica

end SymPlGH.Decision.Compile.Bal.OrdPal
