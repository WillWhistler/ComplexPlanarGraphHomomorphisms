module

public import SymPlGH.Evaluation.Odd.Record.OpProduct
public import SymPlGH.Evaluation.Odd.Record.Wire.WireKeyScheme
public import SymPlGH.Complexity.Structured.Natural
public import SymPlGH.Complexity.Structured.NaturalMultiplication
public import SymPlGH.Complexity.Structured.FramedListSplitAt
public import SymPlGH.Complexity.Structured.FramedListFlatten
public import SymPlGH.Complexity.Structured.FramedListSingleton
public import SymPlGH.Complexity.Structured.FramedListAppend

/-!
# The compressed corner algebras along a comb: the schemes and the products of a join

Lemma 15.24 (at a join `I J` the uncompressed action is the composition
`(H_I H_J)(T_I T_J) → (H_I T_I)(H_J T_J) → T_I T_J`. The first map passes `H_J` across `T_I`, the second uses
the child actions; a moving list of one letter splits the receiver and passes the letter across its children in
sequence; matrix elements are multiplied with the inverse Gram at each joined index), Lemma 15.24 (independent
columns of this product are kept).

A comb is a tree of intervals whose right children are letters. At a node `K = I b` of a comb the keys beyond the
static ones are, in this order:

* the identity;
* the candidates of the compressed algebra: for every flagged member `e` of the left child and every member `g` of the
  family of the letter `b`, the action of `z_e ⊗ x_g`; it splits over the window `k' < d` into the product of the
  action of `z_e` and the passage coefficient `Π^b[k', g]` on the left child and the action of `x_{k'}` on the letter;
* the passage coefficients `Π^a[k'', k]` of every letter `a` across the node, split over `k' < d` into `Π^a[k', k]` on
  the left child and `Π^a[k'', k']` on the letter (the receiver split).

After the join the node flags its candidates by the Gram matrix of their actions (`OpJoin.opJoinProgram`) and prints
the tables of the products of the flagged members with the passage coefficients (`OpProd.mulTabProgram`); these
derived keys follow the extra keys and are read by the parent. A letter used as a right child carries, after its
derived keys, the line-inserted copies of the identity, of the actions of its members and of its passage
coefficients.

* `CombExt.CombE`: the record of a node; `CombExt.combSchemes`, `CombExt.schP`: the schemes of the extra keys of a
  join from the records of its children; `CombExt.combPost`, `CombExt.postP`: the derived tables and the record of a
  node from its tables at the extra keys.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Complexity SymPlGH.Complexity.Structured SymPlGH.Statement
open RecordDatum JoinAlg JoinCore JoinProg
open scoped BigOperators

namespace CombExt

/-- **The record of a node of a comb**: its number of static keys, its number of candidate keys and its last letter;
its flagged members; the flagged members and the coordinates of the candidates of the nodes of the comb so far. -/
abbrev CombE (K : Type) := (ℕ × ℕ × ℕ) × (List ℕ × List (List ℕ × List (List K)))

/-! ## The layout of the keys -/

section Layout

variable (c d p : ℕ)

/-- **The terms of a split key** with an affine layout: the window `n < m`, the line indices `s, s' < c`, the left
index `x₁ + n a₁` and the right index `x₂ + (s c + s') a₂ + n a₃`. -/
def affTerms (m a₁ a₂ a₃ x₁ x₂ : ℕ) : List Term :=
  (List.range m).flatMap fun n => (List.range c).flatMap fun s => (List.range c).map fun s' =>
    (x₁ + n * a₁, s, s', x₂ + (s * c + s') * a₂ + n * a₃)

/-- The number of passage keys of a node. -/
abbrev nPi : ℕ := p * d * d

/-- The index of the passage key `Π^a[k', k]` of a node with `s₀` static keys and `N` candidate keys. -/
def piIdx (s₀ N a k' k : ℕ) : ℕ := s₀ + 1 + N + (a * d * d + k) + k' * d

/-- The index of the product of the flagged member `e` with the passage key `Π^a[k', g]`. -/
def derIdx (s₀ N e a k' g : ℕ) : ℕ := s₀ + 1 + N + nPi d p + e * nPi d p + (a * d * d + g) + k' * d

/-- The first line-inserted key of a letter with `s₀` static keys, `N` candidate keys and `n` flagged members. -/
def lineBase (s₀ N n : ℕ) : ℕ := s₀ + 1 + N + nPi d p + n * nPi d p

/-- **The schemes of the extra keys of a join** `K = I b` from the left child (`s₁` static keys, `N₁` candidate keys,
`n₁` flagged members) and the letter `b` (`s₂` static keys, `N₂` candidate keys, `n₂` flagged members). -/
def combSchemes (s₁ N₁ n₁ s₂ N₂ n₂ b : ℕ) : List (List Term) :=
  let B := lineBase d p s₂ N₂ n₂
  [affTerms c 1 0 1 0 s₁ B] ++
    (((List.range n₁).flatMap fun e => (List.range d).map fun g =>
      affTerms c d d d 1 (s₁ + 1 + N₁ + nPi d p + e * nPi d p + (b * d * d + g)) (B + c * c)) ++
    ((List.range p).flatMap fun a => (List.range d).flatMap fun k'' => (List.range d).map fun k =>
      affTerms c d d (nPi d p) 1 (s₁ + 1 + N₁ + (a * d * d + k)) (B + c * c + c * c * d + (a * d + k'') * d)))

/-- **The pairs of keys of the derived tables** of a node with `N` candidate keys: every flagged member `σ_e` (an index
among the identity and the candidates) with every passage key. -/
def combPairs (N : ℕ) (σ : List ℕ) : List (ℕ × ℕ) :=
  (List.range σ.length).flatMap fun e => (List.range (nPi d p)).map fun π => (σ[e]?.getD 0, 1 + N + π)

end Layout

/-! ## The programs -/

variable {dP : ℕ} (P : Presentation dP) (conj : P.K →+* P.K) (c d p : ℕ)

local notation "KB" => P.bitEncoding
local notation "KLL" => listBitEncoding (listBitEncoding P.bitEncoding)
local notation "K4" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding)))
local notation "K5" => listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding (listBitEncoding P.bitEncoding))))
local notation "NB" => natBitEncoding
local notation "NL" => listBitEncoding natBitEncoding
local notation "TB" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding))
local notation "TL" => listBitEncoding (prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding
  (prodBitEncoding natBitEncoding natBitEncoding)))
local notation "N3" => prodBitEncoding natBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
local notation "HB" => listBitEncoding (prodBitEncoding (listBitEncoding natBitEncoding)
  (listBitEncoding (listBitEncoding P.bitEncoding)))

/-- The encoding of the record of a node. -/
abbrev combEBits : BitEncoding (CombE P.K) :=
  prodBitEncoding N3 (prodBitEncoding NL HB)

local notation "EB" => combEBits P
local notation "EE" => prodBitEncoding (combEBits P) (combEBits P)

/-- **The terms of a split key with an affine layout**, from the pair `(x₁, x₂)`. -/
def affTermsProgram (m a₁ a₂ a₃ : ℕ) : Program (ℕ × ℕ) (List Term) (prodBitEncoding NB NB) TL :=
  let X := prodBitEncoding NB NB
  let X1 := prodBitEncoding NB X
  let X2 := prodBitEncoding NB X1
  let X3 := prodBitEncoding NB X2
  -- context (s', (s, (n, x)))
  let x3 : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) (ℕ × ℕ) X3 X :=
    (projectSecond NB X).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let n3 : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ℕ X3 NB :=
    (projectFirst NB X).comp ((projectSecond NB X1).comp (projectSecond NB X2))
  let s3 : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ℕ X3 NB := (projectFirst NB X1).comp (projectSecond NB X2)
  let s'3 : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ℕ X3 NB := projectFirst NB X2
  let mulC : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ℕ X3 NB → ℕ → Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) ℕ X3 NB :=
    fun u k => multiplication.comp (u.fanout (constant X3 NB k))
  let i₁ := add.comp (((projectFirst NB NB).comp x3).fanout (mulC n3 a₁))
  let line := add.comp ((mulC s3 c).fanout s'3)
  let i₂ := add.comp ((add.comp (((projectSecond NB NB).comp x3).fanout (mulC line a₂))).fanout (mulC n3 a₃))
  let term3 : Program (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) Term X3 TB := i₁.fanout (s3.fanout (s'3.fanout i₂))
  let row2 : Program (ℕ × (ℕ × (ℕ × ℕ))) (List Term) X2 TL := mapOver (constant X2 NL (List.range c)) term3
  let blk1 : Program (ℕ × (ℕ × ℕ)) (List Term) X1 TL :=
    (flattenFramedList TB).comp (mapOver (constant X1 NL (List.range c)) row2)
  (flattenFramedList TB).comp (mapOver (constant X NL (List.range m)) blk1)

/-- The affine terms program computes the terms. -/
theorem affTermsProgram_run (m a₁ a₂ a₃ x₁ x₂ : ℕ) :
    (affTermsProgram c m a₁ a₂ a₃).run (x₁, x₂) = affTerms c m a₁ a₂ a₃ x₁ x₂ := by
  simp [affTermsProgram, affTerms, List.flatMap]

/-- The header of the schemes of a join: `((s₁, N₁), ((B, b), σ₁))` with `B` the first line-inserted key of the
letter. -/
abbrev Head := (ℕ × ℕ) × ((ℕ × ℕ) × List ℕ)

local notation "EH" => prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding)
  (prodBitEncoding (prodBitEncoding natBitEncoding natBitEncoding) (listBitEncoding natBitEncoding))

/-- The header of the schemes of a join from the records of its children. -/
def headP : Program (CombE P.K × CombE P.K) Head EE EH :=
  let e₁ : Program (CombE P.K × CombE P.K) (CombE P.K) EE EB := projectFirst EB EB
  let e₂ : Program (CombE P.K × CombE P.K) (CombE P.K) EE EB := projectSecond EB EB
  let tr : Program (CombE P.K) (ℕ × ℕ × ℕ) EB N3 := projectFirst N3 (prodBitEncoding NL HB)
  let sg : Program (CombE P.K) (List ℕ) EB NL :=
    (projectFirst NL HB).comp (projectSecond N3 (prodBitEncoding NL HB))
  let s₀ : Program (CombE P.K) ℕ EB NB := (projectFirst NB (prodBitEncoding NB NB)).comp tr
  let nN : Program (CombE P.K) ℕ EB NB := (projectFirst NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp tr)
  let lt : Program (CombE P.K) ℕ EB NB := (projectSecond NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp tr)
  let cst : ℕ → Program (CombE P.K × CombE P.K) ℕ EE NB := fun k => constant EE NB k
  let nP := nPi d p
  let B := add.comp ((add.comp ((add.comp ((add.comp ((s₀.comp e₂).fanout (cst 1))).fanout (nN.comp e₂))).fanout
    (cst nP))).fanout (multiplication.comp (((lengthFramedList NB).comp (sg.comp e₂)).fanout (cst nP))))
  ((s₀.comp e₁).fanout (nN.comp e₁)).fanout ((B.fanout (lt.comp e₂)).fanout (sg.comp e₁))

/-- The head program computes the head of a join. -/
theorem headP_run (e₁ e₂ : CombE P.K) :
    (headP P d p).run (e₁, e₂) =
      ((e₁.1.1, e₁.1.2.1), ((lineBase d p e₂.1.1 e₂.1.2.1 e₂.2.1.length, e₂.1.2.2), e₁.2.1)) := by
  simp [headP, lineBase]

/-- **The schemes of the extra keys of a join** from its header. -/
def bodyP : Program Head (List (List Term)) EH (listBitEncoding TL) :=
  let H1 := prodBitEncoding NB EH
  let H2 := prodBitEncoding NB H1
  let H3 := prodBitEncoding NB H2
  let s₁ : Program Head ℕ EH NB := (projectFirst NB NB).comp (projectFirst (prodBitEncoding NB NB)
    (prodBitEncoding (prodBitEncoding NB NB) NL))
  let N₁ : Program Head ℕ EH NB := (projectSecond NB NB).comp (projectFirst (prodBitEncoding NB NB)
    (prodBitEncoding (prodBitEncoding NB NB) NL))
  let rest : Program Head ((ℕ × ℕ) × List ℕ) EH (prodBitEncoding (prodBitEncoding NB NB) NL) :=
    projectSecond (prodBitEncoding NB NB) (prodBitEncoding (prodBitEncoding NB NB) NL)
  let B : Program Head ℕ EH NB := (projectFirst NB NB).comp ((projectFirst (prodBitEncoding NB NB) NL).comp rest)
  let b : Program Head ℕ EH NB := (projectSecond NB NB).comp ((projectFirst (prodBitEncoding NB NB) NL).comp rest)
  let σ₁ : Program Head (List ℕ) EH NL := (projectSecond (prodBitEncoding NB NB) NL).comp rest
  let nP := nPi d p
  -- the identity
  let idS : Program Head (List Term) EH TL := (affTermsProgram c 1 0 1 0).comp (s₁.fanout B)
  -- the candidates, context (g, (e, h))
  let h2 : Program (ℕ × (ℕ × Head)) Head H2 EH := (projectSecond NB EH).comp (projectSecond NB H1)
  let e2 : Program (ℕ × (ℕ × Head)) ℕ H2 NB := (projectFirst NB EH).comp (projectSecond NB H1)
  let g2 : Program (ℕ × (ℕ × Head)) ℕ H2 NB := projectFirst NB H1
  let c2 : ℕ → Program (ℕ × (ℕ × Head)) ℕ H2 NB := fun k => constant H2 NB k
  let x₁C := add.comp ((add.comp ((add.comp ((add.comp ((add.comp ((s₁.comp h2).fanout (c2 1))).fanout
    (N₁.comp h2))).fanout (c2 nP))).fanout (multiplication.comp (e2.fanout (c2 nP))))).fanout
    (add.comp ((multiplication.comp ((multiplication.comp ((b.comp h2).fanout (c2 d))).fanout (c2 d))).fanout g2)))
  let x₂C := add.comp ((B.comp h2).fanout (c2 (c * c)))
  let candS : Program (ℕ × (ℕ × Head)) (List Term) H2 TL := (affTermsProgram c d d d 1).comp (x₁C.fanout x₂C)
  let candL : Program Head (List (List Term)) EH (listBitEncoding TL) :=
    (flattenFramedList TL).comp (mapOver ((rangeLen NB).comp σ₁)
      (mapOver (constant H1 NL (List.range d)) candS))
  -- the passage keys, context (k, (k'', (a, h)))
  let h3 : Program (ℕ × (ℕ × (ℕ × Head))) Head H3 EH :=
    (projectSecond NB EH).comp ((projectSecond NB H1).comp (projectSecond NB H2))
  let a3 : Program (ℕ × (ℕ × (ℕ × Head))) ℕ H3 NB :=
    (projectFirst NB EH).comp ((projectSecond NB H1).comp (projectSecond NB H2))
  let k''3 : Program (ℕ × (ℕ × (ℕ × Head))) ℕ H3 NB := (projectFirst NB H1).comp (projectSecond NB H2)
  let k3 : Program (ℕ × (ℕ × (ℕ × Head))) ℕ H3 NB := projectFirst NB H2
  let c3 : ℕ → Program (ℕ × (ℕ × (ℕ × Head))) ℕ H3 NB := fun k => constant H3 NB k
  let x₁P := add.comp ((add.comp ((add.comp ((s₁.comp h3).fanout (c3 1))).fanout (N₁.comp h3))).fanout
    (add.comp ((multiplication.comp ((multiplication.comp (a3.fanout (c3 d))).fanout (c3 d))).fanout k3)))
  let x₂P := add.comp ((add.comp ((add.comp ((B.comp h3).fanout (c3 (c * c)))).fanout (c3 (c * c * d)))).fanout
    (multiplication.comp ((add.comp ((multiplication.comp (a3.fanout (c3 d))).fanout k''3)).fanout (c3 d))))
  let piS : Program (ℕ × (ℕ × (ℕ × Head))) (List Term) H3 TL := (affTermsProgram c d d nP 1).comp (x₁P.fanout x₂P)
  let piL : Program Head (List (List Term)) EH (listBitEncoding TL) :=
    (flattenFramedList TL).comp (mapOver (constant EH NL (List.range p))
      ((flattenFramedList TL).comp (mapOver (constant H1 NL (List.range d))
        (mapOver (constant H2 NL (List.range d)) piS))))
  (consFramedList TL).comp (idS.fanout ((appendFramedList TL).comp (candL.fanout piL)))

/-- The body program computes the body of a join. -/
theorem bodyProgram_run (s₁ N₁ B b : ℕ) (σ₁ : List ℕ) :
    (bodyP c d p).run ((s₁, N₁), ((B, b), σ₁)) =
      [affTerms c 1 0 1 0 s₁ B] ++
        (((List.range σ₁.length).flatMap fun e => (List.range d).map fun g =>
          affTerms c d d d 1 (s₁ + 1 + N₁ + nPi d p + e * nPi d p + (b * d * d + g)) (B + c * c)) ++
        ((List.range p).flatMap fun a => (List.range d).flatMap fun k'' => (List.range d).map fun k =>
          affTerms c d d (nPi d p) 1 (s₁ + 1 + N₁ + (a * d * d + k)) (B + c * c + c * c * d + (a * d + k'') * d))) := by
  simp [bodyP, affTermsProgram_run, List.flatMap]

/-- **The schemes of the extra keys of a join** (`combSchemes`) from the records of its children, as a program. -/
def schP : Program (CombE P.K × CombE P.K) (List (List Term)) EE (listBitEncoding TL) :=
  (bodyP c d p).comp (headP P d p)

/-- The scheme program computes the schemes of a join. -/
theorem schP_run (e₁ e₂ : CombE P.K) :
    (schP P c d p).run (e₁, e₂) =
      combSchemes c d p e₁.1.1 e₁.1.2.1 e₁.2.1.length e₂.1.1 e₂.1.2.1 e₂.2.1.length e₂.1.2.2 := by
  first | rw [schP, Program.comp_run, headP_run, bodyProgram_run] | (rw [schP]; dsimp only; rw [Program.comp_run, headP_run, bodyProgram_run])
  rfl

/-- **The derived tables and the record of a node** from the records of its children, its number of static keys and
its tables at its extra keys: the candidates are flagged by the Gram matrix of their actions (with the identity at
the Gram key), and the derived tables are the products of the flagged members with the passage keys. -/
def combPost (e₁ e₂ : CombE P.K) (s₀ : ℕ) (T : Tab P.K) : Tab P.K × CombE P.K :=
  let N := e₁.2.1.length * d
  let σΓ := (OpJoin.opJoinProgram P conj c).run (T.take (1 + N), 0)
  ((OpProd.mulTabProgram P c).run ((T, 0), combPairs d p N σΓ.1), ((s₀, N, e₂.1.2.2), (σΓ.1, e₁.2.2 ++ [σΓ])))

local notation "EY" => prodBitEncoding (prodBitEncoding (prodBitEncoding (combEBits P) (combEBits P))
  natBitEncoding) K5

/-- The first stage of `postP`: the flags and coordinates of the candidates and the number of candidates, the input
retained. -/
def postStageProgram : Program (((CombE P.K × CombE P.K) × ℕ) × Tab P.K)
    (((List ℕ × List (List P.K)) × ℕ) × (((CombE P.K × CombE P.K) × ℕ) × Tab P.K)) EY
    (prodBitEncoding (prodBitEncoding (prodBitEncoding NL KLL) NB) EY) :=
  let x : Program (((CombE P.K × CombE P.K) × ℕ) × Tab P.K) ((CombE P.K × CombE P.K) × ℕ) EY
    (prodBitEncoding EE NB) := projectFirst (prodBitEncoding EE NB) K5
  let T : Program (((CombE P.K × CombE P.K) × ℕ) × Tab P.K) (Tab P.K) EY K5 := projectSecond (prodBitEncoding EE NB) K5
  let e₁ := (projectFirst EB EB).comp ((projectFirst EE NB).comp x)
  let σ₁ := (projectFirst NL HB).comp ((projectSecond N3 (prodBitEncoding NL HB)).comp e₁)
  let N := multiplication.comp (((lengthFramedList NB).comp σ₁).fanout (constant EY NB d))
  let T' := (takeFramedList K4).comp ((add.comp ((constant EY NB 1).fanout N)).fanout T)
  let oj := (OpJoin.opJoinProgram P conj c).comp (T'.fanout (constant EY NB 0))
  (oj.fanout N).fanout (Program.identity EY)

/-- **The derived tables and the record of a node** (`combPost`), as a program. -/
def postP : Program (((CombE P.K × CombE P.K) × ℕ) × Tab P.K) (Tab P.K × CombE P.K) EY (prodBitEncoding K5 EB) :=
  let EZ := prodBitEncoding (prodBitEncoding (prodBitEncoding NL KLL) NB) EY
  let Z := (((List ℕ × List (List P.K)) × ℕ) × (((CombE P.K × CombE P.K) × ℕ) × Tab P.K))
  let σΓ : Program Z (List ℕ × List (List P.K)) EZ (prodBitEncoding NL KLL) :=
    (projectFirst (prodBitEncoding NL KLL) NB).comp (projectFirst (prodBitEncoding (prodBitEncoding NL KLL) NB) EY)
  let σ : Program Z (List ℕ) EZ NL := (projectFirst NL KLL).comp σΓ
  let N : Program Z ℕ EZ NB :=
    (projectSecond (prodBitEncoding NL KLL) NB).comp (projectFirst (prodBitEncoding (prodBitEncoding NL KLL) NB) EY)
  let y : Program Z (((CombE P.K × CombE P.K) × ℕ) × Tab P.K) EZ EY :=
    projectSecond (prodBitEncoding (prodBitEncoding NL KLL) NB) EY
  let T : Program Z (Tab P.K) EZ K5 := (projectSecond (prodBitEncoding EE NB) K5).comp y
  let x : Program Z ((CombE P.K × CombE P.K) × ℕ) EZ (prodBitEncoding EE NB) :=
    (projectFirst (prodBitEncoding EE NB) K5).comp y
  let s₀ : Program Z ℕ EZ NB := (projectSecond EE NB).comp x
  let e₁ : Program Z (CombE P.K) EZ EB := (projectFirst EB EB).comp ((projectFirst EE NB).comp x)
  let e₂ : Program Z (CombE P.K) EZ EB := (projectSecond EB EB).comp ((projectFirst EE NB).comp x)
  let b : Program Z ℕ EZ NB := (projectSecond NB NB).comp ((projectSecond NB (prodBitEncoding NB NB)).comp
    ((projectFirst N3 (prodBitEncoding NL HB)).comp e₂))
  let hist₁ : Program Z (List (List ℕ × List (List P.K))) EZ HB :=
    (projectSecond NL HB).comp ((projectSecond N3 (prodBitEncoding NL HB)).comp e₁)
  -- the pairs, context (π, (e, z))
  let Z1 := prodBitEncoding NB EZ
  let Z2 := prodBitEncoding NB Z1
  let z2 : Program (ℕ × (ℕ × Z)) Z Z2 EZ := (projectSecond NB EZ).comp (projectSecond NB Z1)
  let e2 : Program (ℕ × (ℕ × Z)) ℕ Z2 NB := (projectFirst NB EZ).comp (projectSecond NB Z1)
  let π2 : Program (ℕ × (ℕ × Z)) ℕ Z2 NB := projectFirst NB Z1
  let pair2 : Program (ℕ × (ℕ × Z)) (ℕ × ℕ) Z2 (prodBitEncoding NB NB) :=
    ((getAt NB 0).comp (e2.fanout (σ.comp z2))).fanout
      (add.comp ((add.comp ((constant Z2 NB 1).fanout (N.comp z2))).fanout π2))
  let pairs : Program Z (List (ℕ × ℕ)) EZ (listBitEncoding (prodBitEncoding NB NB)) :=
    (flattenFramedList (prodBitEncoding NB NB)).comp (mapOver ((rangeLen NB).comp σ)
      (mapOver (constant Z1 NL (List.range (nPi d p))) pair2))
  let der : Program Z (Tab P.K) EZ K5 := (OpProd.mulTabProgram P c).comp ((T.fanout (constant EZ NB 0)).fanout pairs)
  let hist : Program Z (List (List ℕ × List (List P.K))) EZ HB :=
    (appendFramedList (prodBitEncoding NL KLL)).comp (hist₁.fanout ((singletonFramedList (prodBitEncoding NL KLL)).comp σΓ))
  let rec_ : Program Z (CombE P.K) EZ EB := (s₀.fanout (N.fanout b)).fanout (σ.fanout hist)
  (der.fanout rec_).comp (postStageProgram P conj c d)

/-- The post program computes the post tables of a join. -/
theorem postP_run (e₁ e₂ : CombE P.K) (s₀ : ℕ) (T : Tab P.K) :
    (postP P conj c d p).run (((e₁, e₂), s₀), T) = combPost P conj c d p e₁ e₂ s₀ T := by
  simp [postP, postStageProgram, combPost, combPairs, List.flatMap]

end CombExt

end SymPlGH.Evaluation.Odd.Record
