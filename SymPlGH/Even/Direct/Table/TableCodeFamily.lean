module

public import SymPlGH.Even.Direct.Table.TableCodeCrossing
public import SymPlGH.Even.Direct.Table.TableCodes

/-!
# The code blocks of a family of letters

Lemma 14.24. For a finite
family of letters (keys) and a finite family of self-dual codes, each code passing each letter with
a placed crossing (`CodeLetterRead`, on the chart of the packet of the letter), and orthonormal
coordinates of the letters (another chart of the same range) and of the codes over `K'`, the code
blocks of every key are magic, and in both orientations they are compressions of placed crossings.

* `codeBlockOf`: the numbered blocks of the code `c` through the key `k`, read in the coordinates of
  the letter after the change of chart.
* `magic_codeBlockOf`, `crossing_codeBlockOf`: their magic laws and their placed crossings, in the
  shape of the fields `codeMagic` of `ReplayTable` and `codes` of `ReplayTable.ActualFor`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {embed : P.field.K →+* ℂ}
  {K' : Type} [Field K'] [StarRing K'] (ι : P.field.K →+* K') {φ : K' →+* ℂ}
  {Key Code : Type}

/-- **The letter side of the table** (Theorem 14.1): for every key, the physical word and currents of its
packet, the chart of the packet, and the orthonormal coordinates of the letter in `K'`, a chart of
the same range read by `φ`. -/
structure KeyLetters (R : ResiduePalette P) (K' : Type) [Field K'] [StarRing K'] (φ : K' →+* ℂ) (Key : Type) where
  n : Key → ℕ
  word : ∀ k, Fin (n k) → Bool
  currents : ∀ k, Fin (n k) → R.PortCurrent
  X : Key → Type
  [fintypeX : ∀ k, Fintype (X k)]
  [decX : ∀ k, DecidableEq (X k)]
  chart : ∀ k, Matrix (Fin (n k) → Fin q ⊕ Fin q) (X k) ℂ
  chartIso : ∀ k, (chart k)ᴴ * chart k = 1
  dim : Key → ℕ
  Y : Key → Type
  [fintypeY : ∀ k, Fintype (Y k)]
  [decY : ∀ k, DecidableEq (Y k)]
  eY : ∀ k, Y k ≃ Fin (dim k)
  coordinates : ∀ k, Matrix (Fin (n k) → Fin q ⊕ Fin q) (Y k) ℂ
  coordinatesIso : ∀ k, (coordinates k)ᴴ * coordinates k = 1
  range : ∀ k, coordinates k * (coordinates k)ᴴ = chart k * (chart k)ᴴ
  E : ∀ k, Y k → (Fin (n k) → Fin q ⊕ Fin q) → K'
  read : ∀ k a y, φ (E k a y) = coordinates k y a

attribute [instance] KeyLetters.fintypeX KeyLetters.decX KeyLetters.fintypeY KeyLetters.decY

/-- **The code side of the table** (Lemma 14.24): for every code, its physical word and currents, its
isometric self-dual chart with its colours numbered, and its coordinates in `K'`. -/
structure TableCodes (R : ResiduePalette P) (K' : Type) [Field K'] [StarRing K'] (φ : K' →+* ℂ) (Code : Type) where
  b : Code → ℕ
  word : ∀ c, Fin (b c) → Bool
  currents : ∀ c, Fin (b c) → R.PortCurrent
  Z : Code → Type
  [fintypeZ : ∀ c, Fintype (Z c)]
  [decZ : ∀ c, DecidableEq (Z c)]
  size : Code → ℕ
  eZ : ∀ c, Z c ≃ Fin (size c)
  chart : ∀ c, Matrix (Fin (b c) → Fin q ⊕ Fin q) (Z c) ℂ
  chartIso : ∀ c, (chart c)ᴴ * chart c = 1
  wordRev : ∀ c, word c ∘ Fin.rev = word c
  currentRev : ∀ c, (fun i => -currents c i.rev) = currents c
  selfDual : ∀ c, reverseDualProbeChart (chart c) = chart c
  E : ∀ c, Z c → (Fin (b c) → Fin q ⊕ Fin q) → K'
  read : ∀ c z y, φ (E c z y) = chart c y z

attribute [instance] TableCodes.fintypeZ TableCodes.decZ

variable (L : KeyLetters R K' φ Key) (T : TableCodes R K' φ Code)

/-- **The code blocks of a key** (Lemma 14.24): the numbered entries of the code passage of `c` through
the letter of `k`, read in the coordinates of the letter. -/
def codeBlockOf (reads : ∀ k c, CodeLetterRead R embed (L.word k) (L.currents k) (L.chart k) (T.word c)
    (T.currents c) (T.chart c)) (c : Code) (k : Key) : ℕ → ℕ → ℕ → ℕ → K' :=
  numberedCodeEntry ι (L.eY k) (T.eZ c)
    ((reads k c).rechart (L.chartIso k) (L.coordinates k) (L.coordinatesIso k) (L.range k)) (L.E k) (T.E c)

/-- **The code blocks are magic** (Lemma 14.24). -/
theorem magic_codeBlockOf (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (reads : ∀ k c, CodeLetterRead R embed (L.word k) (L.currents k) (L.chart k) (T.word c)
      (T.currents c) (T.chart c)) (c : Code) (k : Key) :
    MagicBlocks (fun _ => L.dim k) [0] (T.size c) (fun _ => codeBlockOf ι L T reads c k) :=
  magic_numberedCodeEntry ι starMap hι (L.eY k) (T.eZ c) _ (L.coordinatesIso k) (T.chartIso c) (L.E k) (L.read k)
    (T.E c) (T.read c)

/-- **The code blocks are compressed placed crossings in both orientations** (Lemma 14.24). -/
theorem crossing_codeBlockOf (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (reads : ∀ k c, CodeLetterRead R embed (L.word k) (L.currents k) (L.chart k) (T.word c)
      (T.currents c) (T.chart c)) (c : Code) (k : Key) (o : Bool) :
    ∃ κ : K', κ ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R
        (Fin.append (List.ofFn (T.word c)).get (orFine (fun _ => List.ofFn (L.word k)) (0, o)).get)
        (Fin.append (orFine (fun _ => List.ofFn (L.word k)) (0, o)).get (List.ofFn (T.word c)).get)
        (Fin.append (currentAt R (List.ofFn (T.currents c)))
          (currentAt R (orCurrent R (fun _ => List.ofFn (L.currents k)) (0, o))))
        (Fin.append (currentAt R (orCurrent R (fun _ => List.ofFn (L.currents k)) (0, o)))
          (currentAt R (List.ofFn (T.currents c)))),
      ∀ j i a a', j < T.size c → i < T.size c → a < L.dim k → a' < L.dim k →
        orientedPass (codeBlockOf ι L T reads c k) o j i a a' = κ *
          ∑ y : Fin (orFine (fun _ => List.ofFn (L.word k)) (0, o)).length → Fin q ⊕ Fin q,
            ∑ y' : Fin (List.ofFn (T.word c)).length → Fin q ⊕ Fin q,
            ∑ z' : Fin (List.ofFn (T.word c)).length → Fin q ⊕ Fin q,
            ∑ z : Fin (orFine (fun _ => List.ofFn (L.word k)) (0, o)).length → Fin q ⊕ Fin q,
              star (orEmbed (fun _ => listChart (L.eY k) (L.E k)) (0, o) a (List.ofFn y)) *
                star (listChart (T.eZ c) (T.E c) j (List.ofFn y')) *
                ι (G.table (Fin.append y y') (Fin.append z' z)) * listChart (T.eZ c) (T.E c) i (List.ofFn z') *
                  orEmbed (fun _ => listChart (L.eY k) (L.E k)) (0, o) a' (List.ofFn z) :=
  codeCrossing_oriented ι starMap hι (L.eY k) (T.eZ c) _ (T.wordRev c) (T.currentRev c) (T.selfDual c)
    (L.coordinatesIso k) (T.chartIso c) (L.E k) (L.read k) (T.E c) (T.read c) o

end SymPlGH.Record.Direct
