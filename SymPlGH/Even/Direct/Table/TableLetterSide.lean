module

public import SymPlGH.Even.Direct.Table.TableLetterData

/-!
# The letter side of the replay table read from the keys

Lemma 14.24. The
physical word, the currents, the dimension and the orthonormal coordinates of a numbered letter are
those of its key on the letter side `Ls` of the table; the codes have their words and coordinates on
the code side `Ts`.

* `sideFine`, `sideCurrent`, `sideDim`, `sideEmbed`: the data of a numbered letter.
* `codeWordOf`, `codeCurrentOf`, `codeEmbedOf`: the data of a code.
* `sideEmbed_agree`: the coordinates of an entrance letter read on the letter side.
* `keyed_codeCrossing`: the code passages of a numbered letter, in both orientations, are compressions of
  placed crossings (the clause `codes` of `ReplayTable.ActualFor`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH.CopyPartition SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped BigOperators Matrix

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {K' : Type} [Field K'] [StarRing K']
  (ι : P.field.K →+* K') {embed : P.field.K →+* ℂ} {φ : K' →+* ℂ} {Key Code : Type}
  (index : Key → ℕ) (k₀ : Key) (Ls : KeyLetters R K' φ Key) (Ts : TableCodes R K' φ Code)

/-- The physical word of a numbered letter. -/
def sideFine (x : ℕ) : List Bool := List.ofFn (Ls.word (keyAt index k₀ x))

/-- The currents of a numbered letter. -/
def sideCurrent (x : ℕ) : List R.PortCurrent := List.ofFn (Ls.currents (keyAt index k₀ x))

/-- The dimension of a numbered letter. -/
def sideDim (x : ℕ) : ℕ := Ls.dim (keyAt index k₀ x)

/-- The orthonormal coordinates of a numbered letter. -/
def sideEmbed (x : ℕ) : ℕ → List (Fin q ⊕ Fin q) → K' := listChart (Ls.eY (keyAt index k₀ x)) (Ls.E (keyAt index k₀ x))

/-- The physical word of a code. -/
def codeWordOf (c : Code) : List Bool := List.ofFn (Ts.word c)

/-- The currents of a code. -/
def codeCurrentOf (c : Code) : List R.PortCurrent := List.ofFn (Ts.currents c)

/-- The coordinates of a code. -/
def codeEmbedOf (c : Code) : ℕ → List (Fin q ⊕ Fin q) → K' := listChart (Ts.eZ c) (Ts.E c)

variable {index} (inj : Function.Injective index)

include inj in
/-- The side dimension at an indexed key is the dimension of the key. -/
theorem sideDim_index (k : Key) : sideDim index k₀ Ls (index k) = Ls.dim k := by
  simp only [sideDim, keyAt_index index k₀ inj k]

include inj in
/-- The side fine word at an indexed key is the key word. -/
theorem sideFine_index (k : Key) : sideFine index k₀ Ls (index k) = List.ofFn (Ls.word k) := by
  unfold sideFine
  rw [keyAt_index index k₀ inj k]

include inj in
/-- The side current at an indexed key is the key currents. -/
theorem sideCurrent_index (k : Key) : sideCurrent index k₀ Ls (index k) = List.ofFn (Ls.currents k) := by
  unfold sideCurrent
  rw [keyAt_index index k₀ inj k]

include inj in
/-- The side embedding at an indexed key is the list chart of the key. -/
theorem sideEmbed_index (k : Key) : sideEmbed index k₀ Ls (index k) = listChart (Ls.eY k) (Ls.E k) := by
  unfold sideEmbed
  rw [keyAt_index index k₀ inj k]

include inj in
/-- The oriented side fine word at an indexed key, in closed form. -/
theorem orFine_side (k : Key) (o : Bool) :
    orFine (sideFine index k₀ Ls) (index k, o) = orFine (fun _ => List.ofFn (Ls.word k)) (0, o) := by
  simp only [orFine, sideFine_index k₀ Ls inj k]

include inj in
/-- The oriented side current at an indexed key, in closed form. -/
theorem orCurrent_side (k : Key) (o : Bool) :
    orCurrent R (sideCurrent index k₀ Ls) (index k, o) = orCurrent R (fun _ => List.ofFn (Ls.currents k)) (0, o) := by
  simp only [orCurrent, sideCurrent_index k₀ Ls inj k]

include inj in
/-- The oriented side embedding at an indexed key, in closed form. -/
theorem orEmbed_side (k : Key) (o : Bool) :
    orEmbed (sideEmbed index k₀ Ls) (index k, o) = orEmbed (fun _ => listChart (Ls.eY k) (Ls.E k)) (0, o) := by
  funext a c
  simp only [orEmbed, sideEmbed_index k₀ Ls inj k]

omit [StarRing K'] in
/-- The list of the entries of a list at cast indices is the list. -/
theorem sideList_ofFn_get_cast {α : Type} (c : List α) {n : ℕ} (h : c.length = n) :
    List.ofFn (fun k : Fin n => c.get (Fin.cast h.symm k)) = c := by
  subst h
  simp

include inj in
/-- **The coordinates of an entrance letter on the letter side** (Theorem 14.1): if the letter of the key `k`
has the dimension, the physical word and the coordinates of `Ls` at `k`, the coordinates of the numbered
letter agree with those of the entrance letter on every assignment of its word below its dimension. -/
theorem sideEmbed_agree (L : EntranceLetter R ι) (k : Key) (hdim : L.dim = Ls.dim k)
    (hfine : L.fine = List.ofFn (Ls.word k)) (hembed : ∀ a y, L.embed (Ls.eY k a) (List.ofFn y) = Ls.E k a y)
    (a : ℕ) (c : List (Fin q ⊕ Fin q)) (ha : a < L.dim) (hc : c.length = L.fine.length) :
    sideEmbed index k₀ Ls (index k) a c = L.embed a c := by
  rw [sideEmbed_index k₀ Ls inj k]
  have hn : c.length = Ls.n k := by rw [hc, hfine, List.length_ofFn]
  have ha' : a < Ls.dim k := hdim ▸ ha
  unfold listChart
  split_ifs with h
  · rw [← hembed, Equiv.apply_symm_apply, sideList_ofFn_get_cast c hn]
  · exact absurd ⟨ha', hn⟩ h

variable (reads : ∀ k c, CodeLetterRead R embed (Ls.word k) (Ls.currents k) (Ls.chart k) (Ts.word c)
    (Ts.currents c) (Ts.chart c))

include inj in
/-- **The code passages of a numbered letter are placed crossings** (Lemma 14.24): in both
orientations the blocks of the code `c` through the numbered letter of `k` are a nonzero multiple of the
compression, by the coordinates of the letter and of the code, of a placed crossing of the code word over
the letter word. -/
theorem keyed_codeCrossing (starMap : ∀ z, φ (star z) = star (φ z)) (hι : ∀ z, φ (ι z) = embed z)
    (c : Code) (k : Key) (o : Bool) :
    ∃ κ : K', κ ≠ 0 ∧
      ∃ G : MarkedRectangularOperator R
        (Fin.append (codeWordOf Ts c).get (orFine (sideFine index k₀ Ls) (index k, o)).get)
        (Fin.append (orFine (sideFine index k₀ Ls) (index k, o)).get (codeWordOf Ts c).get)
        (Fin.append (currentAt R (codeCurrentOf Ts c)) (currentAt R (orCurrent R (sideCurrent index k₀ Ls) (index k, o))))
        (Fin.append (currentAt R (orCurrent R (sideCurrent index k₀ Ls) (index k, o))) (currentAt R (codeCurrentOf Ts c))),
      ∀ j i a b, j < Ts.size c → i < Ts.size c → a < sideDim index k₀ Ls (index k) →
        b < sideDim index k₀ Ls (index k) →
        keyedCodePass (ι := ι) index Ls Ts reads c (index k, o) j i a b = κ *
          ∑ y : Fin (orFine (sideFine index k₀ Ls) (index k, o)).length → Fin q ⊕ Fin q,
            ∑ y' : Fin (codeWordOf Ts c).length → Fin q ⊕ Fin q,
            ∑ z' : Fin (codeWordOf Ts c).length → Fin q ⊕ Fin q,
            ∑ z : Fin (orFine (sideFine index k₀ Ls) (index k, o)).length → Fin q ⊕ Fin q,
              star (orEmbed (sideEmbed index k₀ Ls) (index k, o) a (List.ofFn y)) *
                star (codeEmbedOf Ts c j (List.ofFn y')) *
                ι (G.table (Fin.append y y') (Fin.append z' z)) * codeEmbedOf Ts c i (List.ofFn z') *
                  orEmbed (sideEmbed index k₀ Ls) (index k, o) b (List.ofFn z) := by
  rw [orFine_side k₀ Ls inj k o, orCurrent_side k₀ Ls inj k o, orEmbed_side k₀ Ls inj k o,
    sideDim_index k₀ Ls inj k]
  simp only [keyedCodePass, codeBlocks_index index inj _ k, codeWordOf, codeCurrentOf, codeEmbedOf]
  exact crossing_codeBlockOf ι Ls Ts starMap hι reads c k o

end SymPlGH.Record.Direct
