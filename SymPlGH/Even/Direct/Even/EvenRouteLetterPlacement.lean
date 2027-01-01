module

public import SymPlGH.Even.Direct.Even.EvenRouteFrameCable
public import SymPlGH.Problem.Marked.MarkedCofacialCoefficientCut
public import SymPlGH.Problem.CurrentDoubledProbe
public import SymPlGH.Problem.NativeFine.NativeFineMatrixHost

/-!
# Placed letters on port words and their genuine mates

Theorem 14.1 (a letter is a supported carrier on a physical
word, the genuine dual is read on the reversed word with the negated currents and the conjugate
coordinates), Lemma 14.35 (Section 14: every generator is realised at a boundary fixing shores and charges by
retaining the range projections).

A letter placed on ports of the palette (`PortPlacement`) has a shore and a current at each port and an
isometric chart of its coordinates on colour tuples, vanishing off the typed tuples, whose identity is a
bank member. Its genuine mate (`PortPlacement.mate`) is placed on the reversed ports with the negated
currents and the conjugate reversed chart (`reverseDualProbeChart`); its identity is the transpose of
that of the letter (`currentCodeMapBank_dualTranspose`). The ports are read as a typed word
(`paletteWord`, of length `n` up to `len_paletteWord`) with the chart read on it (`PortPlacement.wordChart`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

/-- **The typed word of a sequence of ports**, port `0` first. -/
def paletteWord : ∀ {n : ℕ}, (Fin n → Letter R) → Word (Letter R)
  | 0, _ => .empty
  | _ + 1, v => .tensor (.letter (v 0)) (paletteWord (fun i => v i.succ))

/-- A palette word has the length of its letter family. -/
theorem len_paletteWord : ∀ {n : ℕ} (v : Fin n → Letter R), len (paletteWord v) = n
  | 0, _ => rfl
  | n + 1, v => by
    change 1 + len (paletteWord (fun i => v i.succ)) = n + 1
    rw [len_paletteWord]
    omega

/-- The flat form of a palette word is its letter family. -/
theorem flat_paletteWord : ∀ {n : ℕ} (v : Fin n → Letter R),
    flat (paletteWord v) = v ∘ Fin.cast (len_paletteWord v)
  | 0, _ => funext fun j => j.elim0
  | n + 1, v => by
    funext j
    change Fin.append (flat (Word.letter (v 0) : Word (Letter R))) (flat (paletteWord (fun i => v i.succ))) j = _
    rw [flat_paletteWord]
    refine Fin.addCases (m := len (Word.letter (v 0) : Word (Letter R)))
      (n := len (paletteWord fun i => v i.succ)) (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]
      have hk : (k : ℕ) < 1 := k.isLt
      change v 0 = v (Fin.cast _ (Fin.castAdd _ k))
      congr 1
      ext
      change (0 : ℕ) = (k : ℕ)
      omega
    · rw [Fin.append_right]
      simp only [Function.comp_apply]
      congr 1
      ext
      change (k : ℕ) + 1 = 1 + k
      omega

/-- The shores of a palette word are the shores of its letters. -/
theorem shores_paletteWord {n : ℕ} (v : Fin n → Letter R) :
    shores (paletteWord v) = (fun j => (v j).1) ∘ Fin.cast (len_paletteWord v) := by
  funext j
  change (flat (paletteWord v) j).1 = _
  rw [flat_paletteWord]
  rfl

/-- The currents of a palette word are the currents of its letters. -/
theorem currents_paletteWord {n : ℕ} (v : Fin n → Letter R) :
    currents (paletteWord v) = (fun j => (v j).2) ∘ Fin.cast (len_paletteWord v) := by
  funext j
  change (flat (paletteWord v) j).2 = _
  rw [flat_paletteWord]
  rfl

/-- **A letter placed on ports of the palette** (Theorem 14.1): a shore and a current at each port, and
an isometric chart of the coordinates on colour tuples, vanishing off the typed tuples, whose identity
is a bank member. -/
structure PortPlacement (R : ResiduePalette P) (I : Type) [Fintype I] [DecidableEq I] where
  n : ℕ
  shore : Fin n → Bool
  current : Fin n → R.PortCurrent
  chart : Matrix (Fin n → Fin q ⊕ Fin q) I ℂ
  typed : ∀ z, ¬ (∀ j, shoreSide (z j) = shore j) → ∀ x, chart z x = 0
  iso : chartᴴ * chart = 1
  wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank shore shore current current chart chart

namespace PortPlacement

variable {I : Type} [Fintype I] [DecidableEq I] (L : PortPlacement R I)

/-- The ports of the placed letter. -/
def ports : Fin L.n → Letter R := fun j => (L.shore j, L.current j)

/-- The typed word of the placed letter. -/
def word : Word (Letter R) := paletteWord L.ports

/-- The word of a placed letter has its number of ports. -/
theorem len_word : len L.word = L.n := len_paletteWord L.ports

/-- The shores of the word of a placed letter are its shore. -/
theorem shores_word : shores L.word = L.shore ∘ Fin.cast L.len_word := shores_paletteWord L.ports

/-- The currents of the word of a placed letter are its currents. -/
theorem currents_word : currents L.word = L.current ∘ Fin.cast L.len_word := currents_paletteWord L.ports

/-- The chart of the placed letter on its typed word. -/
def wordChart : Matrix (Fin (len L.word) → Fin q ⊕ Fin q) I ℂ :=
  L.chart.submatrix (fun z => z ∘ Fin.cast L.len_word.symm) id

/-- The word chart vanishes off the typed colourings. -/
theorem wordChart_typed : ∀ z, ¬ (∀ j, shoreSide (z j) = shores L.word j) → ∀ x, L.wordChart z x = 0 := by
  intro z hz x
  apply L.typed
  intro h
  apply hz
  intro j
  rw [L.shores_word]
  have := h (Fin.cast L.len_word j)
  simpa [Function.comp_apply] using this

/-- Reading the ports as a typed word keeps bank members (both directions at once: the ports and the
word have the same shores and currents up to the identification of positions). -/
theorem mem_word_iff {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) {T : Matrix J I ℂ} :
    T ∈ R.currentCodeMapBank L.shore M.shore L.current M.current L.chart M.chart →
    T ∈ R.currentCodeMapBank (shores L.word) (shores M.word) (currents L.word) (currents M.word)
      L.wordChart M.wordChart := by
  intro h
  have := R.currentCodeMapBank_recastCuts h L.len_word M.len_word L.shores_word.symm M.shores_word.symm
    L.currents_word.symm M.currents_word.symm (Equiv.refl _) (Equiv.refl _) rfl rfl
  simpa [wordChart] using this

/-- The chart on the word is the chart relabelled by a bijection of colour tuples. -/
theorem wordChart_eq : L.wordChart =
    L.chart.submatrix ((finCongr L.len_word).arrowCongr (Equiv.refl (Fin q ⊕ Fin q))) (Equiv.refl _) := by
  ext z x
  rfl

/-- The word chart is an isometry. -/
theorem wordChart_iso : L.wordChartᴴ * L.wordChart = 1 := by
  rw [wordChart_eq, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, L.iso,
    Matrix.submatrix_one_equiv]

/-- The identity is a bank member of the word chart on the word of the letter. -/
theorem wordChart_wire : (1 : Matrix I I ℂ) ∈ R.currentCodeMapBank (shores L.word) (shores L.word)
    (currents L.word) (currents L.word) L.wordChart L.wordChart :=
  L.mem_word_iff L L.wire

/-- **The genuine mate of a placed letter** (Theorem 14.1): the reversed ports with the negated currents
and the conjugate reversed chart. -/
def mate : PortPlacement R I where
  n := L.n
  shore := L.shore ∘ Fin.rev
  current := fun j => -L.current j.rev
  chart := reverseDualProbeChart L.chart
  typed z hz x := by
    change star (L.chart (z ∘ Fin.rev) x) = 0
    rw [L.typed (z ∘ Fin.rev) (fun h => hz fun j => by simpa using h j.rev), star_zero]
  iso := reverseDualProbeChart_isometry L.chart L.iso
  wire := by
    have h := R.currentCodeMapBank_dualTranspose L.wire
    rwa [Matrix.transpose_one] at h

/-- Taking the mate twice keeps the chart. -/
theorem mate_mate_chart : L.mate.mate.chart = L.chart := by
  ext z x
  change star (star (L.chart ((z ∘ Fin.rev) ∘ Fin.rev) x)) = _
  rw [star_star]
  have back : ∀ w : Fin L.n → Fin q ⊕ Fin q, (w ∘ Fin.rev) ∘ Fin.rev = w :=
    fun w => funext fun j => congrArg w (Fin.rev_rev j)
  exact congrArg (fun w => L.chart w x) (back z)

end PortPlacement

end SymPlGH.Record.Direct
