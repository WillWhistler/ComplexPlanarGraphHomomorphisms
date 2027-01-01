module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.QCutPortsQ
public import SymPlGH.Evaluation.Ordinary.Record.Strands.QEpsParts
public import SymPlGH.Evaluation.Ordinary.Record.Strands.Notation

/-!
# The sectors of the `A` legs of the matrix parts

See Lemma 17.27.

The `A` legs of an atom are the occurrences of the letter `A` in its output followed by its input; the `k`-th one sits
at the position `occPos` (`occPos_spec`). The sector vector of a pair of tuples of matrix parts is the vector of the
sectors of its `A` legs (`epsOfA`), read off the sectors of the letters, so it is kept by the units keeping those
sectors. When the sets of matrix parts holding the nonzero entries of a matrix fix the sector at every `A` position
(`hQ`), all its nonzero entries have one sector vector (`epsOfA_of_wordIn`), so the part of the matrix at a sector
vector is the matrix or zero (`epsPart_epsOfA`). At the cut a sector of `A` read off the labels and the tag of the
coordinates is fixed on the sets of the ports (`CutGaugeQ.port_secA`), the hypothesis `hQ` at the guarded roles.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary Ribbon Strand

section Occ

variable {α : Type} [DecidableEq α] (a : α)

/-- **The position of the `k`-th occurrence of a letter in a word.** -/
def occPos : ∀ w : List α, Fin (w.count a) → Fin w.length
  | [], k => absurd k.isLt (by simp)
  | b :: w, k =>
    if h : b = a then
      if hk : k.val = 0 then ⟨0, by simp⟩
      else (occPos w ⟨k.val - 1, by have := k.isLt; simp [h] at this; omega⟩).succ
    else (occPos w ⟨k.val, by have := k.isLt; simpa [List.count_cons, h] using this⟩).succ

/-- **The `k`-th occurrence of a letter is the letter.** -/
theorem occPos_spec : ∀ (w : List α) (k : Fin (w.count a)), w[(occPos a w k : ℕ)] = a
  | [], k => absurd k.isLt (by simp)
  | b :: w, k => by
    unfold occPos
    split_ifs with h hk
    · exact h
    · exact occPos_spec w _
    · exact occPos_spec w _

end Occ

section Keys

variable {n : ℕ} {dim₀ : Fin n → ℕ} (sec : ∀ x, Fin (dim₀ x) → Fin 2)

/-- The key list of an index has one entry per letter. -/
theorem length_keysW : ∀ (w : List (Fin n)) (j : WordIdx dim₀ w), (keysW sec w j).length = w.length
  | [], _ => rfl
  | _ :: w, j => by simp [keysW, length_keysW w j.2]

/-- **The sectors at the positions of a tuple in sets fixing the sectors of a letter.** -/
theorem getD_keysW_of_wordIn (xa : Fin n) :
    ∀ (w : List (Fin n)) (Q : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (s : ℕ → Fin 2)
      (_ : ∀ p x m, Q p x m → x = xa → sec x m = s p) (j : WordIdx dim₀ w), WordIn₀ Q w j →
      ∀ p (hp : p < w.length), w[p] = xa → (keysW sec w j).getD p 0 = s p
  | [], _, _, _, _, _, p, hp, _ => absurd hp (by simp)
  | x :: w, Q, s, hQ, (t, j), ⟨h0, hj⟩, 0, _, hx => by
    simpa [keysW] using hQ 0 x t h0 hx
  | x :: w, Q, s, hQ, (t, j), ⟨h0, hj⟩, p + 1, hp, hx => by
    simpa [keysW] using getD_keysW_of_wordIn xa w (fun m => Q (m + 1)) (fun m => s (m + 1))
      (fun p x m h => hQ (p + 1) x m h) j hj p (by simpa using hp) (by simpa using hx)

variable (xa : Fin n) {u v : List (Fin n)}

/-- **The sector vector of the `A` legs of a pair of tuples**: the sectors of the occurrences of the letter `xa` in
the output followed by the input. -/
def epsOfA : WordIdx dim₀ v → WordIdx dim₀ u → (Fin ((v ++ u).count xa) → Fin 2) :=
  epsOfKeys sec (fun l l' k => (l ++ l').getD (occPos xa (v ++ u) k) 0)

/-- **Tuples in sets fixing the sectors of the `A` letter at every position have one sector vector.** -/
theorem epsOfA_of_wordIn (Qo Qi : ℕ → ∀ x : Fin n, Fin (dim₀ x) → Prop) (so si : ℕ → Fin 2)
    (hQo : ∀ p x m, Qo p x m → x = xa → sec x m = so p) (hQi : ∀ p x m, Qi p x m → x = xa → sec x m = si p)
    (j : WordIdx dim₀ v) (i : WordIdx dim₀ u) (hj : WordIn₀ Qo v j) (hi : WordIn₀ Qi u i) :
    epsOfA sec xa j i = fun k =>
      if (occPos xa (v ++ u) k : ℕ) < v.length then so (occPos xa (v ++ u) k) else si (occPos xa (v ++ u) k - v.length)
    := by
  funext k
  have hk := occPos_spec xa (v ++ u) k
  show (keysW sec v j ++ keysW sec u i).getD (occPos xa (v ++ u) k) 0 = _
  split_ifs with hlt
  · rw [List.getD_append _ _ _ _ (by rw [length_keysW]; exact hlt)]
    rw [List.getElem_append_left hlt] at hk
    exact getD_keysW_of_wordIn sec xa v Qo so hQo j hj _ hlt hk
  · have hle : v.length ≤ (occPos xa (v ++ u) k : ℕ) := Nat.le_of_not_lt hlt
    rw [List.getD_append_right _ _ _ _ (by rw [length_keysW]; exact hle), length_keysW]
    rw [List.getElem_append_right hle] at hk
    have hlt' : (occPos xa (v ++ u) k : ℕ) - v.length < u.length := by
      have := (occPos xa (v ++ u) k).isLt
      simp only [List.length_append] at this
      omega
    exact getD_keysW_of_wordIn sec xa u Qi si hQi i hi _ hlt' hk

end Keys

end SymPlGH.Evaluation.Ordinary.TypedRecord.LabelProp

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {N : ℕ} [NeZero N] {W : Type} {Lp : PlanarCounting.Statement.ExactFieldPresentation}
  {T : TypedRecordTables Lp} {ρ : CompiledRoles T N W}
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀]
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} {P : PlainPalette R line neutral evenSort reader} {σ' : Fin T.letters → ι}
  {LB : LetterBends ρ F σ'} {Blk : Type} [Fintype Blk] [DecidableEq Blk] {B : ℕ} [NeZero B]
  {ML MR : ∀ y : Option ι, Blk → Fin B → Fin B → ∀ l m : J₀, Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {G' : Type} [Fintype G'] [DecidableEq G']
  {TA : G' → ∀ l m : J₀, Matrix (R.Idx (.letter (someL σ' (ρ.letter .even))) l m)
    (R.Idx (.letter (someL σ' (ρ.letter .even))) l m) ℂ}
  {ιg : G' → G'} {blkOf : G' → Blk × Blk} {K : ℕ}
  {PX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ}

open scoped Notation.LA_strands

variable {V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ}
  {famA : ∀ l m : J₀, R.Idx (.letter LA) l m → G'} {multA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin 2}
  {rowA colA : ∀ l m : J₀, R.Idx (.letter LA) l m → Fin B}
  {blkX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Blk × Blk}
  {rowX colX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin B}
  {multX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Fin K}
  {liveX : ∀ (b : Bool) (l m : J₀), R.Idx (.letter (letterX ρ σ' b)) l m → Bool}
  {πX : ∀ l m : J₀, R.Idx (.letter (letterX ρ σ' true)) l m ≃ R.Idx (.letter (letterX ρ σ' false)) m l}
  {lA GrA : ∀ l m : J₀, Matrix (R.Idx (.letter LA) l m) (R.Idx (.letter LA) l m) ℂ}
  {lX rX GrX : ∀ (b : Bool) (l m : J₀), Matrix (R.Idx (.letter (letterX ρ σ' b)) l m)
    (R.Idx (.letter (letterX ρ σ' b)) l m) ℂ} {Mq : QMultCoords K}

open scoped Notation.FamQ Notation.RowQ Notation.ColQ Notation.BlkQ Notation.MultQ Notation.LiveQ

namespace CutGaugeQ

variable (hQ : CutGaugeQ ρ P σ' LB ML MR TA ιg blkOf PX V famA multA rowA colA blkX rowX colX multX liveX πX lA GrA
    lX rX GrX Mq)

variable (ρ σ') (g₀ : G') (m₀ : Fin K) (rest : Fin K → Fin K) [Nonempty Blk]

open scoped Notation.GG_2_strands Notation.PG Notation.QTup Notation.TupQ Notation.CRow Notation.CCol Notation.CoreOf
  Notation.RowOf Notation.ColOf

variable (hσ : Function.Injective σ')

variable (hlA2 : ∀ l m, lA l m * lA l m = 1) (hlX2 : ∀ b l m, lX b l m * lX b l m = PX b l m)
  {Gq : Type} [_root_.Group Gq] [DecidableEq Gq] (gr : ∀ x (l l' : J₀), R.Idx (.letter (someL σ' x)) l l' → Gq)
  (hrest : ∀ k k', rest k = rest k' → Mq.bit k = Mq.bit k' → k = k') (hrest_tog : ∀ k, rest (Mq.tog k) = rest k)
  (hline : ∀ (ℓ : LineLetter N) (l l' : J₀),
    Subsingleton (R.Idx (.letter (someL σ' (ρ.letter (CompiledLetter.ofLine ℓ)))) l l'))
  (hgrA : ∀ l m (c c' : R.Idx (.letter LA) l m), famA l m c = famA l m c' →
    gr (ρ.letter .even) l m c = gr (ρ.letter .even) l m c')
  (hgrX : ∀ b l m (c c' : R.Idx (.letter (letterX ρ σ' b)) l m),
    gr (ρ.letter (.odd b)) l m c = gr (ρ.letter (.odd b)) l m c')
  (hdet : ∀ x (l l₁ l₂ : J₀) (i : R.Idx (.letter (someL σ' x)) l l₁) (j : R.Idx (.letter (someL σ' x)) l l₂),
    gr x l l₁ i = gr x l l₂ j → l₁ = l₂)

open scoped Notation.QT_strands SymPlGH.Evaluation.Ordinary.TypedRecord.Ribbon.Notation.QC Notation.K₀ Notation.LK Notation.TupF

open Classical

variable {d : ℕ} (Pt : ∀ x : Fin T.letters, Fin d → Matrix (Fin (pdim PG (someL σ') x)) (Fin (pdim PG (someL σ') x)) ℂ)

end CutGaugeQ

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
