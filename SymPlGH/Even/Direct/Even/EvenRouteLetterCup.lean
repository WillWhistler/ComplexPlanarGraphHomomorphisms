module

public import SymPlGH.Even.Direct.Even.EvenRouteLetterPlacement
public import SymPlGH.Even.Direct.BentCupChart

/-!
# The genuine cup and cap of a placed letter as bank members

Theorem 14.1 (the genuine cups and caps of a letter and its
mate), Lemma 14.35 (Section 13).

The genuine cup of a placed letter, the identity pairing of the letter with its mate, is the bend of
the placed identity of the letter: `currentCodeMapBank_bendIdentity` places the coordinate cup at the
chart `bentCupInclusion J`, which is the ordered product of `J` with the conjugate reversed chart
`reverseDualProbeChart J` of the mate. The genuine cap of the mate followed by the letter is the
transpose of that cup (`currentCodeMapBank_dualTranspose`), read at the same charts.

* `PortPlacement.mem_cup`: the cup at the empty word and the word `L ⊗ (mate L ⊗ ∅)`.
* `PortPlacement.mem_cap`: the cap at the word `mate L ⊗ (L ⊗ ∅)` and the empty word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Typed
open SymPlGH.TwoSorted SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Decision.Spaces Word
open scoped Matrix Kronecker

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P}

namespace PortPlacement

variable {I : Type} [Fintype I] [DecidableEq I] (L : PortPlacement R I)

/-- The word of a pair of placed letters, closed by the empty word. -/
abbrev pairWord {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) : Word (Letter R) :=
  .tensor L.word (.tensor M.word .empty)

/-- The length of a pair word is the sum of the lengths of the two letters. -/
theorem len_pairWord {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) : len (L.pairWord M) = L.n + M.n := by
  change len L.word + (len M.word + 0) = _
  rw [L.len_word, M.len_word]
  rfl

/-- Two relabelled sequences followed by an empty one, concatenated, are the concatenation relabelled. -/
theorem append_comp_cast {T : Type*} {a b a' b' : ℕ} (ha : a' = a) (hb : b' = b) (u : Fin a → T)
    (v : Fin b → T) (w : Fin 0 → T) (h : a' + (b' + 0) = a + b) :
    Fin.append (u ∘ Fin.cast ha) (Fin.append (v ∘ Fin.cast hb) w) = Fin.append u v ∘ Fin.cast h := by
  subst ha hb
  have hw : w = Fin.elim0 := Subsingleton.elim _ _
  subst hw
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Fin.append_left]
    exact (Fin.append_left u v k).symm
  · rw [Fin.append_right, Fin.append_elim0]
    exact (Fin.append_right u v k).symm

/-- A coordinate of a concatenation of pairs is the concatenation of the coordinates. -/
theorem append_map {T S : Type*} {a b : ℕ} (u : Fin a → T) (v : Fin b → T) (g : T → S) (j : Fin (a + b)) :
    g (Fin.append u v j) = Fin.append (g ∘ u) (g ∘ v) j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · rw [Fin.append_left, Fin.append_left]; rfl
  · rw [Fin.append_right, Fin.append_right]; rfl

/-- The flat form of a pair word is the concatenation of the ports of the two letters. -/
theorem flat_pairWord {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) :
    flat (L.pairWord M) = Fin.append L.ports M.ports ∘ Fin.cast (L.len_pairWord M) := by
  change Fin.append (flat L.word) (Fin.append (flat M.word) (flat (Word.empty : Word (Letter R)))) = _
  rw [show flat L.word = L.ports ∘ Fin.cast L.len_word from flat_paletteWord _,
    show flat M.word = M.ports ∘ Fin.cast M.len_word from flat_paletteWord _]
  exact append_comp_cast L.len_word M.len_word _ _ _ _

/-- The shores of a pair word are the shores of the two letters. -/
theorem shores_pairWord {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) :
    shores (L.pairWord M) = Fin.append L.shore M.shore ∘ Fin.cast (L.len_pairWord M) := by
  funext j
  change (flat (L.pairWord M) j).1 = _
  rw [flat_pairWord]
  exact append_map L.ports M.ports Prod.fst _

/-- The currents of a pair word are the currents of the two letters. -/
theorem currents_pairWord {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) :
    currents (L.pairWord M) = Fin.append L.current M.current ∘ Fin.cast (L.len_pairWord M) := by
  funext j
  change (flat (L.pairWord M) j).2 = _
  rw [flat_pairWord]
  exact append_map L.ports M.ports Prod.snd _

/-- The chart of a pair of placed letters on their word. -/
abbrev pairChart {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) :
    Matrix (Fin (len (L.pairWord M)) → Fin q ⊕ Fin q) (I × (J × Unit)) ℂ :=
  orderedProductChart L.wordChart (orderedProductChart M.wordChart (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ))

/-- The chart of a pair on its word is the ordered product of the port charts. -/
theorem pairChart_eq {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) :
    L.pairChart M = (orderedProductChart L.chart M.chart).submatrix
      (fun z => z ∘ Fin.cast (L.len_pairWord M).symm) (fun x => (x.1, x.2.1)) := by
  ext z ⟨x, y, u⟩
  change L.chart (fun k => z (Fin.castAdd _ (Fin.cast L.len_word.symm k))) x *
      (M.chart (fun k => z (Fin.natAdd _ (Fin.castAdd 0 (Fin.cast M.len_word.symm k)))) y * 1) =
    L.chart (fun k => z (Fin.cast (L.len_pairWord M).symm (Fin.castAdd _ k))) x *
      M.chart (fun k => z (Fin.cast (L.len_pairWord M).symm (Fin.natAdd _ k))) y
  rw [mul_one]
  have hL := L.len_word
  congr 2
  funext k
  congr 1
  exact Fin.ext (show len L.word + (k : ℕ) = L.n + (k : ℕ) by omega)

/-- The coordinates of a pair of letters and the pairs of coordinates. -/
def pairIndex (I J : Type) : I × (J × Unit) ≃ I × J :=
  (Equiv.refl _).prodCongr (Equiv.prodPUnit _)

/-- **A member at the ports of a pair of letters is a member at the word of the pair.** -/
theorem mem_pairWord_output {a : ℕ} {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) {u : Fin a → Bool} {p : Fin a → R.PortCurrent}
    {K : Type} [Fintype K] {A : Matrix (Fin a → Fin q ⊕ Fin q) K ℂ} {T : Matrix (I × J) K ℂ}
    (h : T ∈ R.currentCodeMapBank u (Fin.append L.shore M.shore) p (Fin.append L.current M.current) A
      (orderedProductChart L.chart M.chart)) :
    T.submatrix (pairIndex I J) id ∈ R.currentCodeMapBank u (shores (L.pairWord M)) p (currents (L.pairWord M)) A
      (L.pairChart M) :=
  R.currentCodeMapBank_recastCuts h rfl (L.len_pairWord M) rfl (L.shores_pairWord M).symm rfl
    (L.currents_pairWord M).symm (Equiv.refl K) (pairIndex I J) rfl (L.pairChart_eq M).symm

/-- **A member at the ports of a pair of letters, as input, is a member at the word of the pair.** -/
theorem mem_pairWord_input {a : ℕ} {J : Type} [Fintype J] [DecidableEq J] (M : PortPlacement R J) {u : Fin a → Bool} {p : Fin a → R.PortCurrent}
    {K : Type} [Fintype K] {A : Matrix (Fin a → Fin q ⊕ Fin q) K ℂ} {T : Matrix K (I × J) ℂ}
    (h : T ∈ R.currentCodeMapBank (Fin.append L.shore M.shore) u (Fin.append L.current M.current) p
      (orderedProductChart L.chart M.chart) A) :
    T.submatrix id (pairIndex I J) ∈ R.currentCodeMapBank (shores (L.pairWord M)) u (currents (L.pairWord M)) p
      (L.pairChart M) A :=
  R.currentCodeMapBank_recastCuts h (L.len_pairWord M) rfl (L.shores_pairWord M).symm rfl
    (L.currents_pairWord M).symm rfl (pairIndex I J) (Equiv.refl K) (L.pairChart_eq M).symm rfl

/-- The ordered product chart at an appended index is the product of the two charts. -/
theorem orderedProductChart_apply_append {a b : ℕ} {I J : Type} (A : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ)
    (B : Matrix (Fin b → Fin q ⊕ Fin q) J ℂ) (x : Fin a → Fin q ⊕ Fin q) (y : Fin b → Fin q ⊕ Fin q) (i : I)
    (j : J) : orderedProductChart A B (Fin.append x y) (i, j) = A x i * B y j := by
  change (A ⊗ₖ B) ((Fin.appendEquiv a b).symm ((Fin.appendEquiv a b) (x, y))) (i, j) = _
  rw [Equiv.symm_apply_apply, Matrix.kronecker_apply]

/-- The bent chart of a letter is the ordered product of its chart with the chart of its mate. -/
theorem bentCupInclusion_eq {a : ℕ} {I : Type} [Fintype I] (J : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    bentCupInclusion J = orderedProductChart J (reverseDualProbeChart J) :=
  MarkedRectangularOperator.bentCupInclusion_eq_orderedProductChart J

/-- **The genuine cup of a placed letter is a bank member** (Theorem 14.1): the identity pairing of the
letter with its mate, at the empty word and the word of the pair. -/
theorem mem_cup [Nonempty I] :
    (Matrix.of fun (p : I × (I × Unit)) (_ : Unit) => if p.2.1 = p.1 then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank (shores (.empty : Word (Letter R))) (shores (L.pairWord L.mate))
        (currents (.empty : Word (Letter R))) (currents (L.pairWord L.mate))
        (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) (L.pairChart L.mate) := by
  have bent := R.currentCodeMapBank_bendIdentity L.chart L.wire
  rw [bentCupInclusion_eq] at bent
  have h := L.mem_pairWord_output L.mate bent
  have e0 : (Fin.elim0 : Fin 0 → Bool) = shores (.empty : Word (Letter R)) := funext fun j => j.elim0
  have e1 : (Fin.elim0 : Fin 0 → R.PortCurrent) = currents (.empty : Word (Letter R)) :=
    funext fun j => j.elim0
  have e2 : emptyPacketChart = (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) := rfl
  rw [e0, e1, e2] at h
  refine Set.mem_of_eq_of_mem ?_ h
  refine Matrix.ext fun p v => ?_
  obtain ⟨x, y, u⟩ := p
  simp [pairIndex, coordinateCupColumn, eq_comm, Function.swap]

/-- Reversing a sequence followed by its reverse gives it back. -/
theorem append_rev_self {T : Type*} {a : ℕ} (u v : Fin a → T) :
    Fin.append u v ∘ Fin.rev = Fin.append (v ∘ Fin.rev) (u ∘ Fin.rev) := by
  rw [Fin.append_comp_rev]
  funext j
  simp

/-- The conjugate reversed chart of the pair of a letter and its mate is the same chart with the two
coordinates exchanged. -/
theorem reverseDual_pairChart {a : ℕ} {I : Type} (J : Matrix (Fin a → Fin q ⊕ Fin q) I ℂ) :
    reverseDualProbeChart (orderedProductChart J (reverseDualProbeChart J)) =
      (orderedProductChart J (reverseDualProbeChart J)).submatrix id (Equiv.prodComm I I) := by
  ext z ⟨i, j⟩
  obtain ⟨⟨x, y⟩, rfl⟩ := (Fin.appendEquiv a a).surjective z
  change star (orderedProductChart J (reverseDualProbeChart J) (Fin.append x y ∘ Fin.rev) (i, j)) =
    orderedProductChart J (reverseDualProbeChart J) (Fin.append x y) (j, i)
  rw [append_rev_self, orderedProductChart_apply_append, orderedProductChart_apply_append, star_mul]
  change star (star (J ((x ∘ Fin.rev) ∘ Fin.rev) j)) * star (J (y ∘ Fin.rev) i) =
    J x j * star (J (y ∘ Fin.rev) i)
  rw [star_star]
  congr 2
  funext k
  simp

/-- A sequence followed by its reverse is a palindrome. -/
theorem append_self_rev {T : Type*} {a : ℕ} (u : Fin a → T) :
    Fin.append u (u ∘ Fin.rev) ∘ Fin.rev = Fin.append u (u ∘ Fin.rev) := by
  rw [append_rev_self]
  congr 1
  funext k
  simp

/-- A current word followed by its reversed negation is a signed palindrome. -/
theorem append_neg_rev {T : Type*} [InvolutiveNeg T] {a : ℕ} (u : Fin a → T) :
    (fun i => -Fin.append u (fun i => -u i.rev) i.rev) = Fin.append u (fun i => -u i.rev) := by
  funext i
  have e := congrFun (append_rev_self u (fun i => -u i.rev)) i
  simp only [Function.comp_apply] at e
  rw [e]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simp [Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]
    simp

/-- **The genuine cap of a placed letter is a bank member** (Theorem 14.1): the identity pairing of the
letter with its mate, at the word of the pair and the empty word; the transpose of the cup. -/
theorem mem_cap [Nonempty I] :
    (Matrix.of fun (_ : Unit) (p : I × (I × Unit)) => if p.1 = p.2.1 then (1 : ℂ) else 0) ∈
      R.currentCodeMapBank (shores (L.pairWord L.mate)) (shores (.empty : Word (Letter R)))
        (currents (L.pairWord L.mate)) (currents (.empty : Word (Letter R)))
        (L.pairChart L.mate) (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ) := by
  have bent := R.currentCodeMapBank_bendIdentity L.chart L.wire
  rw [bentCupInclusion_eq] at bent
  have t := R.currentCodeMapBank_dualTranspose bent
  have t' := R.currentCodeMapBank_recastCuts (u' := Fin.append L.shore L.mate.shore)
    (v' := shores (.empty : Word (Letter R))) (p' := Fin.append L.current L.mate.current)
    (q' := currents (.empty : Word (Letter R))) (A' := orderedProductChart L.chart L.mate.chart)
    (B' := (fun _ _ => 1 : Matrix (Fin 0 → Fin q ⊕ Fin q) Unit ℂ)) t rfl rfl
    (funext fun i => congrFun (append_self_rev L.shore) i)
    (funext fun j => j.elim0)
    (funext fun i => congrFun (append_neg_rev L.current) i)
    (funext fun j => j.elim0) (Equiv.prodComm I I) (Equiv.refl Unit)
    (by
      rw [reverseDual_pairChart]
      ext z ⟨i, j⟩
      rfl)
    (by
      ext z u
      change star (1 : ℂ) = 1
      exact star_one ℂ)
  have h := L.mem_pairWord_input L.mate t'
  refine Set.mem_of_eq_of_mem ?_ h
  refine Matrix.ext fun v p => ?_
  obtain ⟨x, y, u⟩ := p
  simp [pairIndex, coordinateCupColumn, eq_comm, Function.swap]

end PortPlacement

end SymPlGH.Record.Direct
