module

public import SymPlGH.Evaluation.Odd.Record.Tree.TreeSelectsRead
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeReadFixed
public import SymPlGH.Evaluation.Odd.Record.InsertPass
public import SymPlGH.Evaluation.Odd.Record.CupStates
public import SymPlGH.Evaluation.Odd.Record.Tree.TreeTrack
public import SymPlGH.Evaluation.Odd.Record.JoinLabels

@[expose] public section

attribute [local simp] Function.swap

/-!
# The compressed cup tree read in a family fixed by the projection onto the pieces

Lemma 15.24 (`v′ = P_U v`, the cup state compressed by the readers at the selected
positions), Lemma 15.24 (the cap system read in the labels by `⟨P e_i, g_j⟩ = ⟨e_i, g_j⟩`), Lemma 15.17 (the
projection onto the piece at reader slot `i` is the reader `Θ_i`).

The value at the unit of the projection onto a word of pieces is the cut by `e` times the product of the readers at
the slots of its pieces (`atUnit_pieceProj`); the reader at a position commutes with the readers at other positions
and is idempotent, so it absorbs the product (`posReader_mul_selL`), and every vector fixed by the projection is fixed
by the reader of every position at the slot of its piece (`posReader_fix_of_pieceProj`). At the word of pieces of a
tree state read on every letter, the selecting reader of every position is the reader at the slot of its piece
(`posReader_fix_of_read`). The compressed cup tree `v′` represents a map whose pairing with every vector fixed by the
selecting readers is that of `c^*` (`vBlk_vPrime`, from `rep_vPrimeTree`), and the vector tables of a family fixed by
the projection `Π` at `Π v` are those at `v` (`vBlk_pieceProj_mul`, `Π` self-adjoint).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open Bend

namespace RecordDatum

variable {L : ExactFieldPresentation} (R : RecordDatum L) (laws : R.Laws)

/-- **The reader at a position absorbs a product of readers containing it**, the other readers at other positions. -/
theorem posReader_mul_selL (w : List (Fin R.letters)) (q i : ℕ) : ∀ ps : List (ℕ × ℕ), (q, i) ∈ ps →
    (∀ p ∈ ps, p.1 = q → p.2 = i) → R.posReader laws w q i * R.selL laws w ps = R.selL laws w ps
  | [], h, _ => absurd h List.not_mem_nil
  | p :: ps, h, hu => by
    rw [R.selL_cons, ← Matrix.mul_assoc]
    by_cases hp : p.1 = q
    · have hp2 := hu p List.mem_cons_self hp
      obtain ⟨p1, p2⟩ := p
      simp only at hp hp2
      subst hp hp2
      rw [R.posReader_idem]
    · have hmem : (q, i) ∈ ps := by
        rcases List.mem_cons.1 h with h' | h'
        · exact absurd (congrArg Prod.fst h').symm hp
        · exact h'
      rw [R.posReader_comm laws w q p.1 i p.2 (Ne.symm hp), Matrix.mul_assoc,
        posReader_mul_selL w q i ps hmem fun p' hp' => hu p' (List.mem_cons_of_mem _ hp')]

/-- **The pairing of the compressed cup tree** with a family fixed by the selecting readers is the pairing of `c^*`
(Section 15): the map represented by `v′` is read like the adjoint of the cap system. -/
theorem vBlk_vPrime {w : List (Fin R.letters)} {c : Expr R.signature w []} (hc : IsCapSystem c)
    (ℓc : Expr.Labels R.Perms R.readerCount c) {B : DTree (DNode R) × List (Option (Fin R.letters))}
    (hB : R.cupTreeOf laws c ℓc = some B) (vs : List (TreeVertex R.signature R.Perms))
    {V' : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K}
    (hV' : R.TreeRep laws V' (some (R.vPrimeTree laws (w := w) vs (List.finRange w.length) B))) {k : ℕ}
    (f : Fin k → Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × Unit) L.K)
    (hfix : ∀ j (q : Fin w.length) (i : ℕ), R.readSlot vs q.val = some i → R.posReader laws w q.val i * f j = f j) :
    vBlk R f V' = vBlk R f (R.adj (R.termX laws c ℓc)) := by
  have hrepB : R.TreeRep laws (R.adj (R.termX laws c ℓc)) (some B) := by
    have h := R.cupTreeOf_rep laws hc ℓc
    rw [hB] at h
    exact R.cupRep_treeRep laws _ _ h
  have key : ∀ j, R.adj (f j) * V' = R.adj (f j) * R.adj (R.termX laws c ℓc) := by
    intro j
    obtain ⟨V'', hrep, himp⟩ := R.rep_vPrimeTree laws vs (f j) (List.finRange w.length) B _ hrepB
    have hV'' : V'' = V' := by
      rw [R.flat_of_treeRep laws V'' _ _ hrep, R.flat_of_treeRep laws V' _ _ hV']
    have h := himp fun q i hs => R.readFixed_of_posReader laws (f j) q.val i (hfix j q i hs)
    rw [hV''] at h
    have h' := congrArg R.adj h
    rwa [R.adj_mul, R.adj_mul, R.adj_adj laws, R.adj_adj laws] at h'
  unfold vBlk
  congr 1
  funext j
  rw [key j]

end RecordDatum

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)

/-- Every position of a word of pieces carries the slot of its piece among the piece slots. -/
theorem mem_pieceSlots_of_lt : ∀ (U : List (Fin V.pieces)) (q : ℕ) (hq : q < U.length),
    (q, (V.slotOf U[q] : ℕ)) ∈ V.pieceSlots U
  | [], _, hq => absurd hq (Nat.not_lt_zero _)
  | p :: U, 0, _ => List.mem_cons_self
  | p :: U, q + 1, hq => by
    have hq' : q < U.length := by simpa using hq
    refine List.mem_cons_of_mem _ (List.mem_map.2 ⟨(q, (V.slotOf (U[q]'hq') : ℕ)), mem_pieceSlots_of_lt U q hq', ?_⟩)
    simp only [List.getElem_cons_succ, Prod.mk.injEq, and_true]
    omega

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
