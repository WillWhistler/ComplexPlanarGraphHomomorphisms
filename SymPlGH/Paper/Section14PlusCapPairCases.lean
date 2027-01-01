module

public import SymPlGH.Paper.Section14PlusCapPairOffset
public import SymPlGH.Paper.Section14PlusDiscFamilyWrapCupPosCap

/-! # Folding a reader index to the letter of its cap -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH SymPlGH.Core SymPlGH.Record.Direct SymPlGH.CopyPartition SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd.Record SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner
  SymPlGH.Paper.Decorations SymPlGH.Paper.WireSystemRoute SymPlGH.Paper.Section14RecordKit SymPlGH.Paper.MovingNames
open SymPlGH.Paper.Section14Composite SymPlGH.Paper.StepsDiscs SymPlGH.Paper.WalkTransport

open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

attribute [local instance] Classical.propDecidable


set_option maxHeartbeats 1200000

/-- A cap reads the dual word before the word. -/
def c1CapFold (n i : ℕ) := if i < n then n - 1 - i else i - n

theorem c1CapFold_cases {n i : ℕ} (hi : i < 2 * n) :
    c1CapFold n i < n ∧ (i = n - 1 - c1CapFold n i ∨ i = n + c1CapFold n i) := by
  unfold c1CapFold; split <;> omega

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

theorem c1Cap_ports_inj : Function.Injective (Cat.capPorts ws) := by
  intro as bs h
  induction as generalizing bs with
  | nil => rcases bs with _ | ⟨_, _ | _⟩ <;> simp [PlusCatalogue.capPorts] at *
  | cons a as ih =>
    rcases as with _ | ⟨a',as⟩ <;> rcases bs with _ | ⟨b, _ | ⟨b',bs⟩⟩ <;>
      simp only [PlusCatalogue.capPorts, CExpr.comp.injEq, CExpr.tensor.injEq, CExpr.cap.injEq, reduceCtorEq]
        at h
    · exact congrArg (fun t => [t]) h
    · exact congrArg₂ List.cons h.1.2.1 (ih h.2)

theorem c1Cap_leaf_inj {X Y : Word} (hx : Cat.Listed X) (hy : Cat.Listed Y)
    (he : Cat.capPorts ws (Section14Composite.leafPorts Cat ws X) =
      Cat.capPorts ws (Section14Composite.leafPorts Cat ws Y)) : X = Y := by
  have hf (l : Word) (h : Cat.Listed l) :
      (Section14Composite.leafPorts Cat ws l).map (fun p => portWordAt (Cat.plusProgram ws) p) =
        l.map (fun x => [x]) := by
    rw [Section14Composite.leafPorts, List.map_map]
    exact List.map_congr_left fun x h' => portWordAt_leaf Cat ws x (h _ h')
  have h := c1Cap_ports_inj Cat ws he
  have h' := hf X hx
  rw [h, hf Y hy] at h'
  have hh (l : Word) : (l.map (fun x => [x])).flatten = l := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simpa only [hh] using congrArg List.flatten h'.symm

variable (hd : ∀ a, P.X.letterOf (dualLetter a) = P.R.dual (P.X.letterOf a))
  {c : CExpr P.R.signature} {u v : List (Fin P.R.letters)} {E : Expr P.R.signature u v} {ps : List ℕ}
  {d : Disc Letter (Section14Composite.Piece P)} {Lw Y Rw : Word} {pp : Section14Composite.Piece P}
  {p : List Step}
  (hp : compressedSub c p = some (flatten Cat ws ((Disc.pairing d Lw Y Rw pp).term (plusKinds Cat ws))))
  (he : CExpr.expandVars P.X (Cat.plusProgram ws) c = some (⟨u, v, E⟩, ps))
  (hL : Cat.Listed Lw)

theorem c1Cap_close_length {qp : ℕ × Bool} (hq : pp.expr = .cap qp) :
    (plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp)).length =
      2 * (portWordAt (Cat.plusProgram ws) qp).length := by
  rw [plusCapV, hq]
  simp [length_readsSlots, WordNode.dualWord, two_mul]

/-- The shapes in PlusPairings also handle the one-letter spellings that were
encoded as a single cap. -/
theorem c1Cap_replace_rot {Yr : Word}
    (hs : (∃ qp, pp.expr = CExpr.cap qp) ∨
      ((∀ qp, pp.expr ≠ CExpr.cap qp) ∧
        pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧
        Cat.Listed (WordNode.dualWord Y)))
    (hq : pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Yr))
    (hY : Cat.Listed Yr) :
    plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp) =
      plusCapV Cat ws hd E p (.pairing d Lw (WordNode.dualWord Yr) Rw pp) := by
  rcases hs with ⟨qp,h⟩ | ⟨-,h,hY'⟩
  · simp only [plusCapV, h]
  · rw [c1Cap_leaf_inj Cat ws hY hY' (hq.symm.trans h), dualWord_dualWord_fv]

include hp he hL in
theorem c1Cap_plusCapV_lookup
    (hc : ∀ a, P.X.cap a = some (readCap P.X.letterOf (letterCapOf P.X.letterOf hd) a))
    {Yr : Word}
    (hs : (∃ qp, pp.expr = CExpr.cap qp) ∨
      ((∀ qp, pp.expr ≠ CExpr.cap qp) ∧
        pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws (WordNode.dualWord Y)) ∧
        Cat.Listed (WordNode.dualWord Y)))
    (hq : pp.expr = Cat.capPorts ws (Section14Composite.leafPorts Cat ws Yr))
    (hY : Cat.Listed Yr) {i jD : ℕ}
    (hi : (plusCapV Cat ws hd E p (.pairing d Lw Y Rw pp))[i]? = some jD) :
    let j := c1CapFold Yr.length i
    let v := offAt E ((p ++ [.compR,.tens_r,.tens_l]) ++ rotCapPath Yr j)
    j < Yr.length ∧ (jD = v + 3 ∨ jD = v + 6) := by
  rw [c1Cap_replace_rot Cat ws hd hs hq hY] at hi
  have hi' := (List.getElem?_eq_some_iff.mp hi).choose
  rw [c1Cap_plusCapV_eq_rot Cat ws hd rfl hq hY, List.length_map, length_rotCoords] at hi'
  obtain ⟨hj,hij⟩ := c1CapFold_cases hi'
  have hp' : compressedSub c p = some
      (flatten Cat ws ((Disc.pairing d Lw (WordNode.dualWord Yr) Rw pp).term (plusKinds Cat ws))) := hp
  obtain ⟨hl,hr⟩ := c1Cap_plusCapV_rotate Cat ws hd hp' he hL hc rfl hq hY hj
  refine ⟨hj, ?_⟩
  rcases hij with hl' | hr'
  · rw [hl'] at hi
    exact .inl (Option.some.inj (hi.symm.trans hl))
  · rw [hr'] at hi
    exact .inr (Option.some.inj (hi.symm.trans hr))


end SymPlGH.Paper.Section14Record
