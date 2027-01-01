module

public import SymPlGH.Paper.Section29ThreadedShift
/-!
# Theorem 29.2 with the scalar 1 and a positive constant

Theorem 29.2 of the paper as printed: the matrix has the scalar `1` (the convention of
Sections 28 and 29), and the constant `c₀` of both orders is a positive real number. The value
clause holds at every `δ = δ'` at which `κ^δ` is taken once, and at every labelling of the
terminals with the same constant up to the power of the twin-class sizes of the drawing.

* `ThreadedShift.theorem_29_2`: **Theorem 29.2**.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.ThreadedShift

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadPumpAtom
open Channel PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Assembly
open SymPlGH.Paper.ThreadedLabelled
open PlanarHom.Boolean (Cube)
open Thread (CrossIdentity ParIdentity logWeight bxor)
open SymPlGH.Paper.ShiftRule (TakenOnce)
open scoped ComplexConjugate

variable {l r : ℕ}

/-- **Theorem 29.2 (the threaded gadget)**, with the scalar `1` of Sections 28 and 29: for a
two-terminal value `G` and a summand `j` with `G_j ≠ 0` there are a number `c₀ > 0` and a nonzero
function `T` of four bit vectors with algebraic values, read at `j` from the value of a plane
gadget with four left terminals over the list of the equalities, its conjugate mirror image
drawn too, such that in the interleaved order `(x, t, y, b)` or in the nested order
`(x, t, t', y)`: `T = 0` unless `κ^δ = κ^δ'`, and `T = c₀ G_j(x, y)` if `δ = δ'` and `κ^δ` is
taken once (`CrossShift`, `ParShift`, with the extreme sectors in `CrossIdentity`,
`ParIdentity`); and the same at every labelling of the terminals (`CrossLabelShift`,
`ParLabelShift`) with the constant `(w₀ w₁)^c c₀`. -/
theorem theorem_29_2 (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order)
    (hper : D.period = P.period) (hleft : D.leftClass = P.rowClass)
    (scaled : ∀ x y, B x y = D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y)
    {k e a : ℕ} (lab : Fin P.order ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (blk : Fin k)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i < 1)
    (Rc : RatioCube lab ρ (Matrix.of fun i j => F.complexEmbedding (D.core i j)))
    {t : Matrix (Fin l) (Fin l) F.K} (ht : t ∈ sortedExactTables (Matrix.of B) P.period)
    (G : Fin P.order × Fin P.order → ℂ)
    (hG : ∀ x y, F.complexEmbedding (t x y) = G (P.rowClass x, P.rowClass y))
    (hnz : blockComp lab blk G ≠ 0) (w : Fin 2 → ℕ) (hw0 : w 0 ≠ 0) (hw1 : w 1 ≠ 0)
    (hwid : ∀ s c, Nat.card {x : crossDomains l r s // D.quotientClass x.val = c} = w s)
    {b d : ℕ} (tables : Fin b → Matrix (Fin P.order) (Fin P.order) ℂ) (tk : Fin 4 → Fin b)
    (htK : tables (tk 0) = Matrix.of fun i j => F.complexEmbedding (D.core i j))
    (htC : tables (tk 1) = fun i j => conj (F.complexEmbedding (D.core i j)))
    (htT : tables (tk 2) = fun i j => if Rc.cls i = Rc.cls j then 1 else 0)
    (htB : tables (tk 3) = Pump.blockTie lab) (charge : Fin b → ℤ) (chK : charge (tk 0) = 1)
    (chC : charge (tk 1) = -1) (chT : charge (tk 2) = 0) (chB : charge (tk 3) = 0)
    {S : Type} (tag : Fin P.order → S) (s₀ : S) (htag : ∀ c, tag c = s₀) (cube : Fin d ≃ Cube e)
    (mk : Fin b → Fin b) (hmkT : ∀ j, tables (mk (tk j)) = Pump.conjTable (tables (tk j)))
    (hmkC : ∀ j, charge (mk (tk j)) = -charge (tk j)) (sides : Fin b → Fin 2 × Fin 2)
    (hsd : ∀ j, sides (tk j) = stdSides j) (hsm : ∀ j, sides (mk (tk j)) = sides (tk j)) :
    ∃ (T : Cycles.Tensor e) (c₀ : ℝ), 0 < c₀ ∧
      (∃ x : Fin 4 → Cube e, T (List.ofFn x) ≠ 0) ∧
      (∀ x : Fin 4 → Cube e, IsAlgebraic ℚ (T (List.ofFn x))) ∧
      ∃ (c : ℕ) (sig : SymPlGH.Statement.Signature (Fin k → ℂ) d)
        (Dr : Pump.SignatureDrawing lab tag tables charge D.period (Pump.phaseMoment D w) cube sig)
        (har : sig.arity = 4),
        (∀ x : Fin sig.arity → Fin d,
          sig.table x blk = ((w 0 * w 1 : ℕ) : ℂ) ^ c * T (List.ofFn fun p => cube (x p))) ∧
        (∀ v, Dr.sort v = s₀) ∧ (∀ p, Dr.side (.inl p) = 0) ∧
        (∀ v : Dr.V, ∃ ε, Dr.graph.src ε = .inr v ∨ Dr.graph.dst ε = .inr v) ∧
        (∀ v : Dr.V, ∃ p, Relation.EqvGen
          (fun u u' => ∃ ε, Dr.graph.src ε = u ∧ Dr.graph.dst ε = u') (.inr v) (.inl p)) ∧
        (∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε)) ∧
        ((CrossIdentity (logWeight ρ) (fun x t y b => T [x, t, y, b]) (c₀ : ℂ)
              (fun x y => blockComp lab blk G (x, y)) ∧
            CrossLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * (c₀ : ℂ)) G ∧
            CrossShift ρ (fun x t y b => T [x, t, y, b]) (c₀ : ℂ)
              (fun x y => blockComp lab blk G (x, y)) ∧
            CrossLabelShift lab ρ
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * (c₀ : ℂ)) G) ∨
          (ParIdentity (logWeight ρ) (fun x t t' y => T [x, t, t', y]) (c₀ : ℂ)
              (fun x y => blockComp lab blk G (x, y)) ∧
            ParLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * (c₀ : ℂ)) G ∧
            ParShift ρ (fun x t t' y => T [x, t, t', y]) (c₀ : ℂ)
              (fun x y => blockComp lab blk G (x, y)) ∧
            ParLabelShift lab ρ
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * (c₀ : ℂ)) G)) ∧
        AtomDrawn D w lab tag s₀ tables charge sides cube blk (Cycles.mirrorT T) := by
  obtain ⟨T, C, -, ⟨n, c, hc, hC⟩, rest⟩ := exists_threadedAtom_shift F B P D one_ne_zero hper
    hleft (fun x y => by rw [scaled, one_mul]) lab ρ blk hρ Rc ht G hG hnz w hw0 hw1 hwid tables
    tk htK htC htT htB charge chK chC chT chB tag s₀ htag cube mk hmkT hmkC sides hsd hsm
  rw [map_one, one_pow, div_one] at hC
  subst hC
  exact ⟨T, c, hc, rest⟩

end SymPlGH.Paper.ThreadedShift
