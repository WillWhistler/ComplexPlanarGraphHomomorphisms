module

public import SymPlGH.Paper.ThreadedLabelled.Theorem
public import SymPlGH.Paper.ShiftRuleOnce
/-!
# The threaded gadget at every sector whose coupling is taken once (Theorem 29.2)

Theorem 29.2 of the paper with its value clause in full: in both orders `T = c₀ F_j(x, y)` if
`δ = δ'` and `κ^δ` is taken once (`κ^z ≠ κ^δ` for `z ≠ δ`), not only in the two extreme
sectors `δ = δ' = 0` and `δ = δ' = 1`; and the same at every labelling of the terminals, with
the same constant. Every row of the thread is then a duplicate, shifted by `δ`, of the row to
which it is attached; the shift by `δ` is a twist of the rows (Lemma 28.10 at `δ`,
`ShiftRule.Twist.exists_shift`) and is rigid for the cube table (`ShiftRule.rigid_shift`), and
the computation of the extreme sectors applies.

* `CrossShift`, `ParShift`: the value clause at every `δ` taken once, for a function of four bit
  vectors, in the interleaved order `(x, t, y, b)` and the nested order `(x, t, t', y)`.
* `CrossLabelShift`, `ParLabelShift`: the same at every labelling of the terminals.
* `exists_threadedAtom_shift`: **Theorem 29.2**.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.ThreadedShift

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.ThreadPumpAtom
open Channel PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.TwoSorted PlanarCounting.Statement
open SymPlGH.Assembly
open SymPlGH.Paper.ThreadedLabelled
open PlanarHom.Boolean (Cube)
open Thread (CrossIdentity ParIdentity logWeight bxor)
open SymPlGH.Paper.ShiftRule (TakenOnce)
open scoped ComplexConjugate

section Clauses

variable {k e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The interleaved value clause at every `δ` taken once**: `T(x, x + δ, y, x + δ) = C G(x, y)`
(legs `(x, t, y, b)`, `δ = t + x = b + x`). -/
def CrossShift (ρ : Fin e → ℝ) (T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → ℂ) (C : ℂ) (G : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop :=
  ∀ δ, TakenOnce ρ δ → ∀ x y, T x (bxor x δ) y (bxor x δ) = C * G x y

/-- **The nested value clause at every `δ` taken once**: `T(x, x + δ, y + δ, y) = C G(x, y)`
(legs `(x, t, t', y)`, `δ = t + x = t' + y`). -/
def ParShift (ρ : Fin e → ℝ) (T : (Fin e → Bool) → (Fin e → Bool) → (Fin e → Bool) →
    (Fin e → Bool) → ℂ) (C : ℂ) (G : (Fin e → Bool) → (Fin e → Bool) → ℂ) : Prop :=
  ∀ δ, TakenOnce ρ δ → ∀ x y, T x (bxor x δ) (bxor y δ) y = C * G x y

/-- **The interleaved value clause at every labelling and every `δ` taken once**: the terminals
at `(j₁, x, u₁)` and `(j₂, y, u₂)`, the legs `t` and `b` at `(j₁, x + δ)`, their third
coordinates summed. -/
def CrossLabelShift (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (V : (Fin 4 → ι) → ℂ) (C : ℂ)
    (G : ι × ι → ℂ) : Prop :=
  ∀ δ, TakenOnce ρ δ → ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k)
    (y : Fin e → Bool) (u₂ : Fin a),
    crossEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, bxor x δ)
        (j₁, bxor x δ) =
      C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))

/-- **The nested value clause at every labelling and every `δ` taken once**: the legs `t` and
`t'` at `(j₁, x + δ)` and `(j₂, y + δ)`. -/
def ParLabelShift (lab : ι ≃ Lab k e × Fin a) (ρ : Fin e → ℝ) (V : (Fin 4 → ι) → ℂ) (C : ℂ)
    (G : ι × ι → ℂ) : Prop :=
  ∀ δ, TakenOnce ρ δ → ∀ (j₁ : Fin k) (x : Fin e → Bool) (u₁ : Fin a) (j₂ : Fin k)
    (y : Fin e → Bool) (u₂ : Fin a),
    parEnds lab V (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂)) (j₁, bxor x δ)
        (j₂, bxor y δ) =
      C * G (lab.symm ((j₁, x), u₁), lab.symm ((j₂, y), u₂))

end Clauses

section Network

variable {k e a : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] {lab : ι ≃ Lab k e × Fin a}
  {ρ : Fin e → ℝ} {K : Matrix ι ι ℂ} {R : RatioCube lab ρ K} [Fintype κ] [DecidableEq κ]
  {O : Thread.OldRows ι} {h : ℕ} {H : Thread.History κ R h O.base}

/-- The interleaved value clause at every labelling and every `δ` taken once, for a threaded
network, with the constant of `crossLabelIdentity`. -/
theorem crossLabelShift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₁)
    (V : (Fin 4 → ι) → ℂ) (s c₀ : ℂ) (hc₀ : c₀ ≠ 0) (G : ι × ι → ℂ)
    (hV : ∀ c₁ c₂ xt xb, crossEnds lab V c₁ c₂ xt xb =
      s * Thread.compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb)
    (hG : ∀ c₁ c₂, G (c₁, c₂) = c₀ * Thread.compG H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O)) :
    CrossLabelShift lab ρ V (s * ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h / c₀)) G := by
  intro δ hδ j₁ x u₁ j₂ y u₂
  obtain ⟨twδ⟩ := ShiftRule.Twist.exists_shift R hρ hδ
  have hE := ends_crossF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
  simp only [Equiv.apply_symm_apply] at hE
  have hp := Thread.compT_pure (σ := ShiftRule.shift δ) twδ (fun _ => rfl)
    (ShiftRule.rigid_shift hρ hδ) hE (W := fullW R O) (clo := fullCl R O)
  rw [show ShiftRule.shift δ ((j₁, x) : Lab k e) = (j₁, bxor x δ) from rfl] at hp
  rw [hV, hp, hG]
  field_simp

/-- The nested value clause at every labelling and every `δ` taken once, for a threaded
network. -/
theorem parLabelShift (hρ : ∀ t, 0 < ρ t ∧ ρ t < 1)
    (hT : Thread.Threaded H) (h0 : H.hub' 0 = O.r₁) (hh : H.hub' h = O.r₂)
    (V : (Fin 4 → ι) → ℂ) (s c₀ : ℂ) (hc₀ : c₀ ≠ 0) (G : ι × ι → ℂ)
    (hV : ∀ c₁ c₂ xt xb, parEnds lab V c₁ c₂ xt xb =
      s * Thread.compT H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O) xt xb)
    (hG : ∀ c₁ c₂, G (c₁, c₂) = c₀ * Thread.compG H (fullW R O) (fullLo R O c₁ c₂) (fullCl R O)) :
    ParLabelShift lab ρ V (s * ((a : ℂ) ^ (h + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ h / c₀)) G := by
  intro δ hδ j₁ x u₁ j₂ y u₂
  obtain ⟨twδ⟩ := ShiftRule.Twist.exists_shift R hρ hδ
  have hE := ends_parF hT h0 hh (lab.symm ((j₁, x), u₁)) (lab.symm ((j₂, y), u₂))
  simp only [Equiv.apply_symm_apply] at hE
  have hp := Thread.compT_pure (σ := ShiftRule.shift δ) twδ (fun _ => rfl)
    (ShiftRule.rigid_shift hρ hδ) hE (W := fullW R O) (clo := fullCl R O)
  rw [show ShiftRule.shift δ ((j₁, x) : Lab k e) = (j₁, bxor x δ) from rfl,
    show ShiftRule.shift δ ((j₂, y) : Lab k e) = (j₂, bxor y δ) from rfl] at hp
  rw [hV, hp, hG]
  field_simp

end Network

variable {l r : ℕ}

/-- **Theorem 29.2, with the value clause at every `δ = δ'` at which `κ^δ` is taken once, at
every labelling of the terminals.** As `exists_threadedAtom_labelled`, and moreover, in the
interleaved order `T(x, x + δ, y, x + δ) = C · G_j(x, y)` and in the nested order
`T(x, x + δ, y + δ, y) = C · G_j(x, y)` for every bit vector `δ` such that `κ^δ` is taken once
(`CrossShift`, `ParShift`), and the same at every labelling of the terminals with the constant
`(w₀ w₁) ^ c · C` (`CrossLabelShift`, `ParLabelShift`). The constant is `c₀ > 0` divided by a power of the scalar
`κ` of the presentation of the matrix: it is a positive real number when `κ = 1`, the convention of
the section. -/
theorem exists_threadedAtom_shift (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (P : PeriodicLift fun x y => F.complexEmbedding (B x y))
    (D : TwinPhaseCompletionData F l r P.order P.order) {κ : F.K} (hκ : κ ≠ 0)
    (hper : D.period = P.period) (hleft : D.leftClass = P.rowClass)
    (scaled : ∀ x y, B x y = κ * (D.leftPhase x * D.core (D.leftClass x) (D.rightClass y) *
      D.rightPhase y))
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
    ∃ (T : Cycles.Tensor e) (C : ℂ), C ≠ 0 ∧
      (∃ (n : ℕ) (c : ℝ), 0 < c ∧ C = (c : ℂ) / F.complexEmbedding κ ^ n) ∧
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
        ((CrossIdentity (logWeight ρ) (fun x t y b => T [x, t, y, b]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            CrossLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G ∧
            CrossShift ρ (fun x t y b => T [x, t, y, b]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            CrossLabelShift lab ρ
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G) ∨
          (ParIdentity (logWeight ρ) (fun x t t' y => T [x, t, t', y]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            ParLabelIdentity lab (logWeight ρ)
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G ∧
            ParShift ρ (fun x t t' y => T [x, t, t', y]) C
              (fun x y => blockComp lab blk G (x, y)) ∧
            ParLabelShift lab ρ
              (fun X => drawnValue Dr fun p => X (Fin.cast har p))
              (((w 0 * w 1 : ℕ) : ℂ) ^ c * C) G)) ∧
        AtomDrawn D w lab tag s₀ tables charge sides cube blk (Cycles.mirrorT T) := by
  classical
  have rowOnto : Function.Surjective P.rowClass := fun c => by
    have : 0 < Fintype.card {x // P.rowClass x = c} := P.row_card c ▸ P.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  -- the table is live
  have live : ∃ x y, t x y ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hnz
    have hG0 : G = 0 := by
      funext p
      obtain ⟨x, hx⟩ := rowOnto p.1
      obtain ⟨y, hy⟩ := rowOnto p.2
      have := hG x y
      rw [h0 x y, map_zero, hx, hy] at this
      exact this.symm
    rw [hG0, map_zero]
  obtain ⟨S, hdeg, hval, m, H, hH0, h0, π, hπ, M, hMinc, hMpc⟩ :=
    ThreadNetStart.exists_threadedMap_sorted Rc ht live (Pump.phaseMoment D w)
      ((w 0 * w 1 : ℕ) : ℂ) 0
  let O := S.oldRows (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0
  -- the class reading is a multiple of the class-level table
  let c0 : ℂ := F.complexEmbedding κ ^ Fintype.card S.E *
    ((w 0 : ℂ) ^ Fintype.card (Thread.GRows S.sort) * (w 1 : ℂ) ^ Fintype.card (Thread.GCols S.sort))
  have hc0 : c0 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((map_ne_zero _).mpr hκ)) (by simp [hw0, hw1])
  have hphys := Thread.physical_eq_classTable D scaled S w (by simp [hw0]) (by simp [hw1]) hdeg
    (by rw [hper])
  have hGCT : ∀ p, G p = c0 * (S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0).classTable
      (K := fun a b => F.complexEmbedding (D.core a b))
      (fun v => O.weight (S.rowEq (.inr v)).val)
      (S.colWeight (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) p.1 p.2 := by
    intro p
    obtain ⟨x, hx⟩ := rowOnto p.1
    obtain ⟨y, hy⟩ := rowOnto p.2
    have e1 := hG x y
    rw [hval, Matrix.of_apply, hphys x y, hleft, hx, hy] at e1
    rw [← e1]
    simp only [c0, mul_assoc]
    rfl
  -- the compression is a multiple of the compressed tensor of the history
  have hcomp : ∀ x y, blockComp lab blk G (x, y) = c0 *
      Thread.compG H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
        (Thread.outerCl Rc O x y) := by
    intro x y
    have e := Thread.GadgetNet.compG_initParts (R := Rc)
      (Γ := S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) H
      (fun v => O.weight (S.rowEq (.inr v)).val) _ hH0 (fun v => rfl) blk x y
    refine Eq.trans ?_ (congrArg (c0 * ·) e.symm)
    simp only [blockComp, LinearMap.coe_mk, AddHom.coe_mk, Thread.GadgetNet.classCompression,
      hGCT, Finset.mul_sum]
    rfl
  -- the values of the atom
  have hK : ∀ i j, (Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j ∈ algField :=
    fun i j => embedding_mem_algField F _
  have hKc : ∀ i j, conj ((Matrix.of fun i j => F.complexEmbedding (D.core i j)) i j) ∈ algField :=
    fun i j => conj_mem_algField (hK i j)
  have hw : ∀ r c, O.weight r c ∈ algField := by
    intro r c
    simp only [O, Thread.SortedGadget.oldRows]
    split_ifs
    · exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
    · exact Subfield.zero_mem _
  have hN0 : ∀ p ∈ H.N 0, ∃ col fld es, p = .trunk col fld es := by
    rw [hH0]
    intro p hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, _, rfl⟩
  have hfld : ∀ col fld es, Thread.Part.trunk col fld es ∈ H.N 0 → ∀ c, fld c ∈ algField := by
    rw [hH0]
    intro col fld es hp c
    obtain ⟨c', -, he⟩ := List.mem_map.mp hp
    obtain ⟨-, h2, -⟩ := Thread.Part.trunk.inj he
    rw [← h2]
    exact Subfield.mul_mem _ (Subfield.inv_mem _ (natCast_mem _ _)) (phaseMoment_mem D w _ _ _)
  -- the constants
  have hk : 0 < k := Fin.pos blk
  have ha : 0 < a := Fin.pos (lab ⟨0, P.order_pos⟩).2
  have hcc := Pump.thread_const_ne_zero (h := m) (e := e) ha hk
  obtain ⟨tw⟩ := Thread.Twist.exists_anti (R := Rc) hρ
  obtain ⟨⟨x₀, y₀⟩, hxy⟩ := Function.ne_iff.mp hnz
  have hg0 : Thread.compG H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
      (Thread.outerCl Rc O x₀ y₀) ≠ 0 := by
    intro e0; apply hxy; rw [hcomp, e0, mul_zero]; rfl
  have hC : (a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0 ≠ 0 := div_ne_zero hcc hc0
  -- the drawing hypotheses
  have hW : ((w 0 * w 1 : ℕ) : ℂ) ≠ 0 := by simp [hw0, hw1]
  obtain ⟨hr1, hr2, hrow, htrunk, hN0'⟩ := S.net_drawingHypotheses (R := Rc) (Pump.phaseMoment D w)
    hW 0 hdeg (period := D.period) (by rw [hper]) H hH0
  have hm0 : ∀ s, Pump.phaseMoment D w s 0 = fun _ => ((w 0 * w 1 : ℕ) : ℂ) :=
    fun s => Pump.phaseMoment_zero D w hwid s
  -- the class reading at full labels
  have hcompF : ∀ c₁ c₂, G (c₁, c₂) = c0 *
      Thread.compG H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) := by
    intro c₁ c₂
    rw [hGCT (c₁, c₂)]
    congr 1
    exact (GadgetNet.compG_initPartsF (R := Rc)
      (Γ := S.net (Pump.phaseMoment D w) ((w 0 * w 1 : ℕ) : ℂ) 0) H
      (fun v => O.weight (S.rowEq (.inr v)).val) _ hH0 (fun v => rfl) c₁ c₂).symm
  have hCpos : ∃ (n : ℕ) (c : ℝ), 0 < c ∧
      (a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0 = (c : ℂ) / F.complexEmbedding κ ^ n := by
    have hw0' : (0 : ℝ) < w 0 := by exact_mod_cast Nat.pos_of_ne_zero hw0
    have hw1' : (0 : ℝ) < w 1 := by exact_mod_cast Nat.pos_of_ne_zero hw1
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hk' : (0 : ℝ) < (k * 2 ^ e : ℕ) := by exact_mod_cast Nat.mul_pos hk (pow_pos two_pos e)
    refine ⟨Fintype.card S.E, (a : ℝ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℝ) ^ m /
      ((w 0 : ℝ) ^ Fintype.card (Thread.GRows S.sort) * (w 1 : ℝ) ^ Fintype.card (Thread.GCols S.sort)),
      by positivity, ?_⟩
    have hκ' : F.complexEmbedding κ ≠ 0 := (map_ne_zero _).mpr hκ
    have hw0c : (w 0 : ℂ) ≠ 0 := by exact_mod_cast hw0
    have hw1c : (w 1 : ℂ) ≠ 0 := by exact_mod_cast hw1
    simp only [c0]
    push_cast
    field_simp
  rcases hπ with ⟨rfl, hh⟩ | ⟨rfl, hh⟩
  · -- interleaved order
    let T := Pump.threadedAtomCross H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.crossIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_cross M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomCross_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomCross_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    have hCI : CrossIdentity (logWeight ρ) (fun x t y b => T [x, t, y, b])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      refine ⟨fun x t y b hw' => hI.zero x t y b hw', fun x y => ?_, fun x y => ?_⟩
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, x) (blk, x) = _
        rw [hI.pure_zero x y, hcomp]
        field_simp
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !x i) = _
        rw [hI.pure_one x y, hcomp]
        field_simp
    have hCS : CrossShift ρ (fun x t y b => T [x, t, y, b])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      intro δ hδ x y
      obtain ⟨twδ⟩ := ShiftRule.Twist.exists_shift Rc hρ hδ
      have hp := Thread.compT_pure (σ := ShiftRule.shift δ) twδ (fun _ => rfl)
        (ShiftRule.rigid_shift hρ hδ) (Pump.ends_cross M.threaded h0 hh blk x y)
        (W := Thread.outerW Rc O x y) (clo := Thread.outerCl Rc O x y)
      show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, bxor x δ) (blk, bxor x δ) = _
      rw [show ((blk, bxor x δ) : Lab k e) = ShiftRule.shift δ (blk, x) from rfl, hp]
      beta_reduce
      rw [hcomp]
      field_simp
      rfl
    have hV : ∀ c₁ c₂ xt xb, crossEnds lab
        (fun X => drawnValue Dr fun p => X (Fin.cast (rfl : 4 = 4) p)) c₁ c₂ xt xb =
        ((w 0 * w 1 : ℕ) : ℂ) ^ Fintype.card M.W *
          Thread.compT H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) xt xb := by
      intro c₁ c₂ xt xb
      unfold crossEnds
      simp_rw [← pins_refl]
      exact ThreadNet.valueF M.net tables tk htK htC htT htB tag s₀ htag _ _
        (Pump.weight_eq M tk charge chK chC chT chB (Pump.phaseMoment D w) 0 _ hm0 hrow htrunk hN0')
        c₁ c₂ xt xb
    have hCL := crossLabelIdentity hρ tw M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    have hCLS := crossLabelShift hρ M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    refine ⟨T, _, hC, hCpos, ⟨![x₀, x₀, y₀, x₀], ?_⟩, fun x => ?_, Fintype.card M.W, _, Dr, rfl,
      fun x => rfl, fun v => rfl, hside, hinc, hMpc, hsdr, Or.inl ⟨hCI, ?_, hCS, ?_⟩,
      atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, x₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · exact hCL
    · exact hCLS
  · -- nested order
    let T := Pump.threadedAtomPar H (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) blk
    have hI := Thread.parIdentity hρ tw H blk (Thread.outerW Rc O) (Thread.outerLo Rc O blk)
      (Thread.outerCl Rc O) (fun x y => Pump.ends_par M.threaded h0 hh blk x y)
    let Dr := Pump.threadedAtomPar_drawing M tables tk htK htC htT htB charge chK chC chT chB tag s₀
      htag D.period hr1 hr2 (Pump.phaseMoment D w) 0 ((w 0 * w 1 : ℕ) : ℂ) hm0 hrow htrunk hN0' cube
    have hside : ∀ p, Dr.side (.inl p) = 0 := by
      intro p
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map]
      split
      · rfl
      · next val heq => exact absurd ((M.role_port p).symm.trans heq) (by simp)
    have hsv : ∀ v, Dr.side v = sideFn M v := by
      intro v
      simp only [Dr, Pump.threadedAtomPar_drawing, Pump.drawing_of_map, sideFn]
      generalize M.role v = t
      cases t <;> rfl
    have hsdr : ∀ ε, (Dr.side (Dr.graph.src ε), Dr.side (Dr.graph.dst ε)) = sides (Dr.kind ε) := by
      intro ε
      rw [hsv, hsv]
      exact (map_sides M ε).trans (hsd _).symm
    have hinc := incident_of_dart M hMinc
    have hPI : ParIdentity (logWeight ρ) (fun x t t' y => T [x, t, t', y])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      refine ⟨fun x t t' y hw' => hI.zero x t t' y hw', fun x y => ?_, fun x y => ?_⟩
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, x) (blk, y) = _
        rw [hI.pure_zero x y, hcomp]
        field_simp
      · show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, fun i => !x i) (blk, fun i => !y i) = _
        rw [hI.pure_one x y, hcomp]
        field_simp
    have hPS : ParShift ρ (fun x t t' y => T [x, t, t', y])
        ((a : ℂ) ^ (m + 1) * ((k * 2 ^ e : ℕ) : ℂ) ^ m / c0)
        (fun x y => blockComp lab blk G (x, y)) := by
      intro δ hδ x y
      obtain ⟨twδ⟩ := ShiftRule.Twist.exists_shift Rc hρ hδ
      have hp := Thread.compT_pure (σ := ShiftRule.shift δ) twδ (fun _ => rfl)
        (ShiftRule.rigid_shift hρ hδ) (Pump.ends_par M.threaded h0 hh blk x y)
        (W := Thread.outerW Rc O x y) (clo := Thread.outerCl Rc O x y)
      show Thread.compT H (Thread.outerW Rc O x y) (Thread.outerLo Rc O blk x y)
          (Thread.outerCl Rc O x y) (blk, bxor x δ) (blk, bxor y δ) = _
      rw [show ((blk, bxor x δ) : Lab k e) = ShiftRule.shift δ (blk, x) from rfl,
        show ((blk, bxor y δ) : Lab k e) = ShiftRule.shift δ (blk, y) from rfl, hp]
      beta_reduce
      rw [hcomp]
      field_simp
      rfl
    have hV : ∀ c₁ c₂ xt xb, parEnds lab
        (fun X => drawnValue Dr fun p => X (Fin.cast (rfl : 4 = 4) p)) c₁ c₂ xt xb =
        ((w 0 * w 1 : ℕ) : ℂ) ^ Fintype.card M.W *
          Thread.compT H (fullW Rc O) (fullLo Rc O c₁ c₂) (fullCl Rc O) xt xb := by
      intro c₁ c₂ xt xb
      unfold parEnds
      simp_rw [← pins_swap]
      exact ThreadNet.valueF M.net tables tk htK htC htT htB tag s₀ htag _ _
        (Pump.weight_eq M tk charge chK chC chT chB (Pump.phaseMoment D w) 0 _ hm0 hrow htrunk hN0')
        c₁ c₂ xt xb
    have hPL := parLabelIdentity hρ tw M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    have hPLS := parLabelShift hρ M.threaded h0 hh _ _ c0 hc0 G hV hcompF
    refine ⟨T, _, hC, hCpos, ⟨![x₀, x₀, y₀, y₀], ?_⟩, fun x => ?_, Fintype.card M.W, _, Dr, rfl,
      fun x => rfl, fun v => rfl, hside, hinc, hMpc, hsdr, Or.inr ⟨hPI, ?_, hPS, ?_⟩,
      atomDrawn_mirror _ _ Dr rfl (fun x => rfl) (fun v => rfl) hside hinc hMpc
          hsdr mk (fun ε => hmkT _) (fun ε => hmkC _) (fun ε => hsm _)⟩
    · rw [Pump.ofFn_four]
      show Thread.compT H (Thread.outerW Rc O x₀ y₀) (Thread.outerLo Rc O blk x₀ y₀)
        (Thread.outerCl Rc O x₀ y₀) (blk, x₀) (blk, y₀) ≠ 0
      rw [hI.pure_zero x₀ y₀]
      exact mul_ne_zero hcc hg0
    · exact mem_algField.mp (Pump.compT_mem algField hK hKc hw hN0 hfld blk _ _ _ _)
    · exact hPL
    · exact hPLS

end SymPlGH.Paper.ThreadedShift
