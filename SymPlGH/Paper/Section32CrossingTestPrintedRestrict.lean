module

public import SymPlGH.Hardness.Ordinary.CableLiftAccess

/-!
# The cable restriction with ties read on the rows of the roots (Lemma 32.5)

The restriction of a palette drawn with cables of width two to the pair of
blocks of two roots `(c₀, c₁)` (Lemmas 31.6, 37.2 and 37.3) uses the block ties
`bt₀`, `bt₁` only on the rows of the roots: a tie joins the root to one edge of
every component, and its value on that edge is the entry of the tie on the row
of the root colour. So it suffices that the row of `c₀` of `bt₀` is the
indicator of the block of `c₀`, and likewise for `c₁` and `bt₁`; on the other
rows the ties are arbitrary.

* `pair_cable_valueRow`: the value with two pinned roots.
* `atomPaletteAccess_restrictPairRow`, `atomPaletteAccess_of_pairCableLiftRow`:
  access of the palette of the pair of blocks of the roots.
* `CableSettingRow`, `LiftedAtomRow`, `LiftedIdentityRow`,
  `atomAccess_of_liftedRow`: a cable of width two whose ties are block
  indicators on the rows of the roots, and the atom access of a palette whose
  atoms and identity have lifts.
-/

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SymPlGH.Paper.CrossingTestPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarCounting.Statement (ExactFieldPresentation)

section Assembly

open PlanarHom PlanarHom.MultiGraph PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open PlanarHom.GraphComponentCode SymPlGH.OrderedGateFamily SymPlGH.HolantNetwork SymPlGH.Statement
open SymPlGH.MixedRootedClass PlanarHom.Fisher SymPlGH.Cable
open scoped Classical BigOperators

variable {d b w : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C Bk₀ Bk₁ : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b) (s₀ s₁ : Fin w)

/-- **The value with two pinned roots, ties read on the rows of the roots**:
the Holant value of the palette restricted to the block of `c₁` on the strand
`s₁` and to the block of `c₀` on the strand `s₀`, when the row of `c₀` of `bt₀`
and the row of `c₁` of `bt₁` are the indicators of these blocks. -/
theorem pair_cable_valueRow (blockOf₀ : C → Bk₀) (blockOf₁ : C → Bk₁) (c₀ c₁ : C)
    (hbt₀ : ∀ y, M bt₀ c₀ y = if blockOf₀ c₀ = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ y, M bt₁ c₁ y = if blockOf₁ c₁ = blockOf₁ y then 1 else 0)
    (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
      (∃ p p', blockOf₀ (colour (x p) s₀) ≠ blockOf₀ (colour (x p') s₀)) → σ.table x = 0)
    (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin d,
      (∃ p p', blockOf₁ (colour (x p) s₁) ≠ blockOf₁ (colour (x p') s₁)) → σ.table x = 0)
    (hw : 0 < w) (code : RawCode) (well : code.WellFormed pal.palette) (tieId : M tie = 1) :
    MixedRootedPair.rootedPairValue M id id (c₀, c₁)
        ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ code) =
      ι (holant (restrictBlockBy (restrictBlockBy pal.palette (fun x => blockOf₁ (colour x s₁) = blockOf₁ c₁))
        (fun x => blockOf₀ (colour x s₀) = blockOf₀ c₀)) code) := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt₀ := cableTarget_in code well.2.2.1 s₀
  have htgt₁ := cableTarget_in code well.2.2.1 s₁
  refine (pairValue_targets (pal := (cablePresentation pal w C colour).palette)
    (drawLeft := cableLeft pal drawLeft) (drawRight := cableRight pal drawRight) bt₀ bt₁ (cableCode w code)
    cwell tieId htgt₀ htgt₁ c₀ c₁).trans ?_
  unfold holant
  rw [map_sum]
  let blk₀ : Fin d → Bk₀ := fun x => blockOf₀ (colour x s₀)
  let blk₁ : Fin d → Bk₁ := fun x => blockOf₁ (colour x s₁)
  have targets : ∀ s : Fin w, TargetIn (cableCode w code) (cableTarget w s) →
      (∀ e ∈ (parts (variableGraph (cableCode w code))).map (fun P => cableTarget w s P / w), e < code.edgeCount) ∧
      ∀ x : Fin code.edgeCount, ∃ e ∈ (parts (variableGraph (cableCode w code))).map
        (fun P => cableTarget w s P / w), Reach (variableGraph code).edges e x.val := by
    intro s htgt
    refine ⟨fun e he => ?_, fun x => ?_⟩
    · obtain ⟨P, hP, rfl⟩ := List.mem_map.mp he
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      have := target_lt htgt ⟨j, hj⟩
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact this)
    · obtain ⟨P, hP, hq⟩ := vertex_mem_part (variableGraph (cableCode w code)) (cableEdge x s).val
        (cableEdge x s).isLt
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
      refine ⟨_, List.mem_map.mpr ⟨_, hP, rfl⟩, ?_⟩
      have reach := together_reach (variableGraph (cableCode w code)) ⟨_, hP, htgt ⟨j, hj⟩, hq⟩
      have := cable_reach_project code reach
      rwa [cableEdge_val_div] at this
  obtain ⟨hes₀, cover₀⟩ := targets s₀ htgt₀
  obtain ⟨hes₁, cover₁⟩ := targets s₁ htgt₁
  refine Fintype.sum_equiv (strandAssignmentEquiv w code.edgeCount colour) _ _ (fun a' => ?_)
  let a := strandAssignmentEquiv w code.edgeCount colour a'
  have hcol : ∀ (x : Fin code.edgeCount) (t : Fin w), colour (a x) t = colourIndex C (a' (cableEdge x t)) := by
    intro x t
    simp [a, strandAssignmentEquiv]
  have hrows : ((cableCode w code).left.map (rowValue (cablePresentation pal w C colour).palette.left a')).prod *
      ((cableCode w code).right.map (rowValue (cablePresentation pal w C colour).palette.right a')).prod =
      (code.left.map (rowValue pal.palette.left a)).prod * (code.right.map (rowValue pal.palette.right a)).prod := by
    simp only [cableCode, List.map_map]
    congr 2
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour false pal.palette.left a' row
    · apply List.map_congr_left; intro row _; exact rowValue_cable hw colour true pal.palette.right a' row
  have hties : ∀ {B : Type} (s : Fin w) (blockOf : C → B) (bt : Fin b) (c : C),
      (∀ y, M bt c y = if blockOf c = blockOf y then 1 else 0) →
      TargetIn (cableCode w code) (cableTarget w s) →
      ((parts (variableGraph (cableCode w code))).map
        (targetTie M bt (colourIndex C) c (cableTarget w s) a')).prod =
        (((parts (variableGraph (cableCode w code))).map fun P => cableTarget w s P / w).map
          (edgeTie (fun x => blockOf (colour x s)) (blockOf c) a)).prod := by
    intro B s blockOf bt c hbt htgt
    simp only [List.map_map]
    congr 1
    apply List.map_congr_left
    intro P hP
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hP
    have hlt : cableTarget w s (parts (variableGraph (cableCode w code)))[j] < code.edgeCount * w :=
      target_lt htgt ⟨j, hj⟩
    have hlt' : cableTarget w s (parts (variableGraph (cableCode w code)))[j] / w < code.edgeCount :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
    simp only [Function.comp_apply, targetTie, edgeTie]
    rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt'), hbt]
    simp only [hcol]
    rw [cableEdge_target s _ hlt hlt', eq_comm (a := blockOf c)]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (hties s₀ blockOf₀ bt₀ c₀ hbt₀ htgt₀)
    (hties s₁ blockOf₁ bt₁ c₁ hbt₁ htgt₁)) (congrArg ι hrows)).trans ?_
  rw [mul_assoc, ties_block ι pal.palette blk₁ (blockOf₁ c₁) code well blockLocal₁ _ hes₁ cover₁ a]
  exact ties_block ι (restrictBlockBy pal.palette (fun x => blk₁ x = blockOf₁ c₁)) blk₀ (blockOf₀ c₀) code
    (wellFormed_restrictBlockBy _ pal.palette code well)
    (blockLocal_restrictBlockBy _ pal.palette blk₀ blockLocal₀) _ hes₀ cover₀ a

end Assembly

section Access

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.HolantNetwork SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open scoped Classical BigOperators

variable {h b D d' : ℕ} {C B₀ B₁ : Type} [Fintype C]

/-- **The palette of a pair of blocks of a width-two cable has access, ties
read on the rows of the roots** (Lemmas 31.6 and 37.3 for a cabled variable). -/
theorem atomPaletteAccess_restrictPairRow (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (F : PlanarCounting.Statement.ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b) (tieId : M tie = 1)
    (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (zero₀ : charge bt₀ = 0) (zero₁ : charge bt₁ = 0) (bridgeZero : charge bridge = 0)
    (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₀ (colour (x p) 0) ≠ blockOf₀ (colour (x p') 0)) → σ.table x = 0)
    (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₁ (colour (x p) 1) ≠ blockOf₁ (colour (x p') 1)) → σ.table x = 0)
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M)
    (recode : Program F.K pal.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding pal))
    (hrecode : ∀ x, recode.run (ι x) = x) (c₀ c₁ : C)
    (hbt₀ : ∀ y, M bt₀ c₀ y = if blockOf₀ c₀ = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ y, M bt₁ c₁ y = if blockOf₁ c₁ = blockOf₁ y then 1 else 0)
    (e : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
      (blockOf₀ c₀, blockOf₁ c₁)}) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (restrictPresentation pal (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1)))
        (blockOf₀ c₀, blockOf₁ c₁) e) := by
  obtain ⟨query⟩ := access
  let palR := restrictPresentation pal (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1)))
    (blockOf₀ c₀, blockOf₁ c₁) e
  let good := UndirectedPlaneValid charge
  let sgood : (ℕ × ℕ) × MixedCode → Prop := fun p => PairCofacial b p ∧ good p.2
  let enc := pairRootedBits.toFinEncoding
  let lift : PlaneInput palR → PlaneInput pal := fun input =>
    ⟨input.val, ⟨fun row hrow => (rowValid_restrictDomain _ pal.palette.left row).mp (input.property.1.1 row hrow),
      fun row hrow => (rowValid_restrictDomain _ pal.palette.right row).mp (input.property.1.2.1 row hrow),
      input.property.1.2.2.1, input.property.1.2.2.2⟩, input.property.2⟩
  let W := pairCableWriter pal drawLeft drawRight tie bt₀ bt₁ 0 1
  have validW : ∀ input : PlaneInput pal, sgood (W.run input) := by
    intro input
    rw [pairCableWriter_run]
    have cof := cable pal drawLeft drawRight tie bt₀ bt₁ connL connR input
    exact ⟨cof, cof.planarValid,
      fun v => pairCableGraph_tally pal drawLeft drawRight tie bt₀ bt₁ 0 1 charge balL balR zero₀ zero₁ input.val
        input.property.1 v⟩
  let transform : PlaneInput palR → {p : (ℕ × ℕ) × MixedCode // sgood p} :=
    fun input => ⟨W.run (lift input), validW (lift input)⟩
  let prog : Program (PlaneInput palR) {p : (ℕ × ℕ) × MixedCode // sgood p} (planeInputBitEncoding palR)
      (SymPlGH.BitEncoding.restrict enc sgood) :=
    { run := transform
      outputSize := PolynomialOutputSize.transport_encoding lift transform (fun _ => rfl) (fun _ => rfl)
        W.outputSize
      polytime := PolytimeComputable.transport_encoding lift transform (fun _ => rfl) (fun _ => rfl)
        W.polytime }
  have value (input : PlaneInput palR) :
      rootedPairValue M id id (c₀, c₁) (transform input).val = ι (planarHolantTarget palR input) := by
    change rootedPairValue M id id (c₀, c₁) (W.run (lift input)) = ι (holant palR.palette input.val)
    rw [pairCableWriter_run, pair_cable_valueRow pal drawLeft drawRight tie bt₀ bt₁ 0 1 blockOf₀ blockOf₁ c₀ c₁ hbt₀ hbt₁
      blockLocal₀ blockLocal₁ (by norm_num) input.val (lift input).property.1 tieId]
    congr 1
    rw [← restrictBlock_pair]
    exact (holant_restrictDomain (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1)))
      (blockOf₀ c₀, blockOf₁ c₁) e pal.palette input.val (lift input).property.1).symm
  let pars : ProgramParsimonious (planeInputBitEncoding palR) (SymPlGH.BitEncoding.restrict enc sgood)
      (fun input => ι (planarHolantTarget palR input)) (fun p => rootedPairValue M id id (c₀, c₁) p.val) :=
    { transformProgram := prog
      correct := fun input => value input }
  let q1 := (ProgramRecovery.ofParsimonious (numberFieldEncoding F.planarHomBasis).toFinEncoding
    pars).toStructuredFiniteQuery 0
  have q1' := (q1.postprocessSource recode).changeSemantics
    (source' := planarHolantTarget palR) (funext fun input => hrecode _) rfl
  have bridgeId : ∀ x y, M bridge x y = if (id x : C) = id y then (1 : F.K) else 0 := bridgeRead
  let q2 := rootedPairMixedFiniteQueryOn sgood (fun _ hp => hp.1.pairValid) F.planarHomBasis M id id
    bridge bridge 1 1 one_ne_zero one_ne_zero bridgeId bridgeId (c₀, c₁) good
    (fun p hp word probes => by
      have closed : ∀ (word : List (PairProbe b)) (p : (ℕ × ℕ) × MixedCode), sgood p →
          (∀ probe ∈ word, sgood ((probe.root₀.val, probe.root₁.val), probe.code)) →
          PairCofacial b (p.1, attachPairWord word bridge bridge p) := by
        intro word
        induction word with
        | nil => intro p hp _; exact hp.1
        | cons probe rest ih =>
          intro p hp probes
          let next := attachPair probe.code probe.root₀ probe.root₁ bridge bridge p
          have step : PairCofacial b (p.1, next) := glue bridge bridge p probe hp.1 (probes probe List.mem_cons_self).1
          have bal : good next := ⟨step.planarValid, by
            rw [attachPair_edges]
            have shifted := (probes probe List.mem_cons_self).2.2.shift p.2.vertices
            refine hp.2.2.append ((shifted.cons_neutral _ ?_).cons_neutral _ ?_)
            · exact (dite_eq_left bridge.isLt).trans bridgeZero
            · exact (dite_eq_left bridge.isLt).trans bridgeZero⟩
          exact ih (p.1, next) ⟨step, bal⟩ (fun q hq => probes q (List.mem_cons_of_mem _ hq))
      exact ⟨(closed word p hp probes).planarValid,
        attachPairWord_undirectedBalanced charge word bridge bridge bridgeZero bridgeZero p hp.2.2
          (fun probe member => (probes probe member).2.2)⟩)
  exact ⟨query.comp (q2.comp q1')⟩



/-- **Access of a palette on the classes of a pair of blocks from its lift
drawn with cables of width two, ties read on the rows of the roots**. -/
theorem atomPaletteAccess_of_pairCableLiftRow {m : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (P : SymPlGH.Statement.Presentation m)
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b) (tieId : M tie = 1)
    (bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0)
    (zero₀ : charge bt₀ = 0) (zero₁ : charge bt₁ = 0) (bridgeZero : charge bridge = 0)
    (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₀ (colour (x p) 0) ≠ blockOf₀ (colour (x p') 0)) → σ.table x = 0)
    (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₁ (colour (x p) 1) ≠ blockOf₁ (colour (x p') 1)) → σ.table x = 0)
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M)
    (recode : Program F.K pal.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding pal))
    (hrecode : ∀ x, recode.run (ι x) = x) (c₀ c₁ : C)
    (hbt₀ : ∀ y, M bt₀ c₀ y = if blockOf₀ c₀ = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ y, M bt₁ c₁ y = if blockOf₁ c₁ = blockOf₁ y then 1 else 0)
    (e : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
      (blockOf₀ c₀, blockOf₁ c₁)})
    (κ : Fin d' → Fin m) (w : ℕ) (fib : ∀ j, Fintype.card {i // κ i = j} = w) (hw : (w : P.K) ≠ 0)
    (hmatch : restrictPresentation pal (fun y : B₀ × B₁ => y)
      (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) (blockOf₀ c₀, blockOf₁ c₁) e =
        SymPlGH.Hardness.Ordinary.Quotient.pullbackPresentation P κ w) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host P := by
  have restricted := atomPaletteAccess_restrictPairRow host pal F M charge ι colour blockOf₀ blockOf₁ drawLeft drawRight
    tie bt₀ bt₁ bridge tieId bridgeRead zero₀ zero₁ bridgeZero blockLocal₀ blockLocal₁ connL connR balL balR
    cable glue access recode hrecode c₀ c₁ hbt₀ hbt₁ e
  rw [hmatch] at restricted
  exact SymPlGH.Hardness.Ordinary.Quotient.atomPaletteAccess_of_pullback host P κ w fib hw restricted

end Access

section Lift

open SymPlGH.Statement SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open PlanarHom.Boolean (Cube)
open SymPlGH.Complexity.Structured SymPlGH.Bridge
open scoped Classical

/-- **A cable drawn with width two, ties read on the rows of the roots**: the
data of a `CableSetting`, the tie `bt₀` being the indicator of the block of
`c₀` on the row of `c₀` and the tie `bt₁` that of `c₁` on the row of `c₁`. -/
structure CableSettingRow {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (e : ℕ) where
  C : Type
  [fin : Fintype C]
  B₀ : Type
  B₁ : Type
  nb : ℕ
  M : Fin nb → Matrix C C F.K
  charge : Fin nb → ℤ
  access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M
  tie : Fin nb
  bt₀ : Fin nb
  bt₁ : Fin nb
  bridge : Fin nb
  blockOf₀ : C → B₀
  blockOf₁ : C → B₁
  tieId : M tie = 1
  bridgeRead : ∀ x y, M bridge x y = if x = y then 1 else 0
  zero₀ : charge bt₀ = 0
  zero₁ : charge bt₁ = 0
  bridgeZero : charge bridge = 0
  c₀ : C
  c₁ : C
  hbt₀ : ∀ y, M bt₀ c₀ y = if blockOf₀ c₀ = blockOf₀ y then 1 else 0
  hbt₁ : ∀ y, M bt₁ c₁ y = if blockOf₁ c₁ = blockOf₁ y then 1 else 0
  D : ℕ
  colour : Fin D ≃ (Fin 2 → C)
  d' : ℕ
  emb : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
    (blockOf₀ c₀, blockOf₁ c₁)}
  κ : Fin d' → Cube e
  w : ℕ
  fib : ∀ z, Fintype.card {i // κ i = z} = w
  hw : (w : F.K) ≠ 0

attribute [instance] CableSettingRow.fin

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- **A lifted atom** for a cable with ties read on the rows of the roots. -/
structure LiftedAtomRow (S : CableSettingRow host F e) (n : ℕ) (f : Cycles.Tensor e) where
  table : (Fin n → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour false ⟨n, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  local₀ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin n → Fin S.d', F.complexEmbedding (table fun j => (S.emb (y j)).val) =
    ((S.w : ℂ)⁻¹) ^ n * f (List.ofFn fun j => S.κ (y j))

/-- **A lifted identity**: the identity binary on the right, lifted in the
same way. -/
structure LiftedIdentityRow (S : CableSettingRow host F e) where
  table : (Fin 2 → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour true ⟨2, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  local₀ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin 2 → Fin S.d', table (fun j => (S.emb (y j)).val) = if S.κ (y 0) = S.κ (y 1) then 1 else 0


/-- **Atom access from lifted atoms, ties read on the rows of the roots**
(Lemmas 37.3 and 37.5). -/
theorem atomAccess_of_liftedRow (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (S : CableSettingRow host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → LiftedAtomRow S n f)
    (ident : LiftedIdentityRow S) {d : ℕ} (cube : Fin d ≃ Cube e) :
    AtomAccess host F pal cube := by
  intro pal' hleft hright
  have hl : ∀ i : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      AtomTensor pal (pal'.left.get i).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get i).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l :=
    fun i => hleft _ (List.get_mem _ _)
  choose f hf hfv using hl
  let lift (i : Fin pal'.left.length) : LiftedAtomRow S (pal'.left.get i).arity (f i) := atoms (hf i)
  let Lpal : Palette F.K S.D :=
    ⟨List.ofFn fun i => ⟨(pal'.left.get i).arity, (lift i).table⟩,
      pal'.right.map fun _ => ⟨2, ident.table⟩⟩
  let L : SymPlGH.Statement.Presentation S.D := exactPresentation F Lpal
  have getL : ∀ i : Fin L.palette.left.length,
      L.palette.left.get i = ⟨(pal'.left.get (Fin.cast List.length_ofFn i)).arity,
        (lift (Fin.cast List.length_ofFn i)).table⟩ :=
    fun i => List.get_ofFn _ i
  have lenR : L.palette.right.length = pal'.right.length := List.length_map _
  have mem_r : ∀ σ ∈ L.palette.right, σ = ⟨2, ident.table⟩ := by
    intro σ hσ
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
    rfl
  have getR : ∀ i : Fin L.palette.right.length, L.palette.right.get i = ⟨2, ident.table⟩ :=
    fun i => mem_r _ (List.get_mem _ _)
  let drawLeft : ∀ i : Fin L.palette.left.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour false
      (L.palette.left.get i) := fun i => castCable (getL i).symm (lift _).draw
  let drawRight : ∀ i : Fin L.palette.right.length, CableDrawing 2 (RingHom.id F.K) S.M S.colour true
      (L.palette.right.get i) := fun i => castCable (getR i).symm ident.draw
  have memL : ∀ σ ∈ L.palette.left, ∃ i : Fin pal'.left.length, σ = ⟨(pal'.left.get i).arity, (lift i).table⟩ := by
    intro σ hσ
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hσ
    exact ⟨i, rfl⟩
  have local₀ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₀ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₀ x hx
  have local₁ : ∀ σ ∈ L.palette.left ++ L.palette.right, ∀ x : Fin σ.arity → Fin S.D,
      (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) → σ.table x = 0 := by
    intro σ hσ x hx
    rcases List.mem_append.mp hσ with hσ | hσ
    · obtain ⟨i, rfl⟩ := memL σ hσ
      exact (lift i).local₁ x hx
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hσ
      exact ident.local₁ x hx
  let κ'' : Fin S.d' → Fin d := fun y => cube.symm (S.κ y)
  have fib : ∀ j, Fintype.card {i // κ'' i = j} = S.w := by
    intro j
    rw [← S.fib (cube j)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [κ'', Equiv.symm_apply_eq])
  have hL : ∀ i : Fin pal'.left.length,
      restrictDomainSignature (fun y => (S.emb y).val) ⟨(pal'.left.get i).arity, (lift i).table⟩ =
        Quotient.pullbackSignature κ'' ((S.w : F.K))⁻¹ (pal'.left.get i) := by
    intro i
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    apply F.complexEmbedding.injective
    simp only [Function.comp_def]
    rw [(lift i).restrict y, map_mul, map_pow, map_inv₀, map_natCast]
    congr 1
    have hlen : (List.ofFn fun j => S.κ (y j)).length = (pal'.left.get i).arity := by simp
    rw [hfv i _ hlen]
    unfold signatureTensor
    rw [dite_eq_left_of_eq_true (eq_true hlen)]
    congr 2
    funext j
    simp [κ'']
  have hR : ∀ σ ∈ pal'.right, restrictDomainSignature (fun y => (S.emb y).val) ⟨2, ident.table⟩ =
      Quotient.pullbackSignature κ'' 1 σ := by
    intro σ hσ
    obtain ⟨h2, hid⟩ := hright σ hσ
    obtain ⟨n, t⟩ := σ
    dsimp only at h2 hid
    subst h2
    simp only [restrictDomainSignature, Quotient.pullbackSignature]
    congr 1
    funext y
    simp only [Function.comp_def]
    rw [ident.restrict y, one_pow, one_mul, hid]
    simp [κ'']
  have hmatch : restrictPresentation L (fun y : S.B₀ × S.B₁ => y)
      (fun x => (S.blockOf₀ (S.colour x 0), S.blockOf₁ (S.colour x 1))) (S.blockOf₀ S.c₀, S.blockOf₁ S.c₁) S.emb =
        Quotient.pullbackPresentation (exactPresentation F pal') κ'' S.w := by
    simp only [restrictPresentation, Quotient.pullbackPresentation, restrictDomainPalette, Quotient.pullbackPalette,
      L, Lpal, exactPresentation]
    congr 2
    · rw [List.map_ofFn]
      conv_rhs => rw [← List.ofFn_get pal'.left, List.map_ofFn]
      congr 1
      funext i
      exact hL i
    · rw [List.map_map]
      exact List.map_congr_left fun σ hσ => hR σ hσ
  let recode : Program F.K L.K (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding L) :=
    (Program.ofPolytime L.bitEncoding (valueBitEncoding L) id (coordinates_to_bitized_value_polytime L)).comp
      (Program.ofPolytime (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
        L.bitEncoding (LinearMap.id : F.K →ₗ[ℚ] F.K)
        (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis L (LinearMap.id : F.K →ₗ[ℚ] F.K)))
  have hrecode : ∀ x, recode.run x = x := fun x => by
    simp only [recode, Program.comp_run, Program.ofPolytime_run]
    rfl
  exact atomPaletteAccess_of_pairCableLiftRow host L (exactPresentation F pal') F S.M S.charge (RingHom.id F.K)
    S.colour S.blockOf₀ S.blockOf₁ drawLeft drawRight S.tie S.bt₀ S.bt₁ S.bridge S.tieId
    S.bridgeRead S.zero₀ S.zero₁ S.bridgeZero local₀ local₁
    (fun i => castCable_conn _ _ (lift _).conn) (fun i => castCable_conn _ _ ident.conn)
    (fun i => castCable_balanced _ _ _ _ (lift _).bal) (fun i => castCable_balanced _ _ _ _ ident.bal)
    cable glue S.access recode hrecode S.c₀ S.c₁ S.hbt₀ S.hbt₁ S.emb κ'' S.w fib (by exact_mod_cast S.hw)
    hmatch

end Lift

end SymPlGH.Paper.CrossingTestPrinted
