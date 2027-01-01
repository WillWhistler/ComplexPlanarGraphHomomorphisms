module

public import SymPlGH.Problem.CablePairWriter
public import SymPlGH.Problem.CablePairPlane
public import SymPlGH.Problem.CableBaseBalance
public import SymPlGH.Hardness.Ordinary.AtomRestrict
public import SymPlGH.Hardness.Ordinary.UndirectedBalance
public import SymPlGH.Hardness.Ordinary.HolantQuotientAccess

/-!
# The restriction of a cabled palette to a block on both strands

Lemma 31.6 (to restrict to a block,
colours are partitioned by equality of all rooted instance values; this proves
Lemma 31.6 for any arity), and
Lemma 37.2 (the restriction of a fixed finite
palette of this CSP whose members vanish off `G` to one class reduces to the
palette), for the classes of a width-two cable, which are blocks on the
pair of strands.

Let a palette on pairs of colours be drawn with cables of width two over
binary labels with undirected access, every signature vanishing unless its
arguments share the block of `blockOf₀` on the strand `0` and the block of
`blockOf₁` on the strand `1`. The cable is compiled with two roots
(`pairCableGraph`), balanced when the root ties are neutral
(`pairCableGraph_tally`); the roots are pinned by probes glued at both roots
(`rootedPairMixedFiniteQueryOn`), the gluing keeping the balance
(`attachPairWord_undirectedBalanced`) and, by `PairGlueCofacial`, the roots
on one face. The pinned value is the Holant value of the palette restricted
to the pair of blocks of the roots (`pair_cable_value`), which is the value of
the palette on the colours of that pair of blocks. Hence that palette has
access (`atomPaletteAccess_restrictPair`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.HolantNetwork SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open scoped Classical BigOperators

section Balance

variable {b : ℕ}

/-- The edges of an attached pair are the bridges followed by the shifted host and probe edges. -/
theorem attachPair_edges (probe : MixedCode) (p₀ p₁ : Fin probe.vertices) (bridge₀ bridge₁ : Fin b)
    (host : (ℕ × ℕ) × MixedCode) :
    (attachPair probe p₀ p₁ bridge₀ bridge₁ host).edges =
      host.2.edges ++ ((host.1.1, host.2.vertices + p₀.val, bridge₀.val) ::
        (host.1.2, host.2.vertices + p₁.val, bridge₁.val) ::
          probe.edges.map (fun e => (host.2.vertices + e.1, host.2.vertices + e.2.1, e.2.2))) := by
  show host.2.edges ++ (pairTemplate probe p₀ p₁ bridge₀ bridge₁).edges.map
    (remapEdge (pairTemplate probe p₀ p₁ bridge₀ bridge₁) host.2.vertices [host.1.1, host.1.2]) = _
  congr 1
  simp only [pairTemplate, List.map_cons, List.map_map, Function.comp_def]
  congr 1
  · simp [remapEdge, remapVertex]; omega
  congr 1
  · simp [remapEdge, remapVertex]; omega
  · apply List.map_congr_left
    intro edge _
    simp [remapEdge, remapVertex]; omega

/-- Gluing probes by neutral bridges keeps the undirected balance. -/
theorem attachPairWord_undirectedBalanced (charge : Fin b → ℤ) (word : List (PairProbe b))
    (bridge₀ bridge₁ : Fin b) (neutral₀ : charge bridge₀ = 0) (neutral₁ : charge bridge₁ = 0)
    (host : (ℕ × ℕ) × MixedCode) (hostBalance : UndirectedChargeBalanced charge host.2.edges)
    (probeBalance : ∀ p ∈ word, UndirectedChargeBalanced charge p.code.edges) :
    UndirectedChargeBalanced charge (attachPairWord word bridge₀ bridge₁ host).edges := by
  induction word generalizing host with
  | nil => exact hostBalance
  | cons p rest ih =>
    let next := attachPair p.code p.root₀ p.root₁ bridge₀ bridge₁ host
    change UndirectedChargeBalanced charge (attachPairWord rest bridge₀ bridge₁ (host.1, next)).edges
    apply ih
    · change UndirectedChargeBalanced charge next.edges
      rw [attachPair_edges]
      have shifted := (probeBalance p List.mem_cons_self).shift host.2.vertices
      refine hostBalance.append ((shifted.cons_neutral _ ?_).cons_neutral _ ?_)
      · exact (dite_eq_left bridge₁.isLt).trans neutral₁
      · exact (dite_eq_left bridge₀.isLt).trans neutral₀
    · intro probe mem
      exact probeBalance probe (List.mem_cons_of_mem _ mem)

end Balance

section Compile

variable {d b w : ℕ} (pal : Presentation d) {F : PlanarCounting.Statement.ExactFieldPresentation}
variable {C : Type} [Fintype C] {M : Fin b → Matrix C C F.K} {colour : Fin d ≃ (Fin w → C)}
variable {ι : pal.K →+* F.K}
variable (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing w ι M colour false (pal.palette.left.get i))
variable (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing w ι M colour true (pal.palette.right.get i))
variable (tie bt₀ bt₁ : Fin b) (s₀ s₁ : Fin w) (charge : Fin b → ℤ)

/-- **The compiled cable with two roots is balanced** when the root ties are
neutral. -/
theorem pairCableGraph_tally (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie)) (zero₀ : charge bt₀ = 0) (zero₁ : charge bt₁ = 0)
    (code : RawCode) (well : code.WellFormed pal.palette) (v : ℕ) :
    listTally charge (pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ s₀ s₁ code).edges v = 0 := by
  have cwell := cable_wellFormed colour pal.palette code well
  have htgt₀ := cableTarget_in code well.2.2.1 s₀
  have htgt₁ := cableTarget_in code well.2.2.1 s₁
  have hfam := drawnFamily_tallies (cablePresentation pal w C colour).palette (cableLeft pal drawLeft)
    (cableRight pal drawRight) tie charge (fun i => castDrawing_balanced _ _ charge _ (balL _))
    (fun i => castDrawing_balanced _ _ charge _ (balR _))
  have := listTally_shiftedNetwork (leftTemplate (cablePresentation pal w C colour).palette (cableLeft pal drawLeft) tie)
    (rightTemplate (cablePresentation pal w C colour).palette (cableRight pal drawRight)) 2
    (pairRootEdgesBy bt₀.val bt₁.val (cableTarget w s₀) (cableTarget w s₁) (cableCode w code)) (cableCode w code)
    (fits_of_wellFormed _ _ cwell) (pairRootEdgesBy_valid _ bt₀.val bt₁.val bt₀.isLt bt₁.isLt htgt₀ htgt₁)
    cwell.2.2.1 cwell.2.2.2 charge (fun s => if s then -charge tie else charge tie) (fun k => hfam k) v
  refine this.trans ?_
  have hroot : listTally charge (pairRootEdgesBy bt₀.val bt₁.val (cableTarget w s₀) (cableTarget w s₁)
      (cableCode w code)) v = 0 := by
    unfold listTally pairRootEdgesBy
    apply List.sum_eq_zero
    intro x hx
    simp only [List.map_append, List.map_map, List.mem_append, List.mem_map, Function.comp_apply] at hx
    rcases hx with ⟨part, _, rfl⟩ | ⟨part, _, rfl⟩
    · simp [encodedEdgeCharge, zero₀]
    · simp [encodedEdgeCharge, zero₁]
  rw [hroot, zero_add]
  simp

end Compile

section Restrict

variable {d : ℕ} {A : Type} [Field A] {C B₀ B₁ : Type} {w : ℕ}

/-- The restriction to a pair of blocks is the restriction to one block on each
strand. -/
theorem restrictBlock_pair (pal : Palette A d) (colour : Fin d ≃ (Fin w → C)) (blockOf₀ : C → B₀)
    (blockOf₁ : C → B₁) (s₀ s₁ : Fin w) (β₀ : B₀) (β₁ : B₁) :
    restrictBlock pal (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x s₀), blockOf₁ (colour x s₁))) (β₀, β₁) =
      restrictBlockBy (restrictBlockBy pal (fun x => blockOf₁ (colour x s₁) = β₁))
        (fun x => blockOf₀ (colour x s₀) = β₀) := by
  have sig : ∀ σ : SymPlGH.Statement.Signature A d,
      restrictBlockSignature (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x s₀), blockOf₁ (colour x s₁)))
        (β₀, β₁) σ = restrictBlockBySig (fun x => blockOf₀ (colour x s₀) = β₀)
          (restrictBlockBySig (fun x => blockOf₁ (colour x s₁) = β₁) σ) := by
    intro σ
    unfold restrictBlockSignature restrictBlockBySig
    congr 1
    funext x
    by_cases h₀ : ∀ p, blockOf₀ (colour (x p) s₀) = β₀
    · by_cases h₁ : ∀ p, blockOf₁ (colour (x p) s₁) = β₁
      · have : ∀ p, (blockOf₀ (colour (x p) s₀), blockOf₁ (colour (x p) s₁)) = (β₀, β₁) :=
          fun p => Prod.ext (h₀ p) (h₁ p)
        dsimp only; rw [ite_eq_left this, ite_eq_left h₀, ite_eq_left h₁]
      · have : ¬ ∀ p, (blockOf₀ (colour (x p) s₀), blockOf₁ (colour (x p) s₁)) = (β₀, β₁) :=
          fun h => h₁ fun p => (Prod.ext_iff.mp (h p)).2
        dsimp only; rw [ite_eq_right this, ite_eq_left h₀, ite_eq_right h₁]
    · have : ¬ ∀ p, (blockOf₀ (colour (x p) s₀), blockOf₁ (colour (x p) s₁)) = (β₀, β₁) :=
        fun h => h₀ fun p => (Prod.ext_iff.mp (h p)).1
      dsimp only; rw [ite_eq_right this, ite_eq_right h₀]
  unfold restrictBlock restrictBlockBy
  simp only [List.map_map]
  congr 1 <;> exact List.map_congr_left fun σ _ => sig σ

end Restrict

section Access

variable {h b D d' : ℕ} {C B₀ B₁ : Type} [Fintype C]

/-- **The palette of a pair of blocks of a width-two cable has access**
(Lemmas 31.6 and 37.3 for a cabled variable): from the compiled cable with two
roots, its balance and the plane statements for two roots, the pinned values
at the roots, read by probes glued at both roots, are the Holant values of
the palette restricted to the pair of blocks of the roots. -/
theorem atomPaletteAccess_restrictPair (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (F : PlanarCounting.Statement.ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b) (tieId : M tie = 1)
    (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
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
    rw [pairCableWriter_run, pair_cable_value pal drawLeft drawRight tie bt₀ bt₁ 0 1 blockOf₀ blockOf₁ hbt₀ hbt₁
      blockLocal₀ blockLocal₁ (by norm_num) input.val (lift input).property.1 tieId c₀ c₁]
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
drawn with cables of width two**: the palette of the pair of blocks of
`(c₀, c₁)` is the pullback of `P` along `κ` with fibres of size `w`. -/
theorem atomPaletteAccess_of_pairCableLift {m : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (P : SymPlGH.Statement.Presentation m)
    (F : PlanarCounting.Statement.ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b) (tieId : M tie = 1)
    (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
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
    (e : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
      (blockOf₀ c₀, blockOf₁ c₁)})
    (κ : Fin d' → Fin m) (w : ℕ) (fib : ∀ j, Fintype.card {i // κ i = j} = w) (hw : (w : P.K) ≠ 0)
    (hmatch : restrictPresentation pal (fun y : B₀ × B₁ => y)
      (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) (blockOf₀ c₀, blockOf₁ c₁) e =
        SymPlGH.Hardness.Ordinary.Quotient.pullbackPresentation P κ w) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host P := by
  have restricted := atomPaletteAccess_restrictPair host pal F M charge ι colour blockOf₀ blockOf₁ drawLeft drawRight
    tie bt₀ bt₁ bridge tieId hbt₀ hbt₁ bridgeRead zero₀ zero₁ bridgeZero blockLocal₀ blockLocal₁ connL connR balL balR
    cable glue access recode hrecode c₀ c₁ e
  rw [hmatch] at restricted
  exact SymPlGH.Hardness.Ordinary.Quotient.atomPaletteAccess_of_pullback host P κ w fib hw restricted

end Access

end SymPlGH.Hardness.Ordinary
