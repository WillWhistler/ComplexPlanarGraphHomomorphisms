module

public import SymPlGH.Paper.Section37PhysicalGate
public import SymPlGH.Hardness.Ordinary.CableLiftAccess

/-!
# Lemma 37.3(a) on physical colours: access of a cable read on physical colours

§37.3, the cables of the network read on physical colours `C` with a class
map `cls : C → Cl` whose fibres all have `t` elements. The left gates are
stemmed by a stochastic label `T` supported on the fibres (for instance
`t⁻¹ J`), and the two roots of the compiled cable are pinned by probes glued
through the class indicator `J` at scale one. The pinned value at the classes
of `(c₀, c₁)` sums the pinned values at the `t²` physical pairs over them
(`rootedPairValue_fibres`); when the left signatures are constant on fibres
and the blocks of both strands factor through `cls`, each of these is the
Holant value of the palette restricted to the pair of blocks, so the query
returns `t²` times that value (`atomPaletteAccess_restrictPair_fibre`).

`PhysCableSetting` is the setting of a width-two cable on physical colours
with the tie `T` and the bridge `J`; `PhysLiftedAtom` adds to a lifted atom the
constancy of its table on fibres. `atomAccess_of_physLifted` gives atom access
from lifted atoms and a lifted identity, the answers recoded by the factor
`t⁻²`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.PhysicalCable

open SymPlGH.Statement SymPlGH.Bridge SymPlGH.Reduction.Exact SymPlGH.Complexity
open SymPlGH.Complexity.Structured SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments
open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles
open PlanarHom.Complexity PlanarHom.Complexity.MixedCode PlanarHom.FixedGadgetNetwork
open SymPlGH.HolantNetwork SymPlGH.Cable SymPlGH.MixedRootedPair PlanarHom.Fisher
open PlanarCounting.Statement (ExactFieldPresentation)
open PlanarHom.Boolean (Cube)
open scoped Classical BigOperators

section Fibres

variable {C I K : Type} [Fintype C] [Field K] {b : ℕ}

/-- **The pinned value at a pair of classes** is the sum of the pinned values
at the physical pairs over it. -/
theorem atPair_fibres (M : Fin b → Matrix C C K) (cls : C → I) (s : I × I) (g : MixedCode)
    (r₀ r₁ : Fin g.vertices) :
    atPair M cls cls s g r₀ r₁ =
      ∑ x ∈ Finset.univ.filter (fun x => cls x = s.1), ∑ y ∈ Finset.univ.filter (fun y => cls y = s.2),
        atPair M id id (x, y) g r₀ r₁ := by
  unfold atPair
  simp only [id]
  conv_rhs => arg 2; ext x; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  by_cases h₀ : cls (col r₀) = s.1
  · by_cases h₁ : cls (col r₁) = s.2
    · simp only [h₀, h₁, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (col r₀), Finset.sum_eq_single (col r₁)]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · intro hy; exact absurd (by simp [h₁]) hy
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        simp [Ne.symm hx]
      · intro hx; exact absurd (by simp [h₀]) hx
    · simp only [h₁, and_false, ↓reduceIte]
      symm
      apply Finset.sum_eq_zero
      intro x _
      apply Finset.sum_eq_zero
      intro y hy
      rw [ite_eq_right_iff]
      rintro ⟨-, rfl⟩
      exact absurd (Finset.mem_filter.mp hy).2 h₁
  · simp only [h₀, false_and, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y _
    rw [ite_eq_right_iff]
    rintro ⟨rfl, -⟩
    exact absurd (Finset.mem_filter.mp hx).2 h₀

theorem rootedPairValue_fibres (M : Fin b → Matrix C C K) (cls : C → I) (s : I × I)
    (input : (ℕ × ℕ) × MixedCode) :
    rootedPairValue M cls cls s input =
      ∑ x ∈ Finset.univ.filter (fun x => cls x = s.1), ∑ y ∈ Finset.univ.filter (fun y => cls y = s.2),
        rootedPairValue M id id (x, y) input := by
  unfold rootedPairValue
  split_ifs with h
  · exact atPair_fibres M cls s input.2 _ _
  · simp

/-- The class indicator scaled by `t⁻¹` is stochastic and supported on the
fibres when every fibre has `t` elements. -/
theorem stochastic_of_classScaled (cls : C → I) (t : ℕ) (rowCard : ∀ x, Fintype.card {y // cls y = cls x} = t)
    (ht : (t : K) ≠ 0) (T : Matrix C C K) (hT : ∀ x y, T x y = if cls x = cls y then (t : K)⁻¹ else 0) :
    (∀ x, ∑ y, T x y = 1) ∧ ∀ x y, T x y ≠ 0 → cls x = cls y := by
  refine ⟨fun x => ?_, fun x y hxy => ?_⟩
  · simp only [hT]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hc : (Finset.univ.filter (fun y => cls x = cls y)).card = t := by
      rw [← rowCard x, Fintype.card_subtype]
      congr 1
      ext y
      simp [eq_comm]
    rw [hc, mul_inv_cancel₀ ht]
  · by_contra hne
    exact hxy (by simp [hT, hne])

end Fibres

section Access

variable {h b D d' : ℕ} {C B₀ B₁ Cl : Type} [Fintype C] [Fintype Cl]

/-- **The palette of a pair of blocks of a width-two cable on physical
colours has access**: the left gates stemmed by a stochastic label on the
fibres of `cls`, the roots read through the class indicator `bridge`; the
query returns `t²` times the Holant value of the palette restricted to the
pair of blocks of the roots, recoded by `recode`. -/
theorem atomPaletteAccess_restrictPair_fibre (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁) (cls : C → Cl) (t : ℕ)
    (rowCard : ∀ x, Fintype.card {y // cls y = cls x} = t)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b)
    (tieRow : ∀ x, ∑ y, M tie x y = 1) (tieSupp : ∀ x y, M tie x y ≠ 0 → cls x = cls y)
    (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
    (bridgeRead : ∀ x y, M bridge x y = if cls x = cls y then 1 else 0)
    (block₀_cls : ∀ x y, cls x = cls y → blockOf₀ x = blockOf₀ y)
    (block₁_cls : ∀ x y, cls x = cls y → blockOf₁ x = blockOf₁ y)
    (zero₀ : charge bt₀ = 0) (zero₁ : charge bt₁ = 0) (bridgeZero : charge bridge = 0)
    (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₀ (colour (x p) 0) ≠ blockOf₀ (colour (x p') 0)) → σ.table x = 0)
    (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₁ (colour (x p) 1) ≠ blockOf₁ (colour (x p') 1)) → σ.table x = 0)
    (invL : ∀ (i : Fin pal.palette.left.length) (x x' : Fin (pal.palette.left.get i).arity → Fin D),
      (∀ p s, cls (colour (x p) s) = cls (colour (x' p) s)) →
        (pal.palette.left.get i).table x = (pal.palette.left.get i).table x')
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M)
    (recode : Program F.K pal.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding pal))
    (hrecode : ∀ x, recode.run ((t : F.K) ^ 2 * ι x) = x) (c₀ c₁ : C)
    (e : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
      (blockOf₀ c₀, blockOf₁ c₁)}) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host
      (restrictPresentation pal (fun y : B₀ × B₁ => y) (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1)))
        (blockOf₀ c₀, blockOf₁ c₁) e) := by
  obtain ⟨query⟩ := access
  have gate := cable_gateLeft pal drawLeft tie cls tieRow tieSupp invL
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
  have card : ∀ c : C, (Finset.univ.filter (fun x => cls x = cls c)).card = t := fun c => by
    rw [← Fintype.card_subtype]; exact rowCard c
  have value (input : PlaneInput palR) :
      rootedPairValue M cls cls (cls c₀, cls c₁) (transform input).val =
        (t : F.K) ^ 2 * ι (planarHolantTarget palR input) := by
    change rootedPairValue M cls cls (cls c₀, cls c₁) (W.run (lift input)) =
      (t : F.K) ^ 2 * ι (holant palR.palette input.val)
    rw [pairCableWriter_run, rootedPairValue_fibres]
    have each : ∀ x ∈ Finset.univ.filter (fun x => cls x = cls c₀),
        ∀ y ∈ Finset.univ.filter (fun y => cls y = cls c₁),
        rootedPairValue M id id (x, y)
            ((0, 1), pairCableGraph pal drawLeft drawRight tie bt₀ bt₁ 0 1 input.val) =
          ι (holant palR.palette input.val) := by
      intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      rw [pairCableValue_fibre pal drawLeft drawRight tie bt₀ bt₁ 0 1 blockOf₀ blockOf₁ hbt₀ hbt₁
        blockLocal₀ blockLocal₁ (by norm_num) input.val (lift input).property.1 gate x y,
        block₀_cls x c₀ hx', block₁_cls y c₁ hy']
      congr 1
      rw [← restrictBlock_pair]
      exact (holant_restrictDomain (fun y : B₀ × B₁ => y)
        (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1)))
        (blockOf₀ c₀, blockOf₁ c₁) e pal.palette input.val (lift input).property.1).symm
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => each x hx y hy]
    simp only [Finset.sum_const, card, nsmul_eq_mul]
    ring
  let pars : ProgramParsimonious (planeInputBitEncoding palR) (SymPlGH.BitEncoding.restrict enc sgood)
      (fun input => (t : F.K) ^ 2 * ι (planarHolantTarget palR input))
      (fun p => rootedPairValue M cls cls (cls c₀, cls c₁) p.val) :=
    { transformProgram := prog
      correct := fun input => value input }
  let q1 := (ProgramRecovery.ofParsimonious (numberFieldEncoding F.planarHomBasis).toFinEncoding
    pars).toStructuredFiniteQuery 0
  have q1' := (q1.postprocessSource recode).changeSemantics
    (source' := planarHolantTarget palR) (funext fun input => hrecode _) rfl
  let q2 := rootedPairMixedFiniteQueryOn sgood (fun _ hp => hp.1.pairValid) F.planarHomBasis M cls cls
    bridge bridge 1 1 one_ne_zero one_ne_zero bridgeRead bridgeRead (cls c₀, cls c₁) good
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
drawn with cables of width two on physical colours**: the palette of the pair
of blocks of `(c₀, c₁)` is the pullback of `P` along `κ` with fibres of size
`w`. -/
theorem atomPaletteAccess_of_pairCableLift_fibre {m : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (pal : SymPlGH.Statement.Presentation D) (P : SymPlGH.Statement.Presentation m)
    (F : ExactFieldPresentation)
    (M : Fin b → Matrix C C F.K) (charge : Fin b → ℤ) (ι : pal.K →+* F.K) (colour : Fin D ≃ (Fin 2 → C))
    (blockOf₀ : C → B₀) (blockOf₁ : C → B₁) (cls : C → Cl) (t : ℕ)
    (rowCard : ∀ x, Fintype.card {y // cls y = cls x} = t)
    (drawLeft : ∀ i : Fin pal.palette.left.length, CableDrawing 2 ι M colour false (pal.palette.left.get i))
    (drawRight : ∀ i : Fin pal.palette.right.length, CableDrawing 2 ι M colour true (pal.palette.right.get i))
    (tie bt₀ bt₁ bridge : Fin b)
    (tieRow : ∀ x, ∑ y, M tie x y = 1) (tieSupp : ∀ x y, M tie x y ≠ 0 → cls x = cls y)
    (hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0)
    (hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0)
    (bridgeRead : ∀ x y, M bridge x y = if cls x = cls y then 1 else 0)
    (block₀_cls : ∀ x y, cls x = cls y → blockOf₀ x = blockOf₀ y)
    (block₁_cls : ∀ x y, cls x = cls y → blockOf₁ x = blockOf₁ y)
    (zero₀ : charge bt₀ = 0) (zero₁ : charge bt₁ = 0) (bridgeZero : charge bridge = 0)
    (blockLocal₀ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₀ (colour (x p) 0) ≠ blockOf₀ (colour (x p') 0)) → σ.table x = 0)
    (blockLocal₁ : ∀ σ ∈ pal.palette.left ++ pal.palette.right, ∀ x : Fin σ.arity → Fin D,
      (∃ p p', blockOf₁ (colour (x p) 1) ≠ blockOf₁ (colour (x p') 1)) → σ.table x = 0)
    (invL : ∀ (i : Fin pal.palette.left.length) (x x' : Fin (pal.palette.left.get i).arity → Fin D),
      (∀ p s, cls (colour (x p) s) = cls (colour (x' p) s)) →
        (pal.palette.left.get i).table x = (pal.palette.left.get i).table x')
    (connL : ∀ i, DrawingConn (drawLeft i).graph) (connR : ∀ i, DrawingConn (drawRight i).graph)
    (balL : ∀ i, (drawLeft i).Balanced charge (charge tie))
    (balR : ∀ i, (drawRight i).Balanced charge (charge tie))
    (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (access : BinaryPaletteAccessOn (UndirectedPlaneValid charge) host F M)
    (recode : Program F.K pal.K (numberFieldEncoding F.planarHomBasis).toFinEncoding (valueBitEncoding pal))
    (hrecode : ∀ x, recode.run ((t : F.K) ^ 2 * ι x) = x) (c₀ c₁ : C)
    (e : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
      (blockOf₀ c₀, blockOf₁ c₁)})
    (κ : Fin d' → Fin m) (w : ℕ) (fib : ∀ j, Fintype.card {i // κ i = j} = w) (hw : (w : P.K) ≠ 0)
    (hmatch : restrictPresentation pal (fun y : B₀ × B₁ => y)
      (fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) (blockOf₀ c₀, blockOf₁ c₁) e =
        SymPlGH.Hardness.Ordinary.Quotient.pullbackPresentation P κ w) :
    SymPlGH.Hardness.Sorted.AtomPaletteAccess host P := by
  have restricted := atomPaletteAccess_restrictPair_fibre host pal F M charge ι colour blockOf₀ blockOf₁ cls t
    rowCard drawLeft drawRight tie bt₀ bt₁ bridge tieRow tieSupp hbt₀ hbt₁ bridgeRead block₀_cls block₁_cls
    zero₀ zero₁ bridgeZero blockLocal₀ blockLocal₁ invL connL connR balL balR cable glue access recode hrecode
    c₀ c₁ e
  rw [hmatch] at restricted
  exact SymPlGH.Hardness.Ordinary.Quotient.atomPaletteAccess_of_pullback host P κ w fib hw restricted

end Access

section Setting

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- **A cable drawn with width two on physical colours**: binary labels on a
colour type `C` with undirected access to the host, a class map `cls` with
fibres of `t` elements, a stem `tie` that is stochastic and supported on the
fibres, block ties of two block functions factoring through `cls`, the class
indicator `bridge`, and the pair of blocks of the cable, whose coloured pairs
`emb` are read by a cube label `κ` with fibres of equal size `w`. -/
structure PhysCableSetting {h : ℕ} (host : SymPlGH.GHStatement.Presentation h) (F : ExactFieldPresentation)
    (e : ℕ) where
  C : Type
  [fin : Fintype C]
  Cl : Type
  [clFin : Fintype Cl]
  cls : C → Cl
  t : ℕ
  rowCard : ∀ x, Fintype.card {y // cls y = cls x} = t
  ht : (t : F.K) ≠ 0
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
  tieRow : ∀ x, ∑ y, M tie x y = 1
  tieSupp : ∀ x y, M tie x y ≠ 0 → cls x = cls y
  hbt₀ : ∀ x y, M bt₀ x y = if blockOf₀ x = blockOf₀ y then 1 else 0
  hbt₁ : ∀ x y, M bt₁ x y = if blockOf₁ x = blockOf₁ y then 1 else 0
  bridgeRead : ∀ x y, M bridge x y = if cls x = cls y then 1 else 0
  block₀_cls : ∀ x y, cls x = cls y → blockOf₀ x = blockOf₀ y
  block₁_cls : ∀ x y, cls x = cls y → blockOf₁ x = blockOf₁ y
  zero₀ : charge bt₀ = 0
  zero₁ : charge bt₁ = 0
  bridgeZero : charge bridge = 0
  c₀ : C
  c₁ : C
  D : ℕ
  colour : Fin D ≃ (Fin 2 → C)
  d' : ℕ
  emb : Fin d' ≃ {x : Fin D // (fun y : B₀ × B₁ => y) ((fun x => (blockOf₀ (colour x 0), blockOf₁ (colour x 1))) x) =
    (blockOf₀ c₀, blockOf₁ c₁)}
  κ : Fin d' → Cube e
  w : ℕ
  fib : ∀ z, Fintype.card {i // κ i = z} = w
  hw : (w : F.K) ≠ 0

attribute [instance] PhysCableSetting.fin PhysCableSetting.clFin

/-- **A lifted atom on physical colours**: a signature on the coloured pairs
of arity `n`, drawn with cables of width two, constant on the fibres of `cls`
strandwise, vanishing off the blocks on both strands, and equal to
`w^{-n} f(κ ·)` on the coloured pairs of the cable. -/
structure PhysLiftedAtom (S : PhysCableSetting host F e) (n : ℕ) (f : Cycles.Tensor e) where
  table : (Fin n → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour false ⟨n, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  inv : ∀ x x' : Fin n → Fin S.D, (∀ p s, S.cls (S.colour (x p) s) = S.cls (S.colour (x' p) s)) →
    table x = table x'
  local₀ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin n → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin n → Fin S.d', F.complexEmbedding (table fun j => (S.emb (y j)).val) =
    ((S.w : ℂ)⁻¹) ^ n * f (List.ofFn fun j => S.κ (y j))

/-- **A lifted identity on physical colours**: the identity binary on the
right, lifted in the same way. -/
structure PhysLiftedIdentity (S : PhysCableSetting host F e) where
  table : (Fin 2 → Fin S.D) → F.K
  draw : CableDrawing 2 (RingHom.id F.K) S.M S.colour true ⟨2, table⟩
  conn : DrawingConn draw.graph
  bal : draw.Balanced S.charge (S.charge S.tie)
  local₀ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₀ (S.colour (x p) 0) ≠ S.blockOf₀ (S.colour (x p') 0)) →
    table x = 0
  local₁ : ∀ x : Fin 2 → Fin S.D, (∃ p p', S.blockOf₁ (S.colour (x p) 1) ≠ S.blockOf₁ (S.colour (x p') 1)) →
    table x = 0
  restrict : ∀ y : Fin 2 → Fin S.d', table (fun j => (S.emb (y j)).val) = if S.κ (y 0) = S.κ (y 1) then 1 else 0

/-- **Atom access from lifted atoms on physical colours** (§37.3): if every
atom reading of `pal` has a lifted atom and the identity a lifted identity,
every palette of atom readings with identities on the right has access, given
the plane statements for two roots. -/
theorem atomAccess_of_physLifted (cable : PairCableCofacial) (glue : PairGlueCofacial)
    (S : PhysCableSetting host F e) (pal : ℕ → Set (Cycles.Tensor e))
    (atoms : ∀ {n : ℕ} {f : Cycles.Tensor e}, AtomTensor pal n f → PhysLiftedAtom S n f)
    (ident : PhysLiftedIdentity S) {d : ℕ} (cube : Fin d ≃ Cube e) :
    AtomAccess host F pal cube := by
  intro pal' hleft hright
  have hl : ∀ i : Fin pal'.left.length, ∃ f : Cycles.Tensor e,
      AtomTensor pal (pal'.left.get i).arity f ∧
        ∀ l : List (Cube e), l.length = (pal'.left.get i).arity →
          f l = signatureTensor F.complexEmbedding cube (pal'.left.get i) l :=
    fun i => hleft _ (List.get_mem _ _)
  choose f hf hfv using hl
  let lift (i : Fin pal'.left.length) : PhysLiftedAtom S (pal'.left.get i).arity (f i) := atoms (hf i)
  let Lpal : Palette F.K S.D :=
    ⟨List.ofFn fun i => ⟨(pal'.left.get i).arity, (lift i).table⟩,
      pal'.right.map fun _ => ⟨2, ident.table⟩⟩
  let L : SymPlGH.Statement.Presentation S.D := exactPresentation F Lpal
  have getL : ∀ i : Fin L.palette.left.length,
      L.palette.left.get i = ⟨(pal'.left.get (Fin.cast List.length_ofFn i)).arity,
        (lift (Fin.cast List.length_ofFn i)).table⟩ :=
    fun i => List.get_ofFn _ i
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
  have invL : ∀ (i : Fin L.palette.left.length) (x x' : Fin (L.palette.left.get i).arity → Fin S.D),
      (∀ p s, S.cls (S.colour (x p) s) = S.cls (S.colour (x' p) s)) →
        (L.palette.left.get i).table x = (L.palette.left.get i).table x' := by
    intro i
    have key : ∀ σ ∈ L.palette.left, ∀ x x' : Fin σ.arity → Fin S.D,
        (∀ p s, S.cls (S.colour (x p) s) = S.cls (S.colour (x' p) s)) → σ.table x = σ.table x' := by
      intro σ hσ x x' hx
      obtain ⟨j, rfl⟩ := memL σ hσ
      exact (lift j).inv x x' hx
    exact key _ (List.get_mem _ _)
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
  let scale : F.K →ₗ[ℚ] F.K := LinearMap.mulLeft ℚ (((S.t : F.K) ^ 2)⁻¹)
  let recode : Program F.K L.K (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
      (valueBitEncoding L) :=
    (Program.ofPolytime L.bitEncoding (valueBitEncoding L) id (coordinates_to_bitized_value_polytime L)).comp
      (Program.ofPolytime (PlanarHom.Complexity.numberFieldEncoding F.planarHomBasis).toFinEncoding
        L.bitEncoding scale
        (PlanarHomFieldAnswerRecode.source_to_presentation_bits F.planarHomBasis L scale))
  have hrecode : ∀ x, recode.run ((S.t : F.K) ^ 2 * (RingHom.id F.K) x) = x := fun x => by
    simp only [recode, Program.comp_run, Program.ofPolytime_run]
    show ((S.t : F.K) ^ 2)⁻¹ * ((S.t : F.K) ^ 2 * x) = x
    rw [inv_mul_cancel_left₀ (pow_ne_zero 2 S.ht)]
  exact atomPaletteAccess_of_pairCableLift_fibre host L (exactPresentation F pal') F S.M S.charge (RingHom.id F.K)
    S.colour S.blockOf₀ S.blockOf₁ S.cls S.t S.rowCard drawLeft drawRight S.tie S.bt₀ S.bt₁ S.bridge S.tieRow
    S.tieSupp S.hbt₀ S.hbt₁ S.bridgeRead S.block₀_cls S.block₁_cls S.zero₀ S.zero₁ S.bridgeZero local₀ local₁
    invL (fun i => castCable_conn _ _ (lift _).conn) (fun i => castCable_conn _ _ ident.conn)
    (fun i => castCable_balanced _ _ _ _ (lift _).bal) (fun i => castCable_balanced _ _ _ _ ident.bal)
    cable glue S.access recode hrecode S.c₀ S.c₁ S.emb κ'' S.w fib (by exact_mod_cast S.hw)
    hmatch

end Setting

end SymPlGH.Paper.PhysicalCable
