module

public import SymPlGH.Paper.Section37ModulusPrintedLift

/-!
# The modulus does not depend on the bits: Lemma 37.3(a) for networks on indices

* `pairLift`: the lifted atom on the physical colours of a function of two cables realised by a
  network on indices (`PrintedNetwork`), its closed components deleted and their value carried by a
  loop, its vertices read at their degrees by loads at one end of each, its consecutive marked
  vertices joined by the pair `P₊`, `P₋`.
* `modulus_const_printed`: **Lemma 37.3(a)**.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments PlanarCounting.Statement
open SymPlGH.GHStatement SymPlGH.Drawn SymPlGH.HolantNetwork SymPlGH.Cable SymPlGH.Paper.PhysicalCable
open scoped ComplexConjugate

section Pair

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The relabelling of the labels of a network into a larger family. -/
def relabelNet {m m' : ℕ} (ι : Fin m → Fin m') : Fin (m + 2) → Fin (m' + 2) :=
  Fin.addCases (fun j => Fin.castAdd 2 (ι j)) (fun i => Fin.natAdd m' i)

theorem printedValue_relabelNet {m m' n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    {R' : Fin m' → Matrix (Fin L.order) (Fin L.order) Qbar} (ι : Fin m → Fin m') (hι : ∀ j, R' (ι j) = R j)
    (g : Gadget (m + 2) n) (moment : g.V → Option ℕ) (x : Fin n → Fin L.order) :
    printedValue L R' (relabelGadget g (relabelNet ι)) moment x = printedValue L R g moment x := by
  simp only [printedValue, relabelGadget, relabelNet, netMatrix_relabel ι hι]

theorem hEnds_relabelNet {m m' n : ℕ} (ι : Fin m → Fin m') (g : Gadget (m + 2) n) (w : Fin n ⊕ g.V) :
    hEnds (relabelGadget g (relabelNet ι)) w = hEnds g w := by
  simp only [hEnds, relabelGadget, relabelNet, isH_relabel]

theorem pairHpm {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    (x y : Fin q) :
    PL.M (PL.load (Fin.natAdd m 0) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩) x y *
      PL.M (PL.load (Fin.natAdd m 1) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩) x y = 1 := by
  apply PL.F.complexEmbedding.injective
  rw [map_mul, PL.loadRead, PL.loadRead, physMatrix_hp, physMatrix_hm, map_one]
  have hx := phase_ne_zero P L x
  have hy := phase_ne_zero P L y
  have hu := core_unimodular (L := L) (L.rowClass x) (L.rowClass y)
  simp only [pow_zero, mul_zero, one_mul]
  field_simp
  linear_combination hu

/-- The physical network of a function of two cables realised by a network on indices. -/
def pairGadget {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    {m₀ : ℕ} (net : Gadget (m₀ + 2) 4) (ι : Fin m₀ → Fin m)
    (ℓ : (relabelGadget (liveGadget net) (relabelNet ι)).E ⊕ (relabelGadget (liveGadget net) (relabelNet ι)).E →
      Fin L.period) (iτ : Fin m) : Gadget PL.nb 4 :=
  pairUp (PL.load (Fin.natAdd m 0) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩)
    (PL.load (Fin.natAdd m 1) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩) (lab0 PL iτ)
    (physGadget L PL (relabelGadget (liveGadget net) (relabelNet ι)) ℓ)

open scoped Classical in
theorem pairGadget_value {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    {m₀ : ℕ} {R₀ : Fin m₀ → Matrix (Fin L.order) (Fin L.order) Qbar} (net : Gadget (m₀ + 2) 4)
    (moment : net.V → Option ℕ) (ι : Fin m₀ → Fin m) (hι : ∀ j, R (ι j) = R₀ j)
    (ℓ : (relabelGadget (liveGadget net) (relabelNet ι)).E ⊕ (relabelGadget (liveGadget net) (relabelNet ι)).E →
      Fin L.period)
    (hport : ∀ p, physExp (relabelGadget (liveGadget net) (relabelNet ι)) (fun h => (ℓ h).val) (.inl p) ≡ 0
      [ZMOD L.period])
    (hinner : ∀ v, physExp (relabelGadget (liveGadget net) (relabelNet ι)) (fun h => (ℓ h).val) (.inr v) ≡
      ((moment v.1).elim 0 id : ℕ) [ZMOD L.period])
    (iτ : Fin m) (τ σ : ℂ) (readτ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iτ u v) = if u = v then τ else 0)
    (hσ : ∀ x, printedValue L R₀ net moment x =
      σ * printedValue L R₀ (liveGadget net) (fun v => moment v.1) x)
    (hτ : τ * (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v : (liveGadget net).V => moment v.1 = none)).card = σ)
    (y : Fin 4 → Fin q) :
    PL.F.complexEmbedding ((pairGadget PL net ι ℓ iτ).value PL.M y) =
      printedValue L R₀ net moment (L.rowClass ∘ y) := by
  rw [pairGadget, pairUp_value _ _ _ _ _ (pairHpm PL), map_mul,
    physGadget_value L PL (relabelGadget (liveGadget net) (relabelNet ι)) (fun v => moment v.1) ℓ hport hinner y,
    load_read0, readτ]
  simp only [ite_true]
  erw [printedValue_relabelNet ι hι (liveGadget net) (fun v => moment v.1)]
  rw [hσ, ← hτ]
  ring

end Pair

section PairLift

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem physPins_two (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin q))) :
    strandPins (physColour q) false x =
      ![physColour q (x 0) 0, physColour q (x 0) 1, physColour q (x 1) 0, physColour q (x 1) 1] := by
  funext t; fin_cases t <;> rfl

theorem cableAt_phys (C : SeparatedChart P L X) (b : Cable C) (x : Fin (Fintype.card (Fin 2 → Fin q)))
    (hx : PhysInCable C b x) :
    cableAt C (L.rowClass (physColour q x 0)) (L.rowClass (physColour q x 1)) =
      ((b.1, b.2.1, (C.label (L.rowClass (physColour q x 0))).2.2.1), b.2.2) := by
  rw [physInCable_iff] at hx
  simp only [baseBlock, tagBlock, Prod.mk.injEq] at hx
  simp [cableAt, hx.1.1, hx.1.2, hx.2]

variable (C : SeparatedChart P L X) {F : CableArg C → CableArg C → ℂ} (N : PrintedNetwork C F)
  {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
  (pi : PhysIndex C R) (b : Cable C) (ι : Fin N.m → Fin m)
  (ℓ : (relabelGadget (liveGadget N.net) (relabelNet ι)).E ⊕
    (relabelGadget (liveGadget N.net) (relabelNet ι)).E → Fin L.period) (iτ : Fin m)

open scoped Classical in
theorem pairTable (hι : ∀ j, R (ι j) = N.R j)
    (hport : ∀ p, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inl p) ≡ 0
      [ZMOD L.period])
    (hinner : ∀ v, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inr v) ≡
      ((N.moment v.1).elim 0 id : ℕ) [ZMOD L.period])
    (τ σ : ℂ) (readτ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iτ u v) = if u = v then τ else 0)
    (hσ : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x)
    (hτ : τ * (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card = σ)
    (x : Fin 2 → Fin (Fintype.card (Fin 2 → Fin q))) :
    PL.F.complexEmbedding ((pairGadget PL N.net ι ℓ iτ).value PL.M (strandPins (physColour q) false x)) =
      (N.c : ℂ) * F (cableAt C (L.rowClass (physColour q (x 0) 0)) (L.rowClass (physColour q (x 0) 1)))
        (cableAt C (L.rowClass (physColour q (x 1) 0)) (L.rowClass (physColour q (x 1) 1))) := by
  classical
  rw [pairGadget_value PL N.net N.moment ι hι ℓ hport hinner iτ τ σ readτ hσ hτ _, physPins_two,
    ← N.value]
  congr 1
  funext t
  fin_cases t <;> rfl

/-- The weight `v(s) = w √c u(s)` of the binary of a function of two cables. -/
def pairWeight (C : SeparatedChart P L X) (c : ℚ) (u : Cube C.e → ℝ) (x : PlanarHom.Boolean.Cube C.e) : ℝ :=
  ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℝ) * Real.sqrt c * u (toZ x)

/-- The binary `v(s) v(s')`. -/
def pairTensor (C : SeparatedChart P L X) (c : ℚ) (u : Cube C.e → ℝ) : Hardness.Sorted.Cycles.Tensor C.e :=
  fun l => ((pairWeight C c u (l.getD 0 Hardness.Sorted.Cycles.cube0) *
    pairWeight C c u (l.getD 1 Hardness.Sorted.Cycles.cube0) : ℝ) : ℂ)

open scoped Classical in
/-- **The lifted atom on the physical colours of a function of two cables realised by a network on
indices**, equal on the cables over the triple `b` to `u(s) u(s')`: the binary `v(s) v(s')` with
`v = w √c u`, `w` the multiplicity of the physical cable. -/
def pairLift (hF : SupportedOnTriples C F) (hι : ∀ j, R (ι j) = N.R j)
    (hport : ∀ p, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inl p) ≡ 0
      [ZMOD L.period])
    (hinner : ∀ v, physExp (relabelGadget (liveGadget N.net) (relabelNet ι)) (fun h => (ℓ h).val) (.inr v) ≡
      ((N.moment v.1).elim 0 id : ℕ) [ZMOD L.period])
    (τ σ : ℂ) (readτ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iτ u v) = if u = v then τ else 0)
    (hσ : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x)
    (hτ : τ * (L.rowSize : ℂ) ^ (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card = σ)
    (u : Cube C.e → ℝ)
    (hu : ∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') :
    PhysLiftedAtom (physSetting C PL pi b) 2 (pairTensor C N.c u) where
  table x := (pairGadget PL N.net ι ℓ iτ).value PL.M (strandPins (physColour q) false x)
  draw := (pairGadget PL N.net ι ℓ iτ).toCable false _ rfl fun _ => rfl
  conn := toCable_conn _ _ _ rfl _ (pairUp_conn _ _ _ _ (liveGadget_portConnected N.net))
  bal := toCable_balanced _ _ _ rfl _ _ _ (tallied_zero _)
  inv x x' h := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x,
      pairTable C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x']
    simp only [show ∀ p s, L.rowClass (physColour q (x p) s) = L.rowClass (physColour q (x' p) s) from h]
  local₀ x hx := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x, map_zero]
    exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_base h))
  local₁ x hx := by
    apply PL.F.complexEmbedding.injective
    rw [pairTable C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ x, map_zero]
    exact mul_eq_zero_of_right _ (hF _ _ fun h => fin2_ne hx (triple_cableAt_tag h))
  restrict y := by
    rw [pairTable C N PL ι ℓ iτ hι hport hinner τ σ readτ hσ hτ _]
    rw [cableAt_phys C b _ ((physSetting C PL pi b).emb (y 0)).2,
      cableAt_phys C b _ ((physSetting C PL pi b).emb (y 1)).2, hu]
    have hk : ∀ j, toZ ((physSetting C PL pi b).κ (y j)) =
        (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y j)).val 0))).2.2.1 := by
      intro j
      simp only [physSetting, physBits, toZ_ofZ]
      rfl
    simp only [pairTensor, pairWeight, List.ofFn_succ, List.ofFn_zero, List.getD_cons_zero,
      List.getD_cons_succ, hk]
    rw [show ((physSetting C PL pi b).w : ℂ) = ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℂ) from rfl]
    have hw : ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos; have h3 := L.rowSize_pos
      exact_mod_cast (show fibreSize C * L.rowSize ^ 2 ≠ 0 by unfold fibreSize; positivity)
    have hsq : (Real.sqrt N.c : ℂ) * Real.sqrt N.c = (N.c : ℂ) := by
      have := Real.mul_self_sqrt (show (0 : ℝ) ≤ N.c by exact_mod_cast N.c_pos.le)
      exact_mod_cast this
    have hf : (fibreSize C : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos
      exact_mod_cast (show fibreSize C ≠ 0 by unfold fibreSize; positivity)
    have ht : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    push_cast
    field_simp
    linear_combination (-(u (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y 0)).val 0))).2.2.1 *
      u (C.label (L.rowClass (physColour q ((physSetting C PL pi b).emb (y 1)).val 0))).2.2.1) : ℂ) * hsq

end PairLift

/-! ### The component test from atom access -/

section Test

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Paper.ComponentTestSeveral
open SymPlGH.IsingProbes SymPlGH.TwoSorted SymPlGH.MixedTriangles SymPlGH.Core SymPlGH

variable {h e : ℕ} {host : SymPlGH.GHStatement.Presentation h} {F : ExactFieldPresentation}

/-- A lifted atom on the physical colours depends on its tensor only through the lists of its
arity. -/
def physLiftedAtom_congr {S : PhysCableSetting host F e} {n : ℕ} {f g : Cycles.Tensor e}
    (A : PhysLiftedAtom S n f)
    (hfg : ∀ l : List (PlanarHom.Boolean.Cube e), l.length = n → f l = g l) : PhysLiftedAtom S n g where
  table := A.table
  draw := A.draw
  conn := A.conn
  bal := A.bal
  inv := A.inv
  local₀ := A.local₀
  local₁ := A.local₁
  restrict y := by rw [A.restrict y, hfg _ (List.length_ofFn)]

/-- The values of a lifted atom on the physical colours lie in the field of the setting. -/
theorem physLiftedAtom_mem_coeffField {S : PhysCableSetting host F e} {n : ℕ} {f : Cycles.Tensor e}
    (A : PhysLiftedAtom S n f) (l : List (PlanarHom.Boolean.Cube e)) (hl : l.length = n) :
    f l ∈ coeffField F := by
  have hsurj : ∀ z, ∃ i, S.κ i = z := by
    intro z
    by_contra hz
    push Not at hz
    have h0 : Fintype.card {i // S.κ i = z} = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun i => hz i.1 i.2⟩
    rw [S.fib z] at h0
    exact S.hw (by rw [h0]; simp)
  choose sec hsec using hsurj
  let y : Fin n → Fin S.d' := fun j => sec (l.get ⟨j, by omega⟩)
  have hy : List.ofFn (fun j => S.κ (y j)) = l := by
    apply List.ext_get (by simp [hl])
    intro j h1 h2
    simp [y, hsec]
  have hr := A.restrict y
  rw [hy] at hr
  have hwn : S.w ≠ 0 := fun h0 => S.hw (by rw [h0]; simp)
  have hwc : (S.w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hwn
  refine ⟨(S.w : F.K) ^ n * A.table (fun j => (S.emb (y j)).val), ?_⟩
  rw [map_mul, map_pow, map_natCast, hr, ← mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hwc), one_mul]

/-- **A nonnegative unary with atom access is constant**: the conclusion (iii) of the component
test, for a palette with atom access to a host that is not `#P`-hard, given a limit of its gadget
values with two legs that is an Ising product with couplings strictly between `0` and `1`. -/
theorem const_of_atomAccess (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hS : ∀ z ∈ coeffField F, conj z ∈ coeffField F) (pal : ℕ → Set (Cycles.Tensor e))
    (access : AtomAccess host F pal (Fintype.equivFin (PlanarHom.Boolean.Cube e)).symm)
    (hpal : ∀ {n : ℕ} {f : Cycles.Tensor e}, f ∈ pal n → ∀ l : List (PlanarHom.Boolean.Cube e), l.length = n →
      f l ∈ coeffField F)
    (T : CubeMatrix e F.K) (member : T ∈ frameZero F pal)
    (r : Fin e → ℝ) (strict : ∀ i, 0 < r i ∧ r i < 1)
    (read : ∀ x y, F.complexEmbedding (T x y) = (PlanarHom.Boolean.tensor r x y : ℂ))
    (u : PlanarHom.Boolean.Cube e → ℝ) (nonneg : ∀ x, 0 ≤ u x)
    (hu : (fun l : List (PlanarHom.Boolean.Cube e) => ((u (l.getD 0 cube0) * u (l.getD 1 cube0) : ℝ) : ℂ)) ∈ pal 2) :
    ∀ x y, u x = u y := by
  let _ : CharZero F.K := F.charZero
  by_cases zero : u = 0
  · intro x y; simp [zero]
  let cube : Fin (Fintype.card (PlanarHom.Boolean.Cube e)) ≃ PlanarHom.Boolean.Cube e :=
    (Fintype.equivFin (PlanarHom.Boolean.Cube e)).symm
  have half := uniformHalf_mem_frameZero F pal T member r strict read
  obtain ⟨g, group, frame, -, same⟩ := exists_frame_frameZero F pal half
    (chart_frameZero_of_atoms host nonhard F pal cube (Writer.graphHolantWriter F cube)
      access hS hpal half)
  have values := hpal hu
  choose A hA using fun x y => values [x, y] rfl
  have mem : (Matrix.of fun x y => A x y) ∈ frameZero F pal :=
    mem_frameZero_of_genPal (GenPal.atom hu) fun x y => by rw [Matrix.of_apply, hA x y]
  exact const_of_frame frame (same ▸ mem) u (fun x y => by simp [hA x y]) nonneg zero

end Test

/-! ### The labels of the drawn networks of the cable setting -/

section Pre

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
variable (C : SeparatedChart P L X) {mlb : ℕ} {Rlb : Fin mlb → Matrix (Fin L.order) (Fin L.order) Qbar}
  (Lb : ChartLabels L Rlb) {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}

/-- The labels of the cable setting with physical counterparts: `H`, `H̄` and the named matrices. -/
def stockSet : Set (Fin Lb.nb) := {l | l = Lb.hp ∨ l = Lb.hm ∨ ∃ j, Lb.lab j = l}

open scoped Classical in
/-- The physical counterpart of a label of the cable setting. -/
def preLb (jmap : Fin mlb → Fin m) : Fin Lb.nb → Fin (m + 2) := fun l =>
  if l = Lb.hp then Fin.natAdd m 0 else if l = Lb.hm then Fin.natAdd m 1 else
    if h : ∃ j, Lb.lab j = l then Fin.castAdd 2 (jmap h.choose) else 0

theorem preLb_spec (jmap : Fin mlb → Fin m) (hj : ∀ j, R (jmap j) = Rlb j) (l : Fin Lb.nb)
    (hl : l ∈ stockSet Lb) :
    (∀ a a', netMatrix L R (preLb Lb jmap l) a a' = Lb.F.complexEmbedding (Lb.M l a a')) ∧
      netCharge m (preLb Lb jmap l) = Lb.charge l := by
  classical
  have hpm : Lb.hp ≠ Lb.hm := fun h => by have := Lb.hpCharge; rw [h, Lb.hmCharge] at this; omega
  have hlp : ∀ j, Lb.lab j ≠ Lb.hp := fun j h => by have := Lb.labCharge j; rw [h, Lb.hpCharge] at this; omega
  have hlm : ∀ j, Lb.lab j ≠ Lb.hm := fun j h => by have := Lb.labCharge j; rw [h, Lb.hmCharge] at this; omega
  rcases hl with rfl | rfl | ⟨j, rfl⟩
  · simp only [preLb, ite_true]
    refine ⟨fun a a' => ?_, ?_⟩
    · simp [netMatrix, Lb.hpRead]
    · simp [netCharge, Lb.hpCharge]
  · simp only [preLb, Ne.symm hpm, ite_false, ite_true]
    refine ⟨fun a a' => ?_, ?_⟩
    · simp [netMatrix, Lb.hmRead]
    · simp [netCharge, Lb.hmCharge]
  · have h : ∃ j', Lb.lab j' = Lb.lab j := ⟨j, rfl⟩
    simp only [preLb, hlp j, hlm j, ite_false, h, dite_true]
    refine ⟨fun a a' => ?_, ?_⟩
    · simp only [netMatrix, Fin.addCases_left, Matrix.map_apply, hj]
      have := Lb.labRead h.choose a a'
      rw [h.choose_spec] at this
      exact this.symm
    · simp [netCharge, Lb.labCharge]

theorem kindsIn_cross (s : Fin 4 → Fin Lb.nb) (hs : ∀ j, s j ∈ stockSet Lb) :
    KindsIn (stockSet Lb) (crossGadget Lb s) := by
  have hp : Lb.hp ∈ stockSet Lb := Or.inl rfl
  have hm : Lb.hm ∈ stockSet Lb := Or.inr (Or.inl rfl)
  unfold crossGadget squareGadget spokeStep squareCore
  repeat (first | exact hs _ | exact hp | exact hm | apply kindsIn_adj | apply kindsIn_rot |
    apply kindsIn_edge | exact ⟨0, by omega⟩)

theorem lab_mem (j : Fin mlb) : Lb.lab j ∈ stockSet Lb := Or.inr (Or.inr ⟨j, rfl⟩)

theorem kindsIn_ising (ii : IsingIndex C Rlb) : KindsIn (stockSet Lb) (isingGadget C Lb ii) :=
  kindsIn_cross Lb _ (fun j => by fin_cases j <;> exact lab_mem Lb _)

theorem kindsIn_identity (bi : BasicIndex C Rlb) : KindsIn (stockSet Lb) (identityGadget C Lb bi) := by
  unfold identityGadget
  exact kindsIn_rot (kindsIn_cross Lb _ (fun j => by fin_cases j <;> exact lab_mem Lb _))

theorem kindsIn_path (z : Fin mlb) : KindsIn (stockSet Lb) (pathGadget (Lb.lab z)) := by
  unfold pathGadget
  repeat (first | exact lab_mem Lb _ | apply kindsIn_adj | apply kindsIn_edge | exact ⟨0, by omega⟩)

theorem kindsIn_eq3 (ei : Eq3Index C Rlb) : KindsIn (stockSet Lb) (eq3Gadget C Lb ei) := by
  have hI := kindsIn_identity C Lb ei.toBasicIndex
  have hL : KindsIn (stockSet Lb) (eq3Left C Lb ei) := by
    unfold eq3Left
    exact kindsIn_rot (kindsIn_rot (kindsIn_rot (kindsIn_adj (kindsIn_bare (kindsIn_rot
      (kindsIn_adj (kindsIn_rot (kindsIn_bare hI)) (lab_mem Lb _)))) (lab_mem Lb _))))
  unfold eq3Gadget
  exact kindsIn_seam (a := 4) (k := 2) (c := 2) hL hI

end Pre

/-! ### Lemma 37.3(a) -/

section Main

open SymPlGH.Hardness.Sorted SymPlGH.Hardness.Sorted.Cycles SymPlGH.Paper.ComponentTestSeveral

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem qbar_scalar_read {z : ℂ} (hz : IsAlgebraic ℚ z) : ∃ γ : Qbar,
    ∀ u v : Fin L.order, SymPlGH.Bridge.qbarComplexEmbedding
      ((γ • (1 : Matrix (Fin L.order) (Fin L.order) Qbar)) u v) = if u = v then z else 0 := by
  obtain ⟨γ, hγ⟩ := exists_qbar_reading hz
  exact ⟨γ, fun u v => by by_cases h : u = v <;> simp [h, hγ]⟩

theorem isAlgebraic_natPow_inv (t k : ℕ) : IsAlgebraic ℚ (((t : ℂ) ^ k)⁻¹) :=
  ((isAlgebraic_nat' t).pow k).inv

open scoped Classical in
/-- **Lemma 37.3(a)** (the modulus does not depend on the bits). Suppose that the problem is not
`#P`-hard, and let `N` be an extremal pump, with the coordinates `C` of Theorem 35.1. Let a function
`F` of two cables be supported on triples and realised by a network, and suppose that on the cables
over a triple `(g, p, j)` it is the function `(s, s') ↦ u(s) u(s')`, for a vector `u` on `F₂^e` with
nonnegative real entries. Then `u` is constant. -/
theorem modulus_const_printed (hdiag : ∀ a, L.core a a = 1) (nh : ¬ IsTuringHard P)
    (hX : IsExtremalPump P L X) (C : SeparatedChart P L X)
    {F : CableArg C → CableArg C → ℂ} (hF : SupportedOnTriples C F) (N : PrintedNetwork C F)
    (b : Cable C) (u : Cube C.e → ℝ) (nonneg : ∀ s, 0 ≤ u s)
    (hu : ∀ s s', F ((b.1, b.2.1, s), b.2.2) ((b.1, b.2.1, s'), b.2.2) = u s * u s') :
    ∀ s s', u s = u s' := by
  by_cases zero : ∀ s, u s = 0
  · intro s s'; rw [zero s, zero s']
  push Not at zero
  obtain ⟨s₀, hs₀⟩ := zero
  have hA := hX.1
  -- the value of the closed components
  obtain ⟨σ, hσ⟩ := weightedValue_live N.net.graph (fun e => netMatrix L N.R (N.net.kind e))
    (fun v => momentWeight L (N.moment v))
  have hσ' : ∀ x, printedValue L N.R N.net N.moment x =
      σ * printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) x := fun x => hσ x
  let a₀ := colour C b.1 b.2.1 s₀ b.1
  let a₀' := colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2
  have hcab : cableAt C a₀ a₀' = ((b.1, b.2.1, s₀), b.2.2) := by
    simp [a₀, a₀', cableAt, label_colour]
  have hc0 : (N.c : ℂ) ≠ 0 := by exact_mod_cast N.c_pos.ne'
  have hv0 : printedValue L N.R N.net N.moment ![a₀, a₀', a₀, a₀'] ≠ 0 := by
    rw [N.value, hcab, hu]
    exact mul_ne_zero hc0 (by exact_mod_cast mul_ne_zero hs₀ hs₀)
  have hl0 : printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) ![a₀, a₀', a₀, a₀'] ≠ 0 :=
    fun h => hv0 (by rw [hσ', h, mul_zero])
  have algPV : ∀ {n : ℕ} (g : Gadget (N.m + 2) n) (mo : g.V → Option ℕ) (x : Fin n → Fin L.order),
      IsAlgebraic ℚ (printedValue L N.R g mo x) := fun g mo x =>
    weightedValue_isAlgebraic _ _ _ (fun e => netMatrix_isAlgebraic N.R _) (fun v => momentWeight_isAlgebraic L _) x
  have hσalg : IsAlgebraic ℚ σ := by
    have e : σ = printedValue L N.R N.net N.moment ![a₀, a₀', a₀, a₀'] /
        printedValue L N.R (liveGadget N.net) (fun v => N.moment v.1) ![a₀, a₀', a₀, a₀'] := by
      rw [hσ', mul_div_cancel_right₀ _ hl0]
    rw [e, div_eq_mul_inv]
    exact (algPV _ _ _).mul (algPV _ _ _).inv
  let k := (Finset.univ.filter (fun v : (liveGadget N.net).V => N.moment v.1 = none)).card
  have ht0 : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
  let τ : ℂ := σ * ((L.rowSize : ℂ) ^ k)⁻¹
  have hτ : τ * (L.rowSize : ℂ) ^ k = σ := by
    simp only [τ]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0), mul_one]
  -- the stock labels of the cable setting on indices
  obtain ⟨RE, hRE, rE⟩ := exact_code (sameE_exactAdjoinable C hA)
  obtain ⟨RF, hRF, rF⟩ := exact_code (sameF_exactAdjoinable C hA)
  obtain ⟨RO, hRO, rO⟩ := exact_code (sameO_exactAdjoinable C hA)
  have aw : IsAlgebraic ℚ (fibreSize C : ℂ) := isAlgebraic_nat' _
  have ah : IsAlgebraic ℚ (C.h : ℂ) := isAlgebraic_nat' _
  have aS : IsAlgebraic ℚ (outerSize C : ℂ) := isAlgebraic_nat' _
  have aN := crossConst_isAlgebraic C
  obtain ⟨REs, hREs, rEs⟩ := scaled_code (sameE_exactAdjoinable C hA) ((aN.mul ah).inv)
  obtain ⟨RZ, hRZ, rZ⟩ := scaled_code (sameE_exactAdjoinable C hA) (isAlgebraic_zero (R := ℚ) (A := ℂ))
  obtain ⟨RE3, hRE3, rE3⟩ := scaled_code (sameE_exactAdjoinable C hA) (((aw.pow 3).mul (ah.mul aS)).inv)
  obtain ⟨RT, hRT, rT⟩ := pumpLabel_exists C hA (((aw.pow 2).mul (aN.mul ah)).inv)
  let Rs : Fin 7 → Matrix (Fin L.order) (Fin L.order) Qbar := ![RE, RF, RO, REs, RZ, RT, RE3]
  have hRs : ∀ j, ClassAdjoinable L (Rs j) := by
    intro j; fin_cases j
    exacts [hRE, hRF, hRO, hREs, hRZ, hRT, hRE3]
  obtain ⟨Lb⟩ := exists_chartLabels L Rs hRs
  let ci : CodeIndex C Rs := ⟨1, 2, rF, rO⟩
  let bi : BasicIndex C Rs :=
    { toCodeIndex := ci, iE := 0, iEs := 3, iZero := 4, readE := rE, readEs := rEs,
      readZero := fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding (RZ u v) = 0
        rw [rZ]; split_ifs <;> rfl }
  let ii : IsingIndex C Rs := { toBasicIndex := bi, iT := 5, readT := rT }
  let ei : Eq3Index C Rs := { toBasicIndex := bi, iE3 := 6, readE3 := rE3 }
  -- the scalars carried by loops
  let VI := Fintype.card (isingGadget C Lb ii).V
  let VE := Fintype.card (eq3Gadget C Lb ei).V
  let VZ := Fintype.card (pathGadget (Lb.lab bi.iZero)).V
  let VD := Fintype.card (identityGadget C Lb bi).V
  obtain ⟨γT, rγT⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize 1)
  obtain ⟨γτ, rγτ⟩ := qbar_scalar_read (L := L) (hσalg.mul (isAlgebraic_natPow_inv L.rowSize k))
  obtain ⟨γI, rγI⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VI + 2 * 2))
  obtain ⟨γE, rγE⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VE + 2 * 3))
  obtain ⟨γZ, rγZ⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize (VZ + 2 * 2))
  obtain ⟨γD, rγD⟩ := qbar_scalar_read (L := L) (isAlgebraic_natPow_inv L.rowSize VD)
  let one : Matrix (Fin L.order) (Fin L.order) Qbar := 1
  let extras : Fin 7 → Matrix (Fin L.order) (Fin L.order) Qbar :=
    ![one, γT • one, γτ • one, γI • one, γE • one, γZ • one, γD • one]
  let RP : Fin (7 + 7 + N.m) → Matrix (Fin L.order) (Fin L.order) Qbar := Fin.append (Fin.append Rs extras) N.R
  let st : Fin 7 → Fin (7 + 7 + N.m) := fun j => Fin.castAdd N.m (Fin.castAdd 7 j)
  let ex : Fin 7 → Fin (7 + 7 + N.m) := fun j => Fin.castAdd N.m (Fin.natAdd 7 j)
  let ι : Fin N.m → Fin (7 + 7 + N.m) := fun j => Fin.natAdd (7 + 7) j
  have eqS : ∀ j, RP (st j) = Rs j := fun j => by
    simp only [RP, st]; rw [Fin.append_left, Fin.append_left]
  have eqX : ∀ j, RP (ex j) = extras j := fun j => by
    simp only [RP, ex]; rw [Fin.append_left, Fin.append_right]
  have eqN : ∀ j, RP (ι j) = N.R j := fun j => by
    simp only [RP, ι]; rw [Fin.append_right]
  have hRP : ∀ j, ClassAdjoinable L (RP j) := by
    intro j
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) j'
      · rw [show Fin.castAdd N.m (Fin.castAdd 7 i) = st i from rfl, eqS]; exact hRs i
      · rw [show Fin.castAdd N.m (Fin.natAdd 7 i) = ex i from rfl, eqX]
        fin_cases i
        exacts [classIdentity_adjoinable, (classIdentity_adjoinable (L := L)).smul γT,
          (classIdentity_adjoinable (L := L)).smul γτ, (classIdentity_adjoinable (L := L)).smul γI,
          (classIdentity_adjoinable (L := L)).smul γE, (classIdentity_adjoinable (L := L)).smul γZ,
          (classIdentity_adjoinable (L := L)).smul γD]
    · rw [show Fin.natAdd (7 + 7) j' = ι j' from rfl, eqN]; exact N.insertable j'
  obtain ⟨PL⟩ := exists_physicalLabels L hdiag RP hRP
  have readX : ∀ (i : Fin 7) (z : ℂ), (∀ u v : Fin L.order, SymPlGH.Bridge.qbarComplexEmbedding
      (extras i u v) = if u = v then z else 0) →
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (RP (ex i) u v) = if u = v then z else 0 :=
    fun i z h u v => by rw [eqX]; exact h u v
  let pi : PhysIndex C RP :=
    { iF := st 1, iO := st 2, iJ := ex 0, iT := ex 1
      readF := fun u v => by rw [eqS]; exact rF u v
      readO := fun u v => by rw [eqS]; exact rO u v
      readJ := readX 0 1 (fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding ((1 : Matrix (Fin L.order) (Fin L.order) Qbar) u v) = _
        by_cases h : u = v <;> simp [h, Matrix.one_apply])
      readT := readX 1 _ (fun u v => by
        show SymPlGH.Bridge.qbarComplexEmbedding ((γT • one) u v) = _
        rw [rγT]; simp) }
  let S := physSetting C PL pi b
  let pre := preLb Lb st
  have hpreI : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_ising C Lb ii e)
  have hpreE : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_eq3 C Lb ei e)
  have hpreZ : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_path Lb bi.iZero e)
  have hpreD : ∀ e, _ := fun e => preLb_spec Lb st eqS _ (kindsIn_identity C Lb bi e)
  have scal : ∀ (i : Fin 7) (γ : Qbar) (z : ℂ), extras i = γ • one →
      (∀ u v : Fin L.order, SymPlGH.Bridge.qbarComplexEmbedding ((γ • one) u v) = if u = v then z else 0) →
      ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (RP (ex i) u v) = if u = v then z else 0 :=
    fun i γ z hi h => readX i z (by rw [hi]; exact h)
  -- the lifted atoms of the cable setting, on the physical colours
  let AI := physLift C Lb ci PL pi b (n := 2) (isingGadget C Lb ii) (liftedIsing C Lb ii b) (fun _ => rfl)
    (drawingConn_of_linked _ (crossGadget_linked Lb _)) pre hpreI
    (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge])) (ex 3) (by norm_num)
    (scal 3 γI _ rfl rγI)
  let AE := physLift C Lb ci PL pi b (n := 3) (eq3Gadget C Lb ei) (liftedEq3 C Lb ei b) (fun _ => rfl)
    (drawingConn_of_linked _ (eq3Gadget_linked C Lb ei)) pre hpreE (eq3Gadget_tallied C Lb ei) (ex 4)
    (by norm_num) (scal 4 γE _ rfl rγE)
  let AZ := physLift C Lb ci PL pi b (n := 2) (pathGadget (Lb.lab bi.iZero)) (liftedZero C Lb bi b)
    (fun _ => rfl) (drawingConn_of_linked _ (pathGadget_linked _)) pre hpreZ
    (pathGadget_tallied _ _ (Lb.labCharge _)) (ex 5) (by norm_num) (scal 5 γZ _ rfl rγZ)
  let AD := physIdentity C Lb ci PL pi b (identityGadget C Lb bi) (liftedIdentity C Lb bi b) (fun _ => rfl)
    (drawingConn_of_linked _ (rot_linked _ (crossGadget_linked Lb _))) pre hpreD
    (rot_tallied_zero _ _ (crossGadget_tallied Lb _ (by intro j; fin_cases j <;> simp [Lb.labCharge])))
    (ex 6) (scal 6 γD _ rfl rγD)
  -- the loads of the network
  let G1 := relabelGadget (liveGadget N.net) (relabelNet ι)
  have hpar : ∀ w : Fin 4 ⊕ G1.V,
      ((Sum.elim (fun _ => 0) (fun v => (N.moment v.1).elim 0 id) w : ℕ) : ℤ) ≡ (hEnds G1 w : ℤ) [ZMOD 2] := by
    intro w
    rw [show hEnds G1 w = hEnds N.net (Sum.map id Subtype.val w) from
      (hEnds_relabelNet ι (liveGadget N.net) w).trans (hEnds_live N.net w)]
    rcases w with p | v
    · obtain ⟨r, hr⟩ := N.marked_even p
      simp only [Sum.elim_inl, Sum.map_inl, id]
      rw [hr]
      unfold Int.ModEq
      push_cast
      omega
    · have hp := N.inner_parity v.1
      simp only [Sum.elim_inr, Sum.map_inr]
      unfold Int.ModEq
      omega
  have hend : ∀ v : G1.V, (N.moment v.1).isSome → ∃ x, endPoint G1.graph x = .inr v := by
    intro v _
    obtain ⟨i, hi⟩ := SymPlGH.FiniteType.live_rooted N.net.graph (.inr v)
    exact exists_end_of_conn _ i v hi
  obtain ⟨ℓ, hport, hinner⟩ := exists_loads L G1 (fun v => N.moment v.1) hpar hend
  let AP := pairLift C N PL pi b ι ℓ (ex 2) hF eqN hport hinner τ σ (scal 2 γτ _ rfl rγτ) hσ' hτ u hu
  -- the palette of the binary and the active block
  let f := pairTensor C N.c u
  let pal : ℕ → Set (Cycles.Tensor C.e) := fun k => {z | k = 2 ∧ (z = f ∨ z = isingTensor C b.1)}
  have mirror_f : ∀ l : List (PlanarHom.Boolean.Cube C.e), l.length = 2 →
      f l = (fun l => conj (f l.reverse)) l := by
    intro l hl
    match l, hl with
    | [x, y], _ =>
      simp only [f, pairTensor, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.getD_cons_zero, List.getD_cons_succ, Complex.conj_ofReal, mul_comm]
  have atoms : ∀ {k : ℕ} {z : Cycles.Tensor C.e}, AtomTensor pal k z → Nonempty (PhysLiftedAtom S k z) := by
    intro k z hz
    rcases hz with ⟨rfl, rfl | rfl⟩ | ⟨z₀, ⟨rfl, rfl | rfl⟩, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨AP⟩
    · exact ⟨AI⟩
    · exact ⟨physLiftedAtom_congr AP mirror_f⟩
    · exact ⟨physLiftedAtom_congr AI fun l hl => (mirror_ising C b.1 l hl).symm⟩
    · exact ⟨AE⟩
    · exact ⟨AZ⟩
  have access := atomAccess_of_physLifted SymPlGH.MixedRootedPair.pair_cable_cofacial
    SymPlGH.MixedRootedPair.pair_glue_cofacial S pal (fun hf => Classical.choice (atoms hf)) AD
    (Fintype.equivFin (PlanarHom.Boolean.Cube C.e)).symm
  have hpal : ∀ {k : ℕ} {z : Cycles.Tensor C.e}, z ∈ pal k → ∀ l : List (PlanarHom.Boolean.Cube C.e),
      l.length = k → z l ∈ coeffField PL.F := by
    intro k z hz l hl
    obtain ⟨A⟩ := atoms (Or.inl hz)
    exact physLiftedAtom_mem_coeffField A l hl
  have hT : isingTensor C b.1 ∈ pal 2 := ⟨rfl, Or.inr rfl⟩
  choose T hTv using fun x y => physLiftedAtom_mem_coeffField AI [x, y] rfl
  have hTmem : (Matrix.of fun x y => T x y) ∈ frameZero PL.F pal :=
    mem_frameZero_of_genPal (GenPal.atom hT) fun x y => (hTv x y).symm
  have hconst := const_of_atomAccess nh PL.conjClosed pal access hpal (Matrix.of fun x y => T x y) hTmem
    (C.ρ b.1) (fun c => ⟨C.ρ_pos _ c, C.ρ_lt_one _ c⟩)
    (fun x y => by
      simp only [Matrix.of_apply]
      rw [hTv x y]
      simp [isingTensor, ising_toZ])
    (pairWeight C N.c u) (fun x => by
      have := nonneg (toZ x)
      unfold pairWeight
      positivity) ⟨rfl, Or.inl rfl⟩
  intro s s'
  have e := hconst (ofZ s) (ofZ s')
  simp only [pairWeight, toZ_ofZ] at e
  have hpos : (0 : ℝ) < ((fibreSize C * L.rowSize ^ 2 : ℕ) : ℝ) * Real.sqrt N.c := by
    refine mul_pos ?_ (Real.sqrt_pos.mpr (by exact_mod_cast N.c_pos))
    have h1 := C.two_le_h; have h2 := C.s_pos; have h3 := L.rowSize_pos
    exact_mod_cast (show 0 < fibreSize C * L.rowSize ^ 2 by unfold fibreSize; positivity)
  exact mul_left_cancel₀ hpos.ne' e

end Main

end SymPlGH.Paper.ModulusPrinted
