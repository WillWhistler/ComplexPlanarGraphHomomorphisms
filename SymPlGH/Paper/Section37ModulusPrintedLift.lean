module

public import SymPlGH.Paper.Section37ModulusPrintedValue
public import SymPlGH.Paper.Section37PhysicalCableAccess

@[expose] public section

attribute [local simp] Function.swap

/-!
# The lifted atoms of a triple on the physical colours (Lemma 37.3(a))

The cable setting of a triple `(g, p, j)` of a separated chart on the physical colours
(`physSetting`), and lifted atoms in it: those of the drawn networks of the cable setting on indices
(`physLift`, `physIdentity`), and that of a function of two cables realised by a network on indices
whose inner vertices are even or carry moments (`PrintedNetwork`, `pairLift`).
-/

noncomputable section

namespace SymPlGH.Paper.ModulusPrinted

open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Moments PlanarCounting.Statement
open SymPlGH.GHStatement SymPlGH.Drawn SymPlGH.HolantNetwork
open scoped ComplexConjugate

/-! ### Labels in a set -/

section Kinds

variable {b n : ℕ}

/-- All labels of the gadget lie in `S`. -/
def KindsIn (S : Set (Fin b)) (g : Gadget b n) : Prop := ∀ e, g.kind e ∈ S

variable {S : Set (Fin b)}

theorem kindsIn_edge {k : Fin b} (hk : k ∈ S) : KindsIn S (edge k) := fun _ => hk

theorem kindsIn_adj {n : ℕ} {g : Gadget b n} {i : Fin (n - 1)} {k : Fin b} (h : KindsIn S g) (hk : k ∈ S) :
    KindsIn S (adj g i k) := by
  rintro (e | e)
  · exact h e
  · exact hk

theorem kindsIn_loop {n : ℕ} {g : Gadget b n} {j : Fin n} {k : Fin b} (h : KindsIn S g) (hk : k ∈ S) :
    KindsIn S (loop g j k) := by
  rintro (e | e)
  · exact h e
  · exact hk

theorem kindsIn_bare {n : ℕ} {g : Gadget b (n + 1)} (h : KindsIn S g) : KindsIn S (bare g) := h

theorem kindsIn_rot {n : ℕ} {g : Gadget b (n + 2)} (h : KindsIn S g) : KindsIn S (rot g) := h

theorem kindsIn_sum0 {n : ℕ} {g : Gadget b (n + 2)} (h : KindsIn S g) : KindsIn S (sum0 g) := h

theorem kindsIn_seam {a k c : ℕ} {g : Gadget b (a + k)} {g' : Gadget b (c + k)} (h : KindsIn S g)
    (h' : KindsIn S g') : KindsIn S (Gadget.seam g g') := by
  rintro (e | e)
  · exact h e
  · exact h' e

end Kinds

/-! ### Drawn networks of the cable setting on the physical colours -/

section Stock

variable {q : ℕ} {P : Presentation q} {L : OrdLift P}

theorem printedValue_relabel_none {m mb n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (F : ExactFieldPresentation) (M : Fin mb → Matrix (Fin L.order) (Fin L.order) F.K)
    (g : Gadget mb n) (pre : Fin mb → Fin (m + 2))
    (hpre : ∀ e a a', netMatrix L R (pre (g.kind e)) a a' = F.complexEmbedding (M (g.kind e) a a'))
    (x : Fin n → Fin L.order) :
    printedValue L R (relabelGadget g pre) (fun _ => none) x = F.complexEmbedding (g.value M x) := by
  classical
  simp only [printedValue, vertexWeightedValue, momentWeight, Finset.prod_const_one, one_mul, Gadget.value,
    SymPlGH.boundaryGraphValue, map_sum, map_prod, relabelGadget]
  refine Finset.sum_congr rfl fun col _ => Finset.prod_congr rfl fun e _ => hpre e _ _

/-- **A drawn network of the cable setting on the physical colours**: relabelled by labels with
the same readings and charges, with no load, its value at physical colours is `t^{|V|}` times its
value at their indices. -/
theorem stock_value {m mb n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (F : ExactFieldPresentation)
    (M : Fin mb → Matrix (Fin L.order) (Fin L.order) F.K) (charge : Fin mb → ℤ)
    (g : Gadget mb n) (pre : Fin mb → Fin (m + 2))
    (hpre : ∀ e, (∀ a a', netMatrix L R (pre (g.kind e)) a a' = F.complexEmbedding (M (g.kind e) a a')) ∧
      netCharge m (pre (g.kind e)) = charge (g.kind e))
    (htal : Tallied g charge fun _ => 0) (y : Fin n → Fin q) :
    PL.F.complexEmbedding ((physGadget L PL (relabelGadget g pre)
        (fun _ => ⟨0, L.toPeriodicLift.period_pos⟩)).value PL.M y) =
      (L.rowSize : ℂ) ^ Fintype.card g.V * F.complexEmbedding (g.value M (L.rowClass ∘ y)) := by
  have hexp : ∀ w, physExp (relabelGadget g pre)
      (fun h => ((fun _ => (⟨0, L.toPeriodicLift.period_pos⟩ : Fin L.period)) h).val) w = 0 := by
    intro w
    rw [physExp_eq]
    simp only [Nat.cast_zero, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
    have e : (fun e => netCharge m ((relabelGadget g pre).kind e)) = fun e => charge (g.kind e) :=
      funext fun e => (hpre e).2
    rw [e]
    rcases w with p | v
    · exact htal.2 p
    · exact htal.1 v
  rw [physGadget_value L PL (relabelGadget g pre) (fun _ => none) _ (fun p => by rw [hexp]) (fun v => by
      rw [hexp]; rfl) y, printedValue_relabel_none F M g pre (fun e => (hpre e).1)]
  congr 2
  rw [Finset.filter_true_of_mem (fun _ _ => rfl), Finset.card_univ]

end Stock

/-! ### The cable setting of a triple on the physical colours -/

section Setting

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem load_read0 {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (j : Fin m) (x y : Fin q) :
    PL.F.complexEmbedding (PL.M (PL.load (Fin.castAdd 2 j) ⟨0, L.toPeriodicLift.period_pos⟩
      ⟨0, L.toPeriodicLift.period_pos⟩) x y) =
      SymPlGH.Bridge.qbarComplexEmbedding (R j (L.rowClass x) (L.rowClass y)) := by
  rw [PL.loadRead, physMatrix_left]
  simp

theorem load_read_ind {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (j : Fin m) (S : Fin L.order → Fin L.order → Prop)
    [∀ a b, Decidable (S a b)] (c : PL.F.K)
    (h : ∀ a b, SymPlGH.Bridge.qbarComplexEmbedding (R j a b) = if S a b then PL.F.complexEmbedding c else 0)
    (x y : Fin q) :
    PL.M (PL.load (Fin.castAdd 2 j) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩) x y =
      if S (L.rowClass x) (L.rowClass y) then c else 0 := by
  apply PL.F.complexEmbedding.injective
  rw [load_read0, h]
  split_ifs <;> simp

/-- The physical pairs over a set of pairs of indices: `t²` of them over each. -/
theorem card_pairs_lift (L : OrdLift P) (Q : Fin L.order → Fin L.order → Prop) [∀ a b, Decidable (Q a b)] :
    Fintype.card {u : Fin q × Fin q // Q (L.rowClass u.1) (L.rowClass u.2)} =
      L.rowSize ^ 2 * Fintype.card {a : Fin L.order × Fin L.order // Q a.1 a.2} := by
  classical
  let f : {u : Fin q × Fin q // Q (L.rowClass u.1) (L.rowClass u.2)} →
      {a : Fin L.order × Fin L.order // Q a.1 a.2} := fun u => ⟨(L.rowClass u.1.1, L.rowClass u.1.2), u.2⟩
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  rw [Finset.sum_congr rfl (fun a _ => show Fintype.card {u // f u = a} = L.rowSize ^ 2 from ?_),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have e : {u // f u = a} ≃ {x : Fin q // L.rowClass x = a.1.1} × {x : Fin q // L.rowClass x = a.1.2} :=
    { toFun := fun u => (⟨u.1.1.1, by have := congrArg (fun z => z.1.1) u.2; simpa [f] using this⟩,
        ⟨u.1.1.2, by have := congrArg (fun z => z.1.2) u.2; simpa [f] using this⟩)
      invFun := fun v => ⟨⟨(v.1.1, v.2.1), by rw [v.1.2, v.2.2]; exact a.2⟩,
        Subtype.ext (by simp [f, v.1.2, v.2.2])⟩
      left_inv := fun u => by rfl
      right_inv := fun v => by rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, L.row_card, L.row_card, sq]

end Setting

section Setting2

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The pairs of indices over a triple with a given bit vector at the first: `fibreSize` of them. -/
theorem card_classPairs (C : SeparatedChart P L X) (b : Cable C) (z : PlanarHom.Boolean.Cube C.e) :
    Fintype.card {a : Fin L.order × Fin L.order //
      (baseBlock C a.1 = (b.1, b.2.1) ∧ ofZ (C.label a.1).2.2.1 = z) ∧ tagBlock C a.2 = b.2.2} =
      fibreSize C := by
  rw [← card_blockFibre C z]
  symm
  refine Fintype.card_congr
    { toFun := fun β => ⟨(colour C b.1 b.2.1 (toZ β.1.1) β.1.2.1,
        colour C b.2.2 β.1.2.2.1 β.1.2.2.2.1 β.1.2.2.2.2), by
          refine ⟨⟨?_, ?_⟩, ?_⟩
          · simp [baseBlock, label_colour]
          · simp [label_colour, ofZ_toZ, β.2]
          · simp [tagBlock, label_colour]⟩
      invFun := fun a => ⟨(z, (C.label a.1.1).2.2.2,
        ((C.label a.1.2).2.1, (C.label a.1.2).2.2.1, (C.label a.1.2).2.2.2)), rfl⟩
      left_inv := fun β => by
        obtain ⟨⟨z', k, p', y, k'⟩, hz⟩ := β
        simp only at hz
        subst hz
        simp [label_colour]
      right_inv := fun a => by
        obtain ⟨⟨a₁, a₂⟩, ⟨hb, hz⟩, ht⟩ := a
        simp only [baseBlock, tagBlock, Prod.mk.injEq] at hb ht hz
        apply Subtype.ext
        simp only [Prod.mk.injEq]
        constructor
        · apply C.label.injective
          rw [label_colour, ← hz, toZ_ofZ]
          ext <;> simp [hb.1, hb.2]
        · apply C.label.injective
          rw [label_colour]
          ext <;> simp [ht] }

end Setting2

section PhysSetting

open SymPlGH.Paper.PhysicalCable
open scoped Classical

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The readings, among the named matrices, of the codes `F` and `O`, of the identity and of the
identity divided by the number `t` of twins of an index. -/
structure PhysIndex (C : SeparatedChart P L X) {m : ℕ} (R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar) where
  iF : Fin m
  iO : Fin m
  iJ : Fin m
  iT : Fin m
  readF : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iF u v) = if SameF C u v then 1 else 0
  readO : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iO u v) = if SameO C u v then 1 else 0
  readJ : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iJ u v) = if u = v then 1 else 0
  readT : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iT u v) = if u = v then ((L.rowSize : ℂ))⁻¹ else 0

/-- The unloaded physical label of a named matrix. -/
abbrev lab0 {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    (j : Fin m) : Fin PL.nb :=
  PL.load (Fin.castAdd 2 j) ⟨0, L.toPeriodicLift.period_pos⟩ ⟨0, L.toPeriodicLift.period_pos⟩

/-- The two physical colours of a pair. -/
abbrev physColour (q : ℕ) : Fin (Fintype.card (Fin 2 → Fin q)) ≃ (Fin 2 → Fin q) := (Fintype.equivFin _).symm

/-- The condition on the physical pairs of the triple `b`. -/
def PhysInCable (C : SeparatedChart P L X) (b : Cable C) (x : Fin (Fintype.card (Fin 2 → Fin q))) : Prop :=
  (fun y : (Fin C.h × Fin C.s) × Fin C.h => y)
      ((fun x => (baseBlock C (L.rowClass (physColour q x 0)), tagBlock C (L.rowClass (physColour q x 1)))) x) =
    (baseBlock C (L.rowClass (classRep P L (colour C b.1 b.2.1 0 b.1))),
      tagBlock C (L.rowClass (classRep P L (colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2))))

instance (C : SeparatedChart P L X) (b : Cable C) : DecidablePred (PhysInCable C b) := fun x => by
  unfold PhysInCable; infer_instance

theorem physInCable_iff (C : SeparatedChart P L X) (b : Cable C) (x : Fin (Fintype.card (Fin 2 → Fin q))) :
    PhysInCable C b x ↔ baseBlock C (L.rowClass (physColour q x 0)) = (b.1, b.2.1) ∧
      tagBlock C (L.rowClass (physColour q x 1)) = b.2.2 := by
  simp [PhysInCable, classRep_spec, baseBlock, tagBlock, label_colour]

/-- The bit vector of the first index of a physical pair. -/
def physBits (C : SeparatedChart P L X) (x : Fin (Fintype.card (Fin 2 → Fin q))) : PlanarHom.Boolean.Cube C.e :=
  ofZ (C.label (L.rowClass (physColour q x 0))).2.2.1

theorem card_physFibre (C : SeparatedChart P L X) (b : Cable C) (z : PlanarHom.Boolean.Cube C.e) :
    Fintype.card {i : Fin (Fintype.card {x // PhysInCable C b x}) //
      physBits C ((Fintype.equivFin {x // PhysInCable C b x}).symm i).1 = z} = fibreSize C * L.rowSize ^ 2 := by
  classical
  let e1 : {i : Fin (Fintype.card {x // PhysInCable C b x}) //
      physBits C ((Fintype.equivFin {x // PhysInCable C b x}).symm i).1 = z} ≃
      {x : {x // PhysInCable C b x} // physBits C x.1 = z} :=
    Equiv.subtypeEquiv (Fintype.equivFin _).symm (fun _ => Iff.rfl)
  let e2 := Equiv.subtypeSubtypeEquivSubtypeInter (fun x => PhysInCable C b x) (fun x => physBits C x = z)
  let e3 : {x // PhysInCable C b x ∧ physBits C x = z} ≃
      {u : Fin q × Fin q // (fun a₁ a₂ => (baseBlock C a₁ = (b.1, b.2.1) ∧ ofZ (C.label a₁).2.2.1 = z) ∧
        tagBlock C a₂ = b.2.2) (L.rowClass u.1) (L.rowClass u.2)} :=
    Equiv.subtypeEquiv ((physColour q).trans (piFinTwoEquiv fun _ => Fin q)) (fun x => by
      rw [physInCable_iff]
      simp only [physBits, piFinTwoEquiv_apply, Equiv.trans_apply]
      tauto)
  rw [Fintype.card_congr (e1.trans (e2.trans e3))]
  exact (card_pairs_lift L (fun a₁ a₂ => (baseBlock C a₁ = (b.1, b.2.1) ∧ ofZ (C.label a₁).2.2.1 = z) ∧
    tagBlock C a₂ = b.2.2)).trans (by beta_reduce; rw [card_classPairs C b z, mul_comm])

/-- **The cable setting of the triple `b` on the physical colours.** -/
abbrev physSetting (C : SeparatedChart P L X) {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (pi : PhysIndex C R) (b : Cable C) : PhysCableSetting P PL.F C.e where
  C := Fin q
  Cl := Fin L.order
  cls := L.rowClass
  t := L.rowSize
  rowCard x := by convert L.row_card (L.rowClass x)
  ht := by
    have : (L.rowSize : PL.F.K) = algebraMap ℚ PL.F.K L.rowSize := by simp
    rw [this]
    exact (map_ne_zero _).mpr (by exact_mod_cast L.rowSize_pos.ne')
  B₀ := Fin C.h × Fin C.s
  B₁ := Fin C.h
  nb := PL.nb
  M := PL.M
  charge := fun _ => 0
  access := PL.access
  tie := lab0 PL pi.iT
  bt₀ := lab0 PL pi.iF
  bt₁ := lab0 PL pi.iO
  bridge := lab0 PL pi.iJ
  blockOf₀ x := baseBlock C (L.rowClass x)
  blockOf₁ x := tagBlock C (L.rowClass x)
  tieRow := (stochastic_of_classScaled L.rowClass L.rowSize (fun x => by convert L.row_card (L.rowClass x)) (by
      have : (L.rowSize : PL.F.K) = algebraMap ℚ PL.F.K L.rowSize := by simp
      rw [this]
      exact (map_ne_zero _).mpr (by exact_mod_cast L.rowSize_pos.ne'))
    (PL.M (lab0 PL pi.iT)) (fun x y => by
      rw [load_read_ind PL pi.iT (· = ·) _ (fun a b => by rw [pi.readT, map_inv₀, map_natCast])]
      split_ifs <;> rfl)).1
  tieSupp := (stochastic_of_classScaled L.rowClass L.rowSize (fun x => by convert L.row_card (L.rowClass x)) (by
      have : (L.rowSize : PL.F.K) = algebraMap ℚ PL.F.K L.rowSize := by simp
      rw [this]
      exact (map_ne_zero _).mpr (by exact_mod_cast L.rowSize_pos.ne'))
    (PL.M (lab0 PL pi.iT)) (fun x y => by
      rw [load_read_ind PL pi.iT (· = ·) _ (fun a b => by rw [pi.readT, map_inv₀, map_natCast])]
      split_ifs <;> rfl)).2
  hbt₀ x y := by
    rw [load_read_ind PL pi.iF (SameF C) 1 (fun a b => by rw [pi.readF, map_one])]
    split_ifs with h1 h2 h2 <;> simp_all [baseBlock, SameF, Prod.ext_iff]
  hbt₁ x y := by
    rw [load_read_ind PL pi.iO (SameO C) 1 (fun a b => by rw [pi.readO, map_one])]
    split_ifs with h1 h2 h2 <;> simp_all [tagBlock, SameO]
  bridgeRead x y := by
    convert load_read_ind PL pi.iJ (· = ·) 1 (fun a b => by rw [pi.readJ, map_one]) x y
  block₀_cls x y h := by simp only [h]
  block₁_cls x y h := by simp only [h]
  zero₀ := rfl
  zero₁ := rfl
  bridgeZero := rfl
  c₀ := classRep P L (colour C b.1 b.2.1 0 b.1)
  c₁ := classRep P L (colour C b.2.2 ⟨0, C.s_pos⟩ 0 b.2.2)
  D := Fintype.card (Fin 2 → Fin q)
  colour := physColour q
  d' := Fintype.card {x // PhysInCable C b x}
  emb := (Fintype.equivFin _).symm
  κ i := physBits C ((Fintype.equivFin {x // PhysInCable C b x}).symm i).1
  w := fibreSize C * L.rowSize ^ 2
  fib z := card_physFibre C b z
  hw := by
    have := algebraRat.charZero PL.F.K
    have h1 := C.two_le_h; have h2 := C.s_pos; have h3 := L.rowSize_pos
    have : fibreSize C * L.rowSize ^ 2 ≠ 0 := by unfold fibreSize; positivity
    exact_mod_cast this

end PhysSetting

/-! ### Lifted atoms of drawn networks of the cable setting, on the physical colours -/

section PhysLift

open SymPlGH.Paper.PhysicalCable SymPlGH.Cable

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- The pairs of indices of physical pairs. -/
def clsPins {n : ℕ} (x : Fin n → Fin (Fintype.card (Fin 2 → Fin q))) :
    Fin n → Fin (Fintype.card (Fin 2 → Fin L.order)) :=
  fun j => (cableColour L).symm (fun s => L.rowClass (physColour q (x j) s))

theorem rowClass_strandPins {n : ℕ} (side : Bool) (x : Fin n → Fin (Fintype.card (Fin 2 → Fin q))) :
    L.rowClass ∘ strandPins (physColour q) side x = strandPins (cableColour L) side (clsPins (L := L) x) := by
  funext k
  simp [strandPins, clsPins]

theorem drawingConn_withEdge {n : ℕ} {V E : Type} {G : PlanarHom.MultiGraph (Fin n ⊕ V) E}
    (h : DrawingConn G) (u v : Fin n ⊕ V) : DrawingConn (G.withEdge u v) :=
  ⟨fun w => by obtain ⟨p, hp⟩ := h.1 w; exact ⟨p, conn_withEdge _ _ hp⟩,
    fun k => conn_withEdge _ _ (h.2 k)⟩

theorem tallied_zero {b n : ℕ} (g : Gadget b n) : Tallied g (fun _ => 0) fun _ => -0 := by
  refine ⟨fun v => ?_, fun p => ?_⟩ <;> simp [graphTally]

/-- The physical network of a drawn network of the cable setting, with a loop carrying a scalar. -/
def stockPhys {m mb n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar} (PL : PhysicalLabels L R)
    (g : Gadget mb n) (pre : Fin mb → Fin (m + 2)) (iS : Fin m) (h0 : 0 < n) : Gadget PL.nb n :=
  loop (physGadget L PL (relabelGadget g pre) (fun _ => ⟨0, L.toPeriodicLift.period_pos⟩)) ⟨0, h0⟩ (lab0 PL iS)

theorem stockPhys_value {m mb n : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    (PL : PhysicalLabels L R) (F : ExactFieldPresentation)
    (M : Fin mb → Matrix (Fin L.order) (Fin L.order) F.K) (charge : Fin mb → ℤ)
    (g : Gadget mb n) (pre : Fin mb → Fin (m + 2))
    (hpre : ∀ e, (∀ a a', netMatrix L R (pre (g.kind e)) a a' = F.complexEmbedding (M (g.kind e) a a')) ∧
      netCharge m (pre (g.kind e)) = charge (g.kind e))
    (htal : Tallied g charge fun _ => 0) (iS : Fin m) (h0 : 0 < n) (σ : ℂ)
    (readS : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iS u v) = if u = v then σ else 0)
    (y : Fin n → Fin q) :
    PL.F.complexEmbedding ((stockPhys PL g pre iS h0).value PL.M y) =
      σ * (L.rowSize : ℂ) ^ Fintype.card g.V * F.complexEmbedding (g.value M (L.rowClass ∘ y)) := by
  rw [stockPhys, loop_value, map_mul, stock_value PL F M charge g pre hpre htal, load_read0, readS]
  simp only [ite_true]
  ring

end PhysLift

section PhysLift2

open SymPlGH.Paper.PhysicalCable SymPlGH.Cable

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

theorem inCable_clsPins (C : SeparatedChart P L X) (b : Cable C)
    (x : Fin (Fintype.card (Fin 2 → Fin q))) (hx : PhysInCable C b x) :
    InCable C b ((cableColour L).symm (fun s => L.rowClass (physColour q x s))) := by
  rw [physInCable_iff] at hx
  simp only [InCable, Equiv.apply_symm_apply, baseBlock, tagBlock, label_colour, Prod.mk.injEq] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2⟩, hx.2⟩

/-- The pair of the cable setting on indices under a physical pair of the triple. -/
def clsIndex (C : SeparatedChart P L X) {mlb : ℕ} {Rlb : Fin mlb → Matrix (Fin L.order) (Fin L.order) Qbar}
    (Lb : ChartLabels L Rlb) (ci : CodeIndex C Rlb) (b : Cable C)
    (x : {x : Fin (Fintype.card (Fin 2 → Fin q)) // PhysInCable C b x}) :
    Fin (cableSetting C Lb ci b).d' :=
  (cableSetting C Lb ci b).emb.symm ⟨(cableColour L).symm (fun s => L.rowClass (physColour q x.1 s)),
    inCable_clsPins C b x.1 x.2⟩

theorem clsIndex_κ (C : SeparatedChart P L X) {mlb : ℕ} {Rlb : Fin mlb → Matrix (Fin L.order) (Fin L.order) Qbar}
    (Lb : ChartLabels L Rlb) (ci : CodeIndex C Rlb) (b : Cable C)
    (x : {x : Fin (Fintype.card (Fin 2 → Fin q)) // PhysInCable C b x}) :
    (cableSetting C Lb ci b).κ (clsIndex C Lb ci b x) = physBits C x.1 := by
  have h1 : (blockPairEquiv C b) ((Fintype.equivFin (BlockPair C)).symm (clsIndex C Lb ci b x)) =
      ⟨(cableColour L).symm (fun s => L.rowClass (physColour q x.1 s)), inCable_clsPins C b x.1 x.2⟩ :=
    (cableSetting C Lb ci b).emb.apply_symm_apply _
  rw [← Equiv.eq_symm_apply] at h1
  show ((Fintype.equivFin (BlockPair C)).symm (clsIndex C Lb ci b x)).1 = _
  rw [h1]
  simp [blockPairEquiv, physBits]

end PhysLift2

section PhysLift3

open SymPlGH.Paper.PhysicalCable SymPlGH.Cable

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}
variable (C : SeparatedChart P L X) {mlb : ℕ} {Rlb : Fin mlb → Matrix (Fin L.order) (Fin L.order) Qbar}
  (Lb : ChartLabels L Rlb) (ci : CodeIndex C Rlb) {m : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
  (PL : PhysicalLabels L R) (pi : PhysIndex C R) (b : Cable C)

theorem colour_clsPins {n : ℕ} (x : Fin n → Fin (Fintype.card (Fin 2 → Fin q))) (j : Fin n) :
    (cableSetting C Lb ci b).colour (clsPins (L := L) x j) = fun s => L.rowClass (physColour q (x j) s) :=
  (cableColour L).apply_symm_apply _

theorem stockPhys_table {n : ℕ} (side : Bool) (g : Gadget Lb.nb (n * 2)) (pre : Fin Lb.nb → Fin (m + 2))
    (hpre : ∀ e, (∀ a a', netMatrix L R (pre (g.kind e)) a a' = Lb.F.complexEmbedding (Lb.M (g.kind e) a a')) ∧
      netCharge m (pre (g.kind e)) = Lb.charge (g.kind e))
    (htal : Tallied g Lb.charge fun _ => 0) (iS : Fin m) (h0 : 0 < n * 2) (σ : ℂ)
    (readS : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iS u v) = if u = v then σ else 0)
    (x : Fin n → Fin (Fintype.card (Fin 2 → Fin q))) :
    PL.F.complexEmbedding ((stockPhys PL g pre iS h0).value PL.M (strandPins (physColour q) side x)) =
      σ * (L.rowSize : ℂ) ^ Fintype.card g.V *
        Lb.F.complexEmbedding (gadgetTable C Lb ci b side g (clsPins (L := L) x)) := by
  rw [stockPhys_value PL Lb.F Lb.M Lb.charge g pre hpre htal iS h0 σ readS, rowClass_strandPins]
  rfl

/-- **The lifted atom on the physical colours of a lifted atom of the cable setting on indices**,
drawn by a network over labels with physical counterparts, with a loop carrying `t^{-|V| - 2n}`. -/
def physLift {n : ℕ} {f : Hardness.Sorted.Cycles.Tensor C.e} (g : Gadget Lb.nb (n * 2))
    (A : LiftedAtom (cableSetting C Lb ci b) n f)
    (hA : ∀ x, A.table x = gadgetTable C Lb ci b false g x) (hconn : DrawingConn g.graph)
    (pre : Fin Lb.nb → Fin (m + 2))
    (hpre : ∀ e, (∀ a a', netMatrix L R (pre (g.kind e)) a a' = Lb.F.complexEmbedding (Lb.M (g.kind e) a a')) ∧
      netCharge m (pre (g.kind e)) = Lb.charge (g.kind e))
    (htal : Tallied g Lb.charge fun _ => 0) (iS : Fin m) (h0 : 0 < n * 2)
    (readS : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iS u v) =
      if u = v then (((L.rowSize : ℂ)) ^ (Fintype.card g.V + 2 * n))⁻¹ else 0) :
    PhysLiftedAtom (physSetting C PL pi b) n f where
  table x := (stockPhys PL g pre iS h0).value PL.M (strandPins (physColour q) false x)
  draw := (stockPhys PL g pre iS h0).toCable false _ rfl fun _ => rfl
  conn := toCable_conn _ _ _ rfl _ (drawingConn_withEdge hconn _ _)
  bal := toCable_balanced _ _ _ rfl _ _ _ (tallied_zero _)
  inv x x' h := by
    apply PL.F.complexEmbedding.injective
    erw [stockPhys_table C Lb ci PL b false g pre hpre htal iS h0 _ readS,
      stockPhys_table C Lb ci PL b false g pre hpre htal iS h0 _ readS]
    congr 3
    funext j
    simp only [clsPins]
    congr 1
    funext s
    exact h j s
  local₀ x hx := by
    apply PL.F.complexEmbedding.injective
    refine (stockPhys_table C Lb ci PL b false g pre hpre htal iS h0 _ readS x).trans ?_
    obtain ⟨p, p', hp⟩ := hx
    have hz : gadgetTable C Lb ci b false g (clsPins (L := L) x) = 0 :=
      (hA _).symm.trans (A.local₀ _ ⟨p, p', by rw [colour_clsPins, colour_clsPins]; exact hp⟩)
    rw [hz, map_zero, mul_zero, map_zero]
  local₁ x hx := by
    apply PL.F.complexEmbedding.injective
    refine (stockPhys_table C Lb ci PL b false g pre hpre htal iS h0 _ readS x).trans ?_
    obtain ⟨p, p', hp⟩ := hx
    have hz : gadgetTable C Lb ci b false g (clsPins (L := L) x) = 0 :=
      (hA _).symm.trans (A.local₁ _ ⟨p, p', by rw [colour_clsPins, colour_clsPins]; exact hp⟩)
    rw [hz, map_zero, mul_zero, map_zero]
  restrict y := by
    refine (stockPhys_table C Lb ci PL b false g pre hpre htal iS h0 _ readS _).trans ?_
    have hx : clsPins (L := L) (fun j => ((physSetting C PL pi b).emb (y j)).val) =
        fun j => ((cableSetting C Lb ci b).emb (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j)))).val := by
      funext j
      simp only [clsIndex, Equiv.apply_symm_apply]
      rfl
    have hr := A.restrict fun j => clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j))
    have ht : Lb.F.complexEmbedding (gadgetTable C Lb ci b false g
        (clsPins (L := L) (fun j => ((physSetting C PL pi b).emb (y j)).val))) =
        ((((cableSetting C Lb ci b).w : ℂ))⁻¹) ^ n * f (List.ofFn fun j =>
          (cableSetting C Lb ci b).κ (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j)))) := by
      rw [hx, ← hA]; exact hr
    rw [ht]
    have hκ : ∀ j, (cableSetting C Lb ci b).κ (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j))) =
        (physSetting C PL pi b).κ (y j) := fun j => clsIndex_κ C Lb ci b _
    simp only [hκ]
    rw [show ((cableSetting C Lb ci b).w : ℂ) = fibreSize C from rfl,
      show ((physSetting C PL pi b).w : ℂ) = fibreSize C * (L.rowSize : ℂ) ^ 2 by
        simp]
    have ht : (L.rowSize : ℂ) ≠ 0 := by exact_mod_cast L.rowSize_pos.ne'
    have hw : (fibreSize C : ℂ) ≠ 0 := by
      have h1 := C.two_le_h; have h2 := C.s_pos
      exact_mod_cast (show fibreSize C ≠ 0 by unfold fibreSize; positivity)
    have key : ((L.rowSize : ℂ) ^ (Fintype.card g.V + 2 * n))⁻¹ * (L.rowSize : ℂ) ^ Fintype.card g.V *
        ((fibreSize C : ℂ)⁻¹) ^ n = (((fibreSize C : ℂ) * (L.rowSize : ℂ) ^ 2)⁻¹) ^ n := by
      field_simp
      rw [div_pow, div_pow, one_pow, mul_pow, ← pow_mul, pow_add]
      field_simp
    rw [← key]
    ring

/-- **The lifted identity on the physical colours of a lifted identity of the cable setting on
indices**, with a loop carrying `t^{-|V|}`. -/
def physIdentity (g : Gadget Lb.nb (2 * 2)) (A : LiftedIdentity (cableSetting C Lb ci b))
    (hA : ∀ x, A.table x = gadgetTable C Lb ci b true g x) (hconn : DrawingConn g.graph)
    (pre : Fin Lb.nb → Fin (m + 2))
    (hpre : ∀ e, (∀ a a', netMatrix L R (pre (g.kind e)) a a' = Lb.F.complexEmbedding (Lb.M (g.kind e) a a')) ∧
      netCharge m (pre (g.kind e)) = Lb.charge (g.kind e))
    (htal : Tallied g Lb.charge fun _ => 0) (iS : Fin m)
    (readS : ∀ u v, SymPlGH.Bridge.qbarComplexEmbedding (R iS u v) =
      if u = v then (((L.rowSize : ℂ)) ^ Fintype.card g.V)⁻¹ else 0) :
    PhysLiftedIdentity (physSetting C PL pi b) where
  table x := (stockPhys PL g pre iS (by norm_num)).value PL.M (strandPins (physColour q) true x)
  draw := (stockPhys PL g pre iS (by norm_num)).toCable true _ rfl fun _ => rfl
  conn := toCable_conn _ _ _ rfl _ (drawingConn_withEdge hconn _ _)
  bal := toCable_balanced _ _ _ rfl _ _ _ (tallied_zero _)
  local₀ x hx := by
    apply PL.F.complexEmbedding.injective
    refine (stockPhys_table C Lb ci PL b true g pre hpre htal iS (by norm_num) _ readS x).trans ?_
    obtain ⟨p, p', hp⟩ := hx
    have hz : gadgetTable C Lb ci b true g (clsPins (L := L) x) = 0 :=
      (hA _).symm.trans (A.local₀ _ ⟨p, p', by rw [colour_clsPins, colour_clsPins]; exact hp⟩)
    rw [hz, map_zero, mul_zero, map_zero]
  local₁ x hx := by
    apply PL.F.complexEmbedding.injective
    refine (stockPhys_table C Lb ci PL b true g pre hpre htal iS (by norm_num) _ readS x).trans ?_
    obtain ⟨p, p', hp⟩ := hx
    have hz : gadgetTable C Lb ci b true g (clsPins (L := L) x) = 0 :=
      (hA _).symm.trans (A.local₁ _ ⟨p, p', by rw [colour_clsPins, colour_clsPins]; exact hp⟩)
    rw [hz, map_zero, mul_zero, map_zero]
  restrict y := by
    apply PL.F.complexEmbedding.injective
    refine (stockPhys_table C Lb ci PL b true g pre hpre htal iS (by norm_num) _ readS _).trans ?_
    have hx : clsPins (L := L) (fun j => ((physSetting C PL pi b).emb (y j)).val) =
        fun j => ((cableSetting C Lb ci b).emb (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j)))).val := by
      funext j
      simp only [clsIndex, Equiv.apply_symm_apply]
      rfl
    have hr := A.restrict fun j => clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j))
    have ht : gadgetTable C Lb ci b true g
        (clsPins (L := L) (fun j => ((physSetting C PL pi b).emb (y j)).val)) =
        if (cableSetting C Lb ci b).κ (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y 0))) =
          (cableSetting C Lb ci b).κ (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y 1))) then 1 else 0 := by
      rw [hx, ← hA]; exact hr
    have hκ : ∀ j, (cableSetting C Lb ci b).κ (clsIndex C Lb ci b ((physSetting C PL pi b).emb (y j))) =
        (physSetting C PL pi b).κ (y j) := fun j => clsIndex_κ C Lb ci b _
    rw [ht]
    simp only [hκ]
    have hn : (L.rowSize : ℂ) ^ Fintype.card g.V ≠ 0 := pow_ne_zero _ (by exact_mod_cast L.rowSize_pos.ne')
    split_ifs with h
    · rw [map_one, map_one, mul_one, inv_mul_cancel₀ hn]
    · rw [map_zero, map_zero, mul_zero]

end PhysLift3

/-! ### A function of two cables realised by a network on indices -/

section Printed

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

/-- **A network realising a function of two cables** (Section 37.2): a drawn plane graph with the
four marked vertices `a₁, a'₁, a₂, a'₂` on its outer face, in this cyclic order, whose edges carry
`H`, `H̄` or insertable named matrices on indices; every marked vertex is even (the number of ends at
it of edges `H`, `H̄` is even); every other vertex is even or carries the moment of a degree of the
parity of this number; and its value at indices `a_i` of the positions `ρ_i` and `a'_i` of the outer
parts `j_i` is a fixed positive rational number times `F((ρ₁, j₁), (ρ₂, j₂))`. -/
structure PrintedNetwork (C : SeparatedChart P L X) (F : CableArg C → CableArg C → ℂ) where
  m : ℕ
  R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar
  insertable : ∀ j, ClassAdjoinable L (R j)
  net : Gadget (m + 2) 4
  moment : net.V → Option ℕ
  marked_even : ∀ p, Even (hEnds net (.inl p))
  inner_parity : ∀ v, hEnds net (.inr v) % 2 = (moment v).elim 0 id % 2
  c : ℚ
  c_pos : 0 < c
  value : ∀ a₁ a₁' a₂ a₂' : Fin L.order, printedValue L R net moment ![a₁, a₁', a₂, a₂'] =
    (c : ℂ) * F (cableAt C a₁ a₁') (cableAt C a₂ a₂')

theorem hEnds_eq_tally {m n : ℕ} (g : Gadget (m + 2) n) (w : Fin n ⊕ g.V) :
    (hEnds g w : ℤ) = graphTally g.graph (fun e => (isH m (g.kind e) : ℤ)) w := by
  classical
  unfold hEnds graphTally
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h1 : g.graph.src e = w <;> by_cases h2 : g.graph.dst e = w <;> simp [h1, h2, mul_two]

theorem hEnds_live {m n : ℕ} (g : Gadget (m + 2) n) (w : Fin n ⊕ (liveGadget g).V) :
    hEnds (liveGadget g) w = hEnds g (Sum.map id Subtype.val w) := by
  have h := graphTally_live g.graph (fun e => (isH m (g.kind e) : ℤ)) w
  have e1 := hEnds_eq_tally (liveGadget g) w
  have e2 := hEnds_eq_tally g (Sum.map id Subtype.val w)
  exact_mod_cast e1.trans (h.trans e2.symm)

theorem isH_relabel {m m' : ℕ} (ι : Fin m → Fin m') (k : Fin (m + 2)) :
    isH m' (Fin.addCases (fun j => Fin.castAdd 2 (ι j)) (fun i => Fin.natAdd m' i) k) = isH m k := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k <;> simp [isH]

theorem netCharge_relabel {m m' : ℕ} (ι : Fin m → Fin m') (k : Fin (m + 2)) :
    netCharge m' (Fin.addCases (fun j => Fin.castAdd 2 (ι j)) (fun i => Fin.natAdd m' i) k) = netCharge m k := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k <;> simp [netCharge]

theorem netMatrix_relabel {m m' : ℕ} {R : Fin m → Matrix (Fin L.order) (Fin L.order) Qbar}
    {R' : Fin m' → Matrix (Fin L.order) (Fin L.order) Qbar} (ι : Fin m → Fin m') (hι : ∀ j, R' (ι j) = R j)
    (k : Fin (m + 2)) :
    netMatrix L R' (Fin.addCases (fun j => Fin.castAdd 2 (ι j)) (fun i => Fin.natAdd m' i) k) = netMatrix L R k := by
  refine Fin.addCases (fun j => ?_) (fun i => ?_) k
  · simp [netMatrix, hι]
  · simp [netMatrix]

/-- The algebraic values of a network on indices. -/
theorem weightedValue_isAlgebraic {n : ℕ} {V E : Type} [Fintype V] [Fintype E]
    (G : PlanarHom.MultiGraph (Fin n ⊕ V) E) (A : E → Matrix (Fin L.order) (Fin L.order) ℂ)
    (wt : V → Fin L.order → ℂ) (hA : ∀ e a b, IsAlgebraic ℚ (A e a b)) (hw : ∀ v a, IsAlgebraic ℚ (wt v a))
    (x : Fin n → Fin L.order) : IsAlgebraic ℚ (vertexWeightedValue G A wt x) := by
  classical
  have key : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ integralClosure ℚ ℂ := fun z =>
    isAlgebraic_iff_isIntegral.trans Iff.rfl
  rw [key]
  unfold vertexWeightedValue
  exact Subalgebra.sum_mem _ fun col _ => Subalgebra.mul_mem _
    (Subalgebra.prod_mem _ fun v _ => (key _).mp (hw _ _))
    (Subalgebra.prod_mem _ fun e _ => (key _).mp (hA _ _ _))

theorem momentWeight_isAlgebraic (L : OrdLift P) (o : Option ℕ) (a : Fin L.order) :
    IsAlgebraic ℚ (momentWeight L o a) := by
  rcases o with _ | d
  · exact isAlgebraic_one
  · have key : ∀ z : ℂ, IsAlgebraic ℚ z ↔ z ∈ integralClosure ℚ ℂ := fun z =>
      isAlgebraic_iff_isIntegral.trans Iff.rfl
    rw [key]
    unfold momentWeight classMoment
    refine Subalgebra.sum_mem _ fun x _ => Subalgebra.pow_mem _ ((key _).mp ?_) _
    exact isAlgebraic_of_torsion ⟨L.period, L.toPeriodicLift.period_pos, phase_pow_period P L x⟩

end Printed

end SymPlGH.Paper.ModulusPrinted
