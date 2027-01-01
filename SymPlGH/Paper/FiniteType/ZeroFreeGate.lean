module

public import SymPlGH.Decision.Run.SheetReject

/-!
# The sheet gate accepts every code of an ordinary periodic lift

The admissibility test of the sheet stage (`Sheet.gate`, Section 40) asks for a shape without axes whose core
classes have one size on each shore and whose equations have a solution with roots of unity
of order dividing `Nt c`. An ordinary periodic lift is a presentation
without axes. Normalised at one colour, its phases and core entries are
ratios of entries, so they lie in the field of the code and have order
dividing `Nt c` (`GridPresentation.normalize_pow`). Its own shape then
passes the gate.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteType

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Structure SymPlGH.Assembly
open SymPlGH.Decision.Run SymPlGH.Decision.Run.Sheet
open PlanarCounting.Statement SymPlGH.GHStatement

section Grid

variable {q : ℕ} {D : Fin q → Fin q → ℂ}

theorem isOfFinOrder_of_pow {z : ℂ} (h : ∃ n, 0 < n ∧ z ^ n = 1) : IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr h

/-- An ordinary periodic lift as a presentation without axes. -/
def gridOfLift (L : OrdinaryLift D) : GridPresentation D where
  Core := Fin L.order
  Axis := Empty
  leftCore := L.rowClass
  leftWord := fun _ e => e.elim
  rightCore := L.rowClass
  rightWord := fun _ e => e.elim
  left_onto := fun a s => by
    have hpos : 0 < Fintype.card {x // L.rowClass x = a} := by
      rw [L.row_card a]; exact L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨x, hx, funext fun e => e.elim⟩
  right_onto := fun a s => by
    have hpos : 0 < Fintype.card {x // L.rowClass x = a} := by
      rw [L.row_card a]; exact L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
    exact ⟨x, hx, funext fun e => e.elim⟩
  scale := L.scale
  scale_ne_zero := L.scale_ne_zero
  leftPhase := L.rowPhase
  rightPhase := L.rowPhase
  leftPhase_torsion := fun x => isOfFinOrder_of_pow (L.rowPhase_torsion x)
  rightPhase_torsion := fun x => isOfFinOrder_of_pow (L.rowPhase_torsion x)
  core := L.core
  core_torsion := fun a b => isOfFinOrder_of_pow (L.core_torsion a b)
  hadamard := by rw [Fintype.card_fin]; exact L.hadamard
  axis := fun e => e.elim
  axis_ne_zero := fun e => e.elim
  axis_ne_one := fun e => e.elim
  axis_ne_neg_one := fun e => e.elim
  entry := fun x y => by
    rw [L.entry x y, ← L.phase_eq, ← L.class_eq]
    simp [wordFactor]
  leftMoment := fun _ => ⟨fun e => e.elim, fun a s => by
    rw [show s = fun _ => false from funext fun e => e.elim]
    simp [wordSign]⟩
  rightMoment := fun _ => ⟨fun e => e.elim, fun a s => by
    rw [show s = fun _ => false from funext fun e => e.elim]
    simp [wordSign]⟩

theorem gridOfLift_isOrdinary (L : OrdinaryLift D) : (gridOfLift L).IsOrdinary := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact L.core_symmetric

theorem gridOfLift_reduced (L : OrdinaryLift D) : (gridOfLift L).Reduced := fun e => e.elim

theorem lift_pos (L : OrdinaryLift D) : 0 < q := by
  by_contra h
  have h0 : q = 0 := by omega
  subst h0
  have := L.row_card ⟨0, L.order_pos⟩
  rw [Fintype.card_eq_zero] at this
  exact absurd this.symm (Nat.pos_iff_ne_zero.mp L.rowSize_pos)

end Grid

/-- The shape of a presentation without axes has no word labels. -/
theorem shapeOf_noAxes {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    [IsEmpty G.Axis] :
    (shapeOf G).e = 0 ∧ (shapeOf G).n2 = 0 ∧ (shapeOf G).n4 = 0 := by
  have hcard : Fintype.card G.Axis = 0 := Fintype.card_eq_zero
  have hm : ∀ s, (maskF G s : ℕ) = 0 := fun s => by
    have h1 := (maskF G s).is_lt
    have h2 : 2 ^ Fintype.card G.Axis = 1 := by rw [hcard, pow_zero]
    omega
  refine ⟨hcard, ?_, ?_⟩
  · change (finFunctionFinEquiv (fun x : Fin l => maskF G (G.leftWord x)) : ℕ) = 0
    rw [finFunctionFinEquiv_apply]
    simp [hm]
  · change (finFunctionFinEquiv (fun y : Fin r => maskF G (G.rightWord y)) : ℕ) = 0
    rw [finFunctionFinEquiv_apply]
    simp [hm]

/-- The core classes of the shape of a presentation have the sizes of its
classes. -/
theorem cntL_shapeOf_left {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    (a : Fin (Fintype.card G.Core)) :
    cntL l (shapeOf G).lc a = Fintype.card {x // G.leftCore x = (σ G).symm a} := by
  rw [← card_eq_cntL (fun x => σ G (G.leftCore x)) (shapeOf G).lc
    (fun x => (shapeOf_lc G x).symm) a]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => (σ G).eq_symm_apply.symm)

theorem cntL_shapeOf_right {l r : ℕ} {A : Fin l → Fin r → ℂ} (G : GridPresentation A)
    (a : Fin (Fintype.card G.Core)) :
    cntL r (shapeOf G).rc a = Fintype.card {y // G.rightCore y = (σ G).symm a} := by
  rw [← card_eq_cntL (fun y => σ G (G.rightCore y)) (shapeOf G).rc
    (fun y => (shapeOf_rc G y).symm) a]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun y => (σ G).eq_symm_apply.symm)

/-- **The gate accepts the code of an ordinary periodic lift.** At a code
denoting an ordinary edge whose table is an ordinary periodic lift, the
admissibility test of the sheet stage passes. -/
theorem gate_of_denotes_ordinaryLift {c : SheetCode} {q : ℕ} {P : Presentation q}
    (hD : Denotes c (.ordinary P)) (L : OrdinaryLift (EdgeProblem.ordinary P).entry) :
    gate c = true := by
  have hq := lift_pos L
  obtain ⟨hord, hrows, hcols, Ls, hL, hent⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  have hT : ∀ w ∈ (genField Ls).toSubfield, IsOfFinOrder w →
      w ^ Spec.tExp (o, (l', r'), vs, es) = 1 := fun w hw ht => M1.pow_tExp hL hw ht
  change l' = _ at hrows
  change r' = _ at hcols
  change o = true at hord
  subst hrows hcols hord
  let G := gridOfLift L
  have mode : G.IsOrdinary := gridOfLift_isOrdinary L
  let x0 : Fin r' := ⟨0, hq⟩
  have hx0 : G.leftWord x0 = fun _ => false := funext fun e => e.elim
  have hy0 : G.rightWord x0 = fun _ => false := funext fun e => e.elim
  have hAK : ∀ x y, (EdgeProblem.ordinary P).entry x y ∈ (genField Ls).toSubfield := fun x y => by
    rw [(hent x y).2]; exact val_mem_genField Ls _
  obtain ⟨hp, hp', hc⟩ := G.normalize_pow _ hAK _ hT x0 x0 hx0 hy0
  have hA' : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols),
      (EdgeProblem.ordinary P).entry x y =
      (fun x y : ℕ => NumC.val (envOf Ls) (SheetCode.entry (true, (r', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  obtain ⟨hdo, hso⟩ := ordinary_shapeOf (G.normalize_isOrdinary mode x0)
  have hsem := sem_valsOf (G := G.normalize x0 x0)
    (A' := fun x y : ℕ => NumC.val (envOf Ls) (SheetCode.entry (true, (r', r'), vs, es) x y)) hA'
    (G.normalize_reduced x0 x0 (gridOfLift_reduced L))
    hp hp' hc true (fun _ => hso)
  have hdisc := shapeOf_disc (G.normalize x0 x0) hq true (fun _ => hdo)
  obtain ⟨b1, -, b3, -, b5, -⟩ := shapeOf_bounds (G.normalize x0 x0) hq
  have : IsEmpty (G.normalize x0 x0).Axis := inferInstanceAs (IsEmpty Empty)
  obtain ⟨he, hn2, hn4⟩ := shapeOf_noAxes (G.normalize x0 x0)
  have hmem : shapeOf (G.normalize x0 x0) ∈ gateShapes r' r' := mem_gateShapes b1 he b3 hn2 b5 hn4
  have hrow : ∀ a (ha : a < (shapeOf (G.normalize x0 x0)).m),
      cntL r' (shapeOf (G.normalize x0 x0)).lc a = L.rowSize := fun a ha =>
    (cntL_shapeOf_left (G.normalize x0 x0) ⟨a, ha⟩).trans (L.row_card _)
  have hcol : ∀ a (ha : a < (shapeOf (G.normalize x0 x0)).m),
      cntL r' (shapeOf (G.normalize x0 x0)).rc a = L.rowSize := fun a ha =>
    (cntL_shapeOf_right (G.normalize x0 x0) ⟨a, ha⟩).trans (L.row_card _)
  have huni : Uni r' r' (shapeOf (G.normalize x0 x0)) := by
    refine ⟨fun a ha => ?_, fun b hb => ?_⟩
    · rw [hrow a ha, hrow 0 hdisc.1]
    · rw [hcol b hb, hcol 0 hdisc.1]
  refine List.any_eq_true.2 ⟨shapeOf (G.normalize x0 x0), hmem, ?_⟩
  simp only [gatePassB, Bool.and_eq_true]
  exact ⟨⟨(discB_iff _ _ _ _).2 hdisc, (uniB_iff _ _ _).2 huni⟩,
    sentB_complete hL (fun x hx y hy => (hent ⟨x, hx⟩ ⟨y, hy⟩).1) _ hsem⟩

end SymPlGH.Paper.FiniteType
