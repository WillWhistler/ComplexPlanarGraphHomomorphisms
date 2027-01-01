module

public import SymPlGH.Problem.TwoSorted.TwoSortedShoreTypedPhysicalSum
public import SymPlGH.Problem.OppositeDiamond
public import SymPlGH.Problem.TwoSortedProjection.TwoSortedProjectionBundleResiduePalette
public import PlanarHom.PlanarHeterogeneousGadgetInsertion
public import PlanarHom.TwoTerminalInsertDegree
public import PlanarHom.WheatstonePlanarGadget
public import PlanarHom.PlaneDrawingSelectiveReverse
public import PlanarHom.PlanarCofacialPolygonalization
public import Mathlib.Tactic

/-!
# Opposite-shore diamond with a physical chord

The two outside vertices are the column terminals. The two row
centres are joined by a copy of the supplied row-to-row gadget.
Two opposite arms have one edge and the other two have one fewer
edge than the chosen period.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open PlanarHom PlanarHom.TwoTerminal
open scoped BigOperators Matrix Classical

/-- The original four cross edges and the internal chord. -/
def oppositeDiamondFrame : TwoTerminal Bool (Fin 4 ⊕ Unit) where
  src
    | .inl e => .inr (decide (e.val % 2 = 1))
    | .inr _ => .inr false
  dst
    | .inl e => .inl (decide (2 ≤ e.val))
    | .inr _ => .inr true

/-- Occurrences on the four sides, in terminal order, with the conjugate
bundles on the second and third sides. -/
def oppositeDiamondCopies (period : ℕ) (e : Fin 4) : ℕ :=
  if e.val = 0 ∨ e.val = 3 then 1 else period - 1

/-- The edges of the opposite-shore diamond: the parallel copies of its four sides and the chord
    edges. -/
abbrev OppositeDiamondEdges (period : ℕ) (E : Type) :=
  (Σ e : Fin 4, Fin (oppositeDiamondCopies period e)) ⊕ E

/-- The inserted chord attaches to the two row centres. -/
def oppositeDiamondChordVertex {I : Type} :
    Bool ⊕ I → Bool ⊕ (Bool ⊕ I)
  | .inl b => .inr (.inl b)
  | .inr i => .inr (.inr i)

/-- The two centres and the chord's private vertices are distinct;
every cross-arm occurrence and every chord occurrence is retained. -/
def expandedOppositeDiamond {I E : Type}
    (period : ℕ) (G : TwoTerminal I E) :
    TwoTerminal (Bool ⊕ I) (OppositeDiamondEdges period E) where
  src
    | .inl e => .inr (.inl (decide (e.1.val % 2 = 1)))
    | .inr e => oppositeDiamondChordVertex (G.src e)
  dst
    | .inl e => .inl (decide (2 ≤ e.1.val))
    | .inr e => oppositeDiamondChordVertex (G.dst e)

/-- An expanded diamond uses the given palette at every edge and has
both exposed terminals on the shore opposite to the chord's. -/
def ShoreTyped.oppositeDiamond {I E : Type} {G : TwoTerminal I E}
    (g : ShoreTyped G true true) (period : ℕ) :
    ShoreTyped (expandedOppositeDiamond period G) false false where
  side
    | .inl _ => false
    | .inr (.inl _) => true
    | .inr (.inr i) => g.side (.inr i)
  left_side := rfl
  right_side := rfl
  edge_alternating := by
    have agreement (v : Bool ⊕ I) :
        (match oppositeDiamondChordVertex v with
          | .inl _ => false
          | .inr (.inl _) => true
          | .inr (.inr i) => g.side (.inr i)) = g.side v := by
      rcases v with (b | i)
      · cases b
        · exact g.left_side.symm
        · exact g.right_side.symm
      · rfl
    rintro (e | e)
    · exact Ne.symm Bool.false_ne_true
    · simpa only [expandedOppositeDiamond, agreement] using g.edge_alternating e

private theorem degree_eq_incidence_sum {V E : Type} [Fintype E]
    (G : MultiGraph V E) (v : V) :
    G.degree v = ∑ e : E, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) := by
  classical
  simp only [PlanarHom.MultiGraph.degree, Finset.card_filter, Finset.sum_add_distrib]

/-- Both old terminal occurrences have degree exactly the chosen
period. The formula also permits an empty conjugate bundle. -/
theorem expandedOppositeDiamond_degree_terminal {I E : Type} [Fintype E]
    (period : ℕ) (period_pos : 0 < period) (G : TwoTerminal I E) (b : Bool) :
    (expandedOppositeDiamond period G).degree (.inl b) = period := by
  classical
  rw [degree_eq_incidence_sum, Fintype.sum_sum_type, Fintype.sum_sigma]
  have chord (v : Bool ⊕ I) : oppositeDiamondChordVertex v ≠ .inl b := by cases v <;> simp [oppositeDiamondChordVertex]
  cases b <;> simp [expandedOppositeDiamond, chord, Fin.sum_univ_succ, oppositeDiamondCopies]
  · change Fintype.card (Fin 1) + Fintype.card (Fin (period - 1)) = period
    simpa only [Fintype.card_fin] using (show 1 + (period - 1) = period by omega)
  · change Fintype.card (Fin (period - 1)) + Fintype.card (Fin 1) = period
    simpa only [Fintype.card_fin] using (show (period - 1) + 1 = period by omega)

/-- A centre keeps the incidences of its chord terminal and gains
exactly one period of incidences from the cross edges. -/
theorem expandedOppositeDiamond_degree_centre {I E : Type} [Fintype E]
    (period : ℕ) (period_pos : 0 < period) (G : TwoTerminal I E) (b : Bool) :
    (expandedOppositeDiamond period G).degree (.inr (.inl b)) = period + G.degree (.inl b) := by
  classical
  rw [degree_eq_incidence_sum, Fintype.sum_sum_type, Fintype.sum_sigma, degree_eq_incidence_sum]
  have chord (v : Bool ⊕ I) : oppositeDiamondChordVertex v = .inr (.inl b) ↔ v = .inl b := by
    cases v <;> simp [oppositeDiamondChordVertex]
  cases b <;> simp [expandedOppositeDiamond, chord, Fin.sum_univ_succ, oppositeDiamondCopies]
  all_goals
    refine congrArg₂ Nat.add ?_ (Finset.sum_congr rfl (fun _ _ => ?_))
    · first
      | change Fintype.card (Fin 1) + Fintype.card (Fin (period - 1)) = period
      | change Fintype.card (Fin (period - 1)) + Fintype.card (Fin 1) = period
      simp only [Fintype.card_fin]
      omega
    · split_ifs <;> rfl

/-- Every private chord vertex keeps its exact incidence degree. -/
theorem expandedOppositeDiamond_degree_private {I E : Type} [Fintype E]
    (period : ℕ) (G : TwoTerminal I E) (i : I) :
    (expandedOppositeDiamond period G).degree (.inr (.inr i)) = G.degree (.inr i) := by
  classical
  rw [degree_eq_incidence_sum, Fintype.sum_sum_type, degree_eq_incidence_sum]
  have chord (v : Bool ⊕ I) : oppositeDiamondChordVertex v = .inr (.inr i) ↔ v = .inr i := by
    cases v <;> simp [oppositeDiamondChordVertex]
  simp [expandedOppositeDiamond, chord]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> rfl


open MultiGraph in
private theorem oppositeDiamondFrame_augmented_planar :
    (oppositeDiamondFrame.withEdge (.inl false) (.inl true)).Planar := by
  let base := wheatstone.withEdge (.inl false) (.inl true)
  let flip : Fin 5 ⊕ Unit → Bool := Sum.elim (fun e => decide (e.val = 0 ∨ e.val = 2)) (fun _ => false)
  have plane : base.Planar :=
    wheatstoneStrip.outerCofacial.withEdge_planar (by simp)
  let edges : Fin 5 ≃ Fin 4 ⊕ Unit :=
    (Equiv.swap (1 : Fin 5) 2).trans
      ((finSumFinEquiv : Fin 4 ⊕ Fin 1 ≃ Fin 5).symm.trans
        (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique (Fin 1) Unit)))
  let iso : IncidenceEquiv (base.reverseWhere flip)
      (oppositeDiamondFrame.withEdge (.inl false) (.inl true)) := {
    vertex := Equiv.refl _
    edge := Equiv.sumCongr edges (Equiv.refl _)
    src_eq := by rintro (e | ⟨⟩); fin_cases e <;> rfl; rfl
    dst_eq := by rintro (e | ⟨⟩); fin_cases e <;> rfl; rfl }
  exact iso.planar_iff.mp (plane.reverseWhere flip)

private abbrev AugmentedDiamondEdges := (Fin 4 ⊕ Unit) ⊕ Unit

private def diamondSlotPrivate (I : Type) : AugmentedDiamondEdges → Type
  | .inl (.inr _) => I
  | _ => Empty

private def diamondSlotEdges (period : ℕ) (E : Type) : AugmentedDiamondEdges → Type
  | .inl (.inl e) => Fin (oppositeDiamondCopies period e)
  | .inl (.inr _) => E
  | .inr _ => Fin 1

private def diamondSlotGadget {I E : Type} (period : ℕ) (G : TwoTerminal I E) :
    (e : AugmentedDiamondEdges) → TwoTerminal (diamondSlotPrivate I e) (diamondSlotEdges period E e)
  | .inl (.inl e) => parallelEdges (oppositeDiamondCopies period e)
  | .inl (.inr _) => G
  | .inr _ => parallelEdges 1

private def diamondSlotPrivateEquiv (I : Type) :
    (Σ e : AugmentedDiamondEdges, diamondSlotPrivate I e) ≃ I where
  toFun
    | ⟨.inl (.inl _), v⟩ => v.elim
    | ⟨.inl (.inr _), v⟩ => v
    | ⟨.inr _, v⟩ => v.elim
  invFun v := ⟨.inl (.inr ()), v⟩
  left_inv := by rintro ⟨((e | ⟨⟩) | ⟨⟩), v⟩; exact v.elim; rfl; exact v.elim
  right_inv _ := rfl

private def diamondSlotEdgeEquiv (period : ℕ) (E : Type) :
    (Σ e : AugmentedDiamondEdges, diamondSlotEdges period E e) ≃ OppositeDiamondEdges period E ⊕ Unit where
  toFun
    | ⟨.inl (.inl e), i⟩ => .inl (.inl ⟨e, i⟩)
    | ⟨.inl (.inr _), g⟩ => .inl (.inr g)
    | ⟨.inr _, _⟩ => .inr ()
  invFun
    | .inl (.inl ⟨e, i⟩) => ⟨.inl (.inl e), i⟩
    | .inl (.inr g) => ⟨.inl (.inr ()), g⟩
    | .inr _ => ⟨.inr (), (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨((e | ⟨⟩) | ⟨⟩), i⟩
    · rfl
    · rfl
    · have hi : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      cases hi
      rfl
  right_inv := by rintro ((⟨e, i⟩ | g) | ⟨⟩) <;> rfl

open MultiGraph in
private def expandedOppositeDiamondAugmentedEquiv {I E : Type}
    (period : ℕ) (G : TwoTerminal I E) :
    IncidenceEquiv
      ((oppositeDiamondFrame.withEdge (.inl false) (.inl true)).insertFamily
        (diamondSlotGadget period G))
      ((expandedOppositeDiamond period G).withEdge (.inl false) (.inl true)) where
  vertex := (Equiv.sumCongr (Equiv.refl _) (diamondSlotPrivateEquiv I)).trans
    (Equiv.sumAssoc _ _ _)
  edge := diamondSlotEdgeEquiv period E
  src_eq := by
    rintro ⟨((e | ⟨⟩) | ⟨⟩), i⟩
    · rfl
    · rcases h : G.src i with (b | j) <;> simp [withEdge, insertFamily, insertFamilyVertex, h,
        diamondSlotGadget, diamondSlotEdgeEquiv, diamondSlotPrivateEquiv, expandedOppositeDiamond,
        oppositeDiamondFrame, oppositeDiamondChordVertex]
      cases b <;> rfl
    · rfl
  dst_eq := by
    rintro ⟨((e | ⟨⟩) | ⟨⟩), i⟩
    · rfl
    · rcases h : G.dst i with (b | j) <;> simp [withEdge, insertFamily, insertFamilyVertex, h,
        diamondSlotGadget, diamondSlotEdgeEquiv, diamondSlotPrivateEquiv, expandedOppositeDiamond,
        oppositeDiamondFrame, oppositeDiamondChordVertex]
      cases b <;> rfl
    · rfl

open MultiGraph in
/-- The expanded diamond is an outer-cofacial gadget. The proof retains
one auxiliary terminal arc through the five replacements, then deletes
it to recover the shared face of the two exposed terminals. -/
theorem expandedOppositeDiamond_planarEdgeGadget {I E : Type} [Finite I] [Finite E]
    (period : ℕ) (G : TwoTerminal I E) (drawing : PlanarEdgeGadget G) :
    PlanarEdgeGadget (expandedOppositeDiamond period G) := by
  let _ : ∀ e, Finite (diamondSlotPrivate I e) := by
    rintro ((e | ⟨⟩) | ⟨⟩) <;> dsimp [diamondSlotPrivate] <;> infer_instance
  let _ : ∀ e, Finite (diamondSlotEdges period E e) := by
    rintro ((e | ⟨⟩) | ⟨⟩) <;> dsimp [diamondSlotEdges] <;> infer_instance
  have macros (e : AugmentedDiamondEdges) : PlanarEdgeGadget (diamondSlotGadget period G e) := by
    rcases e with ((e | ⟨⟩) | ⟨⟩)
    · exact (StripDrawing.parallelEdges _).planarEdgeGadget
    · exact drawing
    · exact (StripDrawing.parallelEdges 1).planarEdgeGadget
  have placed := oppositeDiamondFrame_augmented_planar.insertFamily (diamondSlotGadget period G) macros
  obtain ⟨d⟩ := (expandedOppositeDiamondAugmentedEquiv period G).planar_iff.mp placed
  obtain ⟨straight, contact⟩ := d.withoutAddedEdge_cofacial.exists_straightTerminalDrawing (by simp)
  obtain ⟨normal, box, left, right⟩ :=
    straight.exists_normalizedSlitDrawing (by simp) contact
  exact (stripDrawingOfSlit normal box left right).planarEdgeGadget

/-- The exact-field contraction of the two row centres with the
four arm weights. -/
def oppositeDiamondFieldKernel {C R K : Type} [Fintype R] [CommSemiring K]
    (period : ℕ) (A : Matrix C R K) (S : Matrix R R K) : Matrix C C K :=
  fun j l => ∑ a, ∑ b, S a b *
    (A j a * A j b ^ (period - 1) * A l a ^ (period - 1) * A l b)

section Value

variable {I E C R K : Type} {G : TwoTerminal I E}
  [Fintype I] [Fintype E] [Fintype C] [Fintype R] [CommSemiring K]

private def diamondArmWeight (period : ℕ) (A : Matrix C R K)
    (j l : C) (a b : C ⊕ R) : K :=
  symmetricShoreTable A a (.inl j) * symmetricShoreTable A b (.inl j) ^ (period - 1) *
    symmetricShoreTable A a (.inl l) ^ (period - 1) * symmetricShoreTable A b (.inl l)

omit [Fintype I] [Fintype E] [Fintype C] [Fintype R] in
private theorem diamond_arm_product
    (period : ℕ) (A : Matrix C R K) (j l : C) (a b : C ⊕ R) (η : I → C ⊕ R) :
    (∏ e : (Σ i : Fin 4, Fin (oppositeDiamondCopies period i)),
      symmetricShoreTable A
        (extend (.inl j) (.inl l) (Sum.elim (fun t => cond t b a) η)
          ((expandedOppositeDiamond period G).src (.inl e)))
        (extend (.inl j) (.inl l) (Sum.elim (fun t => cond t b a) η)
          ((expandedOppositeDiamond period G).dst (.inl e)))) =
      diamondArmWeight period A j l a b := by
  rw [Fintype.prod_sigma]
  simp only [expandedOppositeDiamond, extend, Sum.elim_inr, Sum.elim_inl]
  simp [Fin.prod_univ_succ, oppositeDiamondCopies, diamondArmWeight, mul_assoc]
  change symmetricShoreTable A a (.inl j) ^ Fintype.card (Fin 1) *
    (symmetricShoreTable A b (.inl j) ^ Fintype.card (Fin (period - 1)) *
      (symmetricShoreTable A a (.inl l) ^ Fintype.card (Fin (period - 1)) *
        symmetricShoreTable A b (.inl l) ^ Fintype.card (Fin 1))) = _
  simp only [Fintype.card_fin, pow_one]

/-- Every chord vertex retains its original mark weight, including
isolated private vertices. The two centres have unit weight on the
row shore and the exposed terminals are left unweighted. -/
theorem ShoreTyped.oppositeDiamond_privateMarkedPhysicalSum
    (g : ShoreTyped G true true) (period : ℕ) (A : Matrix C R K)
    (w : I → C ⊕ R → K) (j l : C) :
    (g.oppositeDiamond period).privateMarkedPhysicalSum A (Sum.elim (fun _ _ => 1) w)
        (.inl j) (.inl l) =
      oppositeDiamondFieldKernel period A
        (fun a b => g.privateMarkedPhysicalSum A w (.inr a) (.inr b)) j l := by
  classical
  unfold privateMarkedPhysicalSum oppositeDiamondFieldKernel
  rw [sum_colorings_sum, sum_colorings_bool]
  simp only [Fintype.prod_sum_type, Fintype.prod_bool, Sum.elim_inl, Sum.elim_inr,
    Bool.cond_false, Bool.cond_true, oppositeDiamond, diamond_arm_product]
  have attachment (a b : R) (η : I → C ⊕ R) (v : Bool ⊕ I) :
      extend (.inl j) (.inl l) (Sum.elim (fun t => cond t (.inr b) (.inr a)) η)
          (oppositeDiamondChordVertex v) = extend (.inr a) (.inr b) η v := by
    rcases v with (t | i)
    · cases t <;> rfl
    · rfl
  simp only [Fintype.sum_sum_type, sumColourShore, Bool.false_eq_true, ↓reduceIte,
    one_mul, zero_mul, Finset.sum_const_zero, zero_add]
  simp only [expandedOppositeDiamond, attachment, diamondArmWeight, symmetricShoreTable,
    Matrix.add_apply, Matrix.transpose_apply, forwardShoreTable, zero_add]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
    Finset.sum_congr rfl (fun _ _ => ?_)))
  ac_rfl

end Value

open scoped ComplexOrder in
/-- At a fixed torsion period, the physical power on each inverse arm
is the conjugate entry of the realized Hadamard block. -/
theorem oppositeDiamondFieldKernel_embed
    {q : ℕ} {K : Type} [CommSemiring K] (φ : K →+* ℂ)
    (period : ℕ) (period_pos : 0 < period)
    (A : Matrix (Fin q) (Fin q) K) (S : Matrix (Fin q) (Fin q) K)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (T : Matrix (Fin q) (Fin q) ℝ)
    (hA : ∀ j a, φ (A j a) = H a j)
    (hT : ∀ a b, φ (S a b) = (T a b : ℂ))
    (torsion : ∀ a j, H a j ^ period = 1)
    (j l : Fin q) : φ (oppositeDiamondFieldKernel period A S j l) = oppositeDiamond H T j l := by
  have inverseArm (a j : Fin q) : H a j ^ (period - 1) = star (H a j) := by
    have unit : H a j * star (H a j) = 1 :=
      Unitary.mul_star_self_of_mem (hadamard.apply_mem a j)
    have hne : H a j ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at unit
      exact zero_ne_one unit
    apply mul_left_cancel₀ hne
    rw [← pow_succ', show period - 1 + 1 = period by omega, torsion, unit]
  rw [oppositeDiamond_apply]
  simp only [oppositeDiamondFieldKernel, map_sum, map_mul, map_pow, hA, hT, inverseArm, star_mul, star_star]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

open scoped ComplexOrder in
/-- A PSD chord gives the real opposite-shore diamond after applying
the original exact-field embedding. -/
theorem oppositeDiamondFieldKernel_embed_realOppositeDiamond
    {q : ℕ} {K : Type} [CommSemiring K] (φ : K →+* ℂ)
    (period : ℕ) (period_pos : 0 < period)
    (A : Matrix (Fin q) (Fin q) K) (S : Matrix (Fin q) (Fin q) K)
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (T : Matrix (Fin q) (Fin q) ℝ) (positive : T.PosSemidef)
    (hA : ∀ j a, φ (A j a) = H a j)
    (hT : ∀ a b, φ (S a b) = (T a b : ℂ))
    (torsion : ∀ a j, H a j ^ period = 1)
    (j l : Fin q) :
    φ (oppositeDiamondFieldKernel period A S j l) = (realOppositeDiamond H T j l : ℂ) := by
  rw [oppositeDiamondFieldKernel_embed φ period period_pos A S H hadamard T hA hT torsion]
  apply Complex.eq_re_of_ofReal_le (r := 0)
  rw [Complex.ofReal_zero]
  exact oppositeDiamond_entry_nonnegative H T positive j l

section Residues

variable {I E : Type} {G : TwoTerminal I E} [Fintype E]
  {l r : ℕ} {P : Presentation r l}

namespace ShoreTyped

/-- The original palette marks at a private vertex have the residue
of that vertex's incidence degree on its declared shore. -/
def PrivateResidueLaw {a b : Bool} (g : ShoreTyped G a b)
    (R : ResiduePalette P) (left : I → List (Fin P.leftFields.length))
    (right : I → List (Fin P.rightFields.length)) : Prop :=
  ∀ i : I, if g.side (.inr i) then
    ((left i).map R.left_grade).sum % R.leftOrder = G.degree (.inr i) % R.leftOrder
  else
    ((right i).map R.right_grade).sum % R.rightOrder = G.degree (.inr i) % R.rightOrder

/-- The centres need no marks. Their added cross incidences are one
period, the inserted chord is neutral at its ends, and its private
mark words remain literal. -/
theorem oppositeDiamond_residue
    (g : ShoreTyped G true true) (period : ℕ) (period_pos : 0 < period)
    (R : ResiduePalette P) (left : I → List (Fin P.leftFields.length))
    (right : I → List (Fin P.rightFields.length))
    (leftPeriod : R.leftOrder ∣ period) (rightPeriod : R.rightOrder ∣ period)
    (neutral : ∀ b, R.leftOrder ∣ G.degree (.inl b))
    (marks : g.PrivateResidueLaw R left right) :
    (∀ b, R.rightOrder ∣ (expandedOppositeDiamond period G).degree (.inl b)) ∧
      (g.oppositeDiamond period).PrivateResidueLaw R (Sum.elim (fun _ => []) left)
        (Sum.elim (fun _ => []) right) := by
  refine ⟨?_, ?_⟩
  · intro b
    rw [expandedOppositeDiamond_degree_terminal period period_pos G b]
    exact rightPeriod
  · rintro (b | i)
    · change 0 % R.leftOrder =
        (expandedOppositeDiamond period G).degree (.inr (.inl b)) % R.leftOrder
      rw [expandedOppositeDiamond_degree_centre period period_pos G b,
        Nat.zero_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_add leftPeriod (neutral b))]
    · have hi := marks i
      simpa only [PrivateResidueLaw, oppositeDiamond, Sum.elim_inr, expandedOppositeDiamond_degree_private]
        using hi

end ShoreTyped
end Residues

end SymPlGH.TwoSorted
