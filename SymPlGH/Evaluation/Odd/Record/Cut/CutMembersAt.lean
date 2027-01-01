module

public import SymPlGH.Evaluation.Odd.Record.ColourSpanningAt
public import SymPlGH.Evaluation.Odd.Record.RealizationDataAt
public import SymPlGH.Evaluation.Odd.Record.StepFourRecord
public import SymPlGH.Evaluation.Odd.Record.Corner.CornerChecks
public import SymPlGH.Evaluation.Odd.Record.PhaseTablesAt
public import SymPlGH.Evaluation.Odd.Record.RationalReadingAt

/-!
# The cut members of the canonical family at a member

Lemma 15.24.

At a member `C` of the phase calculation over an abstract action, the cut members of the canonical family
(`PhaseComp.cutMembers`): the canonical placements of a list of coloured generators cut by a corner projection `D` on
both sides, in the order of `familyIndex`, zero where the class counts do not fit. On a word of read pieces, at a
realization of the member whose domain contains the generators:

* `Realization.corner_mem`: the corner projection lies in the domain (a rational combination of structural states,
  `cornerFacts'`); `Realization.cornerState_cut`: the cut `D g D` of a state of the domain is a corner state;
  `Realization.cutMembers_cornerState`: the cut members are corner states.
* `Realization.mem_span_cutMembers`: with the spanning property inside the domain (`SpanningForIn`) and every
  transposition variant listed, the cuts of the states of the domain lie in the span of the cut members.
* For a realization from realization data (`RealizationData.toRealization`): the checking entries at tuples constant
  on the classes are unchanged by the cut (`RealizationData.chkAt_cornerCut`: `ω(D)` fixes the basis vectors of such
  tuples), and the operator of a product of realized states is the product of their operators
  (`RealizationData.opOfK_wordProd`); these are the cases of `Realization.chkAt_cornerCut` and
  `Realization.opOfK_wordProd`, which hold at any realization of the member.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Evaluation.Odd.Overlap (SiteMatrix sgn)
open RecordDatum
open scoped BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

open VerShared (opCoords classAverageOp classAverageOp_idem exists_opCoords opOf_opCoords classAverageOp_row_of_constant
  classAverageOp_col_of_constant)

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

variable (C) in
/-- **The cut members of the canonical family** at the member (Section 15), in the order of `familyIndex`: the
canonical placement cut by `D` on both sides, zero where the class counts do not fit. -/
def cutMembers {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf)) (bs : List (Cl → Bool)) (U : List (Fin V.pieces))
    (cls : Fin U.length → Cl) (D : C.NMor [] U) : List (R.OMap (A.nw []) (A.nw U)) :=
  (familyIndex gens.length U.length bs).map fun nb =>
    ((canonicalPlacement C U cls gens nb).map fun m => (cornerCut D m).1).getD 0

namespace Realization

variable {P : PhaseRecipe R laws} (Rz : C.Realization P)

/-- A product of states of the domain lies in the domain. -/
private theorem wordProd_mem {U : List (Fin V.pieces)} {p q : C.NMor [] U} (hp : p.1 ∈ Rz.dom [] U)
    (hq : q.1 ∈ Rz.dom [] U) : (wordProd p q).1 ∈ Rz.dom [] U :=
  Rz.comp_mem _ _ (Rz.tensor_mem _ _ hp hq) (structural_mem_dom Rz (isStructural_wordMul U))

private theorem cornerCut_mem {U : List (Fin V.pieces)} {Dst m : C.NMor [] U} (hD : Dst.1 ∈ Rz.dom [] U)
    (hm : m.1 ∈ Rz.dom [] U) : (cornerCut Dst m).1 ∈ Rz.dom [] U :=
  Rz.wordProd_mem (Rz.wordProd_mem hD hm) hD

/-- **The corner projection lies in the realized domain** (Lemma 15.24: a rational combination of structural
states, `cornerFacts'`), on a word of read pieces. -/
theorem corner_mem {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : C.NMor [] U)
    (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) : Dst.1 ∈ Rz.dom [] U := by
  obtain ⟨D', hω, ps, q, hs, he⟩ := cornerFacts' (C := C) U Cl cls hcls hU
  have : Dst = D' := NMor.ω_injective (hD.trans hω.symm)
  subst this
  rw [he]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨pq, hpq, rfl⟩ := List.mem_map.mp hy
  exact Submodule.smul_mem _ _ (structural_mem_dom Rz (hs _ (List.of_mem_zip hpq).1).isStructural)

/-- **Cuts by the corner projection are corner states**, on a word of read pieces. -/
theorem cornerState_cut {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : C.NMor [] U)
    (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (m : C.NMor [] U) (hm : m.1 ∈ Rz.dom [] U) :
    CornerState Rz U Dst (cornerCut Dst m).1 := by
  refine ⟨Rz.cornerCut_mem (Rz.corner_mem hU cls hcls Dst hD) hm, cornerCut Dst m, rfl, ?_⟩
  apply NMor.ω_injective
  obtain ⟨X, hX⟩ := exists_opCoords m.ω
  have h1 : (cornerCut Dst m).ω = opCoords U (V.classAverageOp U cls * X * V.classAverageOp U cls) := by
    rw [cornerCut, ω_wordProd hU (ω_wordProd hU hD hX) hD]
  change (wordProd (wordProd Dst (cornerCut Dst m)) Dst).ω = _
  rw [ω_wordProd hU (ω_wordProd hU hD h1) hD, h1]
  congr 1
  have hi := classAverageOp_idem U cls hcls
  calc V.classAverageOp U cls * (V.classAverageOp U cls * X * V.classAverageOp U cls) * V.classAverageOp U cls
      = (V.classAverageOp U cls * V.classAverageOp U cls) * X *
          (V.classAverageOp U cls * V.classAverageOp U cls) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi]

/-- The zero state is a corner state, on a word of read pieces. -/
theorem cornerState_zero {U : List (Fin V.pieces)} (hU : C.LiveWord U) (Dst : C.NMor [] U) :
    CornerState Rz U Dst 0 := by
  refine ⟨Submodule.zero_mem _, zeroState C U, rfl, ?_⟩
  apply NMor.ω_injective
  have h0 : (zeroState C U).ω = opCoords U 0 := by
    have hz : opCoords U (0 : Matrix (WordIdx V.spin U) (WordIdx V.spin U) ℂ) = 0 := by
      ext y u
      simp [VerShared.opCoords]
    rw [hz]
    change C.omega [] U (cplx 0) = 0
    rw [show cplx (0 : R.OMap (A.nw []) (A.nw U)) = 0 from by ext i j; simp [cplx]]
    exact map_zero _
  obtain ⟨Y, hY⟩ := exists_opCoords Dst.ω
  rw [cornerCut, ω_wordProd hU (ω_wordProd hU hY h0) hY, h0]
  simp

/-- The tensor powers of a state of the domain lie in the domain. -/
theorem repState_mem {w : List (Fin V.pieces)} (f : C.NMor [] w) (hf : f.1 ∈ Rz.dom [] w) :
    ∀ k, (repState C f k).1 ∈ Rz.dom [] (VerShared.repWord w k)
  | 0 => Rz.id_mem []
  | k + 1 => Rz.tensor_mem _ _ hf (repState_mem f hf k)

/-- **The exponent products of generators of the domain lie in the domain.** -/
theorem expState_mem {Cl : Type} {letterOf : Cl → Fin V.pieces} :
    ∀ (gs : List (C.ColouredGen Cl letterOf)), (∀ g ∈ gs, g.state.1 ∈ Rz.dom [] g.word) →
      ∀ ks, (expState C gs ks).1 ∈ Rz.dom [] (expWord gs ks)
  | g :: gs, hgs, k :: ks =>
    Rz.tensor_mem _ _ (Rz.repState_mem g.state (hgs g List.mem_cons_self) k)
      (expState_mem gs (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) ks)
  | [], _, _ => Rz.id_mem []
  | _ :: _, _, [] => Rz.id_mem []

/-- **The canonical placements of generators in the domain lie in the domain.** -/
theorem placement_mem {U : List (Fin V.pieces)} {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (cls : Fin U.length → Cl)
    (nb : (Fin gens.length → ℕ) × (Cl → Bool)) (m : C.NMor [] U)
    (hm : canonicalPlacement C U cls gens nb = some m) : m.1 ∈ Rz.dom [] U := by
  obtain ⟨n, b⟩ := nb
  unfold canonicalPlacement at hm
  simp only at hm
  split_ifs at hm with hc
  obtain ⟨φ, hφ, rfl⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨-, -, -, hstr⟩ := routeMor_spec U _ _ φ (VerificationData.canonicalOrd_nodup cls b _ hc) hφ
  exact Rz.comp_mem _ _ (Rz.expState_mem gens hgens _) (structural_mem_dom Rz hstr)

/-- **The cut members are corner states**, on a word of read pieces. -/
theorem cutMembers_cornerState {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl]
    [DecidableEq Cl] {letterOf : Cl → Fin V.pieces} (gens : List (C.ColouredGen Cl letterOf))
    (hgens : ∀ g ∈ gens, g.state.1 ∈ Rz.dom [] g.word) (bs : List (Cl → Bool)) (cls : Fin U.length → Cl)
    (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (Dst : C.NMor [] U)
    (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) :
    ∀ m ∈ cutMembers C gens bs U cls Dst, CornerState Rz U Dst m := by
  intro y hmem
  obtain ⟨nb, -, hnb⟩ := List.mem_map.mp hmem
  rw [← hnb]
  cases h : canonicalPlacement C U cls gens nb with
  | none => exact Rz.cornerState_zero hU Dst
  | some m => exact Rz.cornerState_cut hU cls hcls Dst hD m (Rz.placement_mem gens hgens cls _ m h)

/-- **The cuts of states of the domain lie in the span of the cut members** (Lemma 15.24, `SpanningForIn`), on a
word of read pieces, the family listing every transposition variant. -/
theorem mem_span_cutMembers {Cl : Type} [Fintype Cl] [DecidableEq Cl] {letterOf : Cl → Fin V.pieces}
    (gens : List (C.ColouredGen Cl letterOf))
    (hsp : C.SpanningForIn (fun U => (Rz.dom [] U : Set (R.OMap (A.nw []) (A.nw U)))) gens)
    (bs : List (Cl → Bool)) (hbs : ∀ b, b ∈ bs) {U : List (Fin V.pieces)} (hU : C.LiveWord U)
    (cls : Fin U.length → Cl) (hcls' : ∀ i, letterOf (cls i) = U.get i) (Dst : C.NMor [] U)
    (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (f : C.NMor [] U) (hf : f.1 ∈ Rz.dom [] U) :
    (cornerCut Dst f).1 ∈ Submodule.span L.K
      (Set.range fun j : Fin (cutMembers C gens bs U cls Dst).length => (cutMembers C gens bs U cls Dst)[j]) := by
  have hcls : ∀ i j, cls i = cls j → U.get i = U.get j := fun i j h => by rw [← hcls' i, ← hcls' j, h]
  obtain ⟨hmem, g, hg, hfix⟩ := Rz.cornerState_cut hU cls hcls Dst hD f hf
  have hge : g = cornerCut Dst f := Subtype.ext hg
  subst hge
  have h := hsp.2 U cls hcls' hU Dst (cornerCut Dst f) hD hfix hmem
  refine Submodule.span_mono ?_ h
  rintro _ ⟨m, ⟨n, b, hn, hm⟩, rfl⟩
  have hnb : (n, b) ∈ familyIndex gens.length U.length bs :=
    List.mem_flatMap.mpr ⟨n, mem_expVectors_of_le hn, List.mem_map.mpr ⟨b, hbs b, rfl⟩⟩
  have hin : (cornerCut Dst m).1 ∈ cutMembers C gens bs U cls Dst :=
    List.mem_map.mpr ⟨(n, b), hnb, by simp [hm]⟩
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hin
  exact ⟨⟨j, hj⟩, hjeq⟩

end Realization

namespace RealizationData

variable {P : PhaseRecipe R laws} (D : C.RealizationData P)

/-- **The checking entries read through `j`** are the entries of the operator of the fibre image. -/
theorem j_opOfK {U : List (Fin V.pieces)} (f : R.OMap (A.nw []) (A.nw U)) (hf : f ∈ D.dom [] U) :
    (opOfK (D.omega' [] U f)).map D.j = opOf U (C.omega [] U (cplx f)) := by
  ext s s'
  have h1 := congrFun (congrFun (D.map_omega' f hf) (siteIdx (parity := V.parity) s s')) ()
  rw [Matrix.map_apply] at h1
  simp only [Matrix.map_apply, opOfK, chkAt, LinearMap.coe_mk, AddHom.coe_mk, map_mul, D.map_sgn, h1]
  rfl

/-- The checking entries through the flattening, at a member. -/
theorem j_chkAt {U : List (Fin V.pieces)} (f : R.OMap (A.nw []) (A.nw U)) (hf : f ∈ D.dom [] U)
    (s s' : WordIdx V.spin U) : D.j (chkAt s s' (D.omega' [] U f)) = opOf U (C.omega [] U (cplx f)) s s' :=
  congrFun (congrFun (D.j_opOfK f hf) s) s'

/-- **The cut by `D` keeps the checking entries at tuples constant on the classes** (Lemma 15.24:
`ω(D)` fixes `e_x`, so `ω(D X D)_{x x'} = ω(X)_{x x'}`), on a word of read pieces (`Realization.chkAt_cornerCut`). -/
theorem chkAt_cornerCut {U : List (Fin V.pieces)} (hU : C.LiveWord U) {Cl : Type} [Fintype Cl] [DecidableEq Cl]
    (cls : Fin U.length → Cl) (hcls : ∀ i j, cls i = cls j → U.get i = U.get j) (s s' : WordIdx V.spin U)
    (hs : ∀ i j, cls i = cls j → (V.wordFun U s i).val = (V.wordFun U s j).val)
    (hs' : ∀ i j, cls i = cls j → (V.wordFun U s' i).val = (V.wordFun U s' j).val)
    (Dst m : C.NMor [] U) (hD : Dst.ω = opCoords U (V.classAverageOp U cls)) (hm : m.1 ∈ D.dom [] U) :
    chkAt s s' (D.omega' [] U (cornerCut Dst m).1) = chkAt s s' (D.omega' [] U m.1) :=
  D.toRealization.chkAt_cornerCut hU cls hcls s s' hs hs' Dst m hD hm

/-- **The operator of a product of realized states is the product of the operators**, on a word of read pieces
(`Realization.opOfK_wordProd`). -/
theorem opOfK_wordProd {U : List (Fin V.pieces)} (hU : C.LiveWord U) {p q : C.NMor [] U} (hp : p.1 ∈ D.dom [] U)
    (hq : q.1 ∈ D.dom [] U) :
    opOfK (D.omega' [] U (wordProd p q).1) = opOfK (D.omega' [] U p.1) * opOfK (D.omega' [] U q.1) :=
  D.toRealization.opOfK_wordProd hU hp hq

end RealizationData

end PhaseComp

end SymPlGH.Evaluation.Odd.Record
