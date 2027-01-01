module

public import SymPlGH.Evaluation.Odd.Record.RouteComposeAt
public import SymPlGH.Evaluation.Odd.Record.PhaseWireAction

/-!
# Lifts of the routings along a tree of intervals in a family of members

Lemma 15.24 (physically it is applied by carrying the three neutral inputs along the
word to their actions, the remaining inputs passing the earlier letters by their supplied passages; each
entry is computed down the tree, a moving neutral input passing every ordinary letter by a fixed map), Lemma 15.17.

In a family of members of the phase calculation, a routing content of an interval of a tree of intervals is lifted at
the member `i` along the tree (`PhaseFamily.liftAt`): at a leaf it is the canonical routing at `i`; at a join it is the
composite `(1_A ⊗ τ_A z_right) ∘ z_left` of the lift of the left half at `i` with the transport along the word `A` of
the left half of the lift of the right half at the member reached after `A` (`PhaseFamily.tauAt`, zero when `A`
reaches no member). So at every join the lift is the composite of the lifts of its halves, and the action of the lift
on the word splits by the cut law of the opened action.

* `PhaseComp.idTensor_comp_eq`: `1_{H_A} ⊗ g` after an actual map is the identity of `A` at the member tensored with
  `g`, after it.
* `liftAt_mem`: the lifts are actual maps at the member.
* `liftAt_route`: **when the transport along the word of the tree is defined and its pieces are read at the members
  along it, the lift is the canonical routing at the member**, by the factorization of the canonical routing at a cut
  (`PhaseComp.routeUnits_cut`) and the transport of the canonical routing (`PhaseFamily.tau_routeOf`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace PhaseComp

variable {V : VerShared R laws} {A : PhaseAction V} {C : PhaseComp A}

/-- **`1_{H_A} ⊗ g` after an actual map is the identity of `A` at the member tensored with `g`** (the neutral
projection of `A` fixes the actual map, and the cut by the member passes to its front). -/
theorem idTensor_comp_eq (hA : A.Laws) (I : List (Fin V.pieces)) {W₁ W W' : List (Fin V.pieces)}
    (g : C.NMor W W') (z : C.NMor W₁ (I ++ W)) :
    ocomp laws (PhaseWire.idTensor A I g.1) z.1 = (((NMor.id C I).tensor g).comp z).1 := by
  have hg := C.actual_bimodule g.1 g.2
  have hP := hA.obimod_projWord I
  obtain ⟨hPz, -⟩ := PhaseWire.projWord_comp_actual hA z.2
  obtain ⟨-, hgP⟩ := PhaseWire.projWord_comp_actual hA g.2
  have hX : R.OBimod laws (ocast R (A.nw_append I W).symm (A.nw_append I W').symm
      (otensor laws (A.projWord I) g.1)) := obimod_ocast _ _ (obimod_otensor hP hg)
  have e1 : ocomp laws (PhaseWire.idTensor A I g.1) z.1 =
      ocomp laws (ocast R (A.nw_append I W).symm (A.nw_append I W').symm (otensor laws (A.projWord I) g.1)) z.1 := by
    conv_lhs => rw [← hPz, hA.projWord_append I W, ocomp_assoc]
    rw [PhaseWire.idTensor, ← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ hP hg, ocomp_oid_left laws _ hP.1, hgP]
  rw [e1]
  show _ = ocomp laws (ocast R (A.nw_append I W).symm (A.nw_append I W').symm
    (otensor laws (ocut R C.comp (A.projWord I)) g.1)) z.1
  rw [otensor_ocut_left laws C.comp_central, ← ocut_ocast, ← ocut_ocomp,
    ← ocomp_ocut_right laws C.comp_central _ _ hX.1 hX.2.1, C.actual_cut _ _ z.1 z.2]

/-- **`1_{H_A} ⊗ g` after an actual map is an actual map.** -/
theorem idTensor_comp_mem (hA : A.Laws) (I : List (Fin V.pieces)) {W₁ W W' : List (Fin V.pieces)}
    {g : R.OMap (A.nw W) (A.nw W')} (hg : g ∈ C.actual W W') {z : R.OMap (A.nw W₁) (A.nw (I ++ W))}
    (hz : z ∈ C.actual W₁ (I ++ W)) : ocomp laws (PhaseWire.idTensor A I g) z ∈ C.actual W₁ (I ++ W') := by
  rw [show ocomp laws (PhaseWire.idTensor A I g) z = _ from idTensor_comp_eq hA I ⟨g, hg⟩ ⟨z, hz⟩]
  exact (((NMor.id C I).tensor ⟨g, hg⟩).comp ⟨z, hz⟩).2

/-- The identity tensor respects heterogeneous equality. -/
theorem heq_idTensor (I : List (Fin V.pieces)) {W W' X X' : List (Fin V.pieces)} (hW : W = W') (hX : X = X')
    {z : R.OMap (A.nw W) (A.nw X)} {z' : R.OMap (A.nw W') (A.nw X')} (h : HEq z z') :
    HEq (PhaseWire.idTensor A I z) (PhaseWire.idTensor A I z') := by
  subst hW hX
  cases eq_of_heq h
  rfl

end PhaseComp

namespace PhaseFamily

open VerificationData (cutSelL cutSelR)
open VerShared (selWord selFin srcWord_eq selWord_append_congr)

variable {V : VerShared R laws} {A : PhaseAction V} (F : PhaseFamily A)

/-- **The pieces read at a member are read at every member reached from it**: free at members reading every piece. -/
def LivePropagates : Prop :=
  ∀ (i : F.ι) (Lw : List (Fin V.pieces)) (j : F.ι), F.trm i Lw = some j → ∀ p, (F.F i).Live p → (F.F j).Live p

/-- **The transport along a word reaching a member**, zero when the word reaches none. -/
def tauAt (i : F.ι) (Lw U W : List (Fin V.pieces)) : R.OMap (A.nw U) (A.nw W) →ₗ[L.K] R.OMap (A.nw U) (A.nw W) :=
  if (F.trm i Lw).isSome then F.tau Lw U W else 0

variable {F}

/-- When the transition from `i` is defined, the member transport is the family's transport. -/
theorem tauAt_of_some {i k : F.ι} {Lw : List (Fin V.pieces)} (htr : F.trm i Lw = some k) (U W : List (Fin V.pieces)) :
    F.tauAt i Lw U W = F.tau Lw U W := by
  simp [tauAt, htr]

/-- The member transport of an actual map is actual at the member. -/
theorem tauAt_mem (hF : F.Laws) (i : F.ι) (Lw U W : List (Fin V.pieces)) (f : R.OMap (A.nw U) (A.nw W))
    (hf : f ∈ (F.F ((F.trm i Lw).getD i)).actual U W) : F.tauAt i Lw U W f ∈ (F.F i).actual U W := by
  cases h : F.trm i Lw with
  | none =>
    simp only [tauAt, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | some k =>
    rw [h, Option.getD_some] at hf
    rw [tauAt_of_some h]
    exact hF.tau_mem i Lw k h U W f hf

variable (F)

/-- **The lift of a routing content along a tree of intervals at a member** (Section 15): for the leaving
wires `Wout` and the selection `s` of natural positions, at a leaf the canonical routing at the member, at a join the
composite `(1_A ⊗ τ_A z_right) ∘ z_left` of the lift of the left half at the member, the wires entering the right
half leaving it, and the transport along the word `A` of the left half of the lift of the right half at the member
reached after `A`. -/
def liftAt : (i : F.ι) → (t : ITree V.pieces) → (Wout : List (Fin V.pieces)) → (s : ℕ → Bool) →
    R.OMap (A.nw (V.srcWord t Wout s)) (A.nw (t.word ++ Wout))
  | i, .leaf w, Wout, s => ((F.F i).routeOf (w ++ Wout) s).1
  | i, .node l r, Wout, s =>
    ocast R rfl (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (PhaseWire.idTensor A l.word (F.tauAt i l.word (V.srcWord r Wout (cutSelR l.word.length s))
          (r.word ++ Wout) (liftAt ((F.trm i l.word).getD i) r Wout (cutSelR l.word.length s))))
        (liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))

variable {F}

/-- **The lifts are actual maps at the member.** -/
theorem liftAt_mem (hA : A.Laws) (hF : F.Laws) : ∀ (i : F.ι) (t : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool), F.liftAt i t Wout s ∈ (F.F i).actual (V.srcWord t Wout s) (t.word ++ Wout)
  | i, .leaf w, Wout, s => ((F.F i).routeOf (w ++ Wout) s).2
  | i, .node l r, Wout, s => by
    have hr := liftAt_mem hA hF ((F.trm i l.word).getD i) r Wout (cutSelR l.word.length s)
    have hl := liftAt_mem hA hF i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    have hτ := tauAt_mem hF i l.word _ _ _ hr
    exact PhaseWire.mem_actual_cast (F.F i) (List.append_assoc l.word r.word Wout).symm
      (PhaseComp.idTensor_comp_mem hA l.word hτ hl)

/-- **The lifts are bimodule maps.** -/
theorem obimod_liftAt (hA : A.Laws) (hF : F.Laws) (i : F.ι) (t : ITree V.pieces) (Wout : List (Fin V.pieces))
    (s : ℕ → Bool) : R.OBimod laws (F.liftAt i t Wout s) :=
  (F.F i).actual_bimodule _ (liftAt_mem hA hF i t Wout s)

/-- Every piece of a selected word is a piece of the word. -/
theorem mem_of_mem_selWord {B : List (Fin V.pieces)} {P : Fin B.length → Bool} {p : Fin V.pieces}
    (hp : p ∈ selWord B P) : p ∈ B := by
  obtain ⟨b, -, rfl⟩ := List.mem_map.mp hp
  exact List.get_mem B b

/-- **The lift is the canonical routing at the member** (Lemma 15.24, through the factorization of the canonical
routing at each join): when the transport along the word of the tree is defined, its pieces and the leaving wires
being read at the member and the pieces read at a member being read at the members reached from it. -/
theorem liftAt_route (hA : A.Laws) (hF : F.Laws) (hlive : F.LivePropagates) :
    ∀ (t : ITree V.pieces) (i : F.ι) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
      (F.trm i t.word).isSome → (F.F i).LiveWord (t.word ++ Wout) →
        HEq (F.liftAt i t Wout s) ((F.F i).routeOf (t.word ++ Wout) s).1
  | .leaf _, _, _, _, _, _ => HEq.rfl
  | .node l r, i, Wout, s, hsome, hlw => by
    obtain ⟨j, htr, hj⟩ : ∃ j, F.trm i l.word = some j ∧ (F.trm j r.word).isSome := by
      rw [ITree.word_node, hF.trm_append] at hsome
      cases h : F.trm i l.word with
      | none =>
        rw [h] at hsome
        exact absurd hsome (by simp)
      | some j =>
        rw [h] at hsome
        exact ⟨j, rfl, hsome⟩
    have hlwi : (F.F i).LiveWord (l.word ++ (r.word ++ Wout)) := by
      rw [← List.append_assoc]
      exact hlw
    have hlwj : (F.F j).LiveWord (r.word ++ Wout) := fun p hp =>
      hlive i l.word j htr p (hlwi p (List.mem_append_right _ hp))
    have hW := srcWord_eq r Wout (cutSelR l.word.length s)
    have hsrc : (F.F i).LiveWord (l.word ++ V.srcWord r Wout (cutSelR l.word.length s)) := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hlwi p (List.mem_append_left _ hp)
      · rw [hW] at hp
        exact hlwi p (List.mem_append_right _ (mem_of_mem_selWord hp))
    have ihr := liftAt_route hA hF hlive r j Wout (cutSelR l.word.length s) hj hlwj
    have ihl := liftAt_route hA hF hlive l i (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
      (by rw [htr]; rfl) hsrc
    -- the transported lift of the right half is the canonical routing at `i`
    have hτ : HEq (F.tau l.word (V.srcWord r Wout (cutSelR l.word.length s)) (r.word ++ Wout)
        (F.liftAt j r Wout (cutSelR l.word.length s)))
        ((F.F i).routeOf (r.word ++ Wout) (cutSelR l.word.length s)).1 := by
      refine (PhaseWire.heq_tau F l.word hW rfl ihr).trans ?_
      rw [tau_routeOf hF htr]
    have e1 := PhaseComp.routeUnits_cut_heq (C := F.F i) l.word (r.word ++ Wout)
      (selFin (l.word ++ (r.word ++ Wout)) s) (selFin (r.word ++ Wout) (cutSelR l.word.length s)) (fun _ => rfl)
      (selFin (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s)) (fun _ => rfl)
      ((F.F i).routeOf (l.word ++ (r.word ++ Wout)) s)
      ((F.F i).routeOf (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s))
      ((F.F i).routeOf (r.word ++ Wout) (cutSelR l.word.length s)) (PhaseComp.routeOf_spec _ _)
      (PhaseComp.routeOf_spec _ _) (PhaseComp.routeOf_spec _ _) hlwi
    refine HEq.trans ?_ (e1.symm.trans (PhaseComp.routeOf_val_heq (List.append_assoc l.word r.word Wout).symm s))
    refine HEq.trans ?_ (heq_of_eq (PhaseComp.idTensor_comp_eq hA l.word
      ((F.F i).routeOf (r.word ++ Wout) (cutSelR l.word.length s))
      ((F.F i).routeOf (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s))))
    show HEq (ocast R rfl (congrArg A.nw (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (PhaseWire.idTensor A l.word (F.tauAt i l.word (V.srcWord r Wout (cutSelR l.word.length s))
          (r.word ++ Wout) (F.liftAt ((F.trm i l.word).getD i) r Wout (cutSelR l.word.length s))))
        (F.liftAt i l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))) _
    rw [tauAt_of_some htr, htr, Option.getD_some]
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp ?_ ?_ rfl (PhaseComp.heq_idTensor l.word hW rfl hτ) ?_
    · rw [srcWord_eq, selWord_append_congr l.word hW]
    · rw [hW]
    · exact ihl.trans (PhaseComp.routeOf_val_heq (by rw [hW]) _)

end PhaseFamily

end SymPlGH.Evaluation.Odd.Record
