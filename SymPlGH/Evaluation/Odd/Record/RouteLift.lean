module

public import SymPlGH.Evaluation.Odd.Record.RouteCompose
public import SymPlGH.Evaluation.Odd.Record.IntervalTree

/-!
# Canonical lifts of the routings along a tree of intervals

Lemma 15.24 (physically it is applied by carrying the three neutral inputs along the
word to their actions, the remaining inputs passing the earlier letters by their supplied passages; each entry is
computed down the tree, a moving neutral input passing every ordinary letter by a fixed map; at a leaf the matrix is
stored for each pair of boundary indices).

A routing content of an interval is the canonical routing with units `routeOf B s` of the word `B = I W_out` (the
interval followed by the wires leaving it) from the letters selected by `s : ℕ → Bool`. Its action on the interval
needs a neutral *uncut* map whose cut by the component is the routing. The lift is defined along a tree of intervals
(`liftTree`): at a leaf a lift chosen as a function of the content (`routeLift`), at a node the composite
`(1 ⊗ z_right) ∘ z_left` of the lifts of the halves, the left half followed by the wires `srcWord right` entering the
right half. So at every node the lift is the composite of the lifts of its children, and the splits of the routing
keys are regroupings (`wireOp_append`).

* `liftTree_neutral`: the lifts are neutral uncut maps.
* `srcWord_eq`: the entering wires of a node are the selected letters of its word followed by its leaving wires.
* `liftTree_cut`: the cut of the lift is the canonical routing of the whole interval, by the factorization of the
  canonical routing at a cut (`routeUnits_cut`, read on maps with the selections given pointwise in
  `routeUnits_cut_heq`). So the keys of a node depend on the tree only through the lifts, whose cuts do not depend on
  it.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open RecordDatum
open scoped BigOperators

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}

/-- A selection of the positions of a word read from a selection of natural positions. -/
def selFin (B : List (Fin V.pieces)) (s : ℕ → Bool) : Fin B.length → Bool := fun i => s i.val

end VerShared

namespace VerificationData
open VerShared (restWord routeValid_selRoute selFin selRoute selWord)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- The selection of the left half of a node with `n` positions: that of the node on its positions, all the
positions of the wires after it. -/
def cutSelL (n : ℕ) (s : ℕ → Bool) : ℕ → Bool := fun q => dite (q < n) (fun _ => s q) (fun _ => true)

/-- The selection of the right half of a node whose left half has `n` positions. -/
def cutSelR (n : ℕ) (s : ℕ → Bool) : ℕ → Bool := fun j => s (n + j)

/-- **The canonical routing with units is structural.** -/
theorem routeUnits_structural (B : List (Fin V.pieces)) (sel : Fin B.length → Bool) (ψ : V.NMor (selWord B sel) B)
    (h : routeUnits B sel = some ψ) : V.IsStructural ψ := by
  simp only [routeUnits, Option.map_eq_some_iff] at h
  obtain ⟨φ, hφ, rfl⟩ := h
  have hnd : (List.ofFn fun b : Fin B.length => selRoute B sel b).Nodup := List.nodup_ofFn.mpr fun a b h =>
    Fin.ext ((routeValid_selRoute B sel).inj a a.isLt b b.isLt h)
  obtain ⟨-, -, -, hs⟩ := routeMor_spec B (selWord B sel ++ restWord B sel) _ φ hnd hφ
  exact IsStructural.comp hs (IsStructural.castSrc _ (IsStructural.tensor (IsStructural.id _)
    (isStructural_unitWord _)))

variable (V) in
/-- **The canonical routing of a word from a selection of natural positions.** -/
def routeOf (B : List (Fin V.pieces)) (s : ℕ → Bool) : V.NMor (selWord B (selFin B s)) B :=
  Classical.choose (routeUnits_isSome (V := V) B (selFin B s))

/-- The route units at the selection of `s` are the route of `s`. -/
theorem routeOf_spec (B : List (Fin V.pieces)) (s : ℕ → Bool) :
    routeUnits B (selFin B s) = some (V.routeOf B s) :=
  Classical.choose_spec (routeUnits_isSome (V := V) B (selFin B s))

variable (V) in
/-- **The lift of the canonical routing at a leaf**: a neutral uncut map whose cut is the routing, chosen as a
function of the word and the selection. -/
def routeLift (B : List (Fin V.pieces)) (s : ℕ → Bool) :
    R.OMap (R.jflat V.base (selWord B (selFin B s))) (R.jflat V.base B) :=
  Classical.choose (IsStructural.uncut (routeUnits_structural B _ _ (routeOf_spec (V := V) B s)))

/-- The lifted route is neutral and its cut is the route. -/
theorem routeLift_spec (B : List (Fin V.pieces)) (s : ℕ → Bool) :
    V.routeLift B s ∈ V.neutral _ _ ∧ (V.routeOf B s).1 = ocut R V.comp (V.routeLift B s) :=
  Classical.choose_spec (IsStructural.uncut (routeUnits_structural B _ _ (routeOf_spec (V := V) B s)))

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cutSelL cutSelR)

variable (V) in
/-- **The wires entering a node** of a tree of intervals with the leaving wires `Wout` and the selection `s`: at a
leaf the selected letters of its word followed by the leaving wires; at a node those of the left half, whose leaving
wires are the wires entering the right half. -/
def srcWord : ITree V.pieces → List (Fin V.pieces) → (ℕ → Bool) → List (Fin V.pieces)
  | .leaf w, Wout, s => selWord (w ++ Wout) (selFin (w ++ Wout) s)
  | .node l r, Wout, s => srcWord l (srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)

end VerShared

namespace VerificationData

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

variable (V) in
/-- **The lift of a routing content along a tree of intervals**: at a leaf the lift of the content, at a node the
composite `(1 ⊗ z_right) ∘ z_left` of the lifts of the two halves. -/
def liftTree : ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
    R.OMap (R.jflat V.base (V.srcWord t Wout s)) (R.jflat V.base (t.word ++ Wout))
  | .leaf w, Wout, s => V.routeLift (w ++ Wout) s
  | .node l r, Wout, s =>
      ocast R rfl (congrArg (R.jflat V.base) (List.append_assoc l.word r.word Wout).symm)
        (ocomp laws (V.idTensor l.word (liftTree r Wout (cutSelR l.word.length s)))
          (liftTree l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)))

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerShared R laws}
open VerificationData (cutSelL cutSelR)

/-- Equal words have equal selected words. -/
theorem selWord_selFin_congr {B B' : List (Fin V.pieces)} (h : B = B') (s : ℕ → Bool) :
    selWord B (selFin B s) = selWord B' (selFin B' s) := by
  subst h
  rfl

/-- Concatenations with equal second words have equal selected words. -/
theorem selWord_append_congr (C : List (Fin V.pieces)) {W W' : List (Fin V.pieces)} (h : W = W') (s : ℕ → Bool) :
    selWord (C ++ W) (selFin (C ++ W) s) = selWord (C ++ W') (selFin (C ++ W') s) := by
  subst h
  rfl

/-- The selected letters of a concatenation, as the selected letters of the first part followed by the wires of the
second part, in the selections of natural positions of the halves of a node. -/
theorem selWord_cut_nat (C D : List (Fin V.pieces)) (s : ℕ → Bool) :
    selWord (C ++ D) (selFin (C ++ D) s) =
      selWord (C ++ selWord D (selFin D (cutSelR C.length s)))
        (selFin (C ++ selWord D (selFin D (cutSelR C.length s))) (cutSelL C.length s)) :=
  selWord_cut C D (selFin (C ++ D) s)

/-- **The wires entering a node are the selected letters of its word followed by its leaving wires.** -/
theorem srcWord_eq : ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
    V.srcWord t Wout s = selWord (t.word ++ Wout) (selFin (t.word ++ Wout) s)
  | .leaf _, _, _ => rfl
  | .node l r, Wout, s => by
    have hr := srcWord_eq r Wout (cutSelR l.word.length s)
    have hl := srcWord_eq l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    change V.srcWord l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s) =
      selWord ((l.word ++ r.word) ++ Wout) (selFin ((l.word ++ r.word) ++ Wout) s)
    rw [hl, selWord_append_congr l.word hr, selWord_selFin_congr (List.append_assoc l.word r.word Wout),
      selWord_cut_nat l.word (r.word ++ Wout) s]

end VerShared

namespace VerificationData
open VerShared (inlPos inrPos selFin selMid selRt selWord selWord_append_congr srcWord_eq)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {V : VerificationData R laws}

/-- **`1 ⊗ z₂` after a neutral map sees only the range of the grade-zero projection.** -/
theorem idTensor_comp_proj (C : List (Fin V.pieces)) {W₁ W D : List (Fin V.pieces)}
    (z₁ : R.OMap (R.jflat V.base W₁) (R.jflat V.base (C ++ W))) (hz₁ : z₁ ∈ V.neutral W₁ (C ++ W))
    (z₂ : R.OMap (R.jflat V.base W) (R.jflat V.base D)) (hz₂ : z₂ ∈ V.neutral W D) :
    ocomp laws (V.idTensor C z₂) z₁ =
      ocomp laws (ocast R (jflat_append V.base C W).symm (jflat_append V.base C D).symm
        (otensor laws (projWord laws V.proj C) z₂)) z₁ := by
  have hP := V.obimod_projWord0 C
  have hz₂b := V.obimod_neutral hz₂
  have hc₁ := V.neutral_proj z₁ hz₁
  have hc₂ := V.neutral_proj z₂ hz₂
  unfold compress at hc₁ hc₂
  have h1 : z₁ = ocomp laws (projWord laws V.proj (C ++ W)) z₁ := by
    conv_rhs => rw [← hc₁]
    rw [ocomp_assoc, V.projWord_idem', hc₁]
  have h2 : ocomp laws z₂ (projWord laws V.proj W) = z₂ := by
    conv_lhs => rw [← hc₂]
    rw [← ocomp_assoc, ← ocomp_assoc, V.projWord_idem', hc₂]
  have hidP : ocomp laws (oid laws (R.jflat V.base C)) (projWord laws V.proj C) = projWord laws V.proj C :=
    ocomp_oid_left laws _ hP.1
  have hL : ocomp laws (V.idTensor C z₂) (projWord laws V.proj (C ++ W)) =
      ocast R (jflat_append V.base C W).symm (jflat_append V.base C D).symm
        (otensor laws (projWord laws V.proj C) z₂) := by
    rw [projWord_append laws V.proj V.obimod_proj C W]
    change ocomp laws (ocast R (jflat_append V.base C W).symm (jflat_append V.base C D).symm
        (otensor laws (oid laws (R.jflat V.base C)) z₂)) _ = _
    rw [← ocast_ocomp, otensor_ocomp_obimod laws _ _ _ _ hP hz₂b, hidP, h2]
  conv_lhs => rw [h1, ocomp_assoc, hL]

/-- **The lifts along a tree of intervals are neutral uncut maps.** -/
theorem liftTree_neutral : ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
    V.liftTree t Wout s ∈ V.neutral (V.srcWord t Wout s) (t.word ++ Wout)
  | .leaf w, Wout, s => (routeLift_spec (w ++ Wout) s).1
  | .node l r, Wout, s => by
    have hr := liftTree_neutral r Wout (cutSelR l.word.length s)
    have hl := liftTree_neutral l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    change ocast R rfl (congrArg (R.jflat V.base) (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (V.idTensor l.word (V.liftTree r Wout (cutSelR l.word.length s)))
        (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s))) ∈
      V.neutral (V.srcWord l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s))
        ((l.word ++ r.word) ++ Wout)
    refine V.neutral_ocast (List.append_assoc l.word r.word Wout).symm ?_
    rw [idTensor_comp_proj l.word _ hl _ hr]
    exact V.neutral_comp _ _ hl (V.neutral_tensor _ _ (V.neutral_id l.word) hr)

/-- **The cut by the component passes `1 ⊗ z₂` after a neutral map**: the cut of `(1_C ⊗ z₂) ∘ z₁` is the composite
of the cut maps `(e P_C ⊗ e z₂) ∘ e z₁`. -/
theorem cut_idTensor_comp (C : List (Fin V.pieces)) {W₁ W D : List (Fin V.pieces)}
    (z₁ : R.OMap (R.jflat V.base W₁) (R.jflat V.base (C ++ W))) (hz₁ : z₁ ∈ V.neutral W₁ (C ++ W))
    (z₂ : R.OMap (R.jflat V.base W) (R.jflat V.base D)) (hz₂ : z₂ ∈ V.neutral W D) :
    ocut R V.comp (ocomp laws (V.idTensor C z₂) z₁) =
      ocomp laws (ocast R (jflat_append V.base C W).symm (jflat_append V.base C D).symm
        (otensor laws (ocut R V.comp (projWord laws V.proj C)) (ocut R V.comp z₂))) (ocut R V.comp z₁) := by
  have hP := V.obimod_projWord0 C
  have hz₂b := V.obimod_neutral hz₂
  have hPc : compress laws V.proj (projWord laws V.proj C) = projWord laws V.proj C := by
    unfold compress
    rw [V.projWord_idem', V.projWord_idem']
  have hYb : R.OBimod laws (ocast R (jflat_append V.base C W).symm (jflat_append V.base C D).symm
      (otensor laws (projWord laws V.proj C) z₂)) := obimod_ocast _ _ (obimod_otensor hP hz₂b)
  rw [idTensor_comp_proj C z₁ hz₁ z₂ hz₂, otensor_ocut_left laws V.comp_central,
    V.otensor_ocut_compressed _ _ hPc hP, ocut_ocut laws, V.comp_idem, ← ocut_ocast, ← ocut_ocomp,
    ocomp_ocut_right laws V.comp_central _ _ hYb.1 hYb.2.1, ocut_ocut laws, V.comp_idem]

/-- The routes of equal words are heterogeneously equal. -/
theorem routeOf_val_heq {B B' : List (Fin V.pieces)} (h : B = B') (s : ℕ → Bool) :
    HEq (V.routeOf B s).1 (V.routeOf B' s).1 := by
  subst h
  rfl

/-- **The factorization of the canonical routing at a cut** (`routeUnits_cut`), for selections of the two factors
given pointwise, read on the underlying maps. -/
theorem routeUnits_cut_heq (C D : List (Fin V.pieces)) (sel : Fin (C ++ D).length → Bool)
    (sel₂ : Fin D.length → Bool) (hsel₂ : ∀ j, sel₂ j = sel (inrPos C D j))
    (sel₁ : Fin (C ++ selWord D sel₂).length → Bool)
    (hsel₁ : ∀ q, sel₁ q = if h : q.val < C.length then sel (inlPos C D ⟨q.val, h⟩) else true)
    (ψ : V.NMor (selWord (C ++ D) sel) (C ++ D))
    (ψ₁ : V.NMor (selWord (C ++ selWord D sel₂) sel₁) (C ++ selWord D sel₂))
    (ψ₂ : V.NMor (selWord D sel₂) D) (h : routeUnits (C ++ D) sel = some ψ)
    (h₁ : routeUnits (C ++ selWord D sel₂) sel₁ = some ψ₁) (h₂ : routeUnits D sel₂ = some ψ₂) :
    HEq ψ.1 (((NMor.id V C).tensor ψ₂).comp ψ₁).1 := by
  obtain rfl : sel₂ = selRt C D sel := funext hsel₂
  obtain rfl : sel₁ = selMid C D sel := funext hsel₁
  rw [routeUnits_cut C D sel ψ ψ₁ ψ₂ h h₁ h₂]
  exact NMor.castSrc_val _ _

/-- **The cut of the lift along a tree of intervals is the canonical routing** (Lemma 15.24, through the
factorization at each node, `routeUnits_cut`). -/
theorem liftTree_cut : ∀ (t : ITree V.pieces) (Wout : List (Fin V.pieces)) (s : ℕ → Bool),
    HEq (ocut R V.comp (V.liftTree t Wout s)) (V.routeOf (t.word ++ Wout) s).1
  | .leaf w, Wout, s => heq_of_eq (routeLift_spec (w ++ Wout) s).2.symm
  | .node l r, Wout, s => by
    have hr := liftTree_cut r Wout (cutSelR l.word.length s)
    have hl := liftTree_cut l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    have hnr := liftTree_neutral r Wout (cutSelR l.word.length s)
    have hnl := liftTree_neutral l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s)
    have hW := srcWord_eq r Wout (cutSelR l.word.length s)
    have e1 := routeUnits_cut_heq l.word (r.word ++ Wout) (selFin (l.word ++ (r.word ++ Wout)) s)
      (selFin (r.word ++ Wout) (cutSelR l.word.length s)) (fun _ => rfl)
      (selFin (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s)) (fun _ => rfl)
      (V.routeOf (l.word ++ (r.word ++ Wout)) s)
      (V.routeOf (l.word ++ selWord (r.word ++ Wout) (selFin (r.word ++ Wout) (cutSelR l.word.length s)))
        (cutSelL l.word.length s))
      (V.routeOf (r.word ++ Wout) (cutSelR l.word.length s)) (routeOf_spec _ _) (routeOf_spec _ _)
      (routeOf_spec _ _)
    refine HEq.trans ?_ ((e1.symm.trans (routeOf_val_heq (List.append_assoc l.word r.word Wout).symm s)))
    change HEq (ocut R V.comp (ocast R rfl (congrArg (R.jflat V.base) (List.append_assoc l.word r.word Wout).symm)
      (ocomp laws (V.idTensor l.word (V.liftTree r Wout (cutSelR l.word.length s)))
        (V.liftTree l (V.srcWord r Wout (cutSelR l.word.length s)) (cutSelL l.word.length s))))) _
    rw [ocut_ocast, cut_idTensor_comp l.word _ hnl _ hnr]
    refine (heq_ocast _ _ _).trans ?_
    refine heq_ocomp ?_ ?_ rfl ?_ ?_
    · rw [srcWord_eq, selWord_append_congr l.word hW]
    · rw [hW]
    · refine (heq_ocast _ _ _).trans (HEq.trans ?_ (heq_ocast _ _ _).symm)
      exact heq_otensor rfl rfl (by rw [hW]) rfl HEq.rfl hr
    · exact hl.trans (routeOf_val_heq (by rw [hW]) _)

end VerificationData

end SymPlGH.Evaluation.Odd.Record
