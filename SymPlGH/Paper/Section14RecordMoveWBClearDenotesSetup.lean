module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesNaming
public import SymPlGH.Paper.Section14RecordMoveWBClearPassInvParts
public import SymPlGH.Paper.Section14RecordMoveM2FacesLegs
public import SymPlGH.Paper.Section14RecordMoveM2DenotesWord

/-!
# The pass of a deleted corner against the state (proof of Theorem 14.10, `Clearing`)

The data of the comparison of the pass on records with the pass on the state (`PassAt`): a record that describes an
unmarked state with the enumeration `e` and keeps the invariants between the stages, the vertex `⟨r₀, ds, T⟩` of the
state, its black corner `k`, the names `yf`, `ys` of the pass, an interval with a nonempty word on the edge after `k`,
and the place of the pass on the record (`PassSpot`).

From these: the name of the corner leaf (`PassAt.cname_eq`), the edges of `k` read on the record
(`PassAt.left_eq`, `PassAt.right_eq`), the fringes of the edge after `k` matching the moved stretch
(`PassAt.fz_match`), the string of the stretch read on the state (`PassAt.word_eq`), its old legs (`PassAt.legs_eq`),
and the naming after the pass (`PassAt.nm'`), under which the crossing of the pass joins the strip of the pass
(`PassAt.join`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- **The data of the pass of the corner `k` of the vertex `⟨r₀, ds, T⟩`**, on the state and on the record. -/
structure PassAt (Kt : OpenKit) (K : RecordKit) (letters : List ℕ) (decs : Bool → List ℕ)
    (PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ) (r : Record) (nm : Naming) (e : Dt ≃ Fin r.graph.count)
    (st : OState Dt) (r₀ : Dt) (ds : List Dt) (T : CTree) (k : Dt) (yf ys : List ℕ) : Prop where
  den : DenotesE Kt K r nm e st
  fringe_ok : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
    f.2.word (Kt.strand f.1) = st.legWord f.2.legs
  OL_nodup : (intervalLegs (st.fringes (st.S.left k))).Nodup
  leaves_nodup : (st.verts.flatMap fun v => v.tree.leaves).Nodup
  verts_nodup : st.verts.Nodup
  leaf_mem : st.cname k ∈ T.leaves
  stage : StageInv K letters r
  vert : (⟨r₀, ds, T⟩ : VRec Dt) ∈ st.verts
  mem : k ∈ ds
  black : st.black k = true
  ne : st.S.right k ≠ st.S.left k
  loop : st.S.left (st.S.left k) ≠ st.S.right (st.S.left k)
  names : PassNames Kt (st.passNorm k) k yf ys
  word_ne : intervalWord Kt (st.fringes (st.S.left k)) ≠ []
  spot : PassSpot r (e k).val

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

theorem hL : ∀ x, (e (st.S.left x)).val = r.graph.left.getD (e x) 0 := P.den.2.1.1
theorem hR : ∀ x, (e (st.S.right x)).val = r.graph.right.getD (e x) 0 := P.den.2.1.2.1
theorem hFr : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes x) ((r.stretches.lookup (e x).val).getD []) :=
  P.den.2.1.2.2.2.2.2.2.1

/-- The edge after `k` on the record. -/
theorem left_eq : r.graph.L (e k).val = (e (st.S.left k)).val := (P.hL k).symm

/-- The edge before `k` on the record. -/
theorem right_enum : r.graph.R (e k).val = (e (st.S.right k)).val := (P.hR k).symm

/-- **The name of the corner of `k`.** -/
theorem cname_eq : st.cname k = r.passCn (e k).val := P.den.2.1.2.2.2.2.1 k P.black

/-- **The fringes of the edge after `k` match the moved stretch.** -/
theorem fz_match : List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
    CTree.Matches Kt f.1 f.2 (g.2.toCTree r.program nm)) (st.fringes (st.S.left k)) (r.passFz (e k).val) := by
  have h := P.hFr (st.S.left k)
  unfold Record.passFz Record.stretchOf
  rw [P.left_eq]
  exact h

/-- The trees of the moved stretch fit their strings. -/
theorem fz_fit : ∀ f ∈ r.passFz (e k).val, f.2.ReadoutsFit r.program := fun f hf =>
  P.stage.fit _ (stretchOf_trees _ f hf)

/-- **The old legs of the moved stretch are the legs of the interval of the state.** -/
theorem legs_eq : intervalLegs (st.fringes (st.S.left k)) =
    readingLegs r.program nm (intervalItems (r.passFz (e k).val)) := by
  rw [readingLegs_intervalItems r.program nm _ P.fz_fit]
  exact fringeLegs_of_matches r.program nm P.fz_match

/-- **The string of the moved stretch, read on the state.** -/
theorem word_eq : intervalWord Kt (st.fringes (st.S.left k)) =
    piecesWord r.program (intervalPieces (r.passFz (e k).val)) := by
  rw [piecesWord_flatMap]
  have hmem : ∀ g ∈ r.passFz (e k).val, g.2 ∈ r.rtrees := fun g hg => stretchOf_trees _ g hg
  have hfr : ∀ f ∈ st.fringes (st.S.left k), f.2.WF (Kt.strand f.1) letters ∧
      f.2.word (Kt.strand f.1) = f.2.legs.map st.ltr :=
    fun f hf => ⟨(P.fringe_ok f hf).1, (P.fringe_ok f hf).2⟩
  have hfit := P.fz_fit
  have hro := P.den.2.2.2.1
  have h := P.fz_match
  unfold intervalWord
  revert hmem hfr hfit
  generalize st.fringes (st.S.left k) = fs at h ⊢
  generalize r.passFz (e k).val = gs at h ⊢
  intro hmem hfr hfit
  induction h with
  | nil => rfl
  | @cons f g fs gs hfg _ ih =>
    simp only [List.flatMap_cons]
    rw [ih (fun g' hg' => hmem g' (List.mem_cons_of_mem _ hg')) (fun f' hf' => hfr f' (List.mem_cons_of_mem _ hf'))
      (fun g' hg' => hfit g' (List.mem_cons_of_mem _ hg'))]
    congr 1
    exact tree_word_pieces hfg.2 (hfr f List.mem_cons_self).1 (hfr f List.mem_cons_self).2
      (hfit g List.mem_cons_self) (hro _ (hmem g List.mem_cons_self))

/-- The interval word has one letter for each of its legs. -/
theorem word_length : (intervalWord Kt (st.fringes (st.S.left k))).length =
    (intervalLegs (st.fringes (st.S.left k))).length :=
  by
  have h : ∀ f ∈ st.fringes (st.S.left k), f.2.word (Kt.strand f.1) = f.2.legs.map st.ltr :=
    fun f hf => (P.fringe_ok f hf).2
  unfold intervalWord intervalLegs
  generalize st.fringes (st.S.left k) = fs at h ⊢
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rw [h f List.mem_cons_self, List.length_map, ih fun g hg => h g (List.mem_cons_of_mem _ hg)]

/-- The program after the pass extends the old one. -/
theorem ws_ext : ∃ more, r.passWs (e k).val = r.program ++ more := (passWs_facts P.stage P.spot).1

end PassAt

end SymPlGH.Paper.Section14Record
