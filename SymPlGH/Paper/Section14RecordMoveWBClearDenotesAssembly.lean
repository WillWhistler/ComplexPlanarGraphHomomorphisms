module

public import SymPlGH.Paper.Section14RecordMoveWBClearDenotesFaceMatch
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields
public import SymPlGH.Paper.Section14OpenUnmarkedCanonUInv

/-!
# The record after the pass of a deleted corner describes the state after it (proof of Theorem 14.10, `Clearing`)

`PassAt.next_denotesE`: let the record `r` describe the unmarked state `st` (`PassAt`), and let `st'` be an unmarked
state with the invariant on the same map, corner names and letters, whose vertex records are those of `st` with the
strip of the pass at the leaf of `k`, whose fringes and white corners change as the pass changes them, whose outer
piece and inner white faces are those of `st` listed from other darts, and whose maps are, at every labelling of the
legs, the old maps times the cup joining `yf` to `ys` exactly on the face holding `k`. Then the record after the pass
(`Record.passRec`) describes `st'` with the naming after the pass and the same enumeration of the darts.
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

namespace PassAt

variable {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st : OState Dt} {r₀ : Dt} {ds : List Dt}
  {T : CTree} {k : Dt} {yf ys : List ℕ}
  (P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys)
include P

/-- The enumeration of the darts for the record after the pass. -/
def e' (_P : PassAt Kt K letters decs PM r nm e st r₀ ds T k yf ys) :
    Dt ≃ Fin (r.passRec (e k).val).graph.count :=
  e.trans (finCongr (congrArg DartCode.count (passRec_graph _P.spot.fz_ne)).symm)

theorem e'_val (x : Dt) : (P.e' x).val = (e x).val := rfl

theorem dart_in_face_iff {f : List ℕ × List (List RItem) × ℕ} {L : List Dt} (j : ℕ)
    (hL : L = (dartsOf e f.1).rotate j) : k ∈ L ↔ (e k).val ∈ f.1 := by
  rw [hL, List.mem_rotate, mem_dartsOf]

omit P in
theorem dartsOf_congr {m m' : ℕ} (e₁ : Dt ≃ Fin m) (e₂ : Dt ≃ Fin m') (h : ∀ x, (e₂ x).val = (e₁ x).val)
    (l : List ℕ) : dartsOf e₂ l = dartsOf e₁ l := by
  have hm : m = m' := by
    have h₁ := Fintype.card_congr e₁
    have h₂ := Fintype.card_congr e₂
    simp only [Fintype.card_fin] at h₁ h₂
    omega
  unfold dartsOf
  refine List.filterMap_congr rfl fun i _ => ?_
  by_cases hi : i < m
  · have hi' : i < m' := hm ▸ hi
    simp only [hi, hi', dite_true, Option.some.injEq]
    apply e₁.injective
    apply Fin.ext
    rw [← h]
    simp
  · have hi' : ¬ i < m' := hm ▸ hi
    simp [hi, hi']

omit P in
/-- **A face match does not see the enumeration beyond the numbers of the darts.** -/
theorem FaceMatch.congr_e {K' : RecordKit} {r' : Record} {nm' : Naming} {m m' : ℕ} (e₁ : Dt ≃ Fin m)
    (e₂ : Dt ≃ Fin m') (h : ∀ x, (e₂ x).val = (e₁ x).val) {entry : Dt → Dt → List SymPlGH.Decision.Even.Open.Item}
    {ltr : ℕ → Letter} {f : List ℕ × List (List RItem) × ℕ} {dsf : List Dt} {R : List ℕ → ℂ}
    {rd : List SymPlGH.Decision.Even.Open.Item} :
    FaceMatch K' r' nm' e₂ entry ltr f dsf R rd ↔ FaceMatch K' r' nm' e₁ entry ltr f dsf R rd := by
  unfold FaceMatch
  rw [dartsOf_congr e₁ e₂ h]

/-- **The record after the pass describes the state after the pass.** -/
theorem next_denotesE (hK : K.DetachedLocal) (hu : UInv Kt letters decs PM st)
    (hbk : st.S.left (st.S.left k) ≠ k) {st' : OState Dt} (hu' : UInv Kt letters decs PM st')
    (hbase : st'.base = st.base) (hcn : st'.cname = st.cname) (hltr : st'.ltr = st.ltr)
    {pre post : List (VRec Dt)} (hsplit : st.verts.Perm (pre ++ ⟨r₀, ds, T⟩ :: post))
    (hv' : st'.verts.Perm (pre ++ ⟨r₀, ds, T.substAt (st.cname k) (stripOn P.passStrip (st.cname k))⟩ :: post))
    (hfr' : st'.fringes = Function.update (Function.update st.fringes (st.S.right k)
      (st.fringes (st.S.right k) ++ m2Renamed (st.fringes (st.S.left k)) yf)) (st.S.left k) [])
    (hseg' : st'.seg = Function.update (Function.update st.seg (st.S.left k)
      (st.seg (st.S.left k) ++ (intervalLegs (st.fringes (st.S.left k))).map Sum.inl)) (st.S.left⁻¹ k)
      (ys.reverse.map Sum.inl ++ st.seg (st.S.left⁻¹ k)))
    (hpieces : ∀ ds₀, st.pieces = [.face ds₀] → ∃ j, st'.pieces = [.face (ds₀.rotate j)] ∧
      (∃ t, st'.frame.outerReading = (st'.deco.reading (ds₀.rotate j)).rotate t) ∧
      ∀ ℓ : ℕ → ℕ, st'.outerMap ((itemLegs st'.frame.outerReading).map ℓ) =
        st.outerMap ((itemLegs st.frame.outerReading).map ℓ) * (if k ∈ ds₀ then joinVal yf ys ℓ else 1))
    (hwhites : ∃ ws' : List (WRec Dt), ws'.Perm st'.whites ∧ List.Forall₂ (fun (w w' : WRec Dt) =>
      (∃ j, w'.ds = w.ds.rotate j) ∧ ∀ ℓ : ℕ → ℕ, w'.R ((itemLegs (st'.deco.reading w'.ds)).map ℓ) =
        w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) * (if k ∈ w.ds then joinVal yf ys ℓ else 1)) st.whites ws') :
    DenotesE Kt K (r.passRec (e k).val) P.nm' P.e' st' := by
  have hS := P.stage
  have hs := P.spot
  have hfz := hs.fz_ne
  have hD := P.den
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, -, -, ⟨outer, inner, hfaces, ⟨ds₀, hp₀, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlegs, hcor⟩ := hD
  have hSS := OState.S_of_base hbase
  have hsh := OState.shore_of_base hbase
  have hfc := OState.faceColour_of_base hbase
  have hbl := OState.black_of_base hbase
  have hgraph := passRec_graph hfz
  have hprog := passRec_program hfz
  have hgL : (r.passRec (e k).val).graph.left = r.graph.left := by rw [hgraph]
  have hgR : (r.passRec (e k).val).graph.right = r.graph.right := by rw [hgraph]
  have hgS : (r.passRec (e k).val).graph.shore = r.graph.shore := by rw [hgraph]
  have hgC : (r.passRec (e k).val).graph.shaded = r.graph.shaded := by rw [hgraph]
  have hgN : (r.passRec (e k).val).graph.cornerNames = r.graph.cornerNames := by rw [hgraph]
  have hdeco : st'.deco.right = st.S.right := by show (⇑st'.S.right) = _; rw [hSS]
  -- the vertex trees and the fringes
  obtain ⟨vs, hvp, hvf⟩ := P.next_verts hsplit hv'
  have hV' : ∃ vs : List (VRec Dt), vs.Perm st'.verts ∧ List.Forall₂ (fun (v : VRec Dt) (w : ℕ × RTree) =>
      (P.e' v.root).val = w.1 ∧ CTree.Matches Kt (st'.C.shore v.root) v.tree
        (w.2.toCTree (r.passRec (e k).val).program P.nm')) vs (r.passRec (e k).val).vertexTrees := by
    refine ⟨vs, hvp, ?_⟩
    rw [passRec_vertexTrees hfz, hprog, hsh]
    exact hvf
  have hFr' : ∀ x, List.Forall₂ (fun (f : Bool × CTree) (g : Bool × RTree) => f.1 = g.1 ∧
      CTree.Matches Kt f.1 f.2 (g.2.toCTree (r.passRec (e k).val).program P.nm')) (st'.fringes x)
        (((r.passRec (e k).val).stretches.lookup (P.e' x).val).getD []) := by
    intro x
    rw [passRec_stretches hfz, hprog, P.e'_val]
    exact P.next_fringes hfr' x
  have hkeyed' := passRec_stretchesKeyed hS hs
  have hkeyed'' : ((r.passRec (e k).val).stretches.map Prod.fst).Nodup ∧
      ∀ s ∈ (r.passRec (e k).val).stretches, s.1 < (r.passRec (e k).val).graph.count := ⟨hkeyed'.1, hkeyed'.2.1⟩
  have hShore' : ∀ x, st'.C.shore x = (r.passRec (e k).val).graph.shore.getD (P.e' x) false := by
    intro x; rw [hsh, hgS, P.e'_val]; exact hSh x
  -- the faces
  have hcyc : ∀ L ∈ st.whites.map (·.ds) ++ facePieces st.pieces, IsCycleList (facePerm st.S) L := by
    intro L hL
    rcases List.mem_append.mp hL with h | h
    · exact (hu.records.whiteCycle L h).1
    · exact (hu.records.outerCycle L h).1
  have hfm : ∀ {f : List ℕ × List (List RItem) × ℕ}, f ∈ r.faces → ∀ {dsf : List Dt} {R : List ℕ → ℂ}
      {rd : List SymPlGH.Decision.Even.Open.Item}, FaceMatch K r nm e st.deco.entry st.ltr f dsf R rd →
      IsCycleList (facePerm st.S) dsf → ∀ {dsf' : List Dt}, (∃ j, dsf' = dsf.rotate j) →
      ∀ {rd' : List SymPlGH.Decision.Even.Open.Item}, (∃ t, rd' = (st'.deco.reading dsf').rotate t) →
      (itemLegs rd').Nodup → ∀ {R' : List ℕ → ℂ}, (∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) =
        R ((itemLegs rd).map ℓ) * (if k ∈ dsf then joinVal yf ys ℓ else 1)) →
      FaceMatch K (r.passRec (e k).val) P.nm' P.e' st'.deco.entry st'.ltr (P.passFace f) dsf' R' rd' := by
    intro f hff dsf R rd hm hc dsf' hds' rd' hrd' hnd' R' hreg
    obtain ⟨j₀, -, hj₀, -, -⟩ := hm.2
    have hiff := P.dart_in_face_iff j₀ hj₀
    rw [hltr, FaceMatch.congr_e e P.e' P.e'_val]
    exact P.next_faceMatch hK hbk hdeco hfr' hseg' hff hm hc hds' hrd' hnd' fun ℓ =>
      (hreg ℓ).trans (by simp only [hiff])
  refine ⟨hdim, ⟨fun d => ?_, fun d => ?_, hShore', fun d => ?_, fun d hd => ?_, hV', hFr', ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [P.e'_val, hSS, hgL, P.e'_val]; exact hL d
  · rw [P.e'_val, hSS, hgR, P.e'_val]; exact hR d
  · rw [hfc, hgC, P.e'_val]; exact hC d
  · rw [hbl] at hd; rw [hcn, hgN, P.e'_val]; exact hN d hd
  · -- faces
    refine ⟨P.passFace outer, inner.map P.passFace, by rw [P.faces_eq, hfaces]; rfl, ?_, ?_⟩
    · obtain ⟨j, hp', hor, hreg⟩ := hpieces ds₀ hp₀
      have hmo : outer ∈ r.faces := by rw [hfaces]; exact List.mem_cons_self
      have hc₀ : IsCycleList (facePerm st.S) ds₀ := hcyc ds₀ (List.mem_append_right _ (by rw [hp₀]; simp [facePieces]))
      have hnd : (itemLegs st'.frame.outerReading).Nodup := by
        obtain ⟨t, ht⟩ := hor
        have hL' : ds₀.rotate j ∈ st'.whites.map (·.ds) ++ facePieces st'.pieces :=
          List.mem_append_right _ (by rw [hp']; simp [facePieces])
        have h := uinv_reading_legs_nodup hu' hL'
        rw [ht]
        exact ((List.rotate_perm _ _).filterMap _).nodup_iff.mpr h
      exact ⟨ds₀.rotate j, hp', hfm hmo hfo hc₀ ⟨j, rfl⟩ hor hnd hreg⟩
    · obtain ⟨ws', hwp', hwf'⟩ := hwhites
      obtain ⟨m₁, hf₁, hp₁⟩ := SymPlGH.Decision.Even.Open.perm_forall₂ hwp hwf'
      refine ⟨m₁, hp₁.trans hwp', ?_⟩
      rw [List.forall₂_map_left_iff]
      have hA : List.Forall₂ (fun f (w : WRec Dt) => f ∈ inner ∧
          FaceMatch K r nm e st.frame.dc.entry st.ltr f w.ds w.R (st.frame.dc.reading w.ds)) inner ws :=
        forall₂_imp_mem hwf fun f hf w hfw => ⟨hf, hfw⟩
      have hB : List.Forall₂ (fun (w w' : WRec Dt) => w ∈ ws ∧ w' ∈ m₁ ∧ ((∃ j, w'.ds = w.ds.rotate j) ∧
          ∀ ℓ : ℕ → ℕ, w'.R ((itemLegs (st'.deco.reading w'.ds)).map ℓ) =
            w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) * (if k ∈ w.ds then joinVal yf ys ℓ else 1))) ws m₁ :=
        forall₂_imp_mem_pass hf₁ fun w hw w' hw' h => ⟨hw, hw', h⟩
      refine forall₂_comp (fun f w w' hfw hww => ?_) hA hB
      obtain ⟨hfi, hfw⟩ := hfw
      obtain ⟨hwws, hw'1, hj, hreg⟩ := hww
      have hff : f ∈ r.faces := by rw [hfaces]; exact List.mem_cons_of_mem _ hfi
      have hwst : w ∈ st.whites := hwp.subset hwws
      have hc : IsCycleList (facePerm st.S) w.ds := hcyc _ (List.mem_append_left _ (List.mem_map_of_mem hwst))
      have hw'm : w' ∈ st'.whites := (hp₁.trans hwp').subset hw'1
      have hnd : (itemLegs (st'.deco.reading w'.ds)).Nodup :=
        uinv_reading_legs_nodup hu' (List.mem_append_left _ (List.mem_map_of_mem hw'm))
      exact hfm hff hfw hc hj ⟨0, by simp⟩ hnd hreg
  · -- letters
    exact letters_of_darts hu' P.e' hV' hFr' hkeyed'' hShore'
  · -- readout words
    intro t ht o ho
    rw [hprog]
    exact P.next_readoutWords hltr t ht o ho
  · -- legs
    refine legs_of_darts hu' P.e' hV' hFr' hkeyed'' fun x hx => ?_
    have hW := white_fringeLegs hu e P.hV P.hFr hS.stretchesKeyed hlegs
    rw [hfc] at hx
    have hlk : x ≠ st.S.left k := fun h => by
      have hb := P.black
      unfold OState.black at hb
      rw [h, hb] at hx; exact absurd hx (by decide)
    have hrk : x ≠ st.S.right k := fun h => by
      have h₁ := st.C.colourAtFace (st.S.right k)
      have h₂ : (st.S.left * st.S.right) (st.S.right k) = st.S.left k := by
        simp only [Equiv.Perm.mul_apply, st.C.pairInvolutive k]
      rw [h₂] at h₁
      have hb := P.black
      unfold OState.black at hb
      rw [h, ← h₁, hb] at hx; exact absurd hx (by decide)
    show (st'.fringes x).flatMap _ = []
    rw [hfr', Function.update_of_ne hlk, Function.update_of_ne hrk]
    exact hW x hx
  · exact corners_of_darts hu' P.e' hV' hFr' hkeyed''

end PassAt

end SymPlGH.Paper.Section14Record
