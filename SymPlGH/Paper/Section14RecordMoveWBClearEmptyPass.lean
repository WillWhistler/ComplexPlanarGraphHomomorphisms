module

public import SymPlGH.Paper.Section14RecordMoveWBClearPassAuto
public import SymPlGH.Paper.Section14RecordMoveWBTermMergePre
public import SymPlGH.Paper.Section14RecordMoveM2DenotesRest
public import SymPlGH.Paper.Section14RecordMoveM2DenotesFields
public import SymPlGH.Paper.Section14RecordMoveWBClearCanonPassMaps

/-!
# A state relisted, with trees cleaning alike, is described by the same record (proof of Theorem 14.10, `Clearing`)

A state whose records are relisted (the white faces and the outer face listed from other darts), whose vertex trees
clean like the old ones, and which keeps the dart code, the names, the letters, the fringes, the contents of the white
corners and the maps on the names of the legs, is described by every record describing the old state with the same
naming and enumeration (`DenotesE.of_relist`).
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

/-- **A relisted state with trees cleaning alike is described by the same record.** -/
theorem DenotesE.of_relist {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {st st' : OState Dt}
    (hD : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hbase : st'.base = st.base) (hcn : st'.cname = st.cname) (hltr : st'.ltr = st.ltr)
    (hfr : st'.fringes = st.fringes) (hseg : st'.seg = st.seg)
    (hv : List.Forall₂ (fun v w : VRec Dt => w.root = v.root ∧ w.ds = v.ds ∧ w.tree.clean = v.tree.clean)
      st.verts st'.verts)
    (hlegs : st'.legs.Perm st.legs) (hcor : st'.corners.Perm st.corners)
    (hpieces : ∀ ds₀, st.pieces = [.face ds₀] → ∃ j, st'.pieces = [.face (ds₀.rotate j)] ∧
      ∀ ℓ : ℕ → ℕ, st'.outerMap ((itemLegs st'.frame.outerReading).map ℓ) =
        st.outerMap ((itemLegs st.frame.outerReading).map ℓ))
    (hwhites : List.Forall₂ (fun w w' : WRec Dt => (∃ j, w'.ds = w.ds.rotate j) ∧ ∀ ℓ : ℕ → ℕ,
      w'.R ((itemLegs (st'.deco.reading w'.ds)).map ℓ) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ))
      st.whites st'.whites) :
    DenotesE Kt K r nm e st' := by
  obtain ⟨hdim, ⟨hL, hR, hSh, hC, hN, ⟨vs, hvp, hvf⟩, hfrD, ⟨outer, inner, hfaces, ⟨ds₀, hp, hfo⟩, ws, hwp, hwf⟩⟩,
    hlet, hro, hlg, hcorD⟩ := hD
  have hSS := OState.S_of_base hbase
  have hsh := OState.shore_of_base hbase
  have hfc := OState.faceColour_of_base hbase
  have hbl := OState.black_of_base hbase
  have hdeco : st'.deco = st.deco := by
    have e₁ : (⇑st'.S.right : Dt → Dt) = ⇑st.S.right := by rw [hSS]
    have e₂ : (st'.C.shore : Dt → Bool) = st.C.shore := hsh
    simp only [OState.deco, Deco.mk.injEq]
    exact ⟨e₁, e₂, hcn, hseg, hfr⟩
  -- the faces
  have hnd : ∀ {f : List ℕ × List (List RItem) × ℕ} {dsf : List Dt} {R : List ℕ → ℂ}
      {rd : List SymPlGH.Decision.Even.Open.Item}, FaceMatch K r nm e st.deco.entry st.ltr f dsf R rd →
      (itemLegs (st.deco.reading dsf)).Nodup → (readingLegs r.program nm (Record.faceReading f)).Nodup := by
    intro f dsf R rd h hn
    obtain ⟨hent, j, t, hj, -, -⟩ := h
    obtain ⟨t', ht'⟩ := reading_rotate_of_match hent j
    rw [hj, ht', ← List.map_rotate, itemLegs_map_inl] at hn
    exact List.nodup_rotate.mp hn
  have hface : ∀ {f : List ℕ × List (List RItem) × ℕ} {dsf : List Dt} {R : List ℕ → ℂ}
      {rd : List SymPlGH.Decision.Even.Open.Item}, FaceMatch K r nm e st.deco.entry st.ltr f dsf R rd →
      (itemLegs (st.deco.reading dsf)).Nodup → ∀ {dsf' : List Dt}, (∃ j, dsf' = dsf.rotate j) →
      ∀ {rd' : List SymPlGH.Decision.Even.Open.Item}, (∃ t, rd' = (st.deco.reading dsf').rotate t) →
      ∀ {R' : List ℕ → ℂ}, (∀ ℓ : ℕ → ℕ, R' ((itemLegs rd').map ℓ) = R ((itemLegs rd).map ℓ)) →
      FaceMatch K r nm e st'.deco.entry st'.ltr f dsf' R' rd' := by
    intro f dsf R rd h hn dsf' hds' rd' hrd' R' hR'
    have hrn := hnd h hn
    obtain ⟨-, j₀, -, hj₀, -, -⟩ := id h
    obtain ⟨j, rfl⟩ := hds'
    obtain ⟨t, rfl⟩ := hrd'
    have hrot : dsf.rotate j = (dartsOf e f.1).rotate (j₀ + j) := by rw [hj₀, List.rotate_rotate]
    obtain ⟨t', ht'⟩ := reading_rotate_of_match h.1 (j₀ + j)
    rw [hdeco, hltr]
    refine FaceMatch.change h hrn (fun _ _ _ _ => rfl) hrot (t' := t' + t) ?_ fun ℓ _ => hR' ℓ
    rw [hrot, ht', List.rotate_rotate]
  have hroots : st'.verts.map (fun v => st'.cname v.root) = st.verts.map fun v => st.cname v.root := by
    rw [hcn]
    have : ∀ {l l' : List (VRec Dt)}, List.Forall₂ (fun v w : VRec Dt => w.root = v.root ∧ w.ds = v.ds ∧
        w.tree.clean = v.tree.clean) l l' → l'.map (fun v => st.cname v.root) = l.map fun v => st.cname v.root := by
      intro l l' h
      induction h with
      | nil => rfl
      | cons h _ ih => simp only [List.map_cons, h.1, ih]
    exact this hv
  obtain ⟨m', hm'f, hm'p⟩ := SymPlGH.Decision.Even.Open.perm_forall₂ hvp hv
  obtain ⟨wm, hwmf, hwmp⟩ := SymPlGH.Decision.Even.Open.perm_forall₂ hwp hwhites
  refine ⟨hdim, ⟨fun d => ?_, fun d => ?_, fun d => ?_, fun d => ?_, fun d hd => ?_, ⟨m', hm'p, ?_⟩,
    fun d => ?_, ⟨outer, inner, hfaces, ?_, wm, hwmp, ?_⟩⟩, ?_, ?_, hlegs.trans hlg, ?_⟩
  · rw [hSS]; exact hL d
  · rw [hSS]; exact hR d
  · rw [hsh]; exact hSh d
  · rw [hfc]; exact hC d
  · rw [hbl] at hd; rw [hcn]; exact hN d hd
  · refine forall₂_comp (fun w v rec hwv hvr => ?_) hm'f.flip hvf
    obtain ⟨h1, -, h3⟩ := hwv
    refine ⟨by rw [h1]; exact hvr.1, ?_⟩
    rw [h1, hsh]
    exact hvr.2.of_clean h3
  · rw [hfr]; exact hfrD d
  · obtain ⟨j, hp', hmap⟩ := hpieces ds₀ hp
    have hds : ds₀ ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_right _ (by rw [hp]; exact List.mem_singleton_self _)
    refine ⟨ds₀.rotate j, hp', hface hfo (uinv_reading_legs_nodup hu hds) ⟨j, rfl⟩ ?_ hmap⟩
    rw [OState.outerReading_face hp', hdeco]
    exact ⟨_, rfl⟩
  · have hwf' := forall₂_imp_mem_wb' hwf fun f w hw h => (⟨hw, h⟩ : w ∈ ws ∧ _)
    refine forall₂_comp (fun f w w' hfw hww => ?_) hwf' hwmf
    obtain ⟨hwws, hfw⟩ := hfw
    obtain ⟨hj, hreg⟩ := hww
    have hwst : w ∈ st.whites := hwp.subset hwws
    have hL : w.ds ∈ st.whites.map (·.ds) ++ facePieces st.pieces :=
      List.mem_append_left _ (List.mem_map_of_mem hwst)
    refine hface hfw (uinv_reading_legs_nodup hu hL) hj ⟨0, ?_⟩ ?_
    · show st'.deco.reading w'.ds = _; rw [hdeco, List.rotate_zero]
    · intro ℓ
      have := hreg ℓ
      show w'.R ((itemLegs (st'.deco.reading w'.ds)).map ℓ) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ)
      exact this
  · rw [hltr]; exact hlet
  · rw [hltr]; exact hro
  · rw [hroots]; exact hcor.trans hcorD

/-- **The pass of a deleted corner across an empty stretch keeps the description**: the record is unchanged, and it
describes the canonical cleaned state after the pass (the state relisted, an empty strip put at the leaf). -/
theorem canon_emptyPass {r : Record} {nm : Naming} {e : Dt ≃ Fin r.graph.count} {s : OState Dt}
    (hD : DenotesE Kt K r nm e (s.canon Kt)) (laws : KitLaws Kt letters decs) (inv : StateInv Kt letters decs PM s)
    (hsup : Supply s.ltr) {ds₀ : List Dt} (hp : s.pieces = [.face ds₀]) {pre post : List (VRec Dt)} {r₀ : Dt}
    {ds : List Dt} {T : CTree} {k : Dt} {yf ys : List ℕ}
    (dat : PassData Kt (s.passNorm k) pre post r₀ ds T k yf ys)
    (hfr : ∀ x ∈ s.blacks.flatten, (s.fringes x).any fringeHasGhost = false)
    (hnil : s.fringes (s.S.left k) = []) :
    DenotesE Kt K r nm e (((s.passNorm k).passNext Kt pre post r₀ ds T k yf ys).canon Kt) := by
  have hu := uinv_canon_of_stateInv inv hsup hp
  have hnil' : (s.passNorm k).fringes ((s.passNorm k).S.left k) = [] := hnil
  have hyf : yf = [] := List.length_eq_zero_iff.mp (by rw [dat.len_f (inv.passNorm k), hnil']; rfl)
  have hys : ys = [] := List.length_eq_zero_iff.mp (by rw [dat.len_s (inv.passNorm k), hnil']; rfl)
  subst hyf hys
  have hcf := canon_fringes_pass (Kt := Kt) hfr
  set j := turnTo (s.S.right (s.S.left k)) ds₀ with hj
  have hp₁ : ((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).pieces = [.face (ds₀.drop j ++ ds₀.take j)] := by
    show s.pieces.map (Piece.rotateBy (turnTo (s.S.right (s.S.left k)))) = _
    rw [hp]; rfl
  have hk := inv.cname_mark k dat.black
  refine DenotesE.of_relist hD hu rfl rfl rfl ?_ ?_ ?_ ?_ (List.Perm.refl _) ?_ ?_
  · rw [canon_pass_fringes dat hfr, hcf, hnil]
    funext x
    by_cases h₁ : x = s.S.left k
    · subst h₁; rw [Function.update_self, hnil]
    · rw [Function.update_of_ne h₁]
      by_cases h₂ : x = s.S.right k
      · subst h₂; rw [Function.update_self]; simp [m2Renamed]
      · rw [Function.update_of_ne h₂]
  · rw [canon_pass_seg inv dat hfr, hcf, hnil]
    funext x
    by_cases h₁ : x = s.S.left⁻¹ k
    · subst h₁; rw [Function.update_self]; simp
    · rw [Function.update_of_ne h₁]
      by_cases h₂ : x = s.S.left k
      · subst h₂; rw [Function.update_self]; simp [intervalLegs]
      · rw [Function.update_of_ne h₂]
  · rw [canon_verts_pass dat, canon_pass_verts inv dat, hnil]
    refine List.rel_append (List.forall₂_same.mpr fun v _ => ⟨rfl, rfl, rfl⟩)
      (.cons ⟨rfl, rfl, ?_⟩ (List.forall₂_same.mpr fun v _ => ⟨rfl, rfl, rfl⟩))
    show (T.stripMarks.gclean.substAt (s.cname k) _).clean = T.stripMarks.gclean.clean
    rw [CTree.clean_substAt_congr _ (S' := .leaf (s.cname k)) ?_ T.stripMarks.gclean, CTree.substAt_leaf_self]
    simp [cornerPassStrip, intervalWord, intervalLegs, WordNode.dualWord, CTree.clean]
  · show (((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).strip.legs.filter fun n =>
      !decide (n ∈ ((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).strip.ghostLegsAll)).Perm
      (s.strip.legs.filter fun n => !decide (n ∈ s.strip.ghostLegsAll))
    rw [pass_ghostLegsAll inv dat hfr]
    show ((s.legs ++ ([] ++ [])).filter _).Perm _
    simp only [List.append_nil]
    exact List.Perm.refl _
  · intro ds₀' hp₀'
    have e₀ : ds₀' = ds₀ := by
      have h : s.pieces = [.face ds₀'] := hp₀'
      rw [hp] at h
      simpa using h.symm
    subst e₀
    obtain ⟨j', hj'⟩ := WRec.rotate_ds_eq s.deco ⟨ds₀', fun _ => 0⟩ j
    change ds₀'.drop j ++ ds₀'.take j = ds₀'.rotate j' at hj'
    refine ⟨j', ?_, fun ℓ => ?_⟩
    · show ((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).pieces = _
      rw [hp₁, hj']
    · have h := pass_canon_outer inv dat hfr laws hp ℓ
      simp only [joinVal, List.map_nil, ite_true, ite_self, mul_one] at h
      exact h
  · show List.Forall₂ _ (s.whites.map fun w => (⟨w.ds, ghostCapMap (fun n => Kt.dim (s.ltr n).1) s.strip.ghostList
      (itemLegs (s.strip.deco.reading w.ds)) (itemLegs (s.strip.canonBase.deco.reading w.ds)) w.R⟩ : WRec Dt))
      (((s.whites.map fun w => w.rotate s.deco (turnTo (s.S.right (s.S.left k)) w.ds)).map fun w =>
        (⟨w.ds, insertCup ([] : List ℕ).head? ([] : List ℕ).length
          (itemLegs (((s.passNorm k).passNext₁ Kt pre post r₀ ds T k [] []).deco.reading w.ds)) w.R⟩ : WRec Dt)).map
        fun w => (⟨w.ds, ghostCapMap (fun n => Kt.dim (s.ltr n).1)
          ((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).strip.ghostList
          (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).strip.deco.reading w.ds))
          (itemLegs (((s.passNorm k).passNext Kt pre post r₀ ds T k [] []).strip.canonBase.deco.reading w.ds))
          w.R⟩ : WRec Dt))
    refine forall₂_map_map₃ fun w hw => ⟨WRec.rotate_ds_eq s.deco w _, fun ℓ => ?_⟩
    have h := pass_canon_white inv dat hfr laws hw ℓ
    simp only [joinVal, List.map_nil, ite_true, ite_self, mul_one] at h
    exact h

end SymPlGH.Paper.Section14Record
