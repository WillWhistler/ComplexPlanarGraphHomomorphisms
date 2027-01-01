module

public import SymPlGH.Paper.Section14RecordMoveShadedFacesReading
public import SymPlGH.Paper.Section14RecordMoveShadedLeafGrowth
public import SymPlGH.Paper.Section14RecordMoveShadedLeafSetup
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDarts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafVerts
public import SymPlGH.Paper.Section14RecordMoveShadedLeafDenotes
public import SymPlGH.Paper.Section14RecordNormRecState

/-!
# The face of the retired tree of the shaded doubled leaf on the record (proof of Lemma 14.23)

The white face `W` on the other side of the leaf, inner, read by the record listed to end at `L d`: the items `A` of
the stretch on the edge of `L d`, the white corner `S_u` of the leaf, the items `B` of the stretch on the edge of `d`,
the white corner `S_h` of the hub and the rest `ρ`. Against the state after the normal form, `ρ A` reads the legs
`blP` before the block, `S_u B` the block `blK`, and `S_h` the white corner `blH` of the hub; rotated by the letters
of the items after `L d` and of `A`, the old reading of the face reads `blK`, `blH`, `blP`, and the map of `W` is the
content of the record's face (`sl_W_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

section Link

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}

/-- **An inner white face of the normal form for the doubled leaf is a white face of the lifted state**, listed from
another dart, its map reading the map of the state at every labelling. -/
theorem blWhites_link (st : OState D) (y : D) (s : Bool) {w₀ : WRec D} (hw : w₀ ∈ (st.blNorm y s).whites) :
    ∃ w ∈ st.whites, ∃ j, w₀.ds = w.ds.rotate j ∧ ∀ ℓ : ℕ → ℕ,
      w₀.R ((itemLegs (st.deco.reading w₀.ds)).map ℓ) = w.R ((itemLegs (st.deco.reading w.ds)).map ℓ) := by
  have hm : w₀ ∈ st.blWs y s := by
    have : (st.blNorm y s).whites = (st.blWs y s).filter (fun w => listHas (st.S.right y) w.ds) ++
        (st.blWs y s).filter (fun w => !listHas (st.S.right y) w.ds) := rfl
    rw [this] at hw
    rcases List.mem_append.mp hw with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp h).1
  obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hm
  have hws : (st.bbRerooted (blE st.S y s)).whites = st.whites := rfl
  have hdc : (st.bbRerooted (blE st.S y s)).deco = st.deco := rfl
  rw [hws] at hw'
  refine ⟨w, hw', ?_⟩
  obtain ⟨j, hj⟩ := WRec.rotate_ds_eq (st.bbRerooted (blE st.S y s)).deco w (blTurn (st.S.right y) w.ds)
  refine ⟨j, hj, fun ℓ => ?_⟩
  have := WRec.rotate_region (st.bbRerooted (blE st.S y s)).deco w (blTurn (st.S.right y) w.ds) ℓ
  rw [hdc] at this
  exact this

end Link

section Split

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm : Naming} {Dt : Type} [Fintype Dt]
  [DecidableEq Dt] {e : Dt ≃ Fin r.graph.count} {st : OState Dt}

/-- The pairs of a list ending in two darts with the darts before them. -/
theorem zip_rotate_two {α : Type} (M : List α) (hM : M ≠ []) (a b : α) :
    (M ++ [a, b]).zip ((M ++ [a, b]).rotate ((M ++ [a, b]).length - 1)) =
      M.zip (b :: M.dropLast) ++ [(a, M.getLast hM), (b, a)] := by
  rw [rotate_length_sub_one (M ++ [a, b]) b (by simp)]
  have e₁ : (M ++ [a, b]).dropLast = M ++ [a] := by
    rw [show M ++ [a, b] = (M ++ [a]) ++ [b] by simp, List.dropLast_concat]
  have e₂ : b :: (M ++ [a]) = (b :: M.dropLast) ++ [M.getLast hM, a] := by
    conv_lhs => rw [← List.dropLast_append_getLast hM]
    simp
  rw [e₁, e₂, List.zip_append (by simp; have := List.length_pos_of_ne_nil hM; omega)]
  rfl

/-- **A face of the record matched with a face of the state, listed to end at two darts `a`, `b` after a run `M`**: the record's face listed to end
at `b` has the entries of `M`, then the entry of `a`, then that of `b`; the run reads the entries of `M`, the entries
of `a` and `b` read their own items, and each starts with the items of the stretch on its edge. -/
theorem face_endAt_two (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {f : List ℕ × List (List RItem) × ℕ}
    (hf : f ∈ r.faces) {ds₀ : List Dt} {R₀ : List ℕ → ℂ} {rd₀ : List SymPlGH.Decision.Even.Open.Item}
    (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f ds₀ R₀ rd₀)
    {M : List Dt} (hM : M ≠ []) {a b : Dt} (hW : ∃ j, M ++ [a, b] = ds₀.rotate j) :
    (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.length = M.length + 2 ∧
    st.deco.chain b M = (readingLegs r.program nm
      (((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.take M.length).reverse.flatten)).map
        Sum.inl ∧
    st.deco.entry a (M.getLast hM) = (readingLegs r.program nm
      ((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [])).map Sum.inl ∧
    st.deco.entry b a = (readingLegs r.program nm
      ((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD [])).map Sum.inl ∧
    r.stretchItems (e (st.S.right a)).val <+:
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [] ∧
    r.stretchItems (e (st.S.right b)).val <+:
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD [] ∧
    r.faces.getD (faceOf r (e b).val) ([], [], 0) ∈ r.faces ∧
    (e b).val ∈ (r.faces.getD (faceOf r (e b).val) ([], [], 0)).1 ∧
    (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1 =
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.take M.length ++
        [(endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [],
          (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD []] := by
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hndf : f.1.Nodup := (List.nodup_flatMap.mp hI.facesNodup.1).1 f hf
  have hlen : f.2.1.length = f.1.length := hI.facesNodup.2.2 f hf
  have hbw : b ∈ ds₀ := by
    obtain ⟨j, hj⟩ := hW
    exact List.mem_rotate.mp (by rw [← hj]; simp)
  have hbi : (e b).val ∈ f.1 := by
    obtain ⟨-, j', t, hds, -, -⟩ := hm
    rw [hds, List.mem_rotate] at hbw
    exact mem_face_of_dartsOf e hbw
  obtain ⟨hget, -⟩ := faceOf_getD hI.facesNodup.1 hf hbi
  rw [hget]
  set g := endAt r.program f (e b).val with hg
  obtain ⟨hD, hent⟩ := dartsOf_endAt hm hlt hndf hlen r.program (Wds := M ++ [a, b]) (x := b) hW (by simp)
  rw [zip_rotate_two M hM a b] at hent
  have hgl : g.2.1.length = M.length + 2 := by
    have := hent.length_eq
    simp only [List.length_append, List.length_zip, List.length_cons, List.length_dropLast] at this
    have hp := List.length_pos_of_ne_nil hM
    rw [← this]; simp; omega
  have hn : (M.zip (b :: M.dropLast)).length = M.length := by
    simp only [List.length_zip, List.length_cons, List.length_dropLast]
    have := List.length_pos_of_ne_nil hM; omega
  have htake := List.forall₂_take M.length hent
  have hdrop := List.forall₂_drop M.length hent
  rw [List.take_left' hn] at htake
  rw [List.drop_left' hn] at hdrop
  -- the last two entries
  generalize hX : g.2.1.drop M.length = X at hdrop
  obtain ⟨eB, eA, rfl, hB, hA⟩ : ∃ eB eA, X = [eB, eA] ∧
      st.frame.dc.entry a (M.getLast hM) = (readingLegs r.program nm eB).map Sum.inl ∧
      st.frame.dc.entry b a = (readingLegs r.program nm eA).map Sum.inl := by
    rcases hdrop with _ | ⟨h₁, hdrop⟩
    rcases hdrop with _ | ⟨h₂, hdrop⟩
    rcases hdrop with _ | _
    exact ⟨_, _, rfl, h₁, h₂⟩
  have htl : (g.2.1.take M.length).length = M.length := by
    rw [List.length_take]; omega
  have hE : g.2.1 = g.2.1.take M.length ++ [eB, eA] := by rw [← hX, List.take_append_drop]
  have hgB : g.2.1.getD M.length [] = eB := by
    rw [hE, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    simp [htl]
  have hgA : g.2.1.getLastD [] = eA := by
    rw [hE, List.getLastD_eq_getLast?, List.getLast?_append]; simp
  -- the numbers of the darts of the listing
  have hg1 : g.1 = (M ++ [a, b]).map fun x => (e x).val := by
    rw [← hD]
    exact (dartsOf_val_norm e g.1 (fun i hi => hlt i (List.mem_rotate.mp hi))).symm
  have hzip : ∀ p ∈ g.1.zip g.2.1, p ∈ f.1.zip f.2.1 := by
    intro p hp
    have : g.1.zip g.2.1 = (f.1.zip f.2.1).rotate (f.1.idxOf (e b).val + 1) := zip_rotate hlen.symm _
    rw [this] at hp
    exact List.mem_rotate.mp hp
  have hstart : ∀ i (hi₁ : i < g.1.length) (hi₂ : i < g.2.1.length),
      r.stretchItems (r.graph.right.getD (g.1[i]) 0) <+: g.2.1[i] := fun i hi₁ hi₂ =>
    hI.entriesStart f hf (g.1[i], g.2.1[i]) (hzip _ (List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simp⟩))
  have hR : ∀ z, (e (st.S.right z)).val = r.graph.right.getD (e z).val 0 := fun z => hd.2.1.2.1 z
  have hg1l : g.1.length = M.length + 2 := by rw [hg1]; simp
  refine ⟨hgl, ?_, by rw [hgB]; exact hB, by rw [hgA]; exact hA, ?_, ?_, hf, hbi, by rw [hgB, hgA]; exact hE⟩
  · rw [Deco.chain_eq_entries]
    have hmap := forall₂_map_eq htake
    have e₁ : st.deco.entry = st.frame.dc.entry := rfl
    rw [e₁, hmap, readingLegs_flatten, List.map_flatten, List.map_reverse, List.map_reverse, List.map_map]
    rfl
  · have h := hstart M.length (by omega) (by omega)
    have e₁ : g.1[M.length]'(by omega) = (e a).val := by simp [hg1]
    have e₂ : g.2.1[M.length]'(by omega) = eB := by
      rw [← hgB, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [e₁, e₂, ← hR] at h
    rw [hgB]; exact h
  · have h := hstart (M.length + 1) (by omega) (by omega)
    have e₁ : g.1[M.length + 1]'(by omega) = (e b).val := by simp [hg1]
    have e₂ : g.2.1[M.length + 1]'(by omega) = eA := by
      have : g.2.1[M.length + 1]? = some eA := by
        rw [hE, List.getElem?_append_right (by omega)]; simp [htl]
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans this)
    rw [e₁, e₂, ← hR] at h
    rw [hgA]; exact h

/-- **A white face of the state listed to end at two darts `a`, `b` after a run `M`**: the record's face listed to end
at `b` has the entries of `M`, then the entry of `a`, then that of `b`; the run reads the entries of `M`, the entries
of `a` and `b` read their own items, and each starts with the items of the stretch on its edge. -/
theorem white_endAt_two (hd : DenotesE Kt K r nm e st) (hI : RunInv K r) {w : WRec Dt} (hw : w ∈ st.whites)
    {M : List Dt} (hM : M ≠ []) {a b : Dt} (hW : ∃ j, M ++ [a, b] = w.ds.rotate j) :
    (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.length = M.length + 2 ∧
    st.deco.chain b M = (readingLegs r.program nm
      (((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.take M.length).reverse.flatten)).map
        Sum.inl ∧
    st.deco.entry a (M.getLast hM) = (readingLegs r.program nm
      ((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [])).map Sum.inl ∧
    st.deco.entry b a = (readingLegs r.program nm
      ((endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD [])).map Sum.inl ∧
    r.stretchItems (e (st.S.right a)).val <+:
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [] ∧
    r.stretchItems (e (st.S.right b)).val <+:
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD [] ∧
    r.faces.getD (faceOf r (e b).val) ([], [], 0) ∈ r.faces ∧
    (e b).val ∈ (r.faces.getD (faceOf r (e b).val) ([], [], 0)).1 ∧
    (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1 =
      (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.take M.length ++
        [(endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getD M.length [],
          (endAt r.program (r.faces.getD (faceOf r (e b).val) ([], [], 0)) (e b).val).2.1.getLastD []] := by
  obtain ⟨f, hf, hm⟩ := face_of_white hd hw
  exact face_endAt_two hd hI hf hm hM hW

end Split

/-! ## The face `W` of the shaded doubled leaf -/

/-- **The rest of the face `W`** after the entries of `L d` and of the dart before it: the entries read backwards from
the first. -/
def Record.slRho (r : Record) (d : ℕ) : List RItem :=
  (((r.slEn d).take ((r.slEn d).length - 2)).reverse).flatten

section W

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- The normalized lifted state of a case is the normal form of the lift at the tip. -/
theorem SLCase.Valid.S₀_eq {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) :
    k.S₀ = (st.liftAt c).blNorm y k.s := by
  cases h <;> rfl

/-- **The face `W` of the shaded doubled leaf, inner, on the record, with its items**: listed to end at `L d`, the items `A` of the
stretch on the edge of `L d` read the fringe of the hub's dart of the bigon, the white corner of the leaf and the items
`B` of the stretch on the edge of `d` the block `blK`, the white corner of the hub the corner `blH`, the rest and `A`
the legs `blP` before the block; the old reading of `W` rotated by the letters of the items after `L d` and of `A`
reads `blK`, `blH`, `blP`; and the map of `W` at `blP blK blH` is the content of the record's face. -/
theorem sl_W_parts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k) {w : D} {L : List D}
    {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hW : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
        k.S₀.blP k.pl k.s w L ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L ∧
      (∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
        R ((k.S₀.blP k.pl k.s w L ++ k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).map ℓ) =
          contentMap K r (r.slW (e y).val).2.2
            ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ)) ∧
      (∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
        r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems) ∧
      r.slW (e y).val ∈ r.faces ∧
      ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
        T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
          r.slSegR (e y).val ++ r.slRho (e y).val := by
  have hk0 := SLCase.Valid.S₀_eq h
  obtain ⟨hS, -, -, -, hU⟩ := SLCase.Valid.base h
  have inv₁ := SLCase.Valid.stateInv hu hp spot hb move hcd h
  set S₀ := k.S₀ with hS₀
  set rU := S₀.S.right (S₀.blU k.pl k.s) with hrU
  set rR := S₀.blR k.pl k.s with hrR
  have hmem : (⟨rU :: rR :: w :: L, R⟩ : WRec D) ∈ S₀.whites := by rw [hW]; exact List.mem_cons_self
  have cyc := (inv₁.records.whiteCycle _ (List.mem_map_of_mem (f := fun w : WRec D => w.ds) hmem)).1
  rw [hk0] at hmem
  obtain ⟨wl, hwl, j, hj, hRl⟩ := blWhites_link (st.liftAt c) y k.s hmem
  have hwl' : wl ∈ st.whites := hwl
  have hnot : ∀ z ∈ rU :: rR :: w :: L, st.deco.right z ≠ c := fun z hz =>
    spot.inner_not hu hp hwl' z (by rw [show rU :: rR :: w :: L = _ from hj] at hz; exact List.mem_rotate.mp hz)
  have hpair : ∀ z, st.S.right (st.S.right z) = z := st.C.pairInvolutive
  have hdeco : S₀.deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := by
    rw [hk0]; rfl
  have hfr : ∀ z, S₀.fringes z = st.fringes z := by intro z; rw [hk0]; rfl
  have hseg : ∀ z, z ≠ c → S₀.seg z = st.seg z := by
    intro z hz; rw [hk0]
    show (st.liftSeg c) z = _
    unfold OState.liftSeg
    rw [Function.update_of_ne hz]
  -- the darts of the face
  have hUy : S₀.blU k.pl k.s = y := hU
  have hrU' : rU = st.S.right y := by rw [hrU, hS, hUy]
  have hstep : SymPlGH.Decision.Even.Open.facePerm S₀.S rU = rR := by
    have := cyc.2.2 0 (by simp)
    simpa using this
  have hleft : st.S.left y = rR := by
    rw [← hstep, hS, hrU']
    show st.S.left y = st.S.left (st.S.right (st.S.right y))
    rw [hpair]
  have cyc₁ : IsCycleList (SymPlGH.Decision.Even.Open.facePerm S₀.S) (rR :: (w :: L) ++ [rU]) := by
    have := cyc.rotate 1
    simpa using this
  have hlastH : st.S.right ((w :: L).getLast (List.cons_ne_nil _ _)) = S₀.blH k.pl k.s := by
    have h := cyc₁.run_last
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at h
    show _ = S₀.S.left⁻¹ (S₀.S.right (S₀.blU k.pl k.s))
    rw [← hrU, ← h, hS]
    simp [SymPlGH.Decision.Even.Open.facePerm]
  -- the face listed to end at the corner of the leaf
  have hWds : ∃ j', (w :: L) ++ [rU, rR] = wl.ds.rotate j' := by
    refine ⟨j + 2, ?_⟩
    rw [← List.rotate_rotate, ← show rU :: rR :: w :: L = _ from hj]
    simp [List.rotate_cons_succ]
  obtain ⟨hgl, hch, hentB, hentA, hpreB, hpreA, hfW, hiW, hEnE⟩ := white_endAt_two hd hrun hwl' (List.cons_ne_nil w L) hWds
  have hLd : r.graph.L (e y).val = (e rR).val := by rw [← hleft]; exact (hd.2.1.1 y).symm
  have hslW : r.slW (e y).val = r.faces.getD (faceOf r (e rR).val) ([], [], 0) := by
    unfold Record.slW; rw [hLd]
  have hslEn : r.slEn (e y).val = (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1 := by
    unfold Record.slEn; rw [hslW, hLd]
  have hRR : ∀ z, (e (st.S.right z)).val = r.graph.right.getD (e z).val 0 := fun z => hd.2.1.2.1 z
  have hslA : r.slA (e y).val = r.stretchItems (e (st.S.right rR)).val := by
    show stretchItemsOf _ = _
    rw [hRR, ← hLd]; rfl
  have hslBs : r.slBs (e y).val = r.stretchItems (e (st.S.right rU)).val := by
    show stretchItemsOf _ = _
    rw [hrU', hpair]; rfl
  set En := (endAt r.program (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).2.1 with hEn
  have hlen2 : En.length - 2 = (w :: L).length := by rw [hgl]; rfl
  -- the parts of the entries
  obtain ⟨segU', hA'⟩ := hpreA
  obtain ⟨segR', hB'⟩ := hpreB
  have hsegU : r.slSegU (e y).val = segU' := by
    show ((r.slEn (e y).val).getLastD []).drop (r.slA (e y).val).length = _
    rw [hslEn, ← hA', hslA, List.drop_left]
  have hsegR : r.slSegR (e y).val = segR' := by
    show ((r.slEn (e y).val).getD ((r.slEn (e y).val).length - 2) []).drop (r.slBs (e y).val).length = _
    rw [hslEn, hlen2, ← hB', hslBs, List.drop_left]
  have hrho : r.slRho (e y).val = ((En.take (w :: L).length).reverse).flatten := by
    unfold Record.slRho; rw [hslEn, hlen2]
  have hfl : ∀ z, st.deco.fringeLegs z = readingLegs r.program nm (r.stretchItems (e z).val) := fun z =>
    fringe_legs hd hs z
  have hnc : ∀ z ∈ rU :: rR :: w :: L, st.S.right z ≠ c := hnot
  have hyc : y ≠ c := by have := hnc rU (by simp); rwa [hrU', hpair] at this
  have hlastmem : (w :: L).getLast (List.cons_ne_nil _ _) ∈ rU :: rR :: w :: L :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getLast_mem _))
  have hHc : S₀.blH k.pl k.s ≠ c := by rw [← hlastH]; exact hnc _ hlastmem
  -- the entry of the corner of the leaf
  have hU1 : readingLegs r.program nm segU' = itemLegs (st.seg y) := by
    have h₁ := hentA
    rw [← hA', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rR rU = (st.deco.fringeLegs (st.S.right rR)).map Sum.inl ++ st.seg y := by
      show _ ++ st.seg (st.S.right rU) = _
      rw [hrU', hpair]; rfl
    rw [h₂, hfl] at h₁
    have h₃ := List.append_cancel_left h₁
    rw [h₃, itemLegs_map_inl]
  -- the entry of the dart before it
  have hB1 : readingLegs r.program nm segR' = itemLegs (st.seg (S₀.blH k.pl k.s)) := by
    have h₁ := hentB
    rw [← hB', readingLegs_append, List.map_append] at h₁
    have h₂ : st.deco.entry rU ((w :: L).getLast (List.cons_ne_nil _ _)) =
        (st.deco.fringeLegs (st.S.right rU)).map Sum.inl ++ st.seg (S₀.blH k.pl k.s) := by
      show _ ++ st.seg (st.S.right _) = _
      rw [hlastH]; rfl
    rw [h₂, hfl] at h₁
    have h₃ := List.append_cancel_left h₁
    rw [h₃, itemLegs_map_inl]
  have hAleg : readingLegs r.program nm (r.slA (e y).val) = intervalLegs (S₀.fringes (S₀.S.right rR)) := by
    rw [hslA, hS]
    show _ = (S₀.fringes (st.S.right rR)).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have hBleg : readingLegs r.program nm (r.slBs (e y).val) = intervalLegs (S₀.fringes y) := by
    rw [hslBs, hrU', hpair]
    show _ = (S₀.fringes y).flatMap fun f => f.2.legs
    rw [hfr]; exact (fringe_legs hd hs _).symm
  have hchain : S₀.deco.chain rR (w :: L) = st.deco.chain rR (w :: L) := by
    rw [hdeco]
    refine st.deco.chain_withSeg_of_not c _ (w :: L) rR fun z hz => hnc z ?_
    exact List.mem_cons_of_mem _ (List.dropLast_subset _ hz)
  have hRho : readingLegs r.program nm (r.slRho (e y).val) = itemLegs (S₀.deco.chain rR (w :: L)) := by
    rw [hchain, hch, itemLegs_map_inl, hrho]
  have p1 : readingLegs r.program nm (r.slA (e y).val) =
      intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) := hAleg
  have p2 : readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
      k.S₀.blK k.pl k.s := by
    rw [hsegU, hU1, hBleg]
    show _ = itemLegs (S₀.seg (S₀.blU k.pl k.s)) ++ intervalLegs (S₀.fringes (S₀.blU k.pl k.s))
    rw [hUy, hseg y hyc]
  have p3 : readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) := by
    rw [hsegR, hB1]
    show _ = itemLegs (S₀.seg (S₀.blH k.pl k.s))
    rw [hseg _ hHc]
  have p4 : readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
      k.S₀.blP k.pl k.s w L := by
    rw [hRho, hAleg]; rfl
  -- the old reading, rotated
  have hT : readingLegs r.program nm En.reverse.flatten =
      readingLegs r.program nm (r.slA (e y).val) ++ (k.S₀.blK k.pl k.s ++
        itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ readingLegs r.program nm (r.slRho (e y).val)) := by
    rw [hEnE, ← p2, ← p3, hrho, hsegU, hsegR, ← hA', ← hB']
    simp [readingLegs_append, List.append_assoc, hslA, hslBs]
  obtain ⟨eo, en, elen⟩ := endAt_legs r.program nm (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val 0
    (hrun.facesNodup.2.2 _ hfW) hiW
  have hY : sbItemsLen r.program (r.slY₀ (e y).val) =
      (readingLegs r.program nm (((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).2.1.drop
        ((r.faces.getD (faceOf r (e rR).val) ([], [], 0)).1.idxOf (e rR).val + 1)).reverse.flatten)).length := by
    rw [readingLegs_length]; unfold Record.slY₀; rw [hslW, hLd]
  have p5 : (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
        (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
      k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L := by
    rw [hY, ← readingLegs_length, hslW, eo, ← List.rotate_rotate, List.rotate_append_length_eq]
    have en' : readingLegs r.program nm (Record.faceReading ((endAt r.program
        (r.faces.getD (faceOf r (e rR).val) ([], [], 0)) (e rR).val).1, En, 0)) =
        readingLegs r.program nm En.reverse.flatten := rfl
    rw [← en, en', hT, List.rotate_append_length_eq, ← p4]
    simp [List.append_assoc]
  -- the map of the face
  have hread : itemLegs ((st.liftAt c).deco.reading (rU :: rR :: w :: L)) =
      k.S₀.blP k.pl k.s w L ++ k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) := by
    have hdl : (st.liftAt c).deco = st.deco.withSeg c (Sum.inr markOne :: Sum.inr markTwo :: st.seg c) := rfl
    rw [hdl, st.deco.reading_withSeg_of_not c _ hnot]
    have hgl' : (rU :: rR :: w :: L).getLast? = some ((w :: L).getLast (List.cons_ne_nil _ _)) := by
      rw [List.getLast?_eq_getLast (by simp)]
      simp [List.getLast_cons]
    have hr : st.deco.reading (rU :: rR :: w :: L) = (st.deco.chain rR (w :: L) ++ st.deco.entry rR rU) ++
        st.deco.entry rU ((w :: L).getLast (List.cons_ne_nil _ _)) := by
      unfold Deco.reading; rw [hgl']; rfl
    rw [hr, hch, hentA, hentB, ← hA', ← hB', ← p4, ← p2, ← p3, hrho, hsegU, hsegR, hslA, hslBs]
    simp [Decision.Even.Open.itemLegs_append, itemLegs_map_inl, readingLegs_append, List.append_assoc]
  have hmemI : ∀ it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++ r.slBs (e y).val ++
      r.slSegR (e y).val ++ r.slY₀ (e y).val, it ∈ r.allItems := by
    have hEn : ∀ it ∈ En.flatten, it ∈ r.allItems := fun it hit => mem_allItems_of_endAt hfW r.program _ hit
    have hne : En ≠ [] := by
      intro h0; have := hgl; rw [h0] at this; simp at this
    have hmB : En.getD (w :: L).length [] ∈ En := by
      rw [List.getD_eq_getElem _ _ (by have := hgl; simp at this ⊢; omega)]; exact List.getElem_mem _
    have hmA : En.getLastD [] ∈ En := by
      rw [List.getLastD_eq_getLast? , List.getLast?_eq_getLast hne]; exact List.getLast_mem _
    intro it hit
    simp only [List.mem_append] at hit
    rcases hit with ((((h₁ | h₁) | h₁) | h₁) | h₁) | h₁
    · rw [hrho] at h₁
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
      exact hEn it (List.mem_flatten.mpr ⟨l, List.mem_of_mem_take (List.mem_reverse.mp hl), hil⟩)
    · refine hEn it (List.mem_flatten.mpr ⟨En.getLastD [], ?_, by rw [← hA', ← hslA]; exact List.mem_append_left _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getLastD [], ?_, by rw [← hA', ← hsegU]; exact List.mem_append_right _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getD (w :: L).length [], ?_, by rw [← hB', ← hslBs]; exact List.mem_append_left _ h₁⟩)
      first | exact hmA | exact hmB
    · refine hEn it (List.mem_flatten.mpr ⟨En.getD (w :: L).length [], ?_, by rw [← hB', ← hsegR]; exact List.mem_append_right _ h₁⟩)
      first | exact hmA | exact hmB
    · unfold Record.slY₀ at h₁
      rw [hslW, hLd] at h₁
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp h₁
      exact List.mem_flatMap.mpr ⟨_, hfW, List.mem_flatten.mpr ⟨l, List.mem_of_mem_drop (List.mem_reverse.mp hl), hil⟩⟩
  have hsplit : ∃ T : List RItem, Record.faceReading (r.slW (e y).val) = r.slY₀ (e y).val ++ T ∧
      T ++ r.slY₀ (e y).val = r.slA (e y).val ++ (r.slSegU (e y).val ++ r.slBs (e y).val) ++
        r.slSegR (e y).val ++ r.slRho (e y).val := by
    set f := r.faces.getD (faceOf r (e rR).val) ([], [], 0) with hf
    have hk : f.1.idxOf (e rR).val + 1 ≤ f.2.1.length := by
      have := List.idxOf_lt_length_of_mem hiW
      rw [hrun.facesNodup.2.2 _ hfW]; omega
    obtain ⟨e₁, e₂⟩ := reverse_rotate_split f.2.1 (f.1.idxOf (e rR).val + 1) hk
    refine ⟨((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten, ?_, ?_⟩
    · unfold Record.faceReading Record.slY₀
      rw [hslW, hLd, e₂, List.flatten_append]
    · have hY : r.slY₀ (e y).val = ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        unfold Record.slY₀; rw [hslW, hLd]
      have hEnr : En.reverse.flatten = ((f.2.1.take (f.1.idxOf (e rR).val + 1)).reverse).flatten ++
          ((f.2.1.drop (f.1.idxOf (e rR).val + 1)).reverse).flatten := by
        show (f.2.1.rotate (f.1.idxOf (e rR).val + 1)).reverse.flatten = _
        rw [e₁, List.flatten_append]
      rw [hY, ← hEnr, hEnE, hrho, hsegU, hsegR, ← hA', ← hB', hslA, hslBs]
      simp [List.append_assoc]
  refine ⟨p1, p2, p3, p4, p5, fun ℓ hv => ?_, hmemI, hslW ▸ hfW, hsplit⟩
  have hwe := (white_endAt hd hrun hwl' (Wds := (w :: L) ++ [rU, rR]) (x := rR) hWds (by rw [List.getLast?_eq_getLast (by simp)]; simp)).2.2 ℓ
  rw [← hslW] at hwe
  rw [← hread, show R = (⟨rU :: rR :: w :: L, R⟩ : WRec D).R from rfl, hRl ℓ, spot.inner_reading hu hp hwl']
  exact hwe hv

/-- **The face `W` of the shaded doubled leaf, inner, on the record**: listed to end at `L d`, the items `A` of the
stretch on the edge of `L d` read the fringe of the hub's dart of the bigon, the white corner of the leaf and the items
`B` of the stretch on the edge of `d` the block `blK`, the white corner of the hub the corner `blH`, the rest and `A`
the legs `blP` before the block; the old reading of `W` rotated by the letters of the items after `L d` and of `A`
reads `blK`, `blH`, `blP`; and the map of `W` at `blP blK blH` is the content of the record's face. -/
theorem sl_W_reading (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k) {w : D} {L : List D}
    {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hW : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) :
    readingLegs r.program nm (r.slA (e y).val) =
        intervalLegs (k.S₀.fringes (k.S₀.S.right (k.S₀.blR k.pl k.s))) ∧
      readingLegs r.program nm (r.slSegU (e y).val) ++ readingLegs r.program nm (r.slBs (e y).val) =
        k.S₀.blK k.pl k.s ∧
      readingLegs r.program nm (r.slSegR (e y).val) = itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ∧
      readingLegs r.program nm (r.slRho (e y).val) ++ readingLegs r.program nm (r.slA (e y).val) =
        k.S₀.blP k.pl k.s w L ∧
      (readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).rotate
          (sbItemsLen r.program (r.slY₀ (e y).val) + sbItemsLen r.program (r.slA (e y).val)) =
        k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s)) ++ k.S₀.blP k.pl k.s w L ∧
      ∀ ℓ : ℕ → ℕ, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map st.ltr)
          ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) →
        R ((k.S₀.blP k.pl k.s w L ++ k.S₀.blK k.pl k.s ++ itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).map ℓ) =
          contentMap K r (r.slW (e y).val).2.2
            ((readingLegs r.program nm (Record.faceReading (r.slW (e y).val))).map ℓ) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -⟩ := sl_W_parts hd hu hrun hs hp spot hb move hcd h hW
  exact ⟨p1, p2, p3, p4, p5, p6⟩

end W

/-! ## The letters of the parts of `W` -/

/-- The string of a list of items, flagged, is the concatenation of the strings of the items. -/
theorem itemsString_slItemFlag (r : Record) (l : List RItem) :
    itemsString r.program (l.map r.slItemFlag) = l.flatMap r.itemWord := by
  induction l with
  | nil => rfl
  | cons it l ih =>
    simp only [List.map_cons, itemsString, List.flatMap_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold Record.slItemFlag Record.itemWord crossWord
    rcases it with ⟨key, side, node⟩
    rcases side with _ | _ | _
    · rfl
    · cases ((r.rtrees.map (RTree.invOf key)).reduceOption.headD false) <;>
        simp [WordNode.dualWord, List.map_reverse, Function.comp_def]
    · rfl

section Letters

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- **Items of the faces of a record, flagged, read the letters of their legs** on any extension of the program, with
as many letters as legs. -/
theorem sl_items_string (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) (more : WordProgram) {l : List RItem} (hl : ∀ it ∈ l, it ∈ r.allItems) :
    itemsString (r.program ++ more) (l.map r.slItemFlag) = (readingLegs r.program nm l).map st.ltr ∧
      slLetters (r.program ++ more) (l.map r.slItemFlag) = sbItemsLen r.program l := by
  have hgrow : itemsString (r.program ++ more) (l.map r.slItemFlag) = itemsString r.program (l.map r.slItemFlag) := by
    refine itemsString_grow r.program more _ fun x hx => ?_
    obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
    have h : (r.slItemFlag it).1 = it.node := by unfold Record.slItemFlag; split <;> rfl
    rw [h]
    obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hrun.itemsOfTrees it (hl it hit))
    rw [RTree.ritems_eq] at hti
    obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hti
    rcases z with it' | c
    · simp only [Sum.getLeft?_inl, Option.some.injEq] at hz'
      subst hz'
      exact (RTree.citems_facts t (hrun.treesBelow t ht) _ hz).2
    · simp at hz'
  have hT := trees_letters hd hu hs
  have hstr : itemsString (r.program ++ more) (l.map r.slItemFlag) = (readingLegs r.program nm l).map st.ltr := by
    rw [hgrow, itemsString_slItemFlag, readingLegs, List.map_flatMap]
    refine List.flatMap_congr fun it hit => ?_
    exact (items_letters st.ltr hs.keysNodup hT it (hs.itemsOfTrees it (hl it hit))).symm
  refine ⟨hstr, ?_⟩
  unfold slLetters
  rw [hstr, List.length_map, readingLegs_length]

/-- **The letters by which the shaded doubled leaf rotates and closes the content of `W`**, inner: the items after
`L d` and those of `A` have as many letters as legs; the block `S_u B` has the letters of `blK`; the content `S_h ρ A`
that the closed tree leaves has the letters of `blH` and `blP`; and the strings of `ρ A`, `S_u B` and `S_h` read the
letters of `blP`, `blK` and `blH`. -/
theorem sl_W_amounts (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hrun : RunInv K r)
    (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D} (spot : LiftSpot st ds c) {y : D}
    (hb : st.C.faceColour y = true) (move : LeafAt st.S st.OuterP (fun _ => False) y)
    (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D} (h : SLCase.Valid Kt st c y k) {w : D} {L : List D}
    {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hW : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) :
    slLetters (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) = sbItemsLen r.program (r.slY₀ (e y).val) ∧
      slLetters (r.slProgram (e y).val) ((r.slA (e y).val).map r.slItemFlag) =
        sbItemsLen r.program (r.slA (e y).val) ∧
      slLetters (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) =
        (k.S₀.blK k.pl k.s).length ∧
      slLetters r.program ((r.slSegR (e y).val ++ r.slRho (e y).val ++ r.slA (e y).val).map r.slItemFlag) =
        (itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).length + (k.S₀.blP k.pl k.s w L).length ∧
      itemsString (r.slProgram (e y).val) ((r.slRho (e y).val ++ r.slA (e y).val).map r.slItemFlag) =
        (k.S₀.blP k.pl k.s w L).map k.S₀.ltr ∧
      itemsString (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) =
        (k.S₀.blK k.pl k.s).map k.S₀.ltr ∧
      itemsString (r.slProgram (e y).val) ((r.slSegR (e y).val).map r.slItemFlag) =
        (itemLegs (k.S₀.seg (k.S₀.blH k.pl k.s))).map k.S₀.ltr := by
  obtain ⟨-, p2, p3, p4, -, -, hmem, -, -⟩ := sl_W_parts hd hu hrun hs hp spot hb move hcd h hW
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have hltr : k.S₀.ltr = st.ltr := by rw [SLCase.Valid.S₀_eq h]; rfl
  have sub : ∀ (l : List RItem), (∀ it ∈ l, it ∈ r.slRho (e y).val ++ r.slA (e y).val ++ r.slSegU (e y).val ++
      r.slBs (e y).val ++ r.slSegR (e y).val ++ r.slY₀ (e y).val) → ∀ it ∈ l, it ∈ r.allItems :=
    fun l hl it hit => hmem it (hl it hit)
  have S := fun (l : List RItem) hl => sl_items_string hd hu hrun hs more (l := l) (sub l hl)
  have S₀' := fun (l : List RItem) hl => sl_items_string hd hu hrun hs [] (l := l) (sub l hl)
  simp only [List.append_nil] at S₀'
  rw [hmore, hltr]
  refine ⟨(S _ (fun it hit => by simp [hit])).2, (S _ (fun it hit => by simp [hit])).2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(S _ (fun it hit => by simp at hit ⊢; tauto)).2, ← readingLegs_length, readingLegs_append, p2]
  · rw [(S₀' _ (fun it hit => by simp at hit ⊢; tauto)).2, ← readingLegs_length, readingLegs_append,
      readingLegs_append, p3, ← p4]
    simp
  · rw [(S _ (fun it hit => by simp at hit ⊢; tauto)).1, readingLegs_append, p4]
  · rw [(S _ (fun it hit => by simp at hit ⊢; tauto)).1, readingLegs_append, p2]
  · rw [(S _ (fun it hit => by simp at hit ⊢; tauto)).1, p3]

/-- The stored form of a node has that node. -/
theorem Record.slFormOf_node (r : Record) (n : ℕ) : (r.slFormOf n).node = n := by
  unfold Record.slFormOf
  cases h : r.forms.find? (fun f => decide (f.node = n)) with
  | none => rfl
  | some f => simpa using List.find?_some h

/-- **The content of `W` on the program of the move, by its parts**, inner: the string of its target is the string of
the items after `L d` followed by a word `Z`, and `Z` followed by that string is the string of `A`, of the block
`S_u B`, of `S_h` and of `ρ`; the nodes of all these items lie below the program of the move. -/
theorem sl_W_tgt (hK : K.DetachedLocal) (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st)
    (hrun : RunInv K r) (hs : StageInv K letters r) {ds : List D} (hp : st.pieces = [.face ds]) {c : D}
    (spot : LiftSpot st ds c) {y : D} (hb : st.C.faceColour y = true)
    (move : LeafAt st.S st.OuterP (fun _ => False) y) (hcd : ¬ st.S.left.SameCycle c y) {k : SLCase D}
    (h : SLCase.Valid Kt st c y k) {w : D} {L : List D} {R : List ℕ → ℂ} {restW : List (WRec D)}
    (hW : k.S₀.whites = ⟨k.S₀.S.right (k.S₀.blU k.pl k.s) :: k.S₀.blR k.pl k.s :: w :: L, R⟩ :: restW) :
    ∃ Z : Word,
      (nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node).tgt =
        itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) ++ Z ∧
      Z ++ itemsString (r.slProgram (e y).val) ((r.slY₀ (e y).val).map r.slItemFlag) =
        itemsString (r.slProgram (e y).val) ((r.slA (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slSegR (e y).val).map r.slItemFlag) ++
          itemsString (r.slProgram (e y).val) ((r.slRho (e y).val).map r.slItemFlag) ∧
      ∀ x ∈ (r.slY₀ (e y).val).map r.slItemFlag ++ (r.slA (e y).val).map r.slItemFlag ++
          (r.slSegR (e y).val).map r.slItemFlag ++ (r.slRho (e y).val).map r.slItemFlag ++
          (r.slSegU (e y).val ++ r.slBs (e y).val).map r.slItemFlag, x.1 < (r.slProgram (e y).val).length := by
  obtain ⟨-, -, -, -, -, -, hmem, hfW, T, hT₁, hT₂⟩ := sl_W_parts hd hu hrun hs hp spot hb move hcd h hW
  obtain ⟨more, hmore⟩ := Record.slProgram_extends hrun (e y).val
  have hnode : ∀ it ∈ r.allItems, (r.slItemFlag it).1 < r.program.length := by
    intro it hit
    have h' : (r.slItemFlag it).1 = it.node := by unfold Record.slItemFlag; split <;> rfl
    rw [h']
    obtain ⟨t, ht, hti⟩ := List.mem_flatMap.mp (hrun.itemsOfTrees it hit)
    rw [RTree.ritems_eq] at hti
    obtain ⟨z, hz, hz'⟩ := List.mem_filterMap.mp hti
    rcases z with it' | c
    · simp only [Sum.getLeft?_inl, Option.some.injEq] at hz'
      subst hz'
      exact (RTree.citems_facts t (hrun.treesBelow t ht) _ hz).2
    · simp at hz'
  have hfr : ∀ it ∈ Record.faceReading (r.slW (e y).val), it ∈ r.allItems := fun it hit =>
    List.mem_flatMap.mpr ⟨_, hfW, by
      unfold Record.faceReading at hit
      obtain ⟨l, hl, hil⟩ := List.mem_flatten.mp hit
      exact List.mem_flatten.mpr ⟨l, List.mem_reverse.mp hl, hil⟩⟩
  have hT : ∀ it ∈ T, it ∈ r.allItems := fun it hit => hfr it (by rw [hT₁]; exact List.mem_append_right _ hit)
  -- the target of the content on the program of the move
  have hval : nodeValue K { r with program := r.slProgram (e y).val } (r.slFormOf (r.slW (e y).val).2.2).node =
      nodeValue K r (r.slW (e y).val).2.2 := by
    rw [Record.slFormOf_node]
    by_cases hi : (r.slW (e y).val).2.2 < r.exprs.length
    · exact nodeValue_extend hK ⟨⟨more, hmore⟩, ⟨[], by simp⟩⟩ hs.backward hs.exprsBelow _ hi
    · unfold nodeValue
      rw [List.getD_eq_default _ _ (by rw [length_valuesFrom]; simp; omega),
        List.getD_eq_default _ _ (by rw [length_valuesFrom]; simp; omega)]
  have hstr : ∀ l : List RItem, (∀ it ∈ l, it ∈ r.allItems) →
      itemsString (r.slProgram (e y).val) (l.map r.slItemFlag) = l.flatMap r.itemWord := by
    intro l hl
    rw [hmore, itemsString_grow r.program more _ (fun x hx => by
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx; exact hnode it (hl it hit)), itemsString_slItemFlag]
  refine ⟨itemsString (r.slProgram (e y).val) (T.map r.slItemFlag), ?_, ?_, ?_⟩
  · rw [hval, hs.contentWord _ hfW, hT₁, List.flatMap_append,
      ← hstr _ (fun it hit => hmem it (by simp [hit])), ← hstr _ hT]
  · rw [← itemsString_append', ← List.map_append, hT₂]
    simp only [List.map_append, itemsString_append', List.append_assoc]
  · intro x hx
    rw [hmore, List.length_append]
    have : ∃ it ∈ r.allItems, x = r.slItemFlag it := by
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with ((((⟨it, hit, rfl⟩ | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) | ⟨it, hit, rfl⟩) <;>
        exact ⟨it, hmem it (by simp at hit ⊢; tauto), rfl⟩
    obtain ⟨it, hit, rfl⟩ := this
    have := hnode it hit
    omega

end Letters

end SymPlGH.Paper.Section14Record
