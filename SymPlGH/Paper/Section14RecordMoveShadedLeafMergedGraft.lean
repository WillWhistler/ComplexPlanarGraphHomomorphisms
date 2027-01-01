module

public import SymPlGH.Paper.Section14RecordMoveShadedLeafMergedDarts
public import SymPlGH.Paper.Section14RecordMoveShadedDenotesMergedAvoid

/-!
# The graft at the hub and the entries of `W` against the hanging trees (Lemma 14.9(b), proof of Lemma 14.23)

The items of the graft at the hub read, on the program of the normal forms and under the naming after the shaded
doubled leaf, the legs of the library's graft at the hub (`Record.sl_xg_legs`, `Record.sl_yg_legs`, `SlAt.gh_legs`).
The run of an entry of a face matched by a white face reads no leg of a hanging tree of the bigon, and neither does
the whole entry when its dart is neither the mate of the tip nor the corner of the leaf (`sl_entry_avoid`,
`sl_endAt_avoid`). After the black leaf petal with the marks stripped, an entry reads the fringe of its edge and the
new content of the white corner before it (`SLCase.Valid.strip_entry_legs`); the white corner of the hub in `W` reads
its old corner across the bigon, the graft at the hub and its own old corner (`bbSeg_blH`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.TwoSorted SymPlGH SymPlGH.NativeOwner SymPlGH.Source
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

/-! ## The graft at the hub -/

namespace Record

variable {K : RecordKit} {r : Record} (hI : RunInv K r) (d : ℕ)
include hI

/-- **The graft at `Q_y` reads the legs of the graft of the state**, on the program of the normal forms of the shaded
doubled leaf. -/
theorem sl_yg_legs {Kt : OpenKit} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) ((r.sbParts d).yg.ritems.map (r.slRR d)) =
      itemLegs (ygTree Kt (FJ ++ FI) (intervalLegs FJ ++ zpy) zLy).items := by
  have hfine := sb_yg_fine hI d
  have hfit := hfine.ritems
  have hrr : (r.sbParts d).yg.ritems.map (r.slRR d) = (r.sbParts d).yg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).yg.ritems]
    refine List.map_congr_left fun it hit => ?_
    have hlen : (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length ≤
        ((List.range (r.sbParts d).sL.1.length).map fun i => 2 * r.sbKeyBound + 1 + i).length := by
      have h := (leftNodes_length (r.sbParts d).sI.2 ((r.sbParts d).J ++ (r.sbParts d).I)).2
      have h' : (r.sbParts d).sL.1.length = (((r.sbParts d).J ++ (r.sbParts d).I).filter fun f => !f.1).length := h
      rw [List.length_map, List.length_range, h']
    rcases ygR_items_key' _ _ _ hlen it hit with h | ⟨f, hf, hk⟩
    · obtain ⟨i, -, hi⟩ := List.mem_map.mp h
      exact sbRR_of_ge hI d (by omega)
    · exact sbRR_hang hI d hf hk
  rw [hrr]
  obtain ⟨more, hmore⟩ := sl_program_sLL hI d
  obtain ⟨-, -, -, ⟨m₃, e₃⟩⟩ := Record.sb_sLL_spec hI d
  rw [readingLegs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm zpx zpy zLx zLy) _ fun it hit => by
    obtain ⟨hk, hn⟩ := hfit it hit
    refine ⟨sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) hk, ?_⟩
    rw [hmore]
    exact WordProgram.word_append _ _ (by rw [e₃, List.length_append]; omega)]
  have hfit' : (r.sbParts d).yg.ReadoutsFit (r.sbParts d).sLL.2 := by
    rw [e₃]; exact RTree.readoutsFit_of_append _ _ (Record.sb_sL_spec hI d).2.1 _ hfine.1 hfine.2.2
  rw [readingLegs_ritems _ _ _ hfit']
  obtain ⟨Sy, hm, hc, -⟩ := H.yg_merged
  rw [items_of_merged_clean hm hc]

/-- **The graft at `P_x` reads the legs of the graft of the state**, on the program of the normal forms of the shaded
doubled leaf. -/
theorem sl_xg_legs {Kt : OpenKit} {nm : Naming} {zpx zpy zLx zLy : List ℕ} {FJ FI : List (Bool × CTree)}
    (H : SBGraftIn Kt r d nm zpx zpy zLx zLy FJ FI) :
    readingLegs (r.slProgram d) (slNaming r d nm zpx zpy zLx zLy) ((r.sbParts d).xg.ritems.map (r.slRR d)) =
      itemLegs (xgTree (fringeWord (FI.map (toFringe Kt))) (intervalLegs FI) zpx (FJ ++ FI)
        (renameTo (lLegs (FJ ++ FI)) zLx)).items := by
  have hfine := sb_xg_fine hI d
  have hfit := hfine.ritems
  have hrr : (r.sbParts d).xg.ritems.map (r.slRR d) = (r.sbParts d).xg.ritems := by
    conv_rhs => rw [← List.map_id (r.sbParts d).xg.ritems]
    refine List.map_congr_left fun it hit => ?_
    rcases xgR_items_key _ _ _ it hit with h | ⟨f, hf, hk⟩
    · exact sbRR_of_ge hI d (by rw [h]; omega)
    · exact sbRR_hang hI d hf hk
  rw [hrr]
  obtain ⟨more, hmore⟩ := sl_program_sLL hI d
  obtain ⟨-, -, ⟨m₃, e₃⟩, -⟩ := Record.sb_sLL_spec hI d
  rw [readingLegs_congr (ws := (r.sbParts d).sLL.2) (nm := sbNaming₀ r d nm zpx zpy zLx zLy) _ fun it hit => by
    obtain ⟨hk, hn⟩ := hfit it hit
    refine ⟨sl_naming_low_keep (hI := hI) (d := d) (nm := nm) (zpx := zpx) (zpy := zpy) (zLx := zLx) (zLy := zLy) (by omega), ?_⟩
    rw [hmore]
    exact WordProgram.word_append _ _ (by rw [e₃, List.length_append]; omega)]
  have hfit' : (r.sbParts d).xg.ReadoutsFit (r.sbParts d).sLL.2 := by
    rw [e₃]; exact RTree.readoutsFit_of_append _ _ (Record.sb_sI_spec hI d).2.1 _ hfine.1 hfine.2.2
  rw [readingLegs_ritems _ _ _ hfit']
  obtain ⟨Sx, hm, hc, -⟩ := H.xg_merged
  rw [items_of_merged_clean hm hc]

end Record

/-! ## The white corner of the hub after the move -/

section Corner

variable {D : Type} [Fintype D] [DecidableEq D] {Kt : OpenKit}

/-- **The white corner of the hub in `W` after the black leaf petal**: its old corner across the bigon, the graft at
the hub and its own old corner. -/
theorem bbSeg_blH (S₀ : OState D) (pl : BBPlan D) (s : Bool) (hne : S₀.bbH₁ pl ≠ S₀.bbH₂ pl) :
    S₀.bbSeg pl Kt (S₀.blH pl s) =
      S₀.seg (S₀.S.right (S₀.blR pl s)) ++ (S₀.blGh pl Kt s).items ++ S₀.seg (S₀.blH pl s) := by
  have hpair : ∀ z, S₀.S.right (S₀.S.right z) = z := S₀.C.pairInvolutive
  cases s
  · have hH : S₀.blH pl false = S₀.bbH₁ pl := rfl
    rw [hH, bbSeg_h₁ S₀ pl hne]
    show _ = S₀.seg (S₀.S.right (S₀.S.right (S₀.bbE₂ pl))) ++ _ ++ _
    rw [hpair]; rfl
  · have hH : S₀.blH pl true = S₀.bbH₂ pl := rfl
    rw [hH, bbSeg_h₂ S₀ pl]
    show _ = S₀.seg (S₀.S.right (S₀.S.right pl.e₁)) ++ _ ++ _
    rw [hpair]; rfl

end Corner

/-! ## The case, its fresh names and its grafts -/

section Case

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {D : Type} [Fintype D] [DecidableEq D] {st : OState D}

/-- The fresh names of a case. -/
theorem SLCase.Valid.fresh {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) : BBFresh Kt k.S₀ k.pl := by
  cases h <;> assumption

/-- The fringes of the normal form of the lift are those of the state. -/
theorem SLCase.Valid.fringes_eq {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) : k.S₀.fringes = st.fringes := by
  cases h <;> rfl

/-- **After the black leaf petal, the marks stripped, an entry** reads the fringe of its edge, then the new content of
the white corner before it. -/
theorem SLCase.Valid.strip_entry_legs {c y : D} {k : SLCase D} (h : SLCase.Valid Kt st c y k) (z z' : k.Dart) :
    itemLegs ((k.next Kt).strip.deco.entry z z') =
      st.deco.fringeLegs (st.S.right ((k.move₁.cut k.S₀.C).flag z)) ++
        itemLegs (k.S₀.bbSeg k.pl Kt (st.S.right ((k.move₁.cut k.S₀.C).flag z'))) := by
  obtain ⟨hS, -⟩ := SymPlGH.Paper.Section14Record.SLCase.Valid.base h
  have hfr := SymPlGH.Paper.Section14Record.SLCase.Valid.fringes_eq h
  set K' := k.move₁.cut k.S₀.C
  have hent : (k.next Kt).strip.deco.entry z z' = ((k.S₀.bbDeco k.pl Kt).entry (K'.flag z) (K'.flag z')).filter notMark := by
    show ((k.next Kt).deco.stripSeg).entry z z' = _
    rw [stripSeg_entry_sl]
    congr 1
    show ((k.S₀.bbDeco k.pl Kt).comap K'.flag K'.map.right K'.colouring.shore).entry z z' = _
    exact Deco.comap_entry (k.S₀.bbDeco k.pl Kt) K'.flag (fun e => K'.mate e) z z'
  rw [hent, itemLegs_filter_notMark]
  show itemLegs (((k.S₀.fringes (k.S₀.S.right (K'.flag z))).flatMap fun f => f.2.legs).map Sum.inl ++
    k.S₀.bbSeg k.pl Kt (k.S₀.S.right (K'.flag z'))) = _
  have hR' : k.S₀.S.right = st.S.right := by rw [hS]
  rw [SymPlGH.Decision.Even.Open.itemLegs_append, itemLegs_map_inl, hfr, hR']
  rfl

end Case

/-! ## The entries against the hanging trees of the bigon -/

section Avoid

variable {Kt : OpenKit} {K : RecordKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {r : Record} {nm : Naming} {D : Type} [Fintype D]
  [DecidableEq D] {e : D ≃ Fin r.graph.count} {st : OState D}

/-- The stretch on the edge of a dart of a face is kept by the move unless the dart is the mate of the tip or the
corner of the leaf. -/
theorem sl_keep_R {d : ℕ} (hI : RunInv K r) (hFS : SLFaceShape r d) (hd : d < r.graph.count)
    (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {w : ℕ} (hw : w ∈ f.1) (h₁ : w ≠ r.graph.R d)
    (h₂ : w ≠ r.graph.L d) : ubKeep r.graph d (r.graph.R w) = true := by
  have hwl : w < r.graph.count := hI.facesNodup.2.1 f hf w hw
  have hout := hFS.bigon_out f hf
  rw [ubKeep_iff]
  have back : ∀ x, x < r.graph.count → r.graph.R w = x → w = r.graph.R x := fun x hx e => by
    rw [← e, (hRR w hwl).2]
  refine ⟨fun e => h₁ (back _ hd e), fun e => h₂ ?_, fun e => ?_, fun e => ?_⟩
  · rw [back _ hFd e, hFS.RF]
  · have := back _ (hRR d hd).1 e
    rw [(hRR d hd).2] at this
    exact hout.1 (this ▸ hw)
  · have := back _ (hRR _ hFd).1 e
    rw [(hRR _ hFd).2] at this
    exact hout.2 (this ▸ hw)

/-- **An entry of a face matched by a white face avoids the hanging trees of the bigon**: its run always, the whole
entry when its dart is neither the mate of the tip nor the corner of the leaf. -/
theorem sl_entry_avoid (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hS : SLShape r d) (hFS : SLFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {rd : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) {k : ℕ} (hk : k < f.2.1.length) :
    (∀ n ∈ readingLegs r.program nm ((f.2.1[k]).drop
        (r.stretchItems (r.graph.R (f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk)))).length),
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
    (f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.R d →
      f.1[k]'(by rw [← hI.facesNodup.2.2 f hf]; exact hk) ≠ r.graph.L d →
      ∀ n ∈ readingLegs r.program nm f.2.1[k], n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hlt : ∀ i ∈ f.1, i < r.graph.count := fun i hi => hI.facesNodup.2.1 f hf i hi
  have hval := dartsOf_val_norm e f.1 hlt
  have hlenD : (dartsOf e f.1).length = f.1.length := by
    have := congrArg List.length hval; simpa using this
  obtain ⟨u, A, B, hu', -, tr, htr, G, hent, hDl⟩ := entry_delim hd hu hs hf hm hwhite k hk (by omega)
  have hw : (e (st.S.right ((dartsOf e f.1)[k]'(by omega)))).val = r.graph.R (f.1[k]'(by omega)) := by
    rw [hd.2.1.2.1]
    congr 1
    have h1 := List.getElem_of_eq hval (i := k) (by simp; omega)
    simpa using h1
  rw [hw] at hent
  have hGav : ∀ n ∈ readingLegs r.program nm G, n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I) := by
    intro n hn
    refine vertex_legs_not_JI hd hu hI hS htr ?_
    obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
    exact List.mem_flatMap.mpr ⟨it, Record.mem_ritems_of_delim hDl it hit, hnit⟩
  refine ⟨?_, fun hQ hP => ?_⟩
  · rw [hent, List.drop_left]
    exact hGav
  · have hkeep := sl_keep_R hI hFS hdc hFd hRR hf (List.getElem_mem _) hQ hP
    intro n hn
    rw [hent, readingLegs_append] at hn
    rcases List.mem_append.mp hn with hn | hn
    · obtain ⟨it, hit, hnit⟩ := List.mem_flatMap.mp hn
      unfold Record.stretchItems at hit
      cases hlk : r.stretches.lookup (r.graph.R (f.1[k]'(by omega))) with
      | none => rw [hlk] at hit; simp at hit
      | some ls =>
        rw [hlk] at hit
        obtain ⟨g, hg, hitg⟩ := List.mem_flatMap.mp hit
        exact kept_legs_not_JI hd hu hI hS (mem_of_lookup' hlk) hkeep hg
          (List.mem_flatMap.mpr ⟨it, hitg, hnit⟩)
    · exact hGav n hn

/-- **The entries of a matched face listed to end at a dart avoid the hanging trees of the bigon**: each run, and
each whole entry whose dart is neither the mate of the tip nor the corner of the leaf. -/
theorem sl_endAt_avoid (hd : DenotesE Kt K r nm e st) (hu : UInv Kt letters decs PM st) (hI : RunInv K r)
    (hs : StageInv K letters r) {d : ℕ} (hS : SLShape r d) (hFS : SLFaceShape r d)
    (hdc : d < r.graph.count) (hFd : r.graph.F d < r.graph.count)
    (hRR : ∀ x < r.graph.count, r.graph.R x < r.graph.count ∧ r.graph.R (r.graph.R x) = x)
    {f : List ℕ × List (List RItem) × ℕ} (hf : f ∈ r.faces) {fds : List D} {R : List ℕ → ℂ}
    {rd : List (ℕ ⊕ ℕ)} (hm : FaceMatch K r nm e st.frame.dc.entry st.ltr f fds R rd)
    (hwhite : ∀ w ∈ fds, st.C.faceColour w = false) (ws : WordProgram) (x : ℕ) {i : ℕ}
    (hi : i < (endAt ws f x).2.1.length) :
    (∀ n ∈ readingLegs r.program nm (((endAt ws f x).2.1[i]).drop
        (r.stretchItems (r.graph.R ((endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega)))).length),
      n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) ∧
    ((endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega) ≠ r.graph.R d →
      (endAt ws f x).1[i]'(by
          have h1 := hI.facesNodup.2.2 f hf
          simp only [endAt, List.length_rotate] at hi ⊢; omega) ≠ r.graph.L d →
      ∀ n ∈ readingLegs r.program nm (endAt ws f x).2.1[i],
        n ∉ stretchLegs r.program nm ((r.sbParts d).J ++ (r.sbParts d).I)) := by
  have hlen := hI.facesNodup.2.2 f hf
  have hi' : i < f.2.1.length := by simpa [endAt] using hi
  have hpos : 0 < f.2.1.length := by omega
  set s := f.1.idxOf x + 1 with hs'
  have hk : (i + s) % f.2.1.length < f.2.1.length := Nat.mod_lt _ hpos
  have e₁ : (endAt ws f x).2.1[i] = f.2.1[(i + s) % f.2.1.length] := by
    show (f.2.1.rotate s)[i]'(by simpa using hi') = _
    rw [List.getElem_rotate]
  have e₂ : (endAt ws f x).1[i]'(by simp only [endAt, List.length_rotate]; omega) =
      f.1[(i + s) % f.2.1.length]'(by omega) := by
    show (f.1.rotate s)[i]'(by simp; omega) = _
    rw [List.getElem_rotate]
    congr 1
    rw [hlen]
  obtain ⟨a₁, a₂⟩ := sl_entry_avoid hd hu hI hs hS hFS hdc hFd hRR hf hm hwhite hk
  rw [e₁, e₂]
  exact ⟨a₁, a₂⟩

end Avoid

end SymPlGH.Paper.Section14Record
