module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitCupStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVisitBlocks
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsRotFacts

/-!
# The visit followed on a record with the final program (Lemma 14.40)

The visit of the unshaded bigon (Theorem 14.10, `The diagram`) is followed on records `s` with the program and the
expressions of the record `R` after the visit, the trees of the record `r` before it with one crossing
of a tree of its own for every placed cup `j` of a set `D` (under the key of the block from `j+1`, `tokKey`), and given
readings `rd` and contents `ct` of the faces (`VisitTrack`). Along a row of operations keeping the runs of the diagram:

* a cup of the visit placed at a face whose reading is cut at the cup (`VisitTrack.cup`) moves the far side of its
  block, read anywhere, to the cup and adds the near side of the new crossing after it, the far side of the new
  crossing taking the place of the moved side;
* a rotation of a content past items read first (`VisitTrack.rot`) moves the items to the end of the reading.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

variable (Cat K) in
/-- **A record following the visit** (see the head of the file): the runs of the diagram, the facts of the row, the
keys of the trees naming their nodes, the program and expressions of `R`, the stretches of `r`, the readings
`rd` and contents `ct`, the crossings, readout leaves and passages of `r` with one crossing for every placed cup, the
items of the readings below the base or sides of the blocks, and every other item read as in `r`. -/
structure VisitTrack (r R : Record) (V : WBVisitKeys) (s : Record) (D : Finset ℕ) (rd : ℕ → List RItem)
    (ct : ℕ → ℕ) : Prop where
  runs : PlusRunInvW Cat K s
  facts : Record.WrapFacts Cat K s
  key : s.KeyNode
  prog : s.program = R.program
  exprs : s.exprs = R.exprs
  stretches : s.stretches = r.stretches
  len : s.faces.length = r.faces.length
  read : ∀ g < r.faces.length, Record.faceReading (s.faces.getD g ([], [], 0)) = rd g
  content : ∀ g, Record.faceContent s g = ct g
  seams : ∀ j ∈ D, j + 1 < V.nVisits r
  cross : ∀ x, x ∈ Record.crossingItems s ↔
    x ∈ Record.crossingItems r ∨ ∃ j ∈ D, x = (V.tokKey r (j + 1), V.PQ)
  reads : Record.readoutItems s = Record.readoutItems r
  lookup : ∀ κ, (Record.crossingInvs s).lookup κ =
    if ∃ j ∈ D, κ = V.tokKey r (j + 1) then some false else (Record.crossingInvs r).lookup κ
  invs : ∀ κ, κ ∈ (Record.crossingInvs s).map Prod.fst ↔
    κ ∈ (Record.crossingInvs r).map Prod.fst ∨ ∃ j ∈ D, κ = V.tokKey r (j + 1)
  items : ∀ it ∈ s.allItems, it.key < V.b ∨ ∃ a < V.nVisits r, (a = 0 ∨ a - 1 ∈ D) ∧ it.key = V.tokKey r a
  itemOf : ∀ it : RItem, (∀ j ∈ D, it.key ≠ V.tokKey r (j + 1)) →
    s.itemOf it = r.itemOf it ∧ (it.node < r.program.length → s.itemWord it = r.itemWord it)

namespace VisitTrack

variable {r R : Record} {V : WBVisitKeys} {s : Record} {D : Finset ℕ} {rd : ℕ → List RItem} {ct : ℕ → ℕ}

/-- The crossing of the block starting at `a` is a crossing by `PQ` with the passage. -/
theorem block_cross (T : VisitTrack Cat K r R V s D rd ct) (B : VisitBaseFacts r V) {a : ℕ}
    (ha : a = 0 ∨ a - 1 ∈ D) :
    (V.tokKey r a, V.PQ) ∈ Record.crossingItems s ∧ (Record.crossingInvs s).lookup (V.tokKey r a) = some false := by
  have zero : (V.tokKey r 0, V.PQ) ∈ Record.crossingItems s ∧
      (Record.crossingInvs s).lookup (V.tokKey r 0) = some false := by
    have hk : V.tokKey r 0 = V.kQ := by unfold WBVisitKeys.tokKey; simp
    rw [hk, T.lookup]
    refine ⟨(T.cross _).mpr (.inl B.kQcross), ?_⟩
    split_ifs with h
    · rfl
    · exact B.kQinv
  rcases ha with rfl | ha
  · exact zero
  · by_cases ha0 : a = 0
    · subst ha0; exact zero
    have e : a - 1 + 1 = a := by omega
    refine ⟨(T.cross _).mpr (.inr ⟨a - 1, ha, by rw [e]⟩), ?_⟩
    rw [T.lookup, if_pos ⟨a - 1, ha, by rw [e]⟩]

/-- The key of the block from `i+1`, for a cup `i` not placed, is fresh. -/
theorem fresh (T : VisitTrack Cat K r R V s D rd ct) (B : VisitBaseFacts r V) (hV : V.VisitsOk r) {i : ℕ}
    (hi : i ∉ D) (hin : i + 1 < V.nVisits r) :
    (∀ p, (V.tokKey r (i + 1), p) ∉ Record.crossingItems s) ∧
    (∀ p d, (V.tokKey r (i + 1), p, d) ∉ Record.readoutItems s) ∧
    (∀ it ∈ s.allItems, it.key ≠ V.tokKey r (i + 1)) ∧
    V.tokKey r (i + 1) ∉ (Record.crossingInvs s).map Prod.fst := by
  have hge : V.b ≤ V.tokKey r (i + 1) := WBVisitKeys.tokKey_ge (by omega)
  have hne : ∀ j ∈ D, V.tokKey r (i + 1) ≠ V.tokKey r (j + 1) := fun j hj e => by
    have := hV.tokKey_inj hin (T.seams j hj) e
    exact hi (by rw [show i = j by omega]; exact hj)
  refine ⟨fun p h => ?_, fun p d h => ?_, fun it hit e => ?_, fun h => ?_⟩
  · rcases (T.cross _).mp h with h | ⟨j, hj, e⟩
    · have := B.crossKey _ _ h; omega
    · exact hne j hj (Prod.mk.inj e).1
  · rw [T.reads] at h
    have := B.readKey _ _ _ h; omega
  · rcases T.items it hit with h | ⟨a, ha, hD, e'⟩
    · omega
    · rw [e'] at e
      have := hV.tokKey_inj ha hin e
      subst this
      rcases hD with h0 | hD
      · omega
      · exact hi (by simpa using hD)
  · rcases (T.invs _).mp h with h | ⟨j, hj, e⟩
    · have := B.invKey _ h; omega
    · exact hne j hj e

open Classical in
/-- **A cup of the visit, followed** (see the head of the file). -/
theorem cup (T : VisitTrack Cat K r R V s D rd ct) (B : VisitBaseFacts r V) (hV : V.VisitsOk r)
    (hK : K.DetachedLocal) (hF : Cat.FlatCat) (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    (hRp : ∃ more, R.program = r.program ++ more)
    {pr : Record} {fa pos i : ℕ} {Pre Rest : List RItem}
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fa) (hfaP : fa < pr.faces.length)
    (hR : (pr.cupFace V.PQ fa pos).Extends R) (hc : ct fa = pr.contentOf fa) (hfa : fa < r.faces.length)
    (hrA : rd fa = Pre ++ Rest) (hpos : pos = (Pre.flatMap s.itemWord).length)
    (hi : i ∉ D) (hin : i + 1 < V.nVisits r)
    (hloc : ∃ g < r.faces.length, ∃ Pw Qw,
      rd g = Pw ++ [⟨V.tokKey r (blockStart D i), some true, V.PQ⟩] ++ Qw) :
    ∃ s', VisitTrack Cat K r R V s' (insert i D)
      (fun g => if g = fa then
        Pre.map (V.repTok r (blockStart D i) i) ++
          [⟨V.tokKey r (blockStart D i), some true, V.PQ⟩, ⟨V.tokKey r (i + 1), some false, V.PQ⟩] ++
          Rest.map (V.repTok r (blockStart D i) i)
        else (rd g).map (V.repTok r (blockStart D i) i))
      (fun g => if g = fa then (pr.cupFace V.PQ fa pos).contentOf fa else ct g) := by
  set a := blockStart D i with ha
  have haD : a = 0 ∨ a - 1 ∈ D := by
    rcases blockStart_cases D i with h | ⟨j, hj, -, e⟩
    · exact .inl h
    · right; rw [ha, e]; simpa using hj
  have han : a < V.nVisits r := lt_of_le_of_lt (blockStart_le D i) (by omega)
  obtain ⟨hcr, hinv⟩ := T.block_cross B haD
  obtain ⟨hcrK, hrdK, hitK, hinvK⟩ := T.fresh B hV hi hin
  obtain ⟨g, hg, Pw, Qw, hrg⟩ := hloc
  have hQ : V.PQ < s.program.length := by
    obtain ⟨more, hm⟩ := hRp
    rw [T.prog, hm, List.length_append]; have := B.PQlt; omega
  have hlen := T.len
  obtain ⟨s', hl, hF', hk', hp', he', -, hst', -, hlen', hra, hca, hoth, hcross, hreads, hlk, hlkK, hinvs, hall,
    hio⟩ := Record.visitCup_rep (s := s) (R := R) (pr := pr) (fa := fa) (κ := V.tokKey r a)
      (K₀ := V.tokKey r (i + 1)) (Q := V.PQ) (pos := pos) (Pre := Pre) (Rest := Rest)
      T.facts hK hF (T.prog ▸ hWL) (T.prog ▸ hOW) T.key T.prog T.exprs hpn hFd hfaP hR (by rw [T.content, hc])
      (by rw [hlen]; exact hfa) (by rw [T.read fa hfa, hrA]) hpos
      ⟨g, Pw, Qw, by rw [hlen]; exact hg, by rw [T.read g hg, hrg]⟩ hinv hcr hQ hcrK hrdK hitK hinvK
  have hrep : (fun x : RItem => if x = ⟨V.tokKey r a, some true, V.PQ⟩ then ⟨V.tokKey r (i + 1), some true, V.PQ⟩
      else x) = V.repTok r a i := rfl
  refine ⟨s', ⟨hl.plusRunInvW T.runs, hF', hk', hp'.trans T.prog, he'.trans T.exprs, hst'.trans T.stretches,
    hlen'.trans hlen, fun g' hg' => ?_, fun g' => ?_, fun j hj => ?_, fun x => ?_, hreads.trans T.reads,
    fun κ => ?_, fun κ => ?_, fun it hit => ?_, fun it hit => ?_⟩⟩
  · by_cases hgf : g' = fa
    · subst hgf; rw [if_pos rfl, hra, hrep]
    · rw [if_neg hgf, (hoth g' hgf).1, T.read g' hg', hrep]
  · by_cases hgf : g' = fa
    · subst hgf; rw [if_pos rfl, hca]
    · rw [if_neg hgf, (hoth g' hgf).2, T.content]
  · rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hin
    · exact T.seams j hj
  · rw [hcross, T.cross]
    constructor
    · rintro (h | h | ⟨j, hj, e⟩)
      · exact .inr ⟨i, Finset.mem_insert_self _ _, h⟩
      · exact .inl h
      · exact .inr ⟨j, Finset.mem_insert_of_mem hj, e⟩
    · rintro (h | ⟨j, hj, e⟩)
      · exact .inr (.inl h)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact .inl e
        · exact .inr (.inr ⟨j, hj, e⟩)
  · by_cases hκ : κ = V.tokKey r (i + 1)
    · subst hκ
      rw [hlkK, if_pos ⟨i, Finset.mem_insert_self _ _, rfl⟩]
    · rw [hlk κ hκ, T.lookup]
      have hiff : (∃ j ∈ insert i D, κ = V.tokKey r (j + 1)) ↔ ∃ j ∈ D, κ = V.tokKey r (j + 1) := by
        constructor
        · rintro ⟨j, hj, e⟩
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact absurd e hκ
          · exact ⟨j, hj, e⟩
        · rintro ⟨j, hj, e⟩; exact ⟨j, Finset.mem_insert_of_mem hj, e⟩
      by_cases h : ∃ j ∈ D, κ = V.tokKey r (j + 1)
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mp h'))]
  · rw [hinvs, T.invs]
    constructor
    · rintro (rfl | h | ⟨j, hj, e⟩)
      · exact .inr ⟨i, Finset.mem_insert_self _ _, rfl⟩
      · exact .inl h
      · exact .inr ⟨j, Finset.mem_insert_of_mem hj, e⟩
    · rintro (h | ⟨j, hj, e⟩)
      · exact .inr (.inl h)
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact .inl e
        · exact .inr (.inr ⟨j, hj, e⟩)
  · rcases List.mem_append.mp (hall.subset hit) with h | h
    · rcases T.items it h with h' | ⟨a', ha', hD, e⟩
      · exact .inl h'
      · exact .inr ⟨a', ha', hD.imp id (Finset.mem_insert_of_mem), e⟩
    · right
      refine ⟨i + 1, hin, .inr (by simp), ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
  · have hk : it.key ≠ V.tokKey r (i + 1) := hit i (Finset.mem_insert_self _ _)
    obtain ⟨e₁, e₂⟩ := hio it hk
    obtain ⟨f₁, f₂⟩ := T.itemOf it fun j hj => hit j (Finset.mem_insert_of_mem hj)
    exact ⟨e₁.trans f₁, fun h => e₂.trans (f₂ h)⟩

/-- **A rotation of a content past the items read first, followed** (see the head of the file). -/
theorem rot {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
    (ops : KitFormOps K Kt letters bank Gen) (T : VisitTrack Cat K r R V s D rd ct)
    (hWL : Cat.WordsListed R.program) (hOW : Cat.OldWords R.program)
    {pr : Record} {fi : ℕ} {A Bs : List RItem}
    (hpn : ∀ h ∈ pr.forms, h.node < pr.exprs.length) (hFd : pr.Found fi) (hfiP : fi < pr.faces.length)
    (hR : (Record.rotItems ops fi (A.map s.itemOf) pr).Extends R) (hc : ct fi = pr.contentOf fi)
    (hfi : fi < r.faces.length) (hrA : rd fi = A ++ Bs) (hnodes : ∀ a ∈ A, a.node < pr.program.length) :
    ∃ s', VisitTrack Cat K r R V s' D (fun g => if g = fi then Bs ++ A else rd g)
      (fun g => if g = fi then (Record.rotItems ops fi (A.map s.itemOf) pr).contentOf fi else ct g) := by
  have hfis : fi < s.faces.length := by rw [T.len]; exact hfi
  obtain ⟨t, ht, hw⟩ := T.facts.words fi hfis
  have htr : Record.FaceTrack K s fi (A ++ Bs) t :=
    ⟨hfis, by rw [T.read fi hfi, hrA], ht, by rw [hw, T.read fi hfi, hrA],
      by rw [← hrA, ← T.read fi hfi]; exact faceReading_nodup_of_keyed T.facts.keyed hfis⟩
  obtain ⟨rs, ta', hch, hfc, htr', hcon, hp, he, hvt, hst, hlen, hoth⟩ :=
    Record.rotItems_links (Cat := Cat) (K := K) ops (R := R) (fi := fi) (fiP := fi) hWL hOW A hpn hFd hfiP hR
      T.prog T.exprs T.facts.typed T.facts.covered (by rw [T.content, hc]) hnodes htr T.facts.cover
  set s' := rs.getLastD s with hs'
  have htrees : s'.trees = s.trees := by unfold Record.trees; rw [hvt, hst]
  have hrt : s'.rtrees = s.rtrees := by unfold Record.rtrees; rw [hvt, hst]
  have hcross : Record.crossingItems s' = Record.crossingItems s := by unfold Record.crossingItems; rw [htrees]
  have hreads : Record.readoutItems s' = Record.readoutItems s := by unfold Record.readoutItems; rw [htrees]
  have hinvs : Record.crossingInvs s' = Record.crossingInvs s := by unfold Record.crossingInvs; rw [htrees]
  have hperm : ∀ f, (Record.faceReading (s'.faces.getD f ([], [], 0))).Perm
      (Record.faceReading (s.faces.getD f ([], [], 0))) := by
    intro f
    by_cases hf : f = fi
    · subst hf; rw [htr'.reading, htr.reading]; exact List.perm_append_comm
    · rw [hoth f hf]
  have hF' : Record.WrapFacts Cat K s' := by
    refine Record.wrapFacts_of_faces T.facts hp he hvt hst hlen hperm (fun f hf => ?_) hfc
    by_cases hff : f = fi
    · subst hff; exact ⟨ta', htr'.legs, by rw [htr'.reading]; exact htr'.words⟩
    · obtain ⟨t₀, ht₀, hw₀⟩ := T.facts.words f (by rw [← hlen]; exact hf)
      have hcf : Record.faceContent s' f = Record.faceContent s f := by
        unfold Record.faceContent; rw [hoth f hff]
      refine ⟨t₀, by rw [hcf, exprLegs_congr hp he]; exact ht₀, ?_⟩
      have hiw : s'.itemWord = s.itemWord := by funext it; unfold Record.itemWord; rw [hrt, hp]
      rw [hp, hw₀, hoth f hff, hiw]
  have hall : s'.allItems.Perm s.allItems := by
    have e : ∀ t : Record, t.allItems.Perm (t.faces.flatMap fun f => Record.faceReading f) := fun t =>
      flatMap_perm_pointwise _ _ (fun f => (faceReading_perm f).symm) t.faces
    refine (e s').trans (List.Perm.trans ?_ (e s).symm)
    exact flatMap_perm_of_getD _ ([], [], 0) _ _ hlen fun i _ => hperm i
  have hio : ∀ it : RItem, s'.itemOf it = s.itemOf it ∧ s'.itemWord it = s.itemWord it := fun it =>
    ⟨by unfold Record.itemOf; rw [hrt], by unfold Record.itemWord; rw [hrt, hp]⟩
  refine ⟨s', ⟨plusRunInvW_of_links T.runs hch, hF', ?_, hp.trans T.prog, he.trans T.exprs, hst.trans T.stretches,
    hlen.trans T.len, fun g hg => ?_, fun g => ?_, T.seams, fun x => by rw [hcross]; exact T.cross x,
    hreads.trans T.reads, fun κ => by rw [hinvs]; exact T.lookup κ, fun κ => by rw [hinvs]; exact T.invs κ,
    fun it hit => T.items it (hall.subset hit), fun it hit => ?_⟩⟩
  · intro κ p p' h₁ h₂
    rw [hcross, hreads] at h₁ h₂
    exact T.key h₁ h₂
  · by_cases hgf : g = fi
    · subst hgf; rw [if_pos rfl, htr'.reading]
    · rw [if_neg hgf, hoth g hgf, T.read g hg]
  · by_cases hgf : g = fi
    · subst hgf; rw [if_pos rfl, hcon]
    · rw [if_neg hgf]; unfold Record.faceContent; rw [hoth g hgf]; exact T.content g
  · obtain ⟨e₁, e₂⟩ := hio it
    obtain ⟨f₁, f₂⟩ := T.itemOf it hit
    exact ⟨e₁.trans f₁, fun h => e₂.trans (f₂ h)⟩

end VisitTrack

end SymPlGH.Paper.Section14Record
