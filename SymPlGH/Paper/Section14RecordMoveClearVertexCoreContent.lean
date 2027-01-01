module

public import SymPlGH.Paper.Section14RecordMoveClearVertexCoreLocate

/-!
# The content of a face after the clearing (proof of Theorem 14.10, `Clearing`)

The content of a face of the cleared record, read on the new reading, is the map of the cleared state: the old map
read on the renamed legs, times the joins of the cups whose legs the face reads (`VertexClearedAt.face_content_new`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open SymPlGH.Decision.Even.Open hiding stackOn StripStack
open SymPlGH.Paper.Section14OpenUnmarked

variable {Dt : Type} [Fintype Dt] [DecidableEq Dt]

/-- The slots of a face, read through the enumeration of the darts. -/
theorem faceSlots_eq {m : ℕ} (e : Dt ≃ Fin m) (f : List ℕ × List (List RItem) × ℕ) (hlt : ∀ i ∈ f.1, i < m) :
    faceSlots f = ((((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))).zip f.2.1).map
      fun p => (((e p.1.1).val, (e p.1.2).val), p.2)) := by
  set D := dartsOf e f.1 with hD
  have hDm := dartsOf_map_val e f.1 hlt
  have hlen : D.length = f.1.length := by rw [← hDm, List.length_map]
  have hzip : (D.zip (D.rotate (D.length - 1))).map
      (Prod.map (fun w : Dt => (e w).val) (fun w : Dt => (e w).val)) = f.1.zip (f.1.rotate (f.1.length - 1)) := by
    rw [← List.zip_map, List.map_rotate, hDm, hlen]
  unfold faceSlots
  rw [← hzip, List.zip_map_left]
  rfl

theorem forall₂_mem_zip {α β : Type} {R : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B →
    ∀ p ∈ A.zip B, R p.1 p.2
  | [], [], .nil, _, hp => by simp at hp
  | _ :: _, _ :: _, .cons h₁ h₂, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h₁
    · exact forall₂_mem_zip h₂ p hp

theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} : ∀ {A : List α} {B : List β}, List.Forall₂ R A B →
    ∀ b ∈ B, ∃ a, R a b
  | [], [], .nil, _, hb => by simp at hb
  | a :: _, _ :: _, .cons h₁ h₂, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, h₁⟩
    · exact forall₂_mem_right h₂ b hb

theorem flatMap_eq_of_forall₂_core {α β γ : Type} {f : α → List γ} {g : β → List γ} : ∀ {A : List α} {B : List β},
    List.Forall₂ (fun a b => f a = g b) A B → A.flatMap f = B.flatMap g
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h₁ h₂ => by simp [List.flatMap_cons, h₁, flatMap_eq_of_forall₂_core h₂]

theorem prod_match_filterMap {α : Type} (s : α → Option ℕ) (F : ℕ → ℂ) : ∀ l : List α,
    (l.map fun a => match s a with | some j => F j | none => 1).prod = ((l.filterMap s).map F).prod
  | [] => rfl
  | a :: l => by
    have ih := prod_match_filterMap s F l
    cases h : s a <;> simp [List.filterMap_cons, h, ih]

/-- The pieces of a contour cut at its leaves carry legs only. -/
theorem splitInr_legs : ∀ (L : List Decision.Even.Open.Item), ∀ P ∈ splitInr L, ∀ y ∈ P, IsLeg y
  | [], P, hP, y, hy => by simp [splitInr] at hP; subst hP; simp at hy
  | Sum.inr _ :: rest, P, hP, y, hy => by
    simp only [splitInr, List.mem_cons] at hP
    rcases hP with rfl | hP
    · simp at hy
    · exact splitInr_legs rest P hP y hy
  | Sum.inl n :: rest, P, hP, y, hy => by
    simp only [splitInr] at hP
    have ih := splitInr_legs rest
    revert hP
    cases hs : splitInr rest with
    | nil => intro hP; simp at hP; subst hP; simp at hy; exact ⟨n, hy⟩
    | cons s ss =>
      intro hP
      rcases List.mem_cons.mp hP with rfl | hP
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨n, rfl⟩
        · exact ih s (by rw [hs]; exact List.mem_cons_self) y hy
      · exact ih P (by rw [hs]; exact List.mem_cons_of_mem _ hP) y hy

section Content

variable {Kt : OpenKit} {K : RecordKit} {r : Record} {nm g : Naming}
    {e : Dt ≃ Fin r.graph.count} {S S₃ : OState Dt} {x : Dt} {u : VRec Dt} {dsx : List Dt} {chR : List RTree}
    {gpR : List (Option ℕ)} {ws : WordProgram} {chS : List CTree} {cu : List (Word × List ℕ × List ℕ)}
    {ms : List (List Decision.Even.Open.Item)} {σ : ℕ → ℕ}

/-- The sectors of the record's clearing spell the contour of the chains of the state cut at its leaves. -/
theorem VertexClearedAt.secs_items (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) :
    (splitCorners (chainToks chR gpR)).map (fun s => s.flatMap (tokLegs ws g)) =
      splitInr (chS.flatMap CTree.items) := by
  rw [splitCorners_legs, chainToks_legs, flatMap_eq_of_forall₂_core h.toks_items]


mutual
theorem RTree.toks_notCorner : ∀ t : RTree, t.cornerNames = [] → ∀ x ∈ t.toks, x.notCorner = true
  | .equality cs, h => RForest.toks_notCorner cs h
  | .crossing _ _ _ c, h => by
    intro x hx
    simp only [RTree.toks, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | hx | rfl
    · rfl
    · exact RTree.toks_notCorner c h x hx
    · rfl
  | .readout _ _ _ _, _ => by intro x hx; simp [RTree.toks] at hx; subst hx; rfl
  | .corner _, h => by simp [RTree.cornerNames] at h
theorem RForest.toks_notCorner : ∀ cs : RForest, cs.cornerNames = [] → ∀ x ∈ cs.toks, x.notCorner = true
  | .nil, _ => by intro x hx; simp [RForest.toks] at hx
  | .cons t rest, h => by
    simp only [RForest.cornerNames, List.append_eq_nil_iff] at h
    intro x hx
    simp only [RForest.toks, List.mem_append] at hx
    rcases hx with hx | hx
    · exact RTree.toks_notCorner t h.1 x hx
    · exact RForest.toks_notCorner rest h.2 x hx
end

/-- The contour of the grafts carries legs only. -/
theorem VertexClearedAt.graft_legs (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ) :
    ∀ y ∈ (chS.take (graftCount chR)).flatMap CTree.items, IsLeg y := by
  intro y hy
  have hF := List.forall₂_take (graftCount chR) h.toks_items
  rw [← flatMap_eq_of_forall₂_core hF] at hy
  obtain ⟨rc, hrc, hy⟩ := List.mem_flatMap.mp hy
  have hrc' : rc ∈ chR.takeWhile (fun t => t.cornerNames.isEmpty) := by
    rw [takeWhile_eq_take_cv]; exact hrc
  have hc : rc.cornerNames = [] := List.isEmpty_iff.mp (List.mem_takeWhile_imp (p := fun t : RTree => t.cornerNames.isEmpty) hrc')
  exact tokLegs_legs ws g rc.toks (RTree.toks_notCorner rc hc) y hy

theorem flatMap_readingLegs {α : Type} (ws : WordProgram) (nm : Naming) (F : α → List RItem) : ∀ l : List α,
    l.flatMap (fun q => readingLegs ws nm (F q)) = readingLegs ws nm (l.map F).flatten
  | [] => rfl
  | q :: l => by
    rw [List.flatMap_cons, flatMap_readingLegs ws nm F l, List.map_cons, List.flatten_cons, readingLegs_append]

theorem prod_flatMap_map {α β : Type} (G : α → List β) (F : β → ℂ) : ∀ l : List α,
    ((l.flatMap G).map F).prod = (l.map fun a => ((G a).map F).prod).prod
  | [] => rfl
  | a :: l => by
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      prod_flatMap_map G F l]

theorem cupsIn_rotate (cu : List (Word × List ℕ × List ℕ)) (N : List ℕ) (k : ℕ) :
    cupsIn cu (N.rotate k) = cupsIn cu N := by
  unfold cupsIn
  congr 1
  funext y
  simp only [List.mem_rotate]

/-- **The content of a face after the clearing agrees with the cleared state**: when the face of the record matched a
face of the state with the map `M` and its reading rotated by `t`, the new content read on the new reading is the
map `M₃` of the cleared state that reads the old map on the renamed legs with the joins of the cups it reads. -/
theorem VertexClearedAt.face_content_new {letters : List ℕ} {decs : Bool → List ℕ}
    {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ}
    (h : VertexClearedAt Kt K r nm g e S S₃ x u dsx chR gpR ws chS cu ms σ)
    (hu : UInv Kt letters decs PM S) (hu₃ : UInv Kt letters decs PM S₃) (hB : Backward r.program)
    (hbelow : ∀ t ∈ r.trees, t.NodesBelow r.program.length) (hfit : ∀ t ∈ r.trees, t.ReadoutsFit r.program)
    (hL : ∀ d, (e (S.S.left d)).val = r.graph.left.getD (e d) 0)
    (hR : ∀ d, (e (S.S.right d)).val = r.graph.right.getD (e d) 0)
    (f : List ℕ × List (List RItem) × ℕ) (hlt : ∀ i ∈ f.1, i < r.graph.count) (hlen : f.2.1.length = f.1.length)
    (hDnd : (dartsOf e f.1).Nodup)
    (hent : List.Forall₂ (fun (ww : Dt × Dt) (its : List RItem) =>
      S.deco.entry ww.1 ww.2 = (readingLegs r.program nm its).map Sum.inl)
      ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))) f.2.1)
    (hsl : ∀ ww ∈ (dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1)),
      S.black (S.S.right ww.2) = false ∧ S.S.left (S.S.right ww.2) = ww.1 ∧ S.C.faceColour ww.1 = false)
    (hrec : ∀ p ∈ ((dartsOf e f.1).zip ((dartsOf e f.1).rotate ((dartsOf e f.1).length - 1))).zip f.2.1,
      r.stretchItems (r.graph.R (e p.1.1).val) <+: p.2 ∧
      readingLegs r.program nm (r.stretchItems (r.graph.R (e p.1.1).val)) = S.deco.fringeLegs (S.S.right p.1.1) ∧
      ∀ it ∈ p.2, it.node < r.program.length ∧ it.key < r.freshKey)
    {M M₃ : List ℕ → ℂ} {t t₃ : ℕ}
    (hM : ∀ l, Valid K.A.dim ((readingLegs r.program nm (Record.faceReading f)).map S.ltr) l →
      M (l.rotate t) = contentMap K r f.2.2 l)
    (hstate : ∀ ℓ : ℕ → ℕ, (∀ n ∈ readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val
        (splitCorners (chainToks chR gpR)) f, f.2.2)), ℓ n < K.A.dim (S.ltr n).1) →
      M₃ (((readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val (splitCorners (chainToks chR gpR)) f,
        f.2.2))).rotate t₃).map ℓ) =
      M (((readingLegs r.program nm (Record.faceReading f)).rotate t).map (ℓ ∘ σ)) *
        ((cupsIn cu ((readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val
          (splitCorners (chainToks chR gpR)) f, f.2.2))).rotate t₃)).map fun y => joinVal y.2.1 y.2.2 ℓ).prod)
    (hnd : (readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val (splitCorners (chainToks chR gpR)) f,
      f.2.2))).Nodup) :
    ∀ l, Valid K.A.dim ((readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val
      (splitCorners (chainToks chR gpR)) f, f.2.2))).map S.ltr) l →
      M₃ (l.rotate t₃) = (insCups ws (clearFaceCups r ws (e x).val (splitCorners (chainToks chR gpR)) f)
        (nodeValue K r f.2.2)).f l [] := by
  obtain ⟨Ls, hLs, hold, hcs⟩ := h.sectors hu
  have hsecs := h.secs_items
  have hgraft := h.graft_legs
  have hslots := faceSlots_eq e f hlt
  set secs := splitCorners (chainToks chR gpR) with hsecsdef
  set D := dartsOf e f.1 with hD
  set Z := D.zip (D.rotate (D.length - 1)) with hZ
  set N := readingLegs ws g (Record.faceReading (f.1, clearEntries r (e x).val secs f, f.2.2)) with hNdef
  set Lold := readingLegs r.program nm (Record.faceReading f) with hLold
  have hn : secs.length = (evens dsx).length := by
    rw [hLs.length_eq, ← List.length_map (f := fun p : List (List Decision.Even.Open.Item) ×
      List (Option ℕ × List ℕ × List ℕ) => p.1.flatten), hold, List.length_map]
  have hLsl : Ls.length = (evens dsx).length := by rw [← hLs.length_eq, hn]
  have hRd : ∀ d, r.graph.R (e d).val = (e (S.S.right d)).val := fun d => (hR d).symm
  have hq : ∀ q ∈ faceSlots f, ∃ p ∈ Z.zip f.2.1, q = (((e p.1.1).val, (e p.1.2).val), p.2) := by
    intro q hqm
    rw [hslots] at hqm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hqm
    exact ⟨p, hp, rfl⟩
  have hex : ∀ q ∈ faceSlots f, ∃ C : List ((ℕ × ℕ) × List ℕ),
      C.map Prod.fst = clearEntryCups r ws (e x).val secs q.1.1 q.1.2 q.2 ∧
      C.map Prod.snd = (match r.graph.sectorOf (e x).val secs.length (r.graph.R q.1.2) with
        | some j => blocksOf (Ls.getD j ([], [])).2
        | none => []) ∧
      (∀ ℓ : ℕ → ℕ, (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod =
        (match r.graph.sectorOf (e x).val secs.length (r.graph.R q.1.2) with
        | some j => ((Ls.getD j ([], [])).2.map fun t => joinVal t.2.1 t.2.2 ℓ).prod
        | none => 1)) ∧
      Inserts ws ((readingLegs r.program nm q.2).map σ) C
        (readingLegs ws g (clearEntry r (e x).val secs q.1.1 q.1.2 q.2)) := by
    intro q hqm
    obtain ⟨p, hp, rfl⟩ := hq q hqm
    have hpZ : p.1 ∈ Z := (List.of_mem_zip hp).1
    obtain ⟨hw', hfw, hwc⟩ := hsl p.1 hpZ
    obtain ⟨hst, hstr, hit⟩ := hrec p hp
    exact h.slot_inserts hu hB hbelow hfit hL hR hLs hold p.1.1 p.1.2 hw' (right_mem_blacks hu hwc) p.2
      (forall₂_mem_zip hent p hp) hst hstr hit
  choose! cf hcf using hex
  obtain ⟨C, hC₁, hC₂, hC₄, hC₃⟩ := inserts_run r ws g (e x).val secs
    (fun q => (readingLegs r.program nm q.2).map σ) cf (faceSlots f).reverse
    (fun q hqm => ⟨(hcf q (List.mem_reverse.mp hqm)).1, (hcf q (List.mem_reverse.mp hqm)).2.2.2⟩)
  have hZl : Z.length = f.2.1.length := by
    have hDm := dartsOf_map_val e f.1 hlt
    have : D.length = f.1.length := by rw [← hDm, List.length_map]
    simp [hZ, this, hlen]
  have hsnd : (faceSlots f).map Prod.snd = f.2.1 := by
    rw [hslots, List.map_map]
    have : (Prod.snd ∘ fun p : (Dt × Dt) × List RItem => (((e p.1.1).val, (e p.1.2).val), p.2)) = Prod.snd := rfl
    rw [this, List.map_snd_zip (by omega)]
  have hL0 : (faceSlots f).reverse.flatMap (fun q => (readingLegs r.program nm q.2).map σ) = Lold.map σ := by
    rw [← List.map_flatMap, flatMap_readingLegs r.program nm Prod.snd, List.map_reverse, hsnd]
    rfl
  have hN : (faceSlots f).reverse.flatMap
      (fun q => readingLegs ws g (clearEntry r (e x).val secs q.1.1 q.1.2 q.2)) = N := by
    rw [flatMap_readingLegs ws g (fun q : (ℕ × ℕ) × List RItem => clearEntry r (e x).val secs q.1.1 q.1.2 q.2),
      List.map_reverse]
    rfl
  rw [hL0, hN] at hC₃
  set s : ((ℕ × ℕ) × List RItem) → Option ℕ := fun q => r.graph.sectorOf (e x).val secs.length (r.graph.R q.1.2)
    with hs
  set J := (faceSlots f).reverse.filterMap s with hJ
  set F : ℕ → ℂ → ℂ := fun _ c => c with hF
  have hJlt : ∀ j ∈ J, j < Ls.length := by
    intro j hj
    obtain ⟨q, hqm, hsq⟩ := List.mem_filterMap.mp hj
    obtain ⟨p, -, rfl⟩ := hq q (List.mem_reverse.mp hqm)
    simp only [hs, hRd, hn] at hsq
    have := (sectorOf_evens hL h.cycle _ j).mp hsq
    rw [hLsl]
    exact (List.getElem?_eq_some_iff.mp this).1
  have hJnd : J.Nodup := by
    have e₁ : J = ((Z.zip f.2.1).reverse.map fun p => p.1.2).filterMap
        (fun w' => r.graph.sectorOf (e x).val secs.length (e (S.S.right w')).val) := by
      rw [hJ, hslots, ← List.map_reverse, List.filterMap_map, List.filterMap_map]
      congr 1
      funext p
      simp [hs, hRd]
    rw [e₁]
    refine List.Nodup.filterMap ?_ ?_
    · intro a a' j ha ha'
      rw [Option.mem_def, hn] at ha ha'
      have e₂ := (sectorOf_evens hL h.cycle _ j).mp ha
      have e₃ := (sectorOf_evens hL h.cycle _ j).mp ha'
      rw [e₂] at e₃
      exact S.S.right.injective (Option.some.inj e₃)
    · rw [List.map_reverse, List.nodup_reverse]
      have : (Z.zip f.2.1).map (fun p => p.1.2) = Z.map Prod.snd := by
        have e₄ : (fun p : (Dt × Dt) × List RItem => p.1.2) = Prod.snd ∘ Prod.fst := rfl
        rw [e₄, ← List.map_map, List.map_fst_zip (by omega)]
      rw [this, hZ, List.map_snd_zip (by simp)]
      exact List.nodup_rotate.mpr hDnd
  have hnil : ∀ p ∈ Ls, ∀ t ∈ p.2, t.2.1 = [] → t.2.2 = [] := by
    intro p hp t ht hy
    obtain ⟨sec, hsec⟩ := forall₂_mem_right hLs p hp
    have := (hsec.lengths t ht).2
    rw [hy] at this
    exact List.length_eq_zero_iff.mp this
  have hread : ∀ j (hj : j < Ls.length), ∀ t ∈ Ls[j].2, t.2.1 ≠ [] → (cupRead N t.2.1 = true ↔ j ∈ J) := by
    intro j hj t ht hy
    have hjs : j < secs.length := by rw [hLs.length_eq]; exact hj
    have hdec : Dec ws g [] secs[j] Ls[j].1 Ls[j].2 := (List.forall₂_iff_get.mp hLs).2 j hjs hj
    obtain ⟨a, rest, hyf⟩ := List.exists_cons_of_ne_nil hy
    have hcr : cupRead N t.2.1 = decide (a ∈ N) := by simp [cupRead, hyf]
    rw [hcr, decide_eq_true_iff]
    constructor
    · intro haN
      rw [← hN] at haN
      obtain ⟨q, hqm, haq⟩ := List.mem_flatMap.mp haN
      obtain ⟨p, hp, rfl⟩ := hq q (List.mem_reverse.mp hqm)
      have hpZ : p.1 ∈ Z := (List.of_mem_zip hp).1
      obtain ⟨hw', hfw, hwc⟩ := hsl p.1 hpZ
      obtain ⟨hst, hstr, hit⟩ := hrec p hp
      have hem := h.entry_match hu hB hbelow hfit hL hR hn hsecs hgraft (splitInr_legs _) p.1.1 p.1.2 hw' hfw
        (right_mem_blacks hu hwc) p.2
        (forall₂_mem_zip hent p hp) hst hstr hit
      have haw : a ∈ itemLegs (S₃.deco.entry p.1.1 p.1.2) := by rw [hem, itemLegs_map_inl]; exact haq
      have hay : a ∈ itemLegs ((splitInr (chS.flatMap CTree.items)).getD j []) := by
        have h₁ := hdec.yf_legs t ht a (by rw [hyf]; exact List.mem_cons_self)
        have h₂ := congrArg (fun l => l.getD j []) hsecs
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hjs,
          Option.map_some, Option.getD_some] at h₂
        rw [List.getD_eq_getElem?_getD, ← h₂]
        exact h₁
      have hjl : j < (evens dsx).length := by rw [← hLsl]; exact hj
      obtain ⟨y, hyj⟩ : ∃ y, (evens dsx)[j]? = some y := ⟨_, List.getElem?_eq_getElem hjl⟩
      have hry := h.sector_leg_entry hu₃ hgraft hyj hay hw' hfw hwc haw
      refine List.mem_filterMap.mpr ⟨_, hqm, ?_⟩
      simp only [hs, hRd, hn]
      rw [hry]
      exact (sectorOf_evens hL h.cycle _ j).mpr hyj
    · intro hjJ
      obtain ⟨q, hqm, hsq⟩ := List.mem_filterMap.mp hjJ
      have hcq := (hcf q (List.mem_reverse.mp hqm)).2.1
      simp only [hs] at hsq
      rw [hsq] at hcq
      dsimp only at hcq
      rw [List.getD_eq_getElem _ _ hj] at hcq
      have hsome : t.1.isSome := by
        have := (hdec.lengths t ht).1
        cases ht1 : t.1 with
        | none => rw [ht1] at this; simp [gapWord] at this; exact absurd (List.length_eq_zero_iff.mp this.symm) hy
        | some _ => rfl
      have hblk : t.2.1 ++ t.2.2.reverse ∈ blocksOf Ls[j].2 := by
        unfold blocksOf
        refine List.mem_filterMap.mpr ⟨t, ht, ?_⟩
        obtain ⟨P, hP⟩ := Option.isSome_iff_exists.mp hsome
        rw [hP]
        rfl
      have hblkC : t.2.1 ++ t.2.2.reverse ∈ C.map Prod.snd := by
        rw [hC₂]
        exact List.mem_flatMap.mpr ⟨q, hqm, by rw [hcq]; exact hblk⟩
      have hperm := Inserts.perm hC₃
      refine hperm.mem_iff.mpr (List.mem_append_right _ (List.mem_flatten.mpr ⟨_, hblkC, ?_⟩))
      rw [hyf]
      exact List.mem_append_left _ List.mem_cons_self
  have hprod : ∀ ℓ : ℕ → ℕ, (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)).prod =
      ((cupsIn cu (N.rotate t₃)).map fun y => joinVal y.2.1 y.2.2 ℓ).prod := by
    intro ℓ
    have e₁ : (C.map fun c => cupLen (ws.word c.1.2).length (c.2.map ℓ)) =
        (C.map fun c => (c.1.2, c.2)).map (fun c => cupLen (ws.word c.1).length (c.2.map ℓ)) := by
      rw [List.map_map]
      rfl
    rw [e₁, hC₄, prod_flatMap_map]
    have e₂ : ∀ q ∈ (faceSlots f).reverse,
        (((cf q).map fun c => (c.1.2, c.2)).map (fun c => cupLen (ws.word c.1).length (c.2.map ℓ))).prod =
        (match s q with
          | some j => ((Ls.getD j ([], [])).2.map fun t => joinVal t.2.1 t.2.2 ℓ).prod
          | none => 1) := by
      intro q hqm
      rw [List.map_map]
      exact (hcf q (List.mem_reverse.mp hqm)).2.2.1 ℓ
    rw [List.map_congr_left e₂, prod_match_filterMap, cupsIn_rotate, prod_cupsIn_zip ℓ N h.gaps.length_eq, hcs,
      prod_cups_sectors ℓ N Ls J hJnd hJlt hread hnil]
  have hM' : ∀ l, Valid K.A.dim (Lold.map S.ltr) l → M (l.rotate t) = (nodeValue K r f.2.2).f l [] := hM
  have key := face_content hC₃ hnd h.ren_ltr hM' hstate hprod
  intro l hl
  rw [key l hl, hC₁]
  rfl

end Content

end SymPlGH.Paper.Section14Record
