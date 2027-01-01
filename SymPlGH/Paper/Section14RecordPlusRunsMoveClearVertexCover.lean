module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexForms
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCoverChain
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexAlignFwd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexBlockFwd
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeCapMeets
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClearVertexCupChains
public import SymPlGH.Paper.Section14RecordPlusRunsMoveRenOcc
public import SymPlGH.Paper.Section14RecordPlusRunsChainRibbonJoins
public import SymPlGH.Paper.Section14RecordPlusRunsChainSpansLetters
public import SymPlGH.Paper.Section14RecordPlusEntryKitFacts

/-!
# The clearing of a vertex keeps the cover of the faces (Theorem 14.10, Lemma 14.23, Lemma 14.40)

The content of a face after the clearing of a vertex is reached from the old content by the cups placed in it
(`CvFormsTrack`); its expansion is the old one with a chain of placed cups, and along the chain the ports of the
target are the old ports with the ports of the cups inserted (`cupCover_of_path`, `CupCover`). Every place of the new
target is the place of an old letter, whose letter traces to it, or the place of a letter of a cup; the places of the
old letters are the places tagged by them in the contour of the cleared tree (`cv_traceR_congr`, `cv_mono_eq`).

So an occurrence in a port of the new target is, at a port of a cup, an occurrence standing at the new target in both
halves of the cup; at an old port, an occurrence of the old cover moved: an occurrence at the old target stands at the
new target in the same port, and an occurrence read at a side of the old reading is read at the side of the item of
its atom, at the place of the atom (`grown_block_fwd`, `clear_face_fwd`). Hence the clearing keeps the cover of the
faces (`faceCover_clearVertex`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record SymPlGH.Decision.Even.Open

/-! ## Generalities -/

theorem cv_leafCount_pos {n : ℕ} {S : CouponSignature n} : ∀ c : CExpr S, 0 < leafCount c
  | .comp f _ => by have := cv_leafCount_pos f; simp only [leafCount]; omega
  | .tensor f _ => by have := cv_leafCount_pos f; simp only [leafCount]; omega
  | .occ _ => by simp [leafCount]
  | .read _ => by simp [leafCount]
  | .select _ => by simp [leafCount]
  | .table _ _ _ => by simp [leafCount]
  | .identity _ => by simp [leafCount]
  | .cup _ => by simp [leafCount]
  | .cap _ => by simp [leafCount]

/-- **The tracing depends only on the expression with its placed cups.** -/
theorem cv_traceR_congr {P : PlusData} {Cat : PlusCatalogue P} {ws : WordProgram} (W : WordProgram)
    (x : CExpr P.R.signature) : ∀ ss ss' : List PlusCatalogue.CupData,
    Cat.cupChainR ws x ss = Cat.cupChainR ws x ss' → Cat.traceR ws W x ss = Cat.traceR ws W x ss'
  | [], [], _ => rfl
  | [], s' :: ss', h => by
    exfalso
    have h1 := congrArg leafCount h
    have h2 := PlusCatalogue.leafCount_x_le (Cat := Cat) (ws := ws) x ss'
    have h3 := cv_leafCount_pos (Cat.cupStepM ws s'.1 s'.2.1 s'.2.2)
    simp only [PlusCatalogue.cupChainR, leafCount] at h1; omega
  | s :: ss, [], h => by
    exfalso
    have h1 := congrArg leafCount h
    have h2 := PlusCatalogue.leafCount_x_le (Cat := Cat) (ws := ws) x ss
    have h3 := cv_leafCount_pos (Cat.cupStepM ws s.1 s.2.1 s.2.2)
    simp only [PlusCatalogue.cupChainR, leafCount] at h1; omega
  | s :: ss, s' :: ss', h => by
    simp only [PlusCatalogue.cupChainR, CExpr.comp.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have ih := cv_traceR_congr W x ss ss' h1
    funext u
    simp only [PlusCatalogue.traceR, PlusCatalogue.cupSrcLetters, h1, h2, ih]
    rfl

/-- **Two increasing enumerations of one set agree.** -/
theorem cv_mono_eq {θ₁ θ₂ : ℕ → ℕ} {n : ℕ} (h₁ : ∀ a b, a < b → b < n → θ₁ a < θ₁ b)
    (h₂ : ∀ a b, a < b → b < n → θ₂ a < θ₂ b) (i₁ : ∀ k < n, ∃ m < n, θ₁ k = θ₂ m)
    (i₂ : ∀ k < n, ∃ m < n, θ₂ k = θ₁ m) : ∀ k < n, θ₁ k = θ₂ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨m, hm, e⟩ := i₁ k hk
    obtain ⟨m', hm', e'⟩ := i₂ k hk
    have a1 : k ≤ m := by
      by_contra hlt
      have := ih m (by omega) hm
      have := h₁ m k (by omega) hk
      omega
    have a2 : k ≤ m' := by
      by_contra hlt
      have := ih m' (by omega) hm'
      have := h₂ m' k (by omega) hk
      omega
    have b1 : θ₂ k ≤ θ₂ m := by
      rcases Nat.lt_or_ge k m with h | h
      · exact le_of_lt (h₂ k m h hm)
      · rw [show m = k by omega]
    have b2 : θ₁ k ≤ θ₁ m' := by
      rcases Nat.lt_or_ge k m' with h | h
      · exact le_of_lt (h₁ k m' h hm')
      · rw [show m' = k by omega]
    omega

/-! ## The content of a face along its cups -/

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit}

/-- **A new node has no occurrence in a port of an old item** (as in the content chains of the clearing). -/
theorem cv_oldPort_noNewOcc (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) {ws₀ more : WordProgram} (hB : Backward ws₀)
    {q : ℕ} (hq₀ : ws₀.length ≤ q) (hq : q < (ws₀ ++ more).length) {it : Item} (hit : it.InProgram ws₀) :
    ∀ π ∈ Cat.itemPorts (ws₀ ++ more) it,
      portOccs (Cat.plusProgram (ws₀ ++ more)) (Cat.flatAddr (ws₀ ++ more) q) π = [] := by
  have hE := hCat ws₀ more hB
  have hlow := hNew ws₀ more hB q hq₀ (by simpa using hq)
  have hQ := Cat.flatAddr_lt (ws₀ ++ more) q hq
  intro π hπ
  cases it with
  | node i b =>
    simp only [PlusCatalogue.itemPorts, List.mem_singleton] at hπ
    subst hπ
    simp only [Item.InProgram] at hit
    have hi := Cat.flatAddr_lt ws₀ i hit
    rw [hE.addr i hit]
    rw [List.eq_nil_iff_forall_not_mem]
    intro kd hkd
    unfold portOccs at hkd
    obtain ⟨kd', hk', -⟩ := List.mem_map.mp hkd
    have := subOcc_le _ _ _ _ hk'
    omega
  | wire a =>
    simp only [PlusCatalogue.itemPorts, List.mem_map] at hπ
    obtain ⟨l, hl, rfl⟩ := hπ
    have hlet : l ∈ Cat.letters := flatW_mem_letters Cat [a] l (by simp [PlusCatalogue.flatW, hl])
    have hg : (Cat.plusProgram (ws₀ ++ more)).getD (Cat.leafAddr (ws₀ ++ more) l) .empty = .letter l.1 l.2 := by
      rw [List.getD_eq_getElem?_getD, Cat.getElem?_leafAddr (ws₀ ++ more) l hlet]; rfl
    unfold portOccs
    simp only
    have hne : Cat.leafAddr (ws₀ ++ more) l ≠ Cat.flatAddr (ws₀ ++ more) q := by
      unfold PlusCatalogue.leafAddr PlusCatalogue.n0; omega
    rw [subOcc_letter _ hg]
    simp [hne]


/-- **The content reached by placed cups has the old expansion with a chain of placed cups**, and the ports of its
target along the chain. -/
theorem cupCover_of_path {R : Record} (hE : Record.ExpOK Cat K R) (hB : R.ExprsBackward) {N c₀ : ℕ}
    {t₀ : List Item} (hl₀ : R.exprLegs K c₀ = some ([], t₀))
    (hlen : (runTgt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R c₀) 0).length =
      Cat.pLen R.program (Cat.ports R.program t₀)) {c : ℕ} (h : CupNodePath N R.exprs c₀ c) :
    ∃ ss t, R.exprLegs K c = some ([], t) ∧
      Record.nodeTagged Cat K R c = Cat.cupChainR R.program (Record.nodeTagged Cat K R c₀) ss ∧
      CupCover Cat R.program (Record.nodeTagged Cat K R c₀) (Cat.ports R.program t₀) ss (Cat.ports R.program t) := by
  induction h with
  | refl => exact ⟨[], t₀, hl₀, rfl, CupCover.nil hlen⟩
  | @step b c p n _ _ ec ih =>
    obtain ⟨ss, t, hlb, hnb, hcc⟩ := ih
    have hc := cv_lt_of_getElem? ec
    have hbc : b < c := by
      obtain ⟨_, hget⟩ := List.getElem?_eq_some_iff.mp ec
      exact hB c hc b (by rw [hget]; simp [ENode.refs])
    obtain ⟨d₁, d₂, hs, hlc⟩ := exprLegs_placeCup_of hE.typed ec hbc hlb
    have ht : d₁ ++ d₂ = t := (splitItems_append (ws := R.program) n t d₁ d₂ hs).symm
    refine ⟨(Cat.ports R.program d₁, (Cat.flatAddr R.program p, false), Cat.ports R.program d₂) :: ss, _, hlc, ?_, ?_⟩
    · rw [nodeTagged_placeCup hE ec hbc hlb hs, hnb]; rfl
    · have hp : Cat.ports R.program (d₁ ++ [Item.node p false, Item.node p true] ++ d₂) =
          Cat.ports R.program d₁ ++ (Cat.flatAddr R.program p, false) ::
            dualP (Cat.flatAddr R.program p, false) :: Cat.ports R.program d₂ := by
        simp [PlusCatalogue.ports, PlusCatalogue.itemPorts, dualP]
      rw [hp]
      apply CupCover.cons
      rw [← PlusCatalogue.ports_append_, ht]
      exact hcc

/-- **An occurrence standing at the target of the content of a face is covered by it.** -/
theorem cv_slot_of_tgtBlock {R : Record} {f q : ℕ} (hf : f < R.faces.length) (hq : q < R.program.length)
    {Ps L Rr : List (ℕ × Bool)} {w : ℕ × Bool} {kd : ℕ × Bool} {TB : OccBlock}
    (ht : TgtBlockAt (Cat := Cat) (ws := R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) Ps
      (Cat.flatAddr R.program q) TB L w Rr kd) :
    ∃ f' X, Record.WBlockAt Cat K R q (.content f' X) ∧ ∀ p < Record.itemLen Cat R q,
      ((tgtL (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) 0).map
        (WPos.content f))[Cat.pLen R.program L + occPos (Record.itemLen Cat R q) kd p]? =
        some (Record.wLetter Cat R q (.content f' X) p) := by
  refine ⟨f, TB, ⟨hf, ht.2.2.1⟩, fun p hp => ?_⟩
  have hp' : p < Cat.qLen R.program (Cat.flatAddr R.program q) := by
    have := itemLen_eq_qLen (Cat := Cat) hq
    show p < ((Cat.plusProgram R.program).word (Cat.flatAddr R.program q)).length
    omega
  rw [List.getElem?_map, occPos_itemLen hq kd p, ht.2.2.2 p hp']
  rfl

/-- The occurrence and the letters of the item of an old atom, forward. -/
theorem cv_fwd_pair (r : Record) (x : ℕ) (ws : WordProgram) (κ c o : ℕ) (rev : Bool) :
    ∃ κ' c' A, r.cvBlkFwd Cat x ws (.side κ c o rev) = .side κ' c' (A + o) rev ∧
      ∀ k, r.cvFwdSide Cat x ws κ c k = .side κ' c' (A + k) := by
  by_cases hex : ∃ d, CvAtomAt r x κ c d
  · refine ⟨hex.choose.1.key, hex.choose.1.sideCode, patomsFlen Cat ws hex.choose.2.1, ?_, fun k => ?_⟩
    · simp only [Record.cvBlkFwd]
      split
      · rfl
      · next h => exact absurd hex h
    · unfold Record.cvFwdSide
      split
      · rfl
      · next h => exact absurd hex h
  · refine ⟨κ, c, 0, ?_, fun k => ?_⟩
    · simp only [Record.cvBlkFwd]
      split
      · next h => exact absurd h hex
      · simp
    · unfold Record.cvFwdSide
      split
      · next h => exact absurd h hex
      · simp

theorem cv_occPos_shift (n A : ℕ) (sd : ℕ × Bool) {p : ℕ} (hp : p < n) :
    A + occPos n sd p = occPos n (A + sd.1, sd.2) p := by
  unfold occPos; split <;> omega

/-- **The clearing of a vertex keeps the cover of the faces** (proof of Theorem 14.10, `Clearing`; proof of
Lemma 14.23, `Boxes`; Lemma 14.40). -/
theorem faceCover_clearVertex (hF : Cat.FlatCat) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew)
    (hK : K.DetachedLocal) {Kt : OpenKit} {letters : List ℕ} {r : Record} {x : ℕ} (hs : ClearSpot r x)
    (hS : StageInv K letters r) (hS' : StageInv K letters (r.clearVertex x)) (hfs : r.FormsSound K Kt)
    (hl : Cat.WordsListed r.program) (hold : Cat.OldWords r.program)
    (hl' : Cat.WordsListed (r.clearVertex x).program) (hold' : Cat.OldWords (r.clearVertex x).program)
    (hP : PlusInv Cat K r) (hFC : FaceCover Cat K r) : FaceCover Cat K (r.clearVertex x) := by
  cases hd : r.clearData x with
  | none =>
    have e : r.clearVertex x = r := by unfold Record.clearVertex; rw [hd]
    rw [e]; exact hFC
  | some v =>
  obtain ⟨ρ, ch, gp, ws⟩ := v
  obtain ⟨-, more, hws⟩ := clearData_program hd hS.backward hS.treesBelow hS.fit
  have hprog : (r.clearVertex x).program = ws := Record.clearVertex_program hd
  subst hprog
  have hprog₀ : (r.clearGrown x).program = (r.clearVertex x).program := Record.clearGrown_program_eq hd
  have hPC₀ := clearGrown_plusCover Cat K hCat hNew hK hS x ⟨hP, hFC⟩
  have T : CvFormsTrack r (r.clearVertex x) := clearVertex_track hS hd
  obtain ⟨es, hes⟩ := T.exprs
  have hext : r.Extends (r.clearVertex x) := ⟨⟨more, hws⟩, ⟨es, hes⟩⟩
  have hex₀ : (r.clearGrown x).exprs = r.exprs := by unfold Record.clearGrown; rw [hd]
  have hext₀ : r.Extends (r.clearGrown x) := ⟨⟨more, by rw [hprog₀]; exact hws⟩, ⟨[], by rw [List.append_nil, hex₀]⟩⟩
  have hcovR : (r.clearVertex x).Covered Cat K := clearVertex_covered Cat K hCat hK hS hP.covered x
  have hE : Record.ExpOK Cat K (r.clearVertex x) := ⟨hl', hold', hS'.typed, hcovR⟩
  intro f hf t ht
  have hfr : f < r.faces.length := by rwa [clearVertex_faces_length] at hf
  obtain ⟨its, labs, htag, hTT, -, -, -, -, -, hN, hRS0, -, -⟩ :=
    clear_face_data (Kt := Kt) hCat hK hs hS hfs hP.covered hl hold hPC₀.2 hd hfr
  -- the old content
  have hc₀mem := List.getElem_mem hfr
  obtain ⟨its₀, hl₀, -⟩ := hS.contentItems _ hc₀mem
  have hc₀ : Record.faceContent r f = r.faces[f].2.2 := by
    unfold Record.faceContent; rw [List.getD_eq_getElem _ _ hfr]
  have hc₀lt : Record.faceContent r f < r.exprs.length := by
    rw [hc₀]; exact face_content_lt hS.contentItems hc₀mem
  have hl₀r : r.exprLegs K (Record.faceContent r f) = some ([], its₀.flatten) := by rw [hc₀]; exact hl₀
  have hl₀R : (r.clearVertex x).exprLegs K (Record.faceContent r f) = some ([], its₀.flatten) := by
    rw [exprLegs_extend hK hext hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc₀lt]; exact hl₀r
  have hfc₀ : Record.faceContent (r.clearGrown x) f = Record.faceContent r f := by
    unfold Record.faceContent; rw [clearGrown_faces]
  have hl₀₀ : (r.clearGrown x).exprLegs K (Record.faceContent (r.clearGrown x) f) = some ([], its₀.flatten) := by
    rw [hfc₀, exprLegs_extend hK hext₀ hS.backward hS.exprsBelow (itemsOn_of_wellTyped hS.typed) _ hc₀lt]
    exact hl₀r
  have hlen₀ := (Record.nodeTagged_lengths hl' hold' hS'.typed hcovR hl₀R 0).2
  have hpath : CupNodePath r.exprs.length (r.clearVertex x).exprs (Record.faceContent r f)
      (Record.faceContent (r.clearVertex x) f) := T.contents f hfr
  obtain ⟨ss, t₁, hl₁, hnT, θM, hθ⟩ := cupCover_of_path hE hS'.exprBackward hl₀R hlen₀ hpath
  have htt : t₁ = t := by
    rw [ht] at hl₁; simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hl₁; exact hl₁.symm
  subst htt
  -- the expansion of the old content
  have hx : Record.nodeTagged Cat K (r.clearVertex x) (Record.faceContent r f) =
      Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f) := by
    have e1 := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hS.backward hS.typed hS.exprsBelow
      hS.exprBackward hP.covered hext hc₀lt
    have e2 := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hS.backward hS.typed hS.exprsBelow
      hS.exprBackward hP.covered hext₀ hc₀lt
    have e4 : extRen Cat r (r.clearVertex x) = extRen Cat r (r.clearGrown x) := by unfold extRen; rw [hprog₀]
    rw [hfc₀, e1, e2, e4]
  rw [hx] at hnT hθ
  set W := Cat.plusProgram (r.clearVertex x).program with hW
  set x₀ := Record.nodeTagged Cat K (r.clearGrown x) (Record.faceContent (r.clearGrown x) f) with hx₀
  -- the traced target
  rw [PlusCatalogue.chainE_eq_cupChainR] at htag
  have hEq := hnT.symm.trans htag
  have hTR := cv_traceR_congr (Cat := Cat) W x₀ _ _ hEq
  have hcv := hTT
  simp only [tracedTgt, PlusCatalogue.chainE_eq_cupChainR] at hcv
  rw [← hTR, ← hEq] at hcv
  change cvTT Cat (r.clearVertex x).program x₀ ss = _ at hcv
  set FT := r.faceTok x (splitCorners (chainToks ch gp)).length r.faces[f] with hFT
  set tags := tagsOf Cat (r.clearVertex x).program (tokAtoms FT) 0 0 with htags
  set N := (runTgt W x₀ 0).length with hNdef
  have hTlen : (cvTT Cat (r.clearVertex x).program x₀ ss).length = tags.length := by rw [hcv, List.length_map]
  -- the places of the old letters, by their tags
  have hcover : ∀ a < N, ∃ p, tags[p]? = some (CTag.old a) := fun a ha => by
    obtain ⟨p, hp⟩ := tagsOf_old_cover Cat (r.clearVertex x).program (tokAtoms FT) 0 0 a (by rw [← hN]; exact ha)
    exact ⟨p, by simpa using hp⟩
  let θT : ℕ → ℕ := fun a => if h : a < N then Classical.choose (hcover a h) else 0
  have hθT : ∀ a (h : a < N), tags[θT a]? = some (CTag.old a) := by
    intro a h; simp only [θT, h, ↓reduceDIte]; exact Classical.choose_spec (hcover a h)
  have hθTlt : ∀ a < N, θT a < tags.length := fun a h => by
    have := hθT a h
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at this; cases this
  have huniq : ∀ p a, tags[p]? = some (CTag.old a) → a < N ∧ θT a = p := by
    intro p a hp
    have ha := (tagsOf_old_range Cat (r.clearVertex x).program (tokAtoms FT) 0 0 p a hp).2
    rw [Nat.zero_add, ← hN] at ha
    refine ⟨ha, ?_⟩
    rcases Nat.lt_trichotomy (θT a) p with h | h | h
    · have := tagsOf_old_mono Cat (r.clearVertex x).program (tokAtoms FT) 0 0 _ _ a a h (hθT a ha) hp; omega
    · exact h
    · have := tagsOf_old_mono Cat (r.clearVertex x).program (tokAtoms FT) 0 0 _ _ a a h hp (hθT a ha); omega
  have hmonoT : ∀ a b, a < b → b < N → θT a < θT b := by
    intro a b hab hb
    rcases Nat.lt_trichotomy (θT a) (θT b) with h | h | h
    · exact h
    · have := hθT a (by omega); rw [h, hθT b hb] at this; simp at this; omega
    · have := tagsOf_old_mono Cat (r.clearVertex x).program (tokAtoms FT) 0 0 _ _ b a h (hθT b hb)
        (hθT a (by omega))
      omega
  have heqθ : ∀ k < N, θM k = θT k := by
    refine cv_mono_eq (fun a b hab _ => hθ.mono hab) hmonoT (fun k hk => ?_) (fun k hk => ?_)
    · obtain ⟨vb₀, -, hv⟩ := hθ.inl k hk
      rw [hcv, List.getElem?_map] at hv
      obtain ⟨tg, htg, he⟩ := Option.map_eq_some_iff.mp hv
      cases tg with
      | old a =>
        obtain ⟨ha, e⟩ := huniq _ a htg
        exact ⟨a, ha, e.symm⟩
      | cup k' i' => simp [CTag.interp] at he
    · by_contra hne
      push Not at hne
      obtain ⟨u, hu⟩ := hθ.inr (θT k) (by rw [hTlen]; exact hθTlt k hk) (fun j₀ hj₀ e => hne j₀ hj₀ e.symm)
      rw [hcv, List.getElem?_map, hθT k hk] at hu
      simp [CTag.interp] at hu
  -- the cover of the face
  refine ⟨(Record.pLen_faceTarget hS' hf ht).symm,
    by rw [List.length_map]; exact Record.tgtL_faceContent_length hS' hl' hold' hcovR hf ht, ?_⟩
  intro q hq hpos L w R hW kd hk
  rcases hθ.port L w R hW with ⟨L₀, R₀, hP₀, hpos₀, hblk⟩ | hcup
  · -- an old port
    have hq₀ : q < (r.clearGrown x).program.length := by rw [hprog₀]; exact hq
    have hqr : q < r.program.length := by
      by_contra hqn
      have hwin : w ∈ Cat.ports (r.clearVertex x).program its₀.flatten := by rw [hP₀]; simp
      obtain ⟨it, hit, hwit⟩ := List.mem_flatMap.mp hwin
      have hin := Record.exprLegs_inProgram K r hS.typed _ _ hl₀r it (by simp [hit])
      have h0 := cv_oldPort_noNewOcc hCat hNew hS.backward (ws₀ := r.program) (more := more) (q := q) (by omega)
        (by rw [← hws]; exact hq) hin w (by rw [← hws]; exact hwit)
      rw [← hws] at h0; rw [h0] at hk; cases hk
    have hil : Record.itemLen Cat (r.clearGrown x) q = Record.itemLen Cat (r.clearVertex x) q := by
      unfold Record.itemLen; rw [hprog₀]
    have hf₀ : f < (r.clearGrown x).faces.length := by rw [clearGrown_faces]; exact hfr
    obtain ⟨-, -, hcl⟩ := hPC₀.2 f hf₀ its₀.flatten hl₀₀
    have hP₀' : Cat.ports (r.clearGrown x).program its₀.flatten = L₀ ++ w :: R₀ := by rw [hprog₀]; exact hP₀
    have hk₀ : kd ∈ portOccs (Cat.plusProgram (r.clearGrown x).program) (Cat.flatAddr (r.clearGrown x).program q) w := by
      rw [hprog₀]; exact hk
    rcases hcl q hq₀ (by rw [hil]; exact hpos) L₀ w R₀ hP₀' kd hk₀ with ⟨κ, c, sd, hso, hS₀⟩ | ⟨f₁, X, hX, hT⟩
    · -- read at a side of the old reading
      have hB' := grown_block_fwd Cat K hs hS hd hS' hF hqr (T := .side κ c sd.1 sd.2) trivial hso
      obtain ⟨κ', c', A, hbf, hfw⟩ := cv_fwd_pair (Cat := Cat) r x (r.clearVertex x).program κ c sd.1 sd.2
      rw [hbf] at hB'
      refine Or.inl ⟨κ', c', (A + sd.1, sd.2), hB', fun p hp => ?_⟩
      have hp₀ : p < Record.itemLen Cat (r.clearGrown x) q := by rw [hil]; exact hp
      have hs₀ := hS₀ p hp₀
      rw [hprog₀, hil] at hs₀
      have hi := occPos_lt_plen (Cat := Cat) hq hk hp
      have hj := hpos₀ _ hi
      have hj₀ : Cat.pLen (r.clearVertex x).program L₀ + occPos (Record.itemLen Cat (r.clearVertex x) q) kd p < N := by
        rw [← hRS0]
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hs₀; cases hs₀
      have hfw' := clear_face_fwd Cat hs hS hd (Kt := Kt) hCat hK hfs hP.covered hl hold hPC₀.2 hfr (hθT _ hj₀)
      simp only [hs₀, Option.map_some, hfw] at hfw'
      rw [← heqθ _ hj₀, hj] at hfw'
      obtain ⟨t', ht', he⟩ := Option.map_eq_some_iff.mp hfw'
      simp only [WPos.side.injEq] at he
      obtain ⟨e1, e2, e3⟩ := he
      rw [ht', ← cv_occPos_shift _ A sd hp, ← e1, ← e2, ← e3]
    · -- standing at the old target
      have hf₁ : f₁ = f := by
        have h0 := hT 0 (by rw [hil]; exact hpos)
        rw [List.getElem?_map] at h0
        simp only [Record.wLetter, Option.map_eq_some_iff, WPos.content.injEq] at h0
        obtain ⟨_, -, h⟩ := h0
        exact h.1.symm
      subst hf₁
      have htb₀ : TgtBlockAt (Cat := Cat) (ws := (r.clearVertex x).program) x₀
          (Cat.ports (r.clearVertex x).program its₀.flatten) (Cat.flatAddr (r.clearVertex x).program q) X L₀ w R₀ kd := by
        refine ⟨hP₀, hk, ?_, fun p hp => ?_⟩
        · have h2 := hX.2
          rw [hprog₀] at h2
          exact h2
        · have hp' : p < Record.itemLen Cat (r.clearGrown x) q := by
            rw [hil, itemLen_eq_qLen (Cat := Cat) hq]; exact hp
          have h := hT p hp'
          rw [hil, occPos_itemLen hq kd p] at h
          simp only [hprog₀, Record.wLetter, List.getElem?_map, Option.map_eq_some_iff, WPos.content.injEq] at h
          obtain ⟨z, hz, -, rfl⟩ := h
          exact hz
      obtain ⟨TB', ht'⟩ := hblk _ X kd htb₀
      rw [← hnT] at ht'
      exact Or.inr (cv_slot_of_tgtBlock hf hq ht')
  · -- a port of a cup
    obtain ⟨TB, ht'⟩ := hcup _ kd hk
    rw [← hnT] at ht'
    exact Or.inr (cv_slot_of_tgtBlock hf hq ht')

end SymPlGH.Paper.Section14Record
