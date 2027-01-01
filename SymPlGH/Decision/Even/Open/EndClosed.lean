module

public import SymPlGH.Decision.Even.Open.PlaneCert

/-!
# Closed trees are plane

Theorem 42.1 and Lemma 14.22: the row of a closed tree is allowed, by retirement. A closed tree of
one shore, a root tree
and a graft at a common root colour summed over that colour, without leaves, is read by a root tree of layout pieces:
the counit piece of the strand above the COPY piece joining the two trees (`exists_rootReads`). The pieces carry the
conjugate passage blocks and decoder entries, so the state of the root tree is the conjugate of the closed state
(`closedState_eq_copy`, `view_tree`); retirement makes it the reading of a generated state on the contour word, for
every reading of the table letters as the words of their remainders (`closedState_lgen`), and the adjoint of that state
bent by the cups reads the closed state against the contour on the dual word (`genState_bend`). Hence the closed trees
of both shores are plane maps of the certificate (`closedPlane_cert`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner Finset
open SymPlGH.Decision.Run SymPlGH.Decision.Branch
open SymPlGH.Decision.Even.Cert (EvenLayout evenAug)

/-! ### Closed trees as strand trees -/

section Strand

variable (K : StrandKit) (R : Cert.EvenRoles) (sh : Bool)

mutual
/-- A well formed root tree with listed decoders is a good strand tree. -/
theorem CTree.good_toStrand : ∀ t : CTree, t.WF K (List.range R.letters.length) → t.DecsIn (decsOf R sh) →
    t.toStrand.Good R sh
  | .copy cs, hw, hd => CForest.good_toStrand cs hw hd
  | .strip _ _ _ c, hw, hd => ⟨fun x hx => List.mem_range.1 (hw.2.2.1 x hx), CTree.good_toStrand c hw.2.2.2 hd⟩
  | .decoder _ _, _, hd => hd
  | .leaf _, _, _ => trivial

/-- A well formed forest with listed decoders is a good strand forest. -/
theorem CForest.good_toStrand : ∀ cs : CForest, cs.WF K (List.range R.letters.length) → cs.DecsIn (decsOf R sh) →
    cs.toStrand.Good R sh
  | .nil, _, _ => trivial
  | .cons t rest, hw, hd => ⟨CTree.good_toStrand t hw.1 hd.1, CForest.good_toStrand rest hw.2 hd.2⟩
end

mutual
/-- A root tree without leaves is a strand tree without marks. -/
theorem CTree.marks_toStrand : ∀ t : CTree, t.leaves = [] → t.toStrand.marks = 0
  | .copy cs, hl => CForest.marks_toStrand cs hl
  | .strip _ _ _ c, hl => CTree.marks_toStrand c hl
  | .decoder _ _, _ => rfl
  | .leaf _, hl => absurd hl (List.cons_ne_nil _ _)

/-- A forest without leaves is a strand forest without marks. -/
theorem CForest.marks_toStrand : ∀ cs : CForest, cs.leaves = [] → cs.toStrand.marks = 0
  | .nil, _ => rfl
  | .cons t rest, hl => by
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 hl
    show t.toStrand.marks + rest.toStrand.marks = 0
    rw [CTree.marks_toStrand t h₁, CForest.marks_toStrand rest h₂]
end

/-- **The closed state is the COPY of the two trees summed over the root colour**, at the indices of the legs. -/
theorem closedState_eq_copy (letters : List ℕ) (T g : CTree) (hTw : T.WF K letters) (hgw : g.WF K letters)
    (hnd : (T.legs ++ g.legs).Nodup) (l : List ℕ) (hl : l.length = (T.legs ++ g.legs).length) :
    closedState K T g (T.legs ++ g.legs) l =
      ∑ c : Fin K.q, (StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).val K c.val 0 l := by
  have hmap := map_assign (fun _ => 0) (T.legs ++ g.legs) l hnd hl
  rw [List.map_append] at hmap
  have hTlen := CTree.legs_length letters T hTw
  have hglen := CTree.legs_length letters g hgw
  have e₁ : T.legs.map (assign (fun _ => 0) (T.legs ++ g.legs) l) = l.take (T.word K).length := by
    have := congrArg (List.take (T.word K).length) hmap
    rwa [List.take_left' (by rw [List.length_map, hTlen])] at this
  have e₂ : g.legs.map (assign (fun _ => 0) (T.legs ++ g.legs) l) = l.drop (T.word K).length := by
    have := congrArg (List.drop (T.word K).length) hmap
    rwa [List.drop_left' (by rw [List.length_map, hTlen])] at this
  have hgle : (l.drop (T.word K).length).length ≤ (g.word K).length := by
    rw [List.length_drop, hl, List.length_append, hTlen, hglen]
    omega
  unfold closedState
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CTree.val_toStrand letters 0 T hTw _ (fun _ _ => rfl) c.val,
    CTree.val_toStrand letters 0 g hgw _ (fun _ _ => rfl) c.val, e₁, e₂]
  show _ = T.toStrand.val K c.val 0 (l.take (T.toStrand.word K).length) *
    (g.toStrand.val K c.val 0 ((l.drop (T.toStrand.word K).length).take (g.toStrand.word K).length) * 1)
  rw [CTree.word_toStrand, CTree.word_toStrand, mul_one, List.take_of_length_le hgle]

end Strand

/-! ### Root trees of pieces -/

section Root

variable {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
  {h : EvenFlat M.r M.R M.D} {hP : Dt.P.Unitary M.d} {hE : Dt.E.Isometric M.d}
  {R : Cert.EvenRoles} {hok : Cert.LayOK s lay} {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)}
  (ht : Cert.TrivFlat M.r) {Q : Cert.PRoles} (hpc : Cert.PcLaws s lay R Q A)

/-- The pointed object without letter has a single point, numbered zero. -/
theorem poIdx_none (u : (Cert.alphaOf M Dt h hP hE lay).PO none) :
    ((Cert.numOf M Dt h hP hE lay).po none).idx u = 0 :=
  Cert.Num.idx_unit u

include ht hpc in
/-- **A tree of the strand of a shore under the counit** is a root tree of pieces: its state is the sum of the tensor
of the strand tree over the root colour. -/
theorem exists_rootReads (sh : Bool) {K : StrandKit} {st : StrandTree}
    {pt : PieceTree (Cert.alphaOf M Dt h hP hE lay) (some (kindOf M Dt h hP hE hok hpc.kindR.1 sh))}
    (hpt : TreeReads M Dt h hP hE R ow (kindOf M Dt h hP hE hok hpc.kindR.1 sh) K st pt) :
    ∃ (rt : PieceTree (Cert.alphaOf M Dt h hP hE lay) none) (fl : rt.Y → List ℕ),
      (∀ y, Valid R.dim (st.word K) (fl y)) ∧
      (∀ u y, rt.state (Cert.tensorOf M Dt h hP hE lay) u y =
        ∑ c : (Cert.alphaOf M Dt h hP hE lay).SlotCol (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)),
          st.val K (((Cert.numOf M Dt h hP hE lay).slot
            (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx c) 0 (fl y)) ∧
      (∀ y, ((rt.benc h (wordRem s lay) (fun _ => Equiv.refl _) y : Fin _) : ℕ) =
        wordNum R.dim (st.word K) (fl y)) ∧
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rt.bw (wordRem s lay))) = wordSize R.dim (st.word K) ∧
      M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.word K))) = wordSize R.dim (st.word K) ∧
      ∃ ι : Spaces.Words.real (Spaces.Words.gl M.R M.D) (rt.bw (wordRem s lay)) ⟶
          Spaces.Words.real (Spaces.Words.gl M.R M.D) (lword ow (st.word K)),
        Spaces.Words.Generated M.d Dt.G ι ∧
          M.r.read ι = fid (M.r.osz (Spaces.Words.real (Spaces.Words.gl M.R M.D) (rt.bw (wordRem s lay)))) := by
  obtain ⟨tg, htQ, ht4, ht2⟩ := hpc.coverCopy sh 4 (by simp)
  obtain ⟨π, hπ⟩ := exists_piece hpc htQ
  have h4 : (Q.tag π.val).1 = 4 := by rw [hπ]; exact ht4
  obtain ⟨hpar, hsig⟩ := counit_shape M Dt h hP hE hok hpc sh π h4 (by rw [hπ]; exact ht2)
  have hf := (fillReads_child ht hpt (fillReads_nil ht)).mono (List.append_nil _)
    (V' := fun cs l => st.val K (cs.headD 0) 0 l) fun cs l hl => by
      have hlen : l.length = (st.word K).length := by
        have := hl.length_eq
        simp only [List.length_append, List.length_nil, add_zero] at this
        omega
      show st.val K _ 0 (l.take _) * 1 = _
      rw [mul_one, List.take_of_length_le (le_of_eq hlen)]
  obtain ⟨rt, ey, hst, hbw, hbe⟩ := exists_node M Dt h hP hE π hsig hpar (PieceFill.child pt PieceFill.nil)
  obtain ⟨fl, hvl, hm, hb, hs, hs', ι, hι, hιr⟩ := hf
  obtain ⟨ι', hι', hι'r⟩ := bc_gen_cast_src (M := M) (Dt := Dt) hbw.symm ι hι
  refine ⟨rt, fun y => fl (ey y), fun y => hvl (ey y), fun u y => ?_, fun y => ?_, ?_, hs', ι', hι', ?_⟩
  · rw [hst]
    simp_rw [hm]
    simp only [sum_sigCol_cons, sum_sigCol_nil, slotCols, List.headD_cons]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hk : ((Cert.numOf M Dt h hP hE lay).pn (kindOf M Dt h hP hE hok hpc.kindR.1 sh)).n = lay.P :=
      kindOf_n Q hpc sh
    have hlaw := hpc.counit π.val π.isLt h4 _ (slotIdxK_lt hk c)
    rw [Cert.pcT, pieces_getD] at hlaw
    have e : ((Cert.numOf M Dt h hP hE lay).sig [.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh)]).idx (c, ()) =
        ((Cert.numOf M Dt h hP hE lay).slot (.inl (kindOf M Dt h hP hE hok hpc.kindR.1 sh))).idx c := by
      erw [sigIdx_cons]
      rw [sigIdx_unit, sigN_nil]
      ring
    rw [e, poIdx_none, hlaw, one_mul]
  · rw [hbe, hb]
  · rw [hbw]; exact hs
  · rw [hι'r, hιr, hbw]

end Root

/-! ### Closed trees are plane maps of a certificate -/

/-- A state read on a word of letters reads every state agreeing with it on the assignments of the word. -/
theorem LGenState.ext' {s : Shape} {lay : EvenLayout} {A : ℕ → FM} {M : Model (evenAug s lay) A} {Dt : M.WData}
    {dim : ℕ → ℕ} {ow : Letter → Spaces.Word ((evenAug s lay).Sym ⊕ (evenAug s lay).Rem)} {w : Word}
    {t t' : List ℕ → ℂ} (h : LGenState M Dt dim ow w t) (e : ∀ l, Valid dim w l → t l = t' l) :
    LGenState M Dt dim ow w t' := by
  obtain ⟨g, hg, hv⟩ := h
  exact ⟨g, hg, fun l hl => (e l hl).symm.trans (hv l hl)⟩

/-- **The conjugate of a closed tree is read by a generated state** at a passing certificate (Theorem 42.1; its row
is allowed by Lemma 14.22), for either shore and any reading `ow` of the table letters by their remainders: the
closed tree is
read by the counit piece over the COPY piece of its root tree and its graft, and retirement makes that root tree a
reading of a generated state. -/
theorem closedState_lgen {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s))
    {ow : Letter → Spaces.Word ((evenAug s (Cert.layOf s)).Sym ⊕ (evenAug s (Cert.layOf s)).Rem)}
    (hrem : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → ∀ o : (evenAug s (Cert.layOf s)).Rem,
      o.val = (Cert.pRolesOf s).rem a → ow a = wordRem s (Cert.layOf s) o)
    (sh : Bool) {T g : CTree}
    (hTw : T.WF ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) (List.range (Cert.rolesOf s).letters.length))
    (hgw : g.WF ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) (List.range (Cert.rolesOf s).letters.length))
    (hTd : T.DecsIn (decsOf (Cert.rolesOf s) sh)) (hgd : g.DecsIn (decsOf (Cert.rolesOf s) sh))
    (hTl : T.leaves = []) (hgl : g.leaves = []) (hnd : (T.legs ++ g.legs).Nodup) :
    LGenState (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim ow
      (T.word ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) ++
        g.word ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh))
      (fun l => star (closedState ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) T g (T.legs ++ g.legs)
        l)) := by
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hvP := Cert.evenValid_moreP_of_moreG hvG
  have hvV := Cert.evenValid_moreV_of_moreP hvP
  have hvT := Cert.evenValid_moreT_of_moreU (Cert.evenValid_moreU_of_moreV hvV)
  have hPc := Cert.pcLaws_of_moreP hvP hlits hex
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hRok := rolesOK_decLetters (rolesOK_of_moreT hvT hex)
  have hgood : (StrandForest.cons T.toStrand (.cons g.toStrand .nil)).Good (Cert.rolesOf s) sh :=
    ⟨CTree.good_toStrand _ _ sh T hTw hTd, CTree.good_toStrand _ _ sh g hgw hgd, trivial⟩
  have hmk : (StrandForest.cons T.toStrand (.cons g.toStrand .nil)).marks = 0 := by
    show T.toStrand.marks + (g.toStrand.marks + 0) = 0
    rw [CTree.marks_toStrand T hTl, CTree.marks_toStrand g hgl]
  obtain ⟨pt, hpt⟩ := exists_forestReads (M := Shape.slotModel ha) (Dt := (Shape.slotModel ha).slotDt)
    (h := Shape.slotModel_evenFlat ha hs hok.nsym) (hP := hl.unitary) (hE := hl.isometric) (hok := hok)
    (ow := ow) ht hPc hrem (stripLaw_of_pcLaws hPc sh) (decLaw_of_pcLaws hPc sh) hRok _ hgood hmk
  obtain ⟨rt, fl, hvl, hst, hbe, hsz', hsw, ι, hι, hιr⟩ := exists_rootReads ht hPc sh hpt
  obtain ⟨gcol, hgcol, hgv⟩ := rootTree_closedState_of_moreV hvV hex ha hD hl hs hok rt
  have hk : ((Cert.numOf (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Shape.slotModel_evenFlat ha hs hok.nsym)
      hl.unitary hl.isometric (Cert.layOf s)).pn
        (kindOf (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Shape.slotModel_evenFlat ha hs hok.nsym)
          hl.unitary hl.isometric hok hPc.kindR.1 sh)).n = (Cert.layOf s).P := kindOf_n (Cert.pRolesOf s) hPc sh
  have hgen : LGenState (Shape.slotModel ha) (Shape.slotModel ha).slotDt (Cert.rolesOf s).dim ow
      ((StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).word
        (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)))
      (fun l => ∑ c : Fin (Cert.layOf s).P, (StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).val
        (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) c.val 0 l) := by
    refine ⟨gcol ≫ ι, Spaces.Words.Generated.comp hgcol hι, fun l hl' => ?_⟩
    have hn : wordNum (Cert.rolesOf s).dim
        ((StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).word
          (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh))) l <
        (Shape.slotModel ha).r.osz (Spaces.Words.real (Spaces.Words.gl (Shape.slotModel ha).R
          (Shape.slotModel ha).D) (rt.bw (wordRem s (Cert.layOf s)))) := by
      rw [hsz']; exact wordNum_lt hl'
    let y := (rt.benc (Shape.slotModel_evenFlat ha hs hok.nsym) (wordRem s (Cert.layOf s))
      (fun _ => Equiv.refl _)).symm ⟨_, hn⟩
    have hy : fl y = l := by
      refine wordNum_inj (hvl y) hl' ?_
      rw [← hbe y]
      exact congrArg Fin.val (Equiv.apply_symm_apply _ _)
    show _ = (Shape.slotModel ha).r.read (gcol ≫ ι) (wordNum (Cert.rolesOf s).dim _ l) 0
    rw [Cert.read_comp_fid_left ht gcol ι hιr (hsw.trans hsz'.symm)]
    have e1 : wordNum (Cert.rolesOf s).dim
        ((StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).word
          (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh))) l =
        ((rt.benc (Shape.slotModel_evenFlat ha hs hok.nsym) (wordRem s (Cert.layOf s)) (fun _ => Equiv.refl _) y :
          Fin _) : ℕ) := by
      rw [hbe y, hy]
      rfl
    rw [e1]
    refine Eq.trans ?_ ((hst () y).symm.trans (hgv () y))
    clear_value y
    subst hy
    exact (Fintype.sum_equiv (finCongr hk) _ _ fun c => rfl).symm
  have hlen : ∀ l, Valid (Cert.rolesOf s).dim
      ((StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).word
        (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh))) l →
      l.length = (T.legs ++ g.legs).length := by
    intro l hl'
    rw [← hl'.length_eq]
    show (T.toStrand.word (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) ++
      (g.toStrand.word (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) ++ [])).length = _
    rw [view_word, view_word, CTree.word_toStrand, CTree.word_toStrand, List.append_nil, List.length_append,
      List.length_append, CTree.legs_length _ T hTw, CTree.legs_length _ g hgw]
  have hgen' := hgen.ext' fun l hl' => by
    show _ = star (closedState ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) T g (T.legs ++ g.legs) l)
    rw [closedState_eq_copy _ _ T g hTw hgw hnd l (hlen l hl'), star_sum]
    exact Finset.sum_congr rfl fun c _ => view_tree _ _ _ _ _
  have hw : (StrandTree.copy (.cons T.toStrand (.cons g.toStrand .nil))).word
      (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) =
      T.word ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) ++
        g.word ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh) := by
    show T.toStrand.word (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) ++
      (g.toStrand.word (viewKit ((kitOf s (Cert.layOf s) A (Cert.rolesOf s)).strand sh)) ++ []) = _
    rw [view_word, view_word, CTree.word_toStrand, CTree.word_toStrand, List.append_nil]
  exact hw ▸ hgen'

/-- **Closed trees are plane** at a passing certificate (Theorem 42.1; its row is allowed by Lemma 14.22): for every
shore, the
state of a closed tree read against its contour on the dual of its word is the reading of a generated state. -/
theorem closedPlane_cert {c : SheetCode} {cc : Option CycCode} {s : Shape} {A : ℕ → FM} {L : List ℝ}
    (hv : Cert.evenValid Cert.moreQ c cc s = true) (hlits : (evenAug s (Cert.layOf s)).Lits L A)
    (hex : (evenAug s (Cert.layOf s)).Extra A) (ha : (evenAug s (Cert.layOf s)).ActionChecks A)
    (hD : (Shape.slotModel ha).slotDt.Matches) (hl : (Shape.slotModel ha).ListedChecksAt (Shape.slotModel ha).slotDt)
    (hs : ScalarRef (evenAug s (Cert.layOf s)) A) (hok : Cert.LayOK s (Cert.layOf s)) (hpos : 0 < s.nrem) :
    ClosedPlane (kitOf s (Cert.layOf s) A (Cert.rolesOf s)) (List.range (Cert.rolesOf s).letters.length)
      (decsOf (Cert.rolesOf s)) (planeOf hv hlits hex ha hD hl hs hok hpos) := by
  intro sh T g hTw hgw hTd hgd hTl hgl hnd
  have hvG := Cert.evenValid_moreG_of_moreQ hv
  have hPc := Cert.pcLaws_of_moreP (Cert.evenValid_moreP_of_moreG hvG) hlits hex
  have hlt : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length → (Cert.pRolesOf s).rem a < s.nrem :=
    fun a ha' => (hPc.rem a.1 ha' a.2).1
  have ht := Shape.slotModel_trivFlat ha hs hok.nsym
  have hrem : ∀ a : Letter, a.1 < (Cert.rolesOf s).letters.length →
      (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a).val = (Cert.pRolesOf s).rem a :=
    fun a ha' => certRemF_val (hlt a ha')
  have hsz := cert_letter_sizes (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) hrem
    (fun a ha' => (hPc.rem a.1 ha' a.2).2) ht hok.nsym hok.kdim
  have hc := certLetterCups (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos) hrem hlt
    (fun a ha' => (hPc.rem a.1 ha' a.2).2) hD hl ht hok.nsym hok.kdim (Cert.ogLaws_of_moreG hvG hlits hex)
  have hcore := closedState_lgen hv hlits hex ha hD hl hs hok
    (ow := fun a => .letter (.inr (certRemF s (Cert.layOf s) (Cert.pRolesOf s) hpos a)))
    (fun a ha' o ho => congrArg (fun o => Spaces.Word.letter (Sum.inr o)) (Fin.ext ((hrem a ha').trans ho.symm)))
    sh hTw hgw hTd hgd hTl hgl hnd
  exact genState_bend ht hsz hc hcore.gen_state

end SymPlGH.Decision.Even.Open
