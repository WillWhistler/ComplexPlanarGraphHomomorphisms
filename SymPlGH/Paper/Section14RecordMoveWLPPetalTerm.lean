module

public import SymPlGH.Paper.Section14RecordMoveWLPWordAlign
public import SymPlGH.Paper.Section14RecordMoveWBTermForm
public import SymPlGH.Paper.Section14RecordMoveWLPRelift

/-!
# The petal reads the state of the term of the aligned bigon (Lemma 14.11, Lemma 14.20(a))

When the record describes the stripped state, a sound form whose node agrees with the content of the bigon rotated
by the items before the near side of `U`, and whose string is the dual of the string of the stack followed by the word
of the interval, has a term whose state the petal reads at its valid index lists, read from the cut just before the
stack of `P_i` (`wlp_petal_term`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Decision.Even.Open
open SymPlGH.Paper.Section14OpenUnmarked

section Bigon

variable {Kt : OpenKit} {letters : List ℕ} {decs : Bool → List ℕ}
  {PM : SymPlGH.Decision.Even.PlaneMaps Kt.dim ℂ} {Dt : Type} [Fintype Dt] [DecidableEq Dt] {c : OState Dt}
  (inv : StateInv Kt letters decs PM c) {pl : LeafPlan Dt} (dat : LeafData Kt decs c pl)

include inv dat in
/-- **The petal reads the state of the term of the aligned bigon.** -/
theorem wlp_petal_term {K : RecordKit} {r : Record} {nm : Naming} (e : Dt ≃ Fin r.graph.count)
    (hD : DenotesE Kt K r nm e c.strip) (hI : StageInv K letters r) (hT : LeafTrees r (e pl.d).val)
    {U : Option (ℕ × ℕ × Bool)} {cz : ℕ} {th : RForest}
    (hs : hubSplit (r.vertexTreeAt (r.graph.leafR₂ (e pl.d).val)) = some (U, cz, th))
    (hFU : LeafFaces r (e pl.d).val U) (hdout : (e pl.d).val ∉ r.outerDarts)
    (hdim : K.A.dim = Kt.dim) {s₁ : Record} {f₁ : BVForm} {wire : ℕ → Letter} {vac : Letter → ℕ → ℂ}
    (hcl : FormClause K Kt s₁ f₁) (hR : ∀ N, f₁.right = some N → BaseIsVac K wire vac N)
    (hL : ∀ N, f₁.left = some N → BaseIsVac K wire vac N)
    (hag : (nodeValue K s₁ f₁.node).Agree (NVal.rotateOut
      (itemsString r.program ((r.bigonPre (e pl.d).val).map r.wlpItemPair)).length
      (nodeValue K r (r.faceWith (e pl.d).val).2.2)))
    (htgt : (nodeValue K s₁ f₁.node).tgt =
      WordNode.dualWord (Decision.Even.Open.stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl)) :
    ∀ w ∈ c.whites, w.ds = [c.lpR₂ pl, pl.d] → ∀ l,
      Valid K.A.dim ((itemLegs (c.strip.deco.reading [c.lpR₂ pl, pl.d])).map c.ltr) l →
        c.lpTermMap Kt vac pl (formTerm K s₁ wire f₁) l = w.R l := by
  intro w hw hwd l hl
  -- the white face is the petal
  have hwP : w = ⟨[c.lpR₂ pl, pl.d], pl.petal⟩ := by
    rw [dat.whites] at hw
    rcases List.mem_cons.mp hw with h | h
    · exact h
    · exact absurd (by rw [hwd]; simp : pl.d ∈ w.ds) (LeafData.d_not_rest dat inv h)
  subst hwP
  obtain ⟨hU, hnear, hIntLegs⟩ := wlp_bigon_state_legs inv dat e hD hI hT hs hFU hdout
  obtain ⟨A, hFR, hAP⟩ := wlp_bigon_reading inv dat e hD hI hT hs hFU hdout
  obtain ⟨-, ⟨-, -, -, -, -, -, -, ⟨outer, inner, hrf, -, ws, hwp, hwf⟩⟩, -, -, -, -⟩ := hD
  set F := r.faceWith (e pl.d).val with hFdef
  set P := r.bigonPre (e pl.d).val
  -- the record face matching the petal
  have hFin : F ∈ inner := by
    have hm := hFU.bigon.1
    rw [hrf] at hm
    rcases List.mem_cons.mp hm with h | h
    · exfalso
      apply hdout
      rw [Record.outerDarts, hrf, List.headD_cons, ← h]
      exact hFU.bigon.2
    · exact h
  obtain ⟨w', hw', hf⟩ := forall₂_exists_of_mem_left hwf F hFin
  have hdw : pl.d ∈ w'.ds := by
    obtain ⟨-, j, t, hds, -⟩ := hf
    rw [hds, List.mem_rotate, dartsOf_mem_iff]
    exact hFU.bigon.2
  have hw'P : w' = ⟨[c.lpR₂ pl, pl.d], pl.petal⟩ := by
    have hw'' : w' ∈ c.whites := hwp.subset hw'
    rw [dat.whites] at hw''
    rcases List.mem_cons.mp hw'' with h | h
    · exact h
    · exact absurd hdw (LeafData.d_not_rest dat inv h)
  rw [hw'P] at hf
  obtain ⟨-, j, t, -, hrd, hval⟩ := hf
  -- the legs of the petal
  set Q := itemLegs (c.strip.deco.reading [c.lpR₂ pl, pl.d]) with hQ
  have hQ₁ : Q = intervalLegs (c.lpInterval pl) ++ stackFirst pl.ps := by
    rw [hQ, show c.strip.deco = c.deco.stripSeg from rfl, Deco.stripSeg_reading, itemLegs_filter_notMark,
      dat.petal_reading inv]
  have hQ₂ : Q = (readingLegs r.program nm (Record.faceReading F)).rotate t := by
    rw [hQ, show c.strip.deco.reading [c.lpR₂ pl, pl.d] = c.strip.frame.dc.reading [c.lpR₂ pl, pl.d] from rfl, hrd,
      ← List.map_rotate, itemLegs_map_inl]
  set LP := readingLegs r.program nm P
  set LA := readingLegs r.program nm A
  have hLF : readingLegs r.program nm (Record.faceReading F) = LP ++ LA := by rw [hFR, readingLegs_app_fuse]
  have hLAP : LA ++ LP = stackFirst pl.ps ++ intervalLegs (c.lpInterval pl) := by
    rw [← readingLegs_app_fuse, hAP, readingLegs_app_fuse, hU, hnear, hIntLegs]
  set k := (intervalLegs (c.lpInterval pl)).length with hk
  have hnd : Q.Nodup := by
    rw [hQ₁]
    exact List.nodup_append_comm.mp (List.nodup_append.mp (dat.del_nodup inv)).2.1
  have hln : l.length = Q.length := by
    have := List.Forall₂.length_eq hl
    rw [List.length_map] at this
    exact this.symm
  -- the rotations close up
  have hper : Q.rotate (k + LA.length + t) = Q := by
    have e₁ : Q.rotate k = LA ++ LP := by rw [hQ₁, hLAP, hk, List.rotate_append_length_eq]
    have e₂ : (LA ++ LP).rotate LA.length = LP ++ LA := List.rotate_append_length_eq _ _
    rw [← List.rotate_rotate, ← List.rotate_rotate, e₁, e₂, ← hLF, ← hQ₂]
  have hlper : l.rotate (k + LA.length + t) = l := by
    rcases (hnd.rotate_eq_self_iff).mp hper with h | h
    · rw [← List.rotate_mod, hln, h, List.rotate_zero]
    · rw [h] at hln
      rw [List.eq_nil_of_length_eq_zero hln]
      rfl
  -- the term
  have hkl : k ≤ l.length := by rw [hln, hQ₁, List.length_append]; omega
  have hz : l.drop k ++ l.take k = l.rotate k := (List.rotate_eq_drop_append_take hkl).symm
  obtain ⟨-, hrdS⟩ := inv.stack_first dat.mem_h
  have hQk : (Q.map c.ltr).rotate k =
      WordNode.dualWord (Decision.Even.Open.stackWord pl.ps) ++ intervalWord Kt (c.lpInterval pl) := by
    rw [← List.map_rotate, hQ₁, hk, List.rotate_append_length_eq, List.map_append, (stack_sides_read hrdS).1,
      dat.intervalWord_eq inv]
    rfl
  have hzv : Valid Kt.dim (nodeValue K s₁ f₁.node).tgt (l.rotate k) := by
    rw [htgt, ← hdim, ← hQk]; exact valid_rotate hl k
  have hFL : readingLegs r.program nm (Record.faceReading F) = Q.rotate (k + LA.length) := by
    have e₁ : Q.rotate k = LA ++ LP := by rw [hQ₁, hLAP, hk, List.rotate_append_length_eq]
    rw [← List.rotate_rotate, e₁, List.rotate_append_length_eq, hLF]
  have hlen₁ : (nodeValue K r F.2.2).tgt.length = LP.length + LA.length := by
    rw [content_tgt_length_wlp hI.typed hI.contentItems nm hFU.bigon.1, hLF, List.length_append]
  have hmP : (itemsString r.program (P.map r.wlpItemPair)).length = LP.length :=
    itemsString_length_legs r.program nm P
  have hzl : (l.rotate k).length = (nodeValue K s₁ f₁.node).tgt.length :=
    List.Forall₂.length_eq hzv |>.symm
  show (formTerm K s₁ wire f₁).state Kt.dim vac (l.drop k ++ l.take k) = pl.petal l
  rw [hz, ← formTerm_state hdim hcl hR hL _ hzv, hag.2.2 _ [] hzl]
  show (nodeValue K r F.2.2).f ((l.rotate k).drop ((nodeValue K r F.2.2).tgt.length -
    (itemsString r.program (P.map r.wlpItemPair)).length) ++ (l.rotate k).take ((nodeValue K r F.2.2).tgt.length -
    (itemsString r.program (P.map r.wlpItemPair)).length)) [] = _
  rw [hlen₁, hmP, show LP.length + LA.length - LP.length = LA.length by omega]
  have hLAle : LA.length ≤ (l.rotate k).length := by
    rw [List.length_rotate, hln, hQ₁, List.length_append]
    have : (LA ++ LP).length = (stackFirst pl.ps ++ intervalLegs (c.lpInterval pl)).length := by rw [hLAP]
    simp only [List.length_append] at this
    omega
  rw [← List.rotate_eq_drop_append_take hLAle, List.rotate_rotate]
  have hv' : Valid K.A.dim ((readingLegs r.program nm (Record.faceReading F)).map c.strip.ltr)
      (l.rotate (k + LA.length)) := by
    rw [hFL, List.map_rotate]; exact valid_rotate hl _
  have := hval _ hv'
  rw [List.rotate_rotate, hlper] at this
  exact this.symm

end Bigon

end SymPlGH.Paper.Section14Record
