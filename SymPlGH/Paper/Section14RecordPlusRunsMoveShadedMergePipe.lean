module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeItems
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedRunsPreMerge
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedBare
public import SymPlGH.Paper.Section14RecordMoveM2InvCloseStage
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedCovered
public import SymPlGH.Paper.Section14RecordPlusRunsEntranceLabelTrace

/-!
# The last steps of the merged content of the shaded bigon as a row (Lemma 14.9(a), proof of Lemma 14.23)

After the juxtaposition the pipeline of the merged content (`Record.sbPipe`) rotates its content past items, one
rotation for each item, and closes it at each removed crossing (`Record.sbCloses`). In a well-typed record extending
the pipeline, each rotation past an item reads the letters of an item of the reading at the head and moves it to the
back (`Record.sbRotRun`), and each closing takes out the near side and then the far side of its crossing, next to
each other in the reading (`SbMergeCloses`, `Record.sbCloseRun`): a row of steps on the target items and the reading
(`MgItemsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- **The removed crossings close at their sides in the reading**: for each, in order, the reading has its near
side and then its far side next to each other, no other item naming its key, the crossing standing in the record;
the next crossing in the reading without the two sides. -/
def SbMergeCloses (s : Record) : List (ℕ × ℕ × Bool) → List RItem → Prop
  | [], _ => True
  | (key, p, _) :: rest, X => ∃ N C : List RItem, X = N ++ ⟨key, some false, p⟩ :: ⟨key, some true, p⟩ :: C ∧
      (∀ x ∈ N, x.key ≠ key) ∧ (∀ x ∈ C, x.key ≠ key) ∧ (key, p) ∈ Record.crossingItems s ∧
      SbMergeCloses s rest (N ++ C)

/-- Two readings with the same keys and nodes, item by item. -/
def ItemsMatch (X Y : List RItem) : Prop := List.Forall₂ (fun a b => a.key = b.key ∧ a.node = b.node) X Y

theorem ItemsMatch.split : ∀ {N L Y : List RItem}, ItemsMatch (N ++ L) Y →
    ∃ N' L', Y = N' ++ L' ∧ ItemsMatch N N' ∧ ItemsMatch L L'
  | [], L, Y, h => ⟨[], Y, rfl, .nil, h⟩
  | a :: N, L, Y, h => by
    cases h with
    | cons hab h' =>
      obtain ⟨N', L', rfl, h1, h2⟩ := ItemsMatch.split h'
      exact ⟨_ :: N', L', rfl, .cons hab h1, h2⟩

theorem ItemsMatch.key_of : ∀ {X Y : List RItem}, ItemsMatch X Y → ∀ y ∈ Y, ∃ x ∈ X, x.key = y.key
  | [], [], .nil, y, hy => by simp at hy
  | _ :: _, _ :: _, .cons hab h, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab.1⟩
    · obtain ⟨x, hx, he⟩ := ItemsMatch.key_of h y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

theorem ItemsMatch.len {s : Record} {ws : WordProgram} (hws : ∃ more, s.program = ws ++ more) :
    ∀ {X Y : List RItem}, ItemsMatch X Y → (∀ y ∈ Y, y.node < ws.length) →
      sbItemsLen ws Y = (X.flatMap s.itemWord).length
  | [], [], .nil, _ => rfl
  | a :: X, b :: Y, .cons hab h, hY => by
    have ih := ItemsMatch.len hws h (fun y hy => hY y (List.mem_cons_of_mem _ hy))
    unfold sbItemsLen at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [ih, itemWord_length_rs, hab.2]
    obtain ⟨more, hm⟩ := hws
    rw [hm, word_prefix _ _ _ (hY b List.mem_cons_self)]

theorem ItemsMatch.append : ∀ {X Y X' Y' : List RItem}, ItemsMatch X Y → ItemsMatch X' Y' → ItemsMatch (X ++ X') (Y ++ Y')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons hab h, h' => .cons hab (ItemsMatch.append h h')

section Steps

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen)

/-- **The node of a closing of a found content.** -/
theorem Record.sbClose_node {pr : Record} {fi : ℕ} (hF : pr.Found fi) (hfi : fi < pr.faces.length) (pos p : ℕ)
    (dual : Bool) :
    (pr.sbClose fi pos p dual).contentOf fi = pr.exprs.length + 1 ∧
      (pr.sbClose fi pos p dual).exprs[pr.exprs.length + 1]? =
        some (.close (pr.contentOf fi) pos (if dual then pr.program.length else p)) := by
  set r₀ : Record := if dual then { pr with program := pr.program ++ [.dual p] } else pr with hr₀
  have hc : r₀.contentOf fi = pr.contentOf fi := by cases dual <;> rfl
  have hfo : r₀.formOfNode = pr.formOfNode := by cases dual <;> rfl
  have hex : r₀.exprs = pr.exprs := by cases dual <;> rfl
  have hfl : r₀.faces = pr.faces := by cases dual <;> rfl
  have e : pr.sbClose fi pos p dual = match r₀.formOfNode (r₀.contentOf fi) with
      | some fm =>
        ((r₀.pushExprs [.close fm.map pos (if dual then pr.program.length else p),
          .close fm.node pos (if dual then pr.program.length else p)]).setContent fi (r₀.exprs.length + 1)).setForm
          fm.node ⟨r₀.exprs.length + 1, fm.right, fm.left, r₀.exprs.length⟩
      | none => r₀ := rfl
  unfold Record.Found at hF
  rw [e, hc, hfo, hex]
  cases hfm : pr.formOfNode (pr.contentOf fi) with
  | none => rw [hfm] at hF; cases hF
  | some fm =>
    have hnode := Record.find?_node_eq hfm
    simp only
    refine ⟨?_, ?_⟩
    · show ((r₀.pushExprs _).setContent fi (pr.exprs.length + 1)).contentOf fi = _
      rw [Record.setContent_contentOf, if_pos ⟨rfl, by rw [pushExprs_faces, hfl]; exact hfi⟩]
    · show (r₀.pushExprs _).exprs[pr.exprs.length + 1]? = _
      rw [← hex, pushExprs_getElem? r₀ _ 1 _ rfl, hnode]

variable {R s : Record} (hT : R.WellTyped K) (hs : s.program = R.program)
include hT hs

/-- **The rotations past the items of the reading at its head** (see the head of the file). -/
theorem Record.sbRotRun : ∀ (A B : List RItem) (its : List Item) (pr : Record) (x : CExpr P.R.signature)
    (t : List Item), List.Forall₂ (fun it a => ∃ b, it = Item.node a.node b) its A →
    (∀ a ∈ A, a.node < pr.program.length) →
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found 0 → 0 < pr.faces.length →
    (Record.rotItems ops 0 its pr).Extends R →
    Record.ExpAt Cat K R (pr.contentOf 0) x t →
    ∃ ss x' t', MgItemsRun Cat s x t (A ++ B) ss x' t' (B ++ A) ∧
      Record.ExpAt Cat K R ((Record.rotItems ops 0 its pr).contentOf 0) x' t' ∧ ∀ st ∈ ss, st.close = none
  | [], B, [], pr, x, t, _, _, _, _, _, _, hx => ⟨[], x, t, by simpa using MgItemsRun.nil x t B, hx, by simp⟩
  | a :: A, B, it :: its, pr, x, t, .cons ⟨b, hb⟩ hA, hnode, hn, hF, hfi, hR, hx => by
    subst hb
    have h₁ := Record.FaceStepE.rotItemFace (Cat := Cat) (K := K) ops hn 0 (.node a.node b)
    have K₁ := Record.FaceKeep.rotItemFace (Cat := Cat) (K := K) ops hn hfi (.node a.node b)
    have hR' : (pr.rotItemFace ops 0 (.node a.node b)).Extends R :=
      (Record.FaceStepE.rotItems (Cat := Cat) (K := K) ops 0 its h₁.nodes).ext.trans_mg hR
    obtain ⟨hcon, hex⟩ := Record.rotItemFace_node ops hF hfi a.node b
    have hext : pr.Extends R := h₁.ext.trans_mg hR'
    have hlt : pr.contentOf 0 < pr.exprs.length + 4 := by
      have := Record.found_lt hn hF; omega
    obtain ⟨cY, cC, hsp, hl, hp⟩ := plusAt_rotate Cat K hT (hR'.getElem?_mg hex) hlt hx.1 hx.2
    have hword : (R.program.word a.node) = pr.program.word a.node := by
      obtain ⟨more, hm⟩ := hext.program
      rw [hm]; exact word_prefix _ _ _ (hnode a List.mem_cons_self)
    have hrot : RotItems Cat s.program (s.itemWord a).length t
        (some (Cat.ports R.program cY, Cat.ports R.program cC)) (cC ++ cY) := by
      rw [itemWord_length_rs, hs, hword]
      exact ⟨cY, cC, hsp, rfl, rfl, rfl⟩
    have hx' : Record.ExpAt Cat K R ((pr.rotItemFace ops 0 (.node a.node b)).contentOf 0)
        (Cat.rotE R.program x (Cat.ports R.program cY) (Cat.ports R.program cC)) (cC ++ cY) := by
      rw [hcon]; exact ⟨hp, hl⟩
    have hnode' : ∀ a' ∈ A, a'.node < (pr.rotItemFace ops 0 (.node a.node b)).program.length := by
      intro a' ha'
      obtain ⟨more, hm⟩ := h₁.ext.program
      rw [hm, List.length_append]
      have := hnode a' (List.mem_cons_of_mem _ ha'); omega
    obtain ⟨ss, x', t', hrun, hx'', hnone⟩ := Record.sbRotRun A (B ++ [a]) its _ _ _ hA hnode' h₁.nodes
      (K₁.found hF) (by rw [h₁.faces]; exact hfi) hR hx'
    refine ⟨⟨some (Cat.ports R.program cY, Cat.ports R.program cC), none, 0, 0⟩ :: ss, x', t', ?_, hx'',
      fun st hst => (List.mem_cons.mp hst).elim (fun h => by rw [h]) (fun h => hnone st h)⟩
    have hrun' : MgItemsRun Cat s (Cat.rotE s.program x (Cat.ports R.program cY, Cat.ports R.program cC).1
        (Cat.ports R.program cY, Cat.ports R.program cC).2) (cC ++ cY) ((A ++ B) ++ [a]) ss x' t' (B ++ a :: A) := by
      rw [hs]; simpa [List.append_assoc] using hrun
    exact .rot hrot hrun'

variable (hF : Cat.FlatCat) (hB : Backward R.program)
include hF hB

/-- **The closings at the removed crossings** (see the head of the file). -/
theorem Record.sbCloseRun (ws : WordProgram) (hws : ∃ more, R.program = ws ++ more) :
    ∀ (l : List (ℕ × ℕ × Bool)) (X its : List RItem) (pr : Record) (x : CExpr P.R.signature) (t : List Item),
    SbMergeCloses s l X → ItemsMatch X its → (∀ x ∈ its, x.node < ws.length) →
    (∀ e ∈ l, e.2.1 < ws.length) → (∃ more, pr.program = ws ++ more) →
    (∀ h ∈ pr.forms, h.node < pr.exprs.length) → pr.Found 0 → 0 < pr.faces.length →
    (Record.sbCloses ws 0 l its pr).Extends R →
    Record.ExpAt Cat K R (pr.contentOf 0) x t →
    ∃ ss x' t', MgItemsRun Cat s x t X ss x' t' (stubsFilter l X) ∧
      Record.ExpAt Cat K R ((Record.sbCloses ws 0 l its pr).contentOf 0) x' t' ∧
      ss.map MgStep.key = l.map Prod.fst ∧
      (∀ st ∈ ss, ∃ e ∈ l, st.key = e.1 ∧ st.node = e.2.1 ∧ ∃ tt, st.close = some tt ∧ ∃ p₀ : ℕ,
        tt.2.1 = (Cat.flatAddr R.program p₀, true) ∧ p₀ < R.program.length ∧
        (p₀ = e.2.1 ∧ e.2.2 = true ∨
          e.2.2 = false ∧ R.program[p₀]? = some (.dual e.2.1) ∧ pr.program.length ≤ p₀)) ∧
      ss.Pairwise (fun st st' => ∀ (tt tt' : List (ℕ × Bool) × (ℕ × Bool) × List (ℕ × Bool)) (p₁ p₂ : ℕ),
        st.close = some tt → st'.close = some tt' → tt.2.1 = (Cat.flatAddr R.program p₁, true) →
        tt'.2.1 = (Cat.flatAddr R.program p₂, true) → p₁ < R.program.length → p₂ < R.program.length →
        ws.length ≤ p₁ → p₁ ≠ p₂)
  | [], X, its, pr, x, t, _, _, _, _, _, _, _, _, _, hx => ⟨[], x, t, MgItemsRun.nil x t X, hx, rfl, by simp, .nil⟩
  | (key, p, inv) :: rest, X, its, pr, x, t, ⟨N, C, hX, hN, hC, hcr, hrest⟩, hm, hits, hl, ⟨mp, hmp⟩, hn, hFd, hfi,
      hR, hx => by
    subst hX
    -- the reading of the pipeline at the same places
    obtain ⟨N', l₁, rfl, hm₁, hmN⟩ := ItemsMatch.split hm
    obtain ⟨a', b', C', rfl, ⟨ha'k, ha'n⟩, ⟨hb'k, hb'n⟩, hmC⟩ : ∃ a' b' C', l₁ = a' :: b' :: C' ∧
        (key = a'.key ∧ p = a'.node) ∧ (key = b'.key ∧ p = b'.node) ∧ ItemsMatch C C' := by
      cases hmN with
      | cons h₁ hmN' =>
        cases hmN' with
        | cons h₂ hmC => exact ⟨_, _, _, rfl, h₁, h₂, hmC⟩
    have hN' : ∀ y ∈ N', y.key ≠ key := by
      intro y hy
      obtain ⟨z, hz, hzk⟩ := hm₁.key_of y hy
      rw [← hzk]; exact hN z hz
    have hC' : ∀ y ∈ C', y.key ≠ key := by
      intro y hy
      obtain ⟨z, hz, hzk⟩ := hmC.key_of y hy
      rw [← hzk]; exact hC z hz
    -- the place of the closing
    set pos := sbItemsLen ws ((N' ++ a' :: b' :: C').takeWhile fun it => decide (it.key ≠ key)) with hpos
    have hpos' : pos = (N.flatMap s.itemWord).length := by
      rw [hpos, takeWhile_split hN' ha'k.symm]
      exact ItemsMatch.len (by rw [hs]; exact hws) hm₁ (fun y hy => hits y (by simp [hy]))
    -- the node of the closing
    have hpw : p < ws.length := hl _ List.mem_cons_self
    have hpl : p < pr.program.length := by rw [hmp, List.length_append]; omega
    have h₁ := Record.FaceStepE.sbClose (Cat := Cat) (K := K) hn 0 pos p hpl (!inv)
    obtain ⟨hcon, hex⟩ := Record.sbClose_node hFd hfi pos p (!inv)
    have hrw : Record.sbCloses ws 0 ((key, p, inv) :: rest) (N' ++ a' :: b' :: C') pr =
        Record.sbCloses ws 0 rest ((N' ++ a' :: b' :: C').filter fun it => decide (it.key ≠ key))
          (pr.sbClose 0 pos p (!inv)) := rfl
    rw [hrw, filter_split hN' ha'k.symm hb'k.symm hC'] at hR ⊢
    have hR' : (pr.sbClose 0 pos p (!inv)).Extends R :=
      (Record.FaceStepE.sbCloses (Cat := Cat) (K := K) ws 0 rest (N' ++ C') h₁.nodes (fun e he =>
        lt_of_lt_of_le (by have := hl e (List.mem_cons_of_mem _ he); rw [hmp, List.length_append]; omega)
          h₁.ext.programLength_le)).ext.trans_mg hR
    have hext : pr.Extends R := h₁.ext.trans_mg hR'
    have hlt : pr.contentOf 0 < pr.exprs.length + 1 := by
      have := Record.found_lt hn hFd; omega
    obtain ⟨c₁, c₂, d₁, d₂, hs1, hs2, hw, hlc, hpc⟩ := plusAt_close Cat K hT (hR'.getElem?_mg hex) hlt hx.1 hx.2
    set p₀ := if !inv then pr.program.length else p with hp₀
    have hprog : (pr.sbClose 0 pos p (!inv)).program = if !inv then pr.program ++ [.dual p] else pr.program := by
      cases inv
      · exact sbClose_match_program ({ pr with program := pr.program ++ [.dual p] } : Record) 0 pos _
      · exact sbClose_match_program pr 0 pos p
    obtain ⟨more', hm''⟩ := hR'.program
    have hp₀R : p₀ < R.program.length := by
      rw [hm'', List.length_append, hprog]
      cases inv
      · simp [hp₀]; omega
      · simp only [hp₀, Bool.not_true]; simp; omega
    have hRp : R.program.word p = pr.program.word p := by
      obtain ⟨more, hm'⟩ := hext.program
      rw [hm']; exact word_prefix _ _ _ hpl
    -- the word of the node closed against
    have hwlen : (R.program.word p₀).length = (R.program.word p).length := by
      cases inv
      · simp only [hp₀, Bool.not_false, if_true]
        have e : R.program.word pr.program.length = WordNode.dualWord (pr.program.word p) := by
          rw [hm'', hprog]
          simp only [Bool.not_false, ↓reduceIte]
          rw [word_prefix _ _ _ (by simp), word_dual_snoc]
        rw [e, dualWord_length, hRp]
      · simp only [hp₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdual : inv = false → R.program[p₀]? = some (.dual p) := by
      intro hinv
      subst hinv
      simp only [hp₀, Bool.not_false, if_true]
      rw [hm'', hprog]
      simp
    have hcl : CloseItems Cat s.program (N.flatMap s.itemWord).length t
        (some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂)) (c₁ ++ d₂) := by
      rw [← hpos', hs]
      exact ⟨p₀, c₁, c₂, d₁, d₂, hp₀R, hs1, hs2, hw, rfl, rfl, rfl, rfl⟩
    have hab : ∀ p', (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂).2.1.1 =
        Cat.flatAddr s.program p' → p' < s.program.length →
        (s.itemWord ⟨key, some false, p⟩ ++ s.itemWord ⟨key, some true, p⟩).length =
          2 * (s.program.word p').length := by
      intro p' hpp hp'
      rw [hs] at hpp hp' ⊢
      have := flatAddr_inj hF hB p₀ hp₀R p' hp' hpp
      subst this
      rw [List.length_append, itemWord_length_rs, itemWord_length_rs, hs, hwlen]
      simp only; omega
    -- the rest of the closings
    have hx' : Record.ExpAt Cat K R ((pr.sbClose 0 pos p (!inv)).contentOf 0)
        (.comp x (Cat.capStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p₀, true)
          (Cat.ports R.program d₂))) (c₁ ++ d₂) := by
      rw [hcon]; exact ⟨hpc, hlc⟩
    obtain ⟨ss, x', t', hrun, hx'', hkeys, hstep, hpair⟩ := Record.sbCloseRun ws hws rest (N ++ C) (N' ++ C')
      (pr.sbClose 0 pos p (!inv)) _ _ hrest (ItemsMatch.append hm₁ hmC)
      (fun y hy => hits y (by simp at hy ⊢; tauto))
      (fun e he => hl e (List.mem_cons_of_mem _ he))
      (by obtain ⟨m', hm'⟩ := Record.sbClose_program pr 0 pos p (!inv); exact ⟨mp ++ m', by rw [hm', hmp,
        List.append_assoc]⟩) h₁.nodes (Record.found_sbClose hFd hfi pos p (!inv)) (by rw [h₁.faces]; exact hfi)
      hR hx'
    have hinfo : ∀ st ∈ (⟨none, some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂),
        key, p⟩ : MgStep) :: ss, ∃ e ∈ (key, p, inv) :: rest, st.key = e.1 ∧ st.node = e.2.1 ∧ ∃ tt,
          st.close = some tt ∧ ∃ p₀ : ℕ, tt.2.1 = (Cat.flatAddr R.program p₀, true) ∧ p₀ < R.program.length ∧
          (p₀ = e.2.1 ∧ e.2.2 = true ∨
            e.2.2 = false ∧ R.program[p₀]? = some (.dual e.2.1) ∧ pr.program.length ≤ p₀) := by
      intro st hst
      rcases List.mem_cons.mp hst with rfl | hst
      · refine ⟨(key, p, inv), List.mem_cons_self .., rfl, rfl, _, rfl, p₀, rfl, hp₀R, ?_⟩
        cases inv
        · exact .inr ⟨rfl, hdual rfl, by simp [hp₀]⟩
        · exact .inl ⟨by simp [hp₀], rfl⟩
      · obtain ⟨e, he, h1, h2, tt, h3, p₁, h4, h5, h6⟩ := hstep st hst
        refine ⟨e, List.mem_cons_of_mem _ he, h1, h2, tt, h3, p₁, h4, h5, ?_⟩
        rcases h6 with h6 | ⟨a1, a2, a3⟩
        · exact .inl h6
        · exact .inr ⟨a1, a2, le_trans h₁.ext.programLength_le a3⟩
    refine ⟨⟨none, some (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true), Cat.ports R.program d₂),
      key, p⟩ :: ss, x', t', ?_, hx'', by simp [hkeys], hinfo, ?_⟩
    · have hrun' : MgItemsRun Cat s (.comp x (Cat.capStepM s.program (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀,
          true), Cat.ports R.program d₂).1 (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true),
          Cat.ports R.program d₂).2.1 (Cat.ports R.program c₁, (Cat.flatAddr R.program p₀, true),
          Cat.ports R.program d₂).2.2)) (c₁ ++ d₂) (N ++ C) ss x' t' (stubsFilter rest (N ++ C)) := by
        rw [hs]; exact hrun
      have hsf : stubsFilter ((key, p, inv) :: rest) (N ++ ⟨key, some false, p⟩ :: ⟨key, some true, p⟩ :: C) =
          stubsFilter rest (N ++ C) := by
        rw [stubsFilter, filter_split hN rfl rfl hC]
      rw [hsf]
      exact .close hcr hcl hab hrun'
    · refine List.Pairwise.cons (fun st' hst' tt tt' p₁ p₂ h0 h' hy hy' hp₁ hp₂ hw => ?_) hpair
      cases h0
      have e₁ : p₁ = p₀ := flatAddr_inj hF hB p₁ hp₁ p₀ hp₀R (by simp only at hy; exact (Prod.mk.inj hy).1.symm)
      subst e₁
      obtain ⟨e', he', -, -, tt₂, h3, p₃, h4, h5, h6⟩ := hstep st' hst'
      rw [h'] at h3; cases h3
      have e₂ : p₂ = p₃ := flatAddr_inj hF hB p₂ hp₂ p₃ h5 (by rw [hy'] at h4; exact (Prod.mk.inj h4).1)
      subst e₂
      cases inv
      · -- a closing against a new dual
        have hp1 : p₀ = pr.program.length := by simp [hp₀]
        have hlen' : (pr.sbClose 0 pos p (!false)).program.length = pr.program.length + 1 := by
          rw [show (pr.sbClose 0 pos p (!false)).program = pr.program ++ [.dual p] from hprog]; simp
        rcases h6 with ⟨rfl, -⟩ | ⟨-, -, a3⟩
        · have := hl e' (List.mem_cons_of_mem _ he')
          rw [hmp, List.length_append] at hp1; omega
        · rw [hlen'] at a3; omega
      · simp only [hp₀, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hw
        omega
