module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedExpansion
public import SymPlGH.Paper.Section14RecordPlusRunsFormCompRuns
public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeLegs
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2RotBase

/-!
# The runs of a stored form after a placed cup (Lemma 14.39, the stored forms)

A cup placed on the map of a stored form and on its node at the same letter (`placeCup` on both) takes their
expansions `Em`, `Ec` to `Em ; Q` and `Ec ; Q` with the same part `Q`, the identities around the cup
(`cupStepM`), since the map and the node have the same target items (`nodeTagged_placeCup_src`). The part has no
joins, no crossings and no composites, so the runs of the new map follow those of the new node
(`formRunsE_placeCup`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **The expansion of a placed cup** with its items, the node reading the source `S`. -/
theorem plusAt_placeCup_src {R : Record} (hT : R.WellTyped K) {j p a n : ℕ}
    (he : R.exprs[j]? = some (.placeCup p a n)) (ha : a < j) {x : CExpr P.R.signature}
    (hx : Record.plusAt Cat (Cat.legTag R.program) K R a = some x) {S ta : List Item}
    (hla : R.exprLegs K a = some (S, ta)) :
    ∃ c₁ c₂, splitItems R.program n ta = some (c₁, c₂) ∧
      R.exprLegs K j = some (S, c₁ ++ [Item.node p false, Item.node p true] ++ c₂) ∧
      Record.plusAt Cat (Cat.legTag R.program) K R j = some (.comp x
        (Cat.cupStepM R.program (Cat.ports R.program c₁) (Cat.flatAddr R.program p, false) (Cat.ports R.program c₂))) := by
  obtain ⟨hj, hej⟩ := exprs_get_of_getElem? he
  obtain ⟨src, tgt, hlg, -⟩ := hT j hj
  have hlg' := hlg
  rw [exprLegs_eq K R j hj, hej] at hlg'
  simp only [ENode.legs, ha, ite_true, hla, Option.bind_some] at hlg'
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.mp hlg'
  simp only [Prod.mk.injEq] at hce
  refine ⟨c.1, c.2, hc, by rw [hlg, ← hce.1, ← hce.2], ?_⟩
  unfold Record.plusAt
  rw [PlusCatalogue.plusFrom_placeCup (Cat := Cat) (ws := R.program) (Cat.legTag R.program) K (R.exprLegs K) R.exprs hj hej ha]
  unfold Record.plusAt at hx
  rw [hx]; simp [hla, hc]

theorem compPairs_idPorts (ws W : WordProgram) : ∀ (ps : List (ℕ × Bool)) (o : ℕ),
    compPairs W (Cat.idPorts ws ps) o = []
  | [], _ => rfl
  | [_], _ => rfl
  | p :: q :: ps, o => by
      simp only [PlusCatalogue.idPorts, compPairs, List.nil_append]
      exact compPairs_idPorts ws W (q :: ps) _

theorem compPairs_cupStepM (ws W : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool))
    (o : ℕ) : compPairs W (Cat.cupStepM ws A y B) o = [] := by
  simp only [PlusCatalogue.cupStepM, compPairs, compPairs_idPorts, List.nil_append]

theorem leaves_cupStepM_noTable (ws : WordProgram) (A : List (ℕ × Bool)) (y : ℕ × Bool) (B : List (ℕ × Bool)) :
    ∀ e ∈ leavesFrom (Cat.cupStepM ws A y B) 0, ∀ l s t, e.2 ≠ CExpr.table l s t := by
  intro e he l s t h
  simp only [PlusCatalogue.cupStepM, leavesFrom, List.mem_append, List.mem_singleton] at he
  rcases he with he | he | he
  · obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat ws A 0 e he
    rw [hw] at h; cases h
  · rw [he] at h; cases h
  · obtain ⟨w, hw⟩ := PlusCatalogue.leavesFrom_idPorts_tables Cat ws B _ e he
    rw [hw] at h; cases h

variable {Cat K}

/-- **The runs of a stored form after a cup placed on its map and on its node**: `r'` has the program of `r` and the
expressions of `r` followed by the placed cups on the map (at `fm'.map`) and on the node (at `fm'.node`) of `fm`. The
facts asked beyond the old runs are those of the record after the cup: its shared leaves, the occurrences of shared
leaves in the identities around the cup, and the codes of the other contents. -/
theorem formRunsE_placeCup {letters : List ℕ} (hCat : Cat.FlatRename) (hK : K.DetachedLocal) {r r' : Record}
    (hS : StageInv K letters r) (hcov : r.Covered Cat K) (hl : Cat.WordsListed r.program)
    (hold : Cat.OldWords r.program) {fm fm' : BVForm} (hfm : fm ∈ r.forms) (hmap : fm.map < r.exprs.length)
    (hnode : fm.node < r.exprs.length) {p pos : ℕ} (hp : r'.program = r.program)
    (he : r'.exprs = r.exprs ++ [.placeCup p fm.map pos, .placeCup p fm.node pos])
    (hm' : fm'.map = r.exprs.length) (hn' : fm'.node = r.exprs.length + 1) (hT' : r'.WellTyped K)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (H : Record.FormRunsE Cat K r fm back fwd bBack bFwd NewM NewC)
    (hsh : ∀ q, Record.SharedLeaf K r' q ↔ Record.SharedLeaf K r q)
    (hQsh : ∀ tgt c₁ c₂, r.exprLegs K fm.node = some ([], tgt) → splitItems r.program pos tgt = some (c₁, c₂) → ∀ q, Record.SharedLeaf K r q → ∀ p' x,
      ¬ OccLetter (Cat.plusProgram r.program)
        (Cat.cupStepM r.program (Cat.ports r.program c₁) (Cat.flatAddr r.program p, false) (Cat.ports r.program c₂))
        (Cat.flatAddr r.program q) p' x)
    (hcodes : ∀ f < r'.faces.length, Record.faceContent r' f ≠ fm'.node → ∃ f₀ < r.faces.length,
      Record.faceContent r f₀ ≠ fm.node ∧ markers (Record.nodeTagged Cat K r' (Record.faceContent r' f)) =
        markers (Record.nodeTagged Cat K r (Record.faceContent r f₀))) :
    Record.FormRuns Cat K r' fm' := by
  obtain ⟨src, tgt, hln, hlm⟩ := hS.formItems fm hfm
  have hext : r.Extends r' := ⟨⟨[], by rw [hp, List.append_nil]⟩, ⟨_, he⟩⟩
  have hgrow : ∀ {c : ℕ}, c < r.exprs.length → Record.nodeTagged Cat K r' c = Record.nodeTagged Cat K r c :=
    fun hc => nodeTagged_grow_same Cat K hCat hK hS.backward hS.typed hS.exprsBelow hS.exprBackward hcov hp ⟨_, he⟩ hc
  have hlegs : ∀ {c : ℕ}, c < r.exprs.length → r'.exprLegs K c = r.exprLegs K c := fun hc =>
    (plusAt_old Cat K hCat hK hS hcov hl hold hext hc).2
  have hplus : ∀ {c : ℕ}, c < r.exprs.length →
      Record.plusAt Cat (Cat.legTag r'.program) K r' c = some (Record.nodeTagged Cat K r c) := by
    intro c hc
    obtain ⟨x, hx⟩ := (plusAt_old Cat K hCat hK hS hcov hl hold hext hc).1
    rw [hx, ← hgrow hc, nodeTagged_of_plusAt Cat K hx]
  have g0 : r'.exprs[r.exprs.length]? = some (.placeCup p fm.map pos) := by
    rw [he, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have g1 : r'.exprs[r.exprs.length + 1]? = some (.placeCup p fm.node pos) := by
    rw [he, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; rfl
  obtain ⟨c₁, c₂, hc, -, hpm⟩ := plusAt_placeCup_src Cat K hT' g0 hmap (hplus hmap) (by rw [hlegs hmap]; exact hlm)
  obtain ⟨d₁, d₂, hd, -, hpn⟩ := plusAt_placeCup_src Cat K hT' g1 (by omega) (hplus hnode)
    (by rw [hlegs hnode]; exact hln)
  rw [hc] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  obtain ⟨rfl, rfl⟩ := hd
  have em := nodeTagged_of_plusAt Cat K hpm
  have en := nodeTagged_of_plusAt Cat K hpn
  rw [hp] at em en hc
  set Q := Cat.cupStepM r.program (Cat.ports r.program c₁) (Cat.flatAddr r.program p, false) (Cat.ports r.program c₂)
  have hmk := markers_noLegs (Cat := Cat) hK hS.backward hS.exprsBelow (more := [])
    (by rw [hp, List.append_nil]) he (by intro e he; simp at he; rcases he with rfl | rfl <;> trivial)
  obtain ⟨back', fwd', bBack', bFwd', NewM', NewC', H'⟩ := formRunsE_comp (Cat := Cat) (K := K) (r := r) (r' := r')
    (fm := fm) (fm' := fm') Q H hp
    (by rw [hm', em])
    (by rw [hn', en])
    (fun o x y φ => PlusCatalogue.runJoins_cupStepM _ _ _ _ o x y φ)
    (leaves_cupStepM_noTable Cat r.program _ _ _)
    (fun o => compPairs_cupStepM Cat r.program _ _ _ _ o)
    hmk.1 hmk.2.1 hmk.2.2 hsh
    (hQsh tgt c₁ c₂ hln hc)
    hcodes
  exact ⟨back', fwd', bBack', bFwd', NewM', NewC', H'⟩

end SymPlGH.Paper.Section14Record
