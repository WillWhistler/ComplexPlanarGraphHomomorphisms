module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedMergeRuns

/-!
# The chains of a node written by a closing (Theorem 14.10, `The diagram`; proof of Lemma 14.23)

A node `q` from `n₀` on that occurs neither in the other faces of the merged record, nor at a side, nor in the two old
contents, nor in a port of their targets, occurs in the merged content only at the bend of a closing whose port reads
it (`Record.MergeRun.new_toCap`): every occurrence there is inherited from a bend or chained to the target, and the
target reads none. When the bends reading `q` are one, any two occurrences of `q` in the merged record are chained
(`Record.MergeRun.newChains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

set_option hygiene false in
local notation "XB" => Record.nodeTagged Cat K r (Record.faceContent r fB)
set_option hygiene false in
local notation "XD" => Record.nodeTagged Cat K r (Record.faceContent r fD)

/-- The ports after a row of steps are ports before it. -/
theorem mem_mgRunPorts {ws : WordProgram} : ∀ {ss : List MgStep} {W : List (ℕ × Bool)} {w : ℕ × Bool},
    MgRunFits Cat ws ss W → w ∈ mgRunPorts ss W → w ∈ W
  | [], _, _, _, h => h
  | s :: ss, W, w, hf, h => by
    have h1 := mem_mgRunPorts (ss := ss) hf.2 h
    unfold MgStep.ports at h1
    have h2 : w ∈ rotOPorts s.rot W := by
      cases hc : s.close with
      | none => rw [hc] at h1; exact h1
      | some t =>
        rw [hc] at h1
        obtain ⟨M, hM, -⟩ := hf.1.2 t hc
        simp only [closeOPorts] at h1
        rw [hM]; simp only [List.mem_append] at h1 ⊢; tauto
    cases hr : s.rot with
    | none => rw [hr] at h2; exact h2
    | some YC =>
      rw [hr] at h2
      rw [hf.1.1 YC hr]
      simp only [rotOPorts, List.mem_append] at h2 ⊢; tauto

section New

variable {r R : Record} {fB fD mF n₀ : ℕ} {ss : List MgStep} {WB WD : List (ℕ × Bool)}
  (h : Record.MergeRun Cat K r R fB fD mF ss WB WD) (ho : Record.MergeRunOccs Cat K r R fB fD mF ss n₀ WB WD)
include h ho

/-- **An occurrence of a node absent from the old contents is chained to a bend reading it.** -/
theorem Record.MergeRun.new_toCap {q : ℕ} (hq : q < r.program.length) (hn : 0 < Record.itemLen Cat r q)
    (hXB : ∀ X, ¬ OccAtO Cat r.program XB 0 (Cat.flatAddr r.program q) X)
    (hXD : ∀ X, ¬ OccAtO Cat r.program XD 0 (Cat.flatAddr r.program q) X)
    (hW : ∀ w ∈ WB ++ WD, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = [])
    {X : OccBlock} (hX : OccAtO Cat r.program (sbmE Cat r.program XB XD ss) 0 (Cat.flatAddr r.program q) X) :
    ∃ ss₁ s ss₂ t kd, ss = ss₁ ++ s :: ss₂ ∧ s.close = some t ∧
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 ∧
      ChainO Cat r.program (sbmE Cat r.program XB XD ss) 0 (Cat.flatAddr r.program q) X
        (shiftB (mgRunShift Cat r.program ss₂) (capBlock (Cat := Cat) (ws := r.program)
          (Cat.rotO r.program s.rot (mgRunE Cat r.program ss₁ (.tensor XB XD))) t.1 kd)) := by
  rcases h.fresh ho hq hn X hX with ⟨B', hI, hch⟩ | ⟨L, w, R', kd, TB, ht, -⟩
  · rcases mgRunInh_cases hI with ⟨B₀, hB₀, -⟩ | ⟨ss₁, s, ss₂, t, kd, hss, hts, hkd, rfl⟩
    · rcases hB₀ with hB₀ | ⟨B₁, hB₁, -⟩
      · exact (hXB _ hB₀).elim
      · exact (hXD _ hB₁).elim
    · exact ⟨ss₁, s, ss₂, t, kd, hss, hts, hkd, hch⟩
  · exfalso
    have hw : w ∈ mgRunPorts ss (WB ++ WD) := by rw [ht.1]; simp
    have := ht.2.1
    rw [hW w (mem_mgRunPorts h.fits hw)] at this
    exact absurd this List.not_mem_nil

/-- **The chains of a node absent from the old diagram** (see the head of the file). -/
theorem Record.MergeRun.newChains {q : ℕ} (hqR : q < R.program.length) (hn : 0 < Record.itemLen Cat r q)
    (hA : ∀ f < R.faces.length, f ≠ mF → ∀ X,
      ¬ OccAt (Cat.plusProgram R.program) (Record.nodeTagged Cat K R (Record.faceContent R f)) (Cat.flatAddr R.program q) X)
    (hS : ∀ κ c sd, ¬ Record.SideOcc Cat R q κ c sd)
    (hXB : ∀ X, ¬ OccAtO Cat r.program XB 0 (Cat.flatAddr r.program q) X)
    (hXD : ∀ X, ¬ OccAtO Cat r.program XD 0 (Cat.flatAddr r.program q) X)
    (hW : ∀ w ∈ WB ++ WD, portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) w = [])
    (hcapU : ∀ (ss₁ ss₂ ss₁' ss₂' : List MgStep) (s s' : MgStep) t t' kd kd', ss = ss₁ ++ s :: ss₂ →
      ss = ss₁' ++ s' :: ss₂' → s.close = some t → s'.close = some t' →
      kd ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t.2.1 →
      kd' ∈ portOccs (Cat.plusProgram r.program) (Cat.flatAddr r.program q) t'.2.1 → ss₁ = ss₁' ∧ kd = kd') :
    ∀ B B', Record.WBlockAt Cat K R q B → Record.WBlockAt Cat K R q B' → Record.WChainLinked Cat K R q B B' := by
  have hq : q < r.program.length := by rw [← h.prog]; exact hqR
  have inMF : ∀ B, Record.WBlockAt Cat K R q B → ∃ X, B = .content mF X ∧
      OccAtO Cat r.program (sbmE Cat r.program XB XD ss) 0 (Cat.flatAddr r.program q) X := by
    intro B hB
    cases B with
    | content f X =>
      obtain ⟨hf, hX⟩ := hB
      by_cases hfm : f = mF
      · subst hfm
        refine ⟨X, rfl, ?_⟩
        rw [h.tag, h.prog] at hX; exact hX
      · exact (hA f hf hfm X hX).elim
    | side κ c off rev => exact (hS κ c (off, rev) hB).elim
  intro B B' hB hB'
  obtain ⟨X, rfl, hX⟩ := inMF B hB
  obtain ⟨X', rfl, hX'⟩ := inMF B' hB'
  obtain ⟨ss₁, s, ss₂, t, kd, hss, ht, hkd, hch⟩ := h.new_toCap ho hq hn hXB hXD hW hX
  obtain ⟨ss₁', s', ss₂', t', kd', hss', ht', hkd', hch'⟩ := h.new_toCap ho hq hn hXB hXD hW hX'
  obtain ⟨e1, e2⟩ := hcapU ss₁ ss₂ ss₁' ss₂' s s' t t' kd kd' hss hss' ht ht' hkd hkd'
  subst e1 e2
  have e3 : s :: ss₂ = s' :: ss₂' := List.append_cancel_left (hss.symm.trans hss')
  obtain ⟨rfl, rfl⟩ := List.cons.inj e3
  rw [ht] at ht'
  cases ht'
  exact h.chainO_wChain (Relation.EqvGen.trans _ _ _ hch (Relation.EqvGen.symm _ _ hch'))

end New

end SymPlGH.Paper.Section14Record
