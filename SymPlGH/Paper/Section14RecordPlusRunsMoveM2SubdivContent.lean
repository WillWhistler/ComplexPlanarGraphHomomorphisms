module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivTagged
public import SymPlGH.Paper.Section14RecordPlusRunsMoveM2SubdivFields
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus
public import SymPlGH.Paper.Section14RecordMoveM2InvRunTyped

/-!
# The expansions of the contents after the subdivision of the contraction (Lemma 14.8)

The subdivision of the contraction (`m2Subdiv`) has the program and the expressions of the contraction with its cups
(`m2Core`), so its nodes have the same items (`m2Subdiv_exprLegs`). Its old nodes expand to their old expansions with
the ports renamed (`m2Subdiv_tagged_old`), and the top of the cups on the content of the face of `ra` expands to the
old expansion of that content with the cups of the pieces placed one after the other (`m2Subdiv_tagged_top`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

/-- The record with the program and the expressions of the subdivision, and the rest of the record. -/
def Record.m2SubGrow (v rs : Record) : Record := { v with program := rs.program, exprs := rs.exprs }

variable {v rs : Record} {d : ℕ} (hs : m2Subdiv v d = some rs)
include hs

theorem m2Subdiv_program_core {r' : Record} (hc : m2Core v d = some r') : rs.program = r'.program := by
  rw [m2Subdiv_program hs, m2Core_program_eq hc]

theorem m2Subdiv_exprs_core {r' : Record} (hc : m2Core v d = some r') : rs.exprs = r'.exprs := by
  rw [m2Subdiv_exprs hs, m2Core_exprs hc]

/-- **The nodes of the subdivision have the items of the contraction with its cups.** -/
theorem m2Subdiv_exprLegs {r' : Record} (hc : m2Core v d = some r') : rs.exprLegs K = r'.exprLegs K := by
  funext i; unfold Record.exprLegs; rw [m2Subdiv_program_core hs hc, m2Subdiv_exprs_core hs hc]

theorem m2Subdiv_extends : v.Extends (Record.m2SubGrow v rs) := by
  obtain ⟨r', hc⟩ := m2Core_isSome v d
  obtain ⟨more, hm⟩ := m2Core_program hc
  exact ⟨⟨more, by show rs.program = _; rw [m2Subdiv_program_core hs hc, hm]⟩,
    ⟨_, by show rs.exprs = _; rw [m2Subdiv_exprs hs, List.append_assoc]⟩⟩

omit hs in
theorem m2Subdiv_tagged_eq : Record.nodeTagged Cat K rs = Record.nodeTagged Cat K (Record.m2SubGrow v rs) := by
  funext i; unfold Record.nodeTagged Record.exprLegs; rfl

/-- **An old node of the subdivision expands to its old expansion, renamed.** -/
theorem m2Subdiv_tagged_old (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) {c : ℕ} (hc : c < v.exprs.length) :
    Record.nodeTagged Cat K rs c = renameP (extRen Cat v rs) (Record.nodeTagged Cat K v c) := by
  rw [m2Subdiv_tagged_eq (v := v)]
  exact nodeTagged_extendOf hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov (m2Subdiv_extends hs) hc

/-- **The top of the cups on the content of the face of `ra` expands to the old expansion of the content with the
cups of the pieces placed one after the other.** -/
theorem m2Subdiv_tagged_top (hCat : Cat.FlatRename) (hK : K.DetachedLocal) (hI : RunInvCore K v)
    (hcov : Record.Covered Cat K v) (hface : ∃ f ∈ v.faces, v.m2Ra d ∈ f.1)
    (hform : ∃ fm ∈ v.forms, fm.node = (v.m2CupFace d).2.2)
    (hcut : ∀ tgt, v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt) →
      ∃ s, splitItems v.program (v.m2Pos d) tgt = some s)
    (hne : ∀ p < rs.program.length, rs.program.word p ≠ []) (hpn : v.m2Pn d ≠ [])
    (hsome : ∃ X, (Cat.plusFrom v.program (Cat.legTag v.program) K (v.exprLegs K) 0 [] v.exprs).getD
      (v.m2CupFace d).2.2 none = some X) :
    ∃ tgt s, v.exprLegs K (v.m2CupFace d).2.2 = some ([], tgt) ∧ splitItems v.program (v.m2Pos d) tgt = some s ∧
      Record.nodeTagged Cat K rs (v.m2CupTop d) = Cat.chainE rs.program
        (renameP (extRen Cat v rs) (Record.nodeTagged Cat K v (v.m2CupFace d).2.2))
        (Cat.cupDatas rs.program s (v.m2Pn d) (v.m2Pn d).length) := by
  obtain ⟨r', hc⟩ := m2Core_isSome v d
  have hprog := m2Subdiv_program_core hs hc
  have hne' : ∀ p < r'.program.length, r'.program.word p ≠ [] := by rw [← hprog]; exact hne
  obtain ⟨srcm, tgt, s, hlc, -, hsp, hch⟩ := m2_chains_typed hI hc hface hform hcut hK hne'
  have hX := m2Subdiv_extends hs
  have hon := itemsOn_of_wellTyped hI.typed
  have ha := (m2_content_facts hI hface).1
  obtain ⟨X, hXs⟩ := hsome
  obtain ⟨more, hm⟩ := hX.program
  have hm' : rs.program = v.program ++ more := hm
  have hlegs := m2Subdiv_exprLegs (K := K) hs hc
  have hTon : ∀ it ∈ tgt, it.InProgram v.program := fun it hit => hon _ _ hlc it (by simpa using hit)
  have hsp' : splitItems rs.program (v.m2Pos d) tgt = some s := by
    rw [hm', splitItems_append' _ _ _ _ hTon]; exact hsp
  obtain ⟨hcutT, -⟩ := splitItems_spec v.program _ _ _ hsp
  refine ⟨tgt, s, hlc, hsp, ?_⟩
  have hpos : 0 < (v.m2Pn d).length := List.length_pos_iff.mpr hpn
  have htop : v.m2CupTop d = v.exprs.length + ((v.m2Pn d).length - 1) := by
    unfold Record.m2CupTop cupChainTop; rw [if_neg hpn]; omega
  -- the plus expansion of the subdivision at the old content
  have hxa : (Cat.plusFrom rs.program (Cat.legTag rs.program) K (rs.exprLegs K) 0 [] rs.exprs).getD
      (v.m2CupFace d).2.2 none = some (renameP (extRen Cat v rs) X) := by
    have e := plusFrom_extendOf hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov hX ha
    have e' : (Cat.plusFrom rs.program (Cat.legTag rs.program) K (rs.exprLegs K) 0 [] rs.exprs) =
        (Cat.plusFrom (Record.m2SubGrow v rs).program (Cat.legTag (Record.m2SubGrow v rs).program) K
          ((Record.m2SubGrow v rs).exprLegs K) 0 [] (Record.m2SubGrow v rs).exprs) := rfl
    rw [e', e, hXs]; rfl
  have hXv : Record.nodeTagged Cat K v (v.m2CupFace d).2.2 = X := by
    unfold Record.nodeTagged; rw [hXs]; rfl
  have hchain : ∀ k (hk : k < (v.m2Pn d).length), ∃ h : v.exprs.length + k < rs.exprs.length,
      rs.exprs[v.exprs.length + k] = .placeCup ((v.m2Pn d)[k])
        (if k = 0 then (v.m2CupFace d).2.2 else v.exprs.length + k - 1)
        (v.m2Pos d + nodesLetters rs.program ((v.m2Pn d).take k)) := by
    intro k hk
    have hl : v.exprs.length + k < rs.exprs.length := by
      rw [m2Subdiv_exprs hs]; simp [length_cupChain]; omega
    refine ⟨hl, ?_⟩
    have hk' : k < (cupChain (v.m2Nf d).2.1.1 (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d) v.exprs.length).length := by
      rw [length_cupChain]; exact hk
    simp only [m2Subdiv_exprs hs]
    rw [List.getElem_append_left (by simp [length_cupChain]; omega), List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_left]
    rw [getElem_cupChain _ _ _ _ _ k hk', m2Subdiv_program hs]
  have hlk : ∀ k (hk : k < (v.m2Pn d).length), rs.exprLegs K (v.exprs.length + k) =
      some ([], s.1 ++ fwdItems ((v.m2Pn d).take (k + 1)) ++ dualRevItems ((v.m2Pn d).take (k + 1)) ++ s.2) := by
    intro k hk; rw [hlegs]; exact (hch k hk).1.1
  have hnei : ∀ it ∈ s.1 ++ fwdItems (v.m2Pn d), it.word rs.program ≠ [] := by
    intro it hit
    have hk1 : (v.m2Pn d).length - 1 + 1 = (v.m2Pn d).length := Nat.sub_add_cancel hpos
    have hin := (hch ((v.m2Pn d).length - 1) (by omega)).1.2.2.2 it (by
      simp only [List.nil_append, m2ChainTgt, hk1, List.take_length]
      rcases List.mem_append.mp hit with h | h
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
    rw [← hprog] at hin
    cases it with
    | node j b =>
      have := hne j hin
      cases b <;> simp [Item.word, WordNode.dualWord, this]
    | wire x => simp [Item.word]
  have key := plusFrom_cupChain (Cat := Cat) rs.program (Cat.legTag rs.program) K (rs.exprLegs K) rs.exprs
    (v.m2Pn d) (v.m2CupFace d).2.2 (v.m2Pos d) v.exprs.length hchain ha hxa
    ((exprLegs_extend hK hX hI.backward hI.exprsBelow hon _ ha).trans hlc)
    hsp' hlk hnei ((v.m2Pn d).length - 1) (by omega)
  rw [hXv]
  unfold Record.nodeTagged
  rw [htop, key, Nat.sub_add_cancel hpos]
  rfl

end SymPlGH.Paper.Section14Record
