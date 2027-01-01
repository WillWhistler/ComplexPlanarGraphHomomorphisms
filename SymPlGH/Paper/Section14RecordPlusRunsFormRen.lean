module

public import SymPlGH.Paper.Section14RecordPlusRunsFormNC
public import SymPlGH.Paper.Section14RecordPlusRunsMoveExtendInv
public import SymPlGH.Paper.Section14RecordPlusRunsMoveClosePlus

/-!
# The runs on two expressions after appending nodes to the program

Appending nodes to the program renames the expressions (`extRen`); the runs of a stored form on two expressions pass
to the renamed expressions (`Record.ExtOK.formRunsX`), as for the runs of the stored forms (`Record.ExtOK.formsRun`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {Pd : PlusData} {Cat : PlusCatalogue Pd} {K : RecordKit} {r r' : Record} (E : Record.ExtOK Cat K r r')
include E

/-- **Appending nodes to the program keeps the runs on two expressions**, renamed. -/
theorem Record.ExtOK.formRunsX {Em Ec : CExpr Pd.R.signature} {back fwd : ℕ × ℕ → ℕ × ℕ}
    {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K r' (renameP (extRen Cat r r') Em) (renameP (extRen Cat r r') Ec) back fwd bBack bFwd NewM NewC := by
  have eL : ∀ c : CExpr Pd.R.signature, ExprLinked (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) =
      ExprLinked (Cat.plusProgram r.program) c := fun c => runLinked_progRename E.ren c
  have eS : ∀ (c : CExpr Pd.R.signature) x, ExprSrc (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) x ↔
      ExprSrc (Cat.plusProgram r.program) c x := by
    intro c x; unfold ExprSrc; rw [runSrc_progRename E.ren]
  have eE : ∀ (c : CExpr Pd.R.signature) x, ExprEnd (renameP (extRen Cat r r') c) x ↔ ExprEnd c x := by
    intro c x; unfold ExprEnd; rw [markers_progRename E.ren]
    simp only [List.mem_map, exists_exists_and_eq_and]
  have eV : ∀ (c : CExpr Pd.R.signature) (p : RunEndPt), RunEndPt.Valid (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) p ↔
      RunEndPt.Valid (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · simp only [RunEndPt.Valid, markers_progRename E.ren, List.mem_map]
      constructor
      · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩; exact ⟨e, he, rfl⟩
      · rintro ⟨e, he, rfl⟩; exact ⟨_, ⟨e, he, rfl⟩, rfl⟩
    · simp only [RunEndPt.Valid, runSrc_progRename E.ren]
  have eLt : ∀ (c : CExpr Pd.R.signature) (p : RunEndPt), RunEndPt.letter (Cat.plusProgram r'.program) (renameP (extRen Cat r r') c) p =
      RunEndPt.letter (Cat.plusProgram r.program) c p := by
    intro c p
    rcases p with o | k
    · rfl
    · simp only [RunEndPt.letter, runSrc_progRename E.ren]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h23⟩ := X
  have hlen : r.program.length ≤ r'.program.length := by
    obtain ⟨more, hm⟩ := E.grow.more; rw [hm, List.length_append]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp only [eL, eS, eE, eV, eLt, runTgt_progRename E.ren, runSrc_progRename E.ren,
    runLetter_progRename E.ren, runJoins_progRename E.ren, markers_progRename E.ren, E.markerLeaf, E.runStarts,
    E.markerAux, List.mem_map, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, markerLeaf_ports, markerAux_ports]
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · simpa only [SrcStart, runLinked_progRename E.ren, runSrc_progRename E.ren, List.mem_map,
      exists_exists_and_eq_and, markers_progRename E.ren, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂] using h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · simpa only [List.map_map] using h12
  · exact h13
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h14
  · simpa only [List.mem_map, exists_exists_and_eq_and] using h15
  · intro q p x hl hsh hx
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occLetter_progRename E.ren] at hx
      have hl₀ : IsProgLeaf r.program q := by
        obtain ⟨-, c, o, e⟩ := hl
        obtain ⟨more, hm⟩ := E.grow.more
        rw [hm, getD_prefix hq] at e
        exact ⟨hq, c, o, e⟩
      obtain ⟨hn, y, hy, hly⟩ := h16 q p x hl₀ (by rwa [E.shared hq] at hsh) hx
      exact ⟨hn, y, by rw [E.addr hq, occLetter_progRename E.ren]; exact hy, hly⟩
    · exact absurd hx ((E.newAbsent (not_lt.mp hq) hl.1 _).1 p x)
  · intro q p x hsh hx
    have hq' : q < r'.program.length := by
      by_contra hn
      obtain ⟨⟨c, o, e, -⟩, -⟩ := hsh
      rw [List.getD_eq_default _ _ (by omega)] at e; cases e
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occLetter_progRename E.ren] at hx
      exact h17 q p x (by rwa [E.shared hq] at hsh) hx
    · exact (E.newAbsent (not_lt.mp hq) hq' _).1 p x hx
  · intro q hq' hsh B hB
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB ⊢
      exact h18 q hq (by rwa [E.shared hq] at hsh) B hB
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro q hq' hsh B B' hB hB' hs
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB hB'
      rw [E.addr hq, chainStep_progRename E.ren] at hs
      rw [E.addr hq, chainLinked_progRename_iff E.ren]
      exact h19 q hq (by rwa [E.shared hq] at hsh) B B' hB hB' hs
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro q hq' hsh B hB
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB
      rw [E.addr hq, chainLinked_progRename_iff E.ren]
      exact h20 q hq (by rwa [E.shared hq] at hsh) B hB
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)
  · intro q hq' hsh B ks hB hj
    by_cases hq : q < r.program.length
    · rw [E.addr hq, occAt_progRename E.ren] at hB
      rw [E.addr hq, word_progRename E.ren] at hj
      simp only [blockLetter_progRename E.ren] at hj
      obtain ⟨D, hD, hDj, hDl⟩ := h23 q hq (by rwa [E.shared hq] at hsh) B ks hB hj
      refine ⟨D, ?_, ?_, ?_⟩
      · rw [E.addr hq, occAt_progRename E.ren]; exact hD
      · rw [E.addr hq, word_progRename E.ren]
        simpa only [blockLetter_progRename E.ren] using hDj
      · rw [E.addr hq, chainLinked_progRename_iff E.ren]; exact hDl
    · exact absurd hB ((E.newAbsent (not_lt.mp hq) hq' _).2 B)

omit E in
/-- The runs on two expressions pass to a record with the same program and appended nodes, when the markers of the
two expressions are legs of local tensors of old nodes. -/
theorem formRunsX_extend_codes (hK : K.DetachedLocal) {r s : Record}
    (hB : Backward r.program) (hE : ∀ e ∈ r.exprs, e.NodesBelow r.program.length) {es : List ENode}
    (hp : s.program = r.program) (he : s.exprs = r.exprs ++ es) (hsh : ∀ q, Record.SharedLeaf K s q ↔ Record.SharedLeaf K r q)
    {Em Ec : CExpr Pd.R.signature} (hcode : ∀ e, e ∈ markers Em ∨ e ∈ markers Ec → (legOfCode e.2.1).1 < r.exprs.length)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r Em Ec back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K s Em Ec back fwd bBack bFwd NewM NewC := by
  have hp' : s.program = r.program ++ [] := by rw [hp, List.append_nil]
  exact formRunsX_congr X hp hsh (fun e h => markerLeaf_extends hB hE hp' he (hcode e h))
    (fun e h => runStarts_extends hK hB hE hp' he (hcode e h) _ _) (fun e h => markerAux_extends hK hB hE hp' he (hcode e h))

omit E in
/-- **The runs of an old stored form on its expansions in an extended record**: the program and the expressions of
`R` extend those of `r`. -/
theorem formRunsX_lift (htr : Cat.TransColour) (hCat : Cat.FlatRename) (hNew : Cat.FlatNew) (hK : K.DetachedLocal)
    {r R : Record} (hI : Record.GrowInv K r) (hcov : r.Covered Cat K) (hext : r.Extends R)
    (hB' : Backward R.program) (hE' : ∀ e ∈ r.exprs, e.NodesBelow R.program.length)
    (hsh : ∀ q, Record.SharedLeaf K R q ↔ Record.SharedLeaf K { r with program := R.program } q)
    {a b : ℕ} (ha : a < r.exprs.length) (hb : b < r.exprs.length)
    {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}
    (X : FormRunsX Cat K r (Record.nodeTagged Cat K r a) (Record.nodeTagged Cat K r b) back fwd bBack bFwd NewM NewC) :
    FormRunsX Cat K R (Record.nodeTagged Cat K R a) (Record.nodeTagged Cat K R b) back fwd bBack bFwd NewM NewC := by
  obtain ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ := hext
  set r₁ : Record := { r with program := R.program }
  have hG : Record.ProgGrow r r₁ := ⟨⟨more, hmore⟩, rfl, rfl, rfl, rfl, rfl⟩
  have E₁ : Record.ExtOK Cat K r r₁ := ⟨hCat, hNew, hK, hI, hcov, hG⟩
  have X₁ := E₁.formRunsX X
  have ha' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ ha
  have hb' := nodeTagged_extendOf (Cat := Cat) (K := K) hCat hK hI.backward hI.typed hI.exprsBelow hI.exprBackward hcov
    ⟨⟨more, hmore⟩, ⟨es, hes⟩⟩ hb
  have eR : extRen Cat r r₁ = extRen Cat r R := rfl
  rw [eR, ← ha', ← hb'] at X₁
  refine formRunsX_extend_codes (r := r₁) (s := R) hK hB' hE' rfl hes hsh ?_ X₁
  rintro e (he | he)
  · rw [ha', markers_progRename E₁.ren] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact markers_code_lt htr hcov a e' he'
  · rw [hb', markers_progRename E₁.ren] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    exact markers_code_lt htr hcov b e' he'

end SymPlGH.Paper.Section14Record
