module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafBoxedRegroupStep
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRenode
public import SymPlGH.Paper.Section14RecordPlusRunsMoveShadedLeafRunsNormPorts

/-!
# The runs of the shaded doubled leaf: the chains of the box regrouped along its output list (Lemma
14.39(d))

The box face of `Record.slUncupped` reads `Cr V_far`; its content `X` is composed with the identities on the nodes
written for the entries of the output list `C_fine^∨ V^∨` (`slRegroupNodes`). The far sides `V_far` read exactly the
ports of the entries of `V`, read backwards; the nodes written for the entries carry the occurrences of every node
before them to the ports of the entries and back (`portEq_regroup`). So the port relations of the chains
(`Record.regroup_chains_of_ports`) come down to the ports of `Cr` against those of `C_fine`: for a node of the program
before the move they carry the occurrences to each other, with as many letters; the nodes of `C_fine` are such nodes;
and a node written by the move that occurs in `X` does not occur in a port of `Cr`. A node written for an entry of the
output list occurs at its own identity only, once. This gives the chains of the regrouped record
(`Record.slUncupped_regroup_chains`), the old occurrences of the leaves (`Record.slUncupped_regroup_leafOcc`), and the
link (`Record.slUncupped_regroup_runLink`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record
open SymPlGH.Decision.Even.Open hiding stackOn StripStack Item

variable {P : PlusData} {Cat : PlusCatalogue P} {K : RecordKit}

theorem portMap_of_none {ws : WordProgram} {Q : ℕ} {A B : List (ℕ × Bool)}
    (h : ∀ w ∈ A, portOccs (Cat.plusProgram ws) Q w = []) : PortMap Cat ws Q A B := by
  intro L w R kd hA hk
  rw [h w (by rw [hA]; simp)] at hk; simp at hk

variable (Cat) in
/-- **The port of an item of a reading**: its node, read as its side reads it in the record `s`. -/
def Record.itemPortIn (s : Record) (ws : WordProgram) (it : RItem) : ℕ × Bool :=
  (Cat.flatAddr ws it.node, Record.sideDual s it.key it.sideCode)

namespace Record

variable {Kt : OpenKit} {letters : List ℕ} {bank : Bool → ℕ → Prop} {Gen : NVal → Prop}
  (ops : KitFormOps K Kt letters bank Gen) (scale : ℕ → ℕ) (r R : Record) (d N : ℕ)

theorem slUncupped_faceReading_box :
    Record.faceReading ((r.slUncupped ops scale R d N).faces.getD r.faces.length ([], [], 0)) =
      r.slBoxCr d ++ r.slVFar ops R d := by
  have hUf : (r.slUncupped ops scale R d N).faces = ((r.slPreBox ops R d).faces.set
      (Section14Record.faceOf r (r.graph.L d))
      ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
        [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
      [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
  rw [hUf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
  simp [slPreBox_faces_length, Record.faceReading]

theorem slUncupped_faces_length : r.faces.length < (r.slUncupped ops scale R d N).faces.length := by
  show r.faces.length < (_ ++ [_]).length
  simp [slPreBox_faces_length]

/-- **The content of the box regrouped along its output list**: the content of the box face composed with the
identities on the nodes written for the entries. -/
theorem slRegroup_tag {X : CExpr P.R.signature} {tX : List Item}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX) :
    Record.nodeTagged Cat K (r.slUncupped ops scale R d N) (r.slBoxR ops scale d N).2.node =
      .comp (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.idPorts R.program ((slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.map
          fun q => (Cat.flatAddr R.program q, false))) := by
  set U := r.slUncupped ops scale R d N with hU
  set qs := (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1 with hqs
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length (r.slCoarse ops scale d N).1.program (r.slOutList d)
    rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hcontU : Record.faceContent U r.faces.length = (r.slCoarse ops scale d N).2.node := by
    have hUf : U.faces = ((r.slPreBox ops R d).faces.set (Section14Record.faceOf r (r.graph.L d))
        ((r.faces.getD (Section14Record.faceOf r (r.graph.L d)) ([], [], 0)).1,
          [r.slVNear ops R d ++ (r.slBoxSg d ++ r.slBoxM d)], (r.slRf₂ ops d).2.node)) ++
        [([], [r.slBoxCr d ++ r.slVFar ops R d], (r.slCoarse ops scale d N).2.node)] := rfl
    unfold Record.faceContent
    rw [hUf, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [slPreBox_faces_length])]
    simp [slPreBox_faces_length]
  have hXt : Record.tagF Cat K U r.faces.length = X := by
    show Record.nodeTagged Cat K U (Record.faceContent U r.faces.length) = X
    rw [hcontU]; exact nodeTagged_of_expAt hX
  obtain ⟨-, -, hexp⟩ := slRegroup_expAt (Cat := Cat) (K := K) hcs hc
  have hB := hexp U hext hT X tX hX
  have hUp : U.program = R.program := rfl
  rw [hXt, ← identChainE_eq_idPorts_ne qs hqne]
  exact nodeTagged_of_expAt hB

/-! ## The nodes written for the entries -/

section Entries

variable (hcs : r.slOutList d ≠ []) (hB : Backward R.program) (hF : Cat.FlatCat)
  (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
  (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
include hcs hRprog hDlt

/-- **An entry of the output list**: an old node, or a dual written for it below the program of the regrouped box. -/
theorem slOut_entry {i : ℕ} (hi : i < (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.length) :
    (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] <
        (r.slCoarse ops scale d N).1.program.length ∨
      ((r.slCoarse ops scale d N).1.program.length ≤
          (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] ∧
        (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] <
          (r.slBoxR ops scale d N).1.program.length ∧
        ((r.slOutList d).getD i (0, false)).2 = false ∧
        ((r.slOutList d).getD i (0, false)).1 < (r.slCoarse ops scale d N).1.program.length ∧
        R.program.getD (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] .empty =
          .dual ((r.slOutList d).getD i (0, false)).1) := by
  have hlen := slRegroupNodes_len_rn (r.slCoarse ops scale d N).1.program (r.slOutList d)
  have hi' : i < (r.slOutList d).length := by rw [← hlen]; exact hi
  have hmemD : (r.slOutList d).getD i (0, false) ∈ r.slOutList d := by
    rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem _
  have hg : (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.getD i 0 =
      (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] := List.getD_eq_getElem _ _ hi
  rcases slRegroupNodes_entry (r.slCoarse ops scale d N).1.program (r.slOutList d) i hi' with ⟨-, h2⟩ | ⟨h1, h2, h3, h4⟩
  · left; rw [← hg, h2]; exact hDlt _ hmemD
  · right
    rw [hg] at h2 h3 h4
    obtain ⟨more, hmore⟩ := hRprog
    rw [slBoxR_program ops scale r d N hcs] at hmore ⊢
    refine ⟨h2, h3, h1, hDlt _ hmemD, ?_⟩
    rw [hmore, List.getD_eq_getElem?_getD, List.getElem?_append_left h3, ← List.getD_eq_getElem?_getD, h4]

include hB hF in
/-- **A written node occurs in the nodes written for the entries only as one of them, at its start.** -/
theorem slOut_occ_new {q : ℕ} (hq₀ : (r.slCoarse ops scale d N).1.program.length ≤ q) (hq : q < R.program.length)
    {i : ℕ} (hi : i < (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.length)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
      (Cat.flatAddr R.program (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i], false)) :
    (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] = q ∧ kd = (0, false) ∧
      ((r.slOutList d).getD i (0, false)).2 = false := by
  obtain ⟨more, hmore⟩ := hRprog
  have hnB : (r.slBoxR ops scale d N).1.program.length ≤ R.program.length := by rw [hmore]; simp
  rcases slOut_entry ops scale r R d N hcs ⟨more, hmore⟩ hDlt hi with h | ⟨h1, h2, h3, h4, h5⟩
  · rw [portOccs_of_lt _ ((hF R.program hB _ (by omega) q hq).2.2 (by omega))] at hk; simp at hk
  · rw [(hF R.program hB _ (by omega) q hq).2.1 _ h5,
      portOccs_of_lt _ (p := (Cat.flatAddr R.program _, true)) ((hF R.program hB _ (by omega) q hq).2.2 (by omega))] at hk
    split_ifs at hk with he
    · simp at hk; exact ⟨he, hk, h3⟩
    · simp at hk

include hB hF in
theorem slOut_occ_above {q : ℕ} (hq₀ : (r.slBoxR ops scale d N).1.program.length ≤ q) (hq : q < R.program.length)
    {i : ℕ} (hi : i < (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.length) :
    portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
      (Cat.flatAddr R.program (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i], false) = [] := by
  obtain ⟨more, hmore⟩ := hRprog
  have hn : (r.slCoarse ops scale d N).1.program.length ≤ (r.slBoxR ops scale d N).1.program.length := by
    rw [slBoxR_program ops scale r d N hcs]
    obtain ⟨m, hm⟩ := slRegroupNodes_prog (r.slCoarse ops scale d N).1.program (r.slOutList d)
    rw [hm]; simp
  have hlt : (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1[i] <
      (r.slBoxR ops scale d N).1.program.length := by
    rcases slOut_entry ops scale r R d N hcs ⟨more, hmore⟩ hDlt hi with h | h
    · omega
    · exact h.2.1
  exact portOccs_of_lt _ ((hF R.program hB _ (by omega) q hq).2.2 (by omega))

end Entries

/-! ## The port relations -/

section Ports

variable {X : CExpr P.R.signature} {tX : List Item}
  (hcs : r.slOutList d ≠ []) (hB : Backward R.program) (hF : Cat.FlatCat)
  (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
  (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
  (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
    (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
  (hCrEq : ∀ q < r.program.length, PortEq Cat R.program (Cat.flatAddr R.program q)
    ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program))
    ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
  (hCfLt : ∀ x ∈ r.slCfine d, x.1 < r.program.length)
  (hCrLen : Cat.pLen R.program ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program)) =
    Cat.pLen R.program ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))

theorem slUncupped_readPorts_box :
    Record.readPorts Cat (r.slUncupped ops scale R d N) r.faces.length =
      (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) ++
        (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) := by
  unfold Record.readPorts
  rw [slUncupped_faceReading_box, List.map_append]
  rfl

include hcs hB hF hRprog hDlt in
/-- The ports of the entries of the output list carry the occurrences of a node of the box to the nodes written for
them and back. -/
theorem slOut_portEq {q : ℕ} (hq : q < (r.slCoarse ops scale d N).1.program.length) :
    PortEq Cat R.program (Cat.flatAddr R.program q)
      ((r.slCfine d).map (fun x => (Cat.flatAddr R.program x.1, x.2)) ++
        (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
      ((slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.map
        fun q => (Cat.flatAddr R.program q, false)) := by
  obtain ⟨more, hmore⟩ := hRprog
  rw [slBoxR_program ops scale r d N hcs] at hmore
  have E := portEq_regroup hF hB (r.slOutList d) (r.slCoarse ops scale d N).1.program ⟨more, hmore⟩ hDlt hq
  have e : (r.slOutList d).map (fun x => (Cat.flatAddr R.program x.1, !x.2)) =
      (r.slCfine d).map (fun x => (Cat.flatAddr R.program x.1, x.2)) ++
        (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2) := by
    simp [slOutList, List.map_append, List.map_map, Function.comp_def]
  rwa [e] at E

include hcs hB hF hRprog hDlt hVfar hCrEq hCfLt hCrLen in
/-- **The identities carry the occurrences of an old node to the reading of the box face.** -/
theorem slRegroup_portsQR {q : ℕ} (hq : q < R.program.length)
    (hO : q < (r.slCoarse ops scale d N).1.program.length ∨ (r.slBoxR ops scale d N).1.program.length ≤ q) :
    PortMap Cat R.program (Cat.flatAddr R.program q)
      ((slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.map
        fun q => (Cat.flatAddr R.program q, false))
      (Record.readPorts Cat (r.slUncupped ops scale R d N) r.faces.length) := by
  rw [slUncupped_readPorts_box, hVfar]
  rcases hO with hO | hO
  · refine portMap_trans (slOut_portEq ops scale r R d N hcs hB hF hRprog hDlt hO).2.1
      (portMap_append ?_ (PortMap.refl _ _) hCrLen.symm)
    by_cases hqa : q < r.program.length
    · exact (hCrEq q hqa).2.1
    · refine portMap_of_none fun w hw => ?_
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
      have h1 := hCfLt x hx
      exact portOccs_of_lt _ ((hF R.program hB _ (by omega) q hq).2.2 (by omega))
  · refine portMap_of_none fun w hw => ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    simp only [List.getElem_map]
    exact slOut_occ_above ops scale r R d N hcs hB hF hRprog hDlt hO hq (by simpa using hi)

include hcs hB hF hRprog hDlt hVfar hCrEq hCrLen in
/-- **The reading of the box face carries the occurrences of an old node of the content to the identities**. -/
theorem slRegroup_portsRQ {q : ℕ}
    (hO : q < (r.slCoarse ops scale d N).1.program.length)
    (hA : r.program.length ≤ q → ∀ w ∈ (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program),
      portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = []) :
    PortMap Cat R.program (Cat.flatAddr R.program q)
      (Record.readPorts Cat (r.slUncupped ops scale R d N) r.faces.length)
      ((slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1.map
        fun q => (Cat.flatAddr R.program q, false)) := by
  rw [slUncupped_readPorts_box, hVfar]
  refine portMap_trans (portMap_append ?_ (PortMap.refl _ _) hCrLen)
    (slOut_portEq ops scale r R d N hcs hB hF hRprog hDlt hO).1.1
  by_cases hqa : q < r.program.length
  · exact (hCrEq q hqa).1.1
  · exact portMap_of_none (hA (by omega))

end Ports

theorem slCoarse_le_slBoxR (hcs : r.slOutList d ≠ []) :
    (r.slCoarse ops scale d N).1.program.length ≤ (r.slBoxR ops scale d N).1.program.length := by
  rw [slBoxR_program ops scale r d N hcs]
  obtain ⟨m, hm⟩ := slRegroupNodes_prog (r.slCoarse ops scale d N).1.program (r.slOutList d)
  rw [hm]; simp

/-! ## The chains -/

/-- **The chains of the box regrouped along its output list** (see the head of the file). -/
theorem slUncupped_regroup_chains {X : CExpr P.R.signature} {tX : List Item}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (hB : Backward R.program) (hF : Cat.FlatCat)
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
    (hItems : ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)))
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₁, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p₂) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₂, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length)[j]? = some (κ, c, k) → j = b + k)
    (hlowC : ∀ x ∈ Record.crossingItems (r.slUncupped ops scale R d N),
      x.2 < (r.slCoarse ops scale d N).1.program.length)
    (hlowR : ∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N),
      x.2.1 < (r.slCoarse ops scale d N).1.program.length)
    (habs : ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slUncupped ops scale R d N).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram R.program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) (Cat.flatAddr R.program q) B)
    (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
    (hCrEq : ∀ q < r.program.length, PortEq Cat R.program (Cat.flatAddr R.program q)
      ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program))
      ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (hCfLt : ∀ x ∈ r.slCfine d, x.1 < r.program.length)
    (hCrLen : Cat.pLen R.program ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program)) =
      Cat.pLen R.program ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (hPartA : ∀ q, r.program.length ≤ q → q < (r.slCoarse ops scale d N).1.program.length →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∀ w ∈ (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program),
        portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = []) :
    PlusRunInvW Cat K (r.slUncupped ops scale R d N) → Record.WRibbonsChain Cat K (r.slRegrouped ops scale R d N) := by
  intro hr
  rw [slRegrouped_eq]
  set U := r.slUncupped ops scale R d N with hU
  set qs := (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1 with hqs
  set n₀ := (r.slCoarse ops scale d N).1.program.length with hn₀
  set nB := (r.slBoxR ops scale d N).1.program.length with hnB
  have htag := slRegroup_tag ops scale r R d N hcs hc hext hT hX
  have hfa := slUncupped_faces_length ops scale r R d N
  have hn : n₀ ≤ nB := slCoarse_le_slBoxR ops scale r d N hcs
  have hBR : nB ≤ R.program.length := by obtain ⟨m, hm⟩ := hRprog; rw [hm]; simp [hnB]
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length (r.slCoarse ops scale d N).1.program (r.slOutList d)
    rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hWs : qs.map (fun q => (Cat.flatAddr R.program q, false)) ≠ [] := by simpa using hqne
  -- the occurrences of a written node
  have shape : ∀ q, n₀ ≤ q → q < R.program.length → ∀ B,
      Record.WBlockAt Cat K (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) q B →
      ∃ i, ∃ hi : i < qs.length, qs[i] = q ∧ ((r.slOutList d).getD i (0, false)).2 = false ∧
        B = .content r.faces.length ⟨leafCount (Record.tagF Cat K U r.faces.length) + i, 0, 0, false⟩ := by
    intro q hq₀ hq B hBk
    cases B with
    | side κ c off rev =>
      exfalso
      obtain ⟨-, p', hp', hk⟩ := hBk
      have hp'' : p' < n₀ := by
        rcases hp' with h | ⟨d', h⟩
        · exact hlowC _ h
        · exact hlowR _ h
      have : portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q)
          (Cat.flatAddr R.program p', Record.sideDual U κ c) = [] :=
        portOccs_of_lt _ ((hF R.program hB _ (by omega) q hq).2.2 (by omega))
      rw [show (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node).program = R.program from rfl] at hk
      exact absurd hk (by rw [show Record.sideDual (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) κ c =
        Record.sideDual U κ c from rfl, this]; simp)
    | content f X' =>
      obtain ⟨hf, ho⟩ := hBk
      rw [regroupRec_faces_length] at hf
      by_cases hff : f = r.faces.length
      · subst hff
        have ho' : OccAt (Cat.plusProgram R.program) (.comp (Record.tagF Cat K U r.faces.length)
            (Cat.idPorts R.program (qs.map fun q => (Cat.flatAddr R.program q, false))))
            (Cat.flatAddr R.program q) X' := by
          have := ho
          rw [show Record.nodeTagged Cat K (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node)
            (Record.faceContent (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) r.faces.length) =
            Record.tagF Cat K (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) r.faces.length from rfl,
            regroupRec_tag_self hfa htag] at this
          exact this
        obtain ⟨e, he, h1, bp, hbp, h2, hkd⟩ := ho'
        simp only [leavesFrom, List.mem_append, Nat.zero_add] at he
        rcases he with he | he
        · exact absurd ⟨e, he, h1, bp, hbp, h2, hkd⟩ (habs q hq₀ hq _ hfa X')
        · obtain ⟨i, hi, rfl⟩ := idPorts_leaf_inv R.program _ _ hWs e he
          simp only [leafPorts, List.mem_singleton] at hbp
          subst hbp
          simp only [List.getElem_map] at h1 h2 hkd
          have hi' : i < qs.length := by simpa using hi
          obtain ⟨e1, e2, e3⟩ := slOut_occ_new ops scale r R d N hcs hB hF hRprog hDlt hq₀ hq hi' hkd
          refine ⟨i, hi', e1, e3, ?_⟩
          obtain ⟨l, po, of, rv⟩ := X'
          simp only [Prod.mk.injEq] at e2
          obtain ⟨rfl, rfl⟩ := e2
          simp only at h1 h2
          subst h1 h2
          simp
      · exfalso
        refine habs q hq₀ hq f hf X' ?_
        have := ho
        rw [show Record.nodeTagged Cat K (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node)
          (Record.faceContent (U.regroupRec r.faces.length (r.slBoxR ops scale d N).2.node) f) =
          Record.tagF Cat K U f from regroupRec_tag_ne hff] at this
        exact this
  refine Record.regroup_chains_of_ports (Old := fun q => q < n₀ ∨ nB ≤ q) hfa htag hWs
    (fun it hit => by rw [slUncupped_faceReading_box] at hit; exact hItems it hit) hnode hkeyed ?_
    (fun q hq hO => slRegroup_portsQR ops scale r R d N hcs hB hF hRprog hDlt hVfar hCrEq hCfLt hCrLen hq hO)
    (fun q hq hO hXB => ?_) hr
  · intro q hq hO B B' hB₁ hB₂
    simp only [not_or, not_lt, not_le] at hO
    obtain ⟨i, hi, hqi, hfi, rfl⟩ := shape q hO.1 hq B hB₁
    obtain ⟨i', hi', hqi', hfi', rfl⟩ := shape q hO.1 hq B' hB₂
    have hlen := slRegroupNodes_len_rn (r.slCoarse ops scale d N).1.program (r.slOutList d)
    have hg : ∀ k (hk : k < qs.length), qs.getD k 0 = qs[k] := fun k hk => List.getD_eq_getElem _ _ hk
    rcases Nat.lt_trichotomy i i' with h | rfl | h
    · have := slRegroupNodes_fresh_lt (r.slCoarse ops scale d N).1.program (r.slOutList d) i i' h
        (by rw [← hlen]; exact hi') hfi hfi'
      rw [← hqs, hg i hi, hg i' hi', hqi, hqi'] at this; omega
    · rfl
    · have := slRegroupNodes_fresh_lt (r.slCoarse ops scale d N).1.program (r.slOutList d) i' i h
        (by rw [← hlen]; exact hi) hfi' hfi
      rw [← hqs, hg i hi, hg i' hi', hqi, hqi'] at this; omega
  · rcases hO with hO | hO
    · exact slRegroup_portsRQ ops scale r R d N hcs hB hF hRprog hDlt hVfar hCrEq hCrLen hO
        (fun ha => hPartA q ha hO hXB)
    · obtain ⟨B, hXB⟩ := hXB
      exact absurd hXB (habs q (by omega) hq _ hfa B)

/-! ## The old occurrences of the leaves, and the link -/

/-- **Every occurrence of an old node in the regrouped record lies on the run of an old occurrence at the image of its
letter** (see the head of the file). -/
theorem slUncupped_regroup_leafOcc {X : CExpr P.R.signature} {tX : List Item} {K₀ : ℕ}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (hB : Backward R.program) (hF : Cat.FlatCat)
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
    (hItems : ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)))
    (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
    (hCrEq : ∀ q < r.program.length, PortEq Cat R.program (Cat.flatAddr R.program q)
      ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program))
      ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (hCfLt : ∀ x ∈ r.slCfine d, x.1 < r.program.length)
    (hCrLen : Cat.pLen R.program ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program)) =
      Cat.pLen R.program ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (tgtLen : (runTgt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
      0).length = (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length).length) :
    PlusRunInvW Cat K (r.slUncupped ops scale R d N) → ∀ q,
      (q < (r.slCoarse ops scale d N).1.program.length ∨ (r.slBoxR ops scale d N).1.program.length ≤ q) ∧
        q < R.program.length → ∀ p x,
      Record.WOcc Cat K (r.slRegrouped ops scale R d N) q p x →
      ∃ y, Record.WOcc Cat K (r.slUncupped ops scale R d N) q p y ∧
        Record.WLinked Cat K (r.slUncupped ops scale R d N) y
          (cupBack r.faces.length r.faces.length 0 0 K₀
            (regroupTr (Cat.plusProgram (r.slUncupped ops scale R d N).program)
              (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
              (Cat.identChainE R.program (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1))
            [] (Record.tgtF Cat K (r.slUncupped ops scale R d N) r.faces.length) x) := by
  intro _
  rw [slRegrouped_eq]
  set qs := (slRegroupNodes (r.slCoarse ops scale d N).1.program (r.slOutList d)).1 with hqs
  have htag := slRegroup_tag ops scale r R d N hcs hc hext hT hX
  have hfa := slUncupped_faces_length ops scale r R d N
  have hqne : qs ≠ [] := by
    intro h; have := slRegroupNodes_fst_length (r.slCoarse ops scale d N).1.program (r.slOutList d)
    rw [← hqs, h] at this
    exact hcs (List.length_eq_zero_iff.mp this.symm)
  have hWs : qs.map (fun q => (Cat.flatAddr R.program q, false)) ≠ [] := by simpa using hqne
  rw [identChainE_eq_idPorts_ne qs hqne]
  exact Record.regroup_leafOcc_of_ports (K₀ := K₀)
    (Old := fun q => (q < (r.slCoarse ops scale d N).1.program.length ∨
      (r.slBoxR ops scale d N).1.program.length ≤ q) ∧ q < R.program.length) hfa htag hWs
    (fun it hit => by rw [slUncupped_faceReading_box] at hit; exact hItems it hit) (fun q h => h.2)
    (fun q hq hO => slRegroup_portsQR ops scale r R d N hcs hB hF hRprog hDlt hVfar hCrEq hCfLt hCrLen hq hO.1) tgtLen

/-- **The box regrouped along its output list keeps the runs of the diagram**, with the chains and the old
occurrences of the leaves (see the head of the file). -/
theorem slUncupped_regroup_runLink {X : CExpr P.R.signature} {tX : List Item} {K₀ : ℕ}
    (hcs : r.slOutList d ≠ [])
    (hc : (r.slCoarse ops scale d N).2.node < (r.slCoarse ops scale d N).1.exprs.length)
    (hext : (r.slBoxR ops scale d N).1.Extends (r.slUncupped ops scale R d N))
    (hT : (r.slUncupped ops scale R d N).WellTyped K)
    (hX : Record.ExpAt Cat K (r.slUncupped ops scale R d N) (r.slCoarse ops scale d N).2.node X tX)
    (hB : Backward R.program) (hF : Cat.FlatCat)
    (hRprog : ∃ more, R.program = (r.slBoxR ops scale d N).1.program ++ more)
    (hDlt : ∀ x ∈ r.slOutList d, x.1 < (r.slCoarse ops scale d N).1.program.length)
    (hItems : ∀ it ∈ r.slBoxCr d ++ r.slVFar ops R d, it.node < R.program.length ∧
      (((it.key, it.node) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∧ it.sideCode < 2) ∨
        (∃ d', (it.key, it.node, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N) ∧ it.sideCode = 2)))
    (hVfar : (r.slVFar ops R d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program) =
      (r.slV d).reverse.map fun x => (Cat.flatAddr R.program x.1, !x.2))
    (hCrEq : ∀ q < r.program.length, PortEq Cat R.program (Cat.flatAddr R.program q)
      ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program))
      ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (hCfLt : ∀ x ∈ r.slCfine d, x.1 < r.program.length)
    (hCrLen : Cat.pLen R.program ((r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program)) =
      Cat.pLen R.program ((r.slCfine d).map fun x => (Cat.flatAddr R.program x.1, x.2)))
    (tgtLen : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) 0).length =
        (Record.readingSlots Cat (r.slUncupped ops scale R d N) f).length)
    (tgtLen' : (runTgt (Cat.plusProgram (r.slUncupped ops scale R d N).program)
      (Record.tagF Cat K (r.slRegrouped ops scale R d N) r.faces.length) 0).length =
      (Record.readingSlots Cat (r.slRegrouped ops scale R d N) r.faces.length).length)
    (hK₀c : ∀ p, (K₀, p) ∉ Record.crossingItems (r.slUncupped ops scale R d N))
    (hK₀r : ∀ p d', (K₀, p, d') ∉ Record.readoutItems (r.slUncupped ops scale R d N))
    (hK₀s : ∀ f < (r.slUncupped ops scale R d N).faces.length,
      ∀ t ∈ Record.readingSlots Cat (r.slUncupped ops scale R d N) f, t.1 ≠ K₀)
    (hnode : ∀ κ p₁ p₂, ((κ, p₁) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₁, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) →
      ((κ, p₂) ∈ Record.crossingItems (r.slUncupped ops scale R d N) ∨
        ∃ d', (κ, p₂, d') ∈ Record.readoutItems (r.slUncupped ops scale R d N)) → p₁ = p₂)
    (hkeyed : ∀ κ c : ℕ, ∃ b : ℕ, ∀ j k : ℕ,
      (Record.readingSlots Cat (r.slUncupped ops scale R d N) r.faces.length)[j]? = some (κ, c, k) → j = b + k)
    (hlowC : ∀ x ∈ Record.crossingItems (r.slUncupped ops scale R d N),
      x.2 < (r.slCoarse ops scale d N).1.program.length)
    (hlowR : ∀ x ∈ Record.readoutItems (r.slUncupped ops scale R d N),
      x.2.1 < (r.slCoarse ops scale d N).1.program.length)
    (habs : ∀ q, (r.slCoarse ops scale d N).1.program.length ≤ q → q < R.program.length →
      ∀ f < (r.slUncupped ops scale R d N).faces.length, ∀ B, ¬ OccAt (Cat.plusProgram R.program)
        (Record.tagF Cat K (r.slUncupped ops scale R d N) f) (Cat.flatAddr R.program q) B)
    (hPartA : ∀ q, r.program.length ≤ q → q < (r.slCoarse ops scale d N).1.program.length →
      (∃ B, OccAt (Cat.plusProgram R.program) (Record.tagF Cat K (r.slUncupped ops scale R d N) r.faces.length)
        (Cat.flatAddr R.program q) B) →
      ∀ w ∈ (r.slBoxCr d).map (Record.itemPortIn Cat (r.slUncupped ops scale R d N) R.program),
        portOccs (Cat.plusProgram R.program) (Cat.flatAddr R.program q) w = []) :
    Record.RunLink Cat K (r.slUncupped ops scale R d N) (r.slRegrouped ops scale R d N) :=
  slUncupped_regroup_link ops scale r R d N hcs hc hext hT hX tgtLen tgtLen' hK₀c hK₀r hK₀s
    (slUncupped_regroup_chains ops scale r R d N hcs hc hext hT hX hB hF hRprog hDlt hItems hnode hkeyed hlowC hlowR
      habs hVfar hCrEq hCfLt hCrLen hPartA) hRprog
    (slUncupped_regroup_leafOcc ops scale r R d N hcs hc hext hT hX hB hF hRprog hDlt hItems hVfar hCrEq hCfLt hCrLen
      (tgtLen _ (slUncupped_faces_length ops scale r R d N)))

end Record

end SymPlGH.Paper.Section14Record
