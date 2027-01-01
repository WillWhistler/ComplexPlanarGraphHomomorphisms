module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBStageVacAddOcc

/-!
# The leaves and the chains of a crossing added with an emitted vector (Theorem 14.10, proof of Lemma 14.23)

Let a crossing `kM` by the letter `pM` of `M` be added with a wire (`Record.AddShape`), where the new content of the
first face is an emitted vector (`VacDiskShape`): boxes without occurrences, the cup on `M`, the map `J` of the stored
form of the old content after the leaves of the head `A`, and the identity on the dual `pD` of `M`, the cup joined to
the identity by the band of the composite; and where the new content of the second face is the old one beside a box
without occurrences. When `pM` and `pD` occur nowhere in the old diagram:

* an old letter node occurs in the new contents only at the images of its old occurrences, and not at the sides of
  `kM` (`Record.AddShape.vacOccD`, `Record.AddShape.vacOccB`, `Record.AddShape.vacOccM`);
* the leaf `pM` occurs only on created letters, and two of its occurrences on one run are one letter
  (`Record.AddShape.vacNewLeafOcc`, `Record.AddShape.vacNewLeafWires`);
* the shared leaves are those of the old diagram, `pM` excepted, which is not shared
  (`Record.AddShape.vacSharedEq`, `Record.AddShape.vacNewLeafShared`);
* the chains of the old diagram give those of the new one; the occurrences of `pM` are chained through the band, the
  target of the identity and the two sides of `kM`, and `pD` occurs once (`Record.AddShape.vacChains`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit)

/-- **An emitted vector as the new content of the face `fD`**: an occurrence lies in the boxes `B₀`, `H₀` (which
carry no occurrence of a node of the program), at the cup on `pM` (leaf `cl`, before `J`), at the identity on `pD`
(the last leaf, after `J`), or inside `J`, placed after the leaves of the head `A`; the band of the composite joins the
cup to the identity, and the target is that of `J` placed, then the letter of the identity. -/
structure VacDiskShape (r R : Record) (fD pM pD : ℕ) (E A B₀ H₀ J : CExpr P.R.signature) (cl : ℕ) : Prop where
  content : Record.nodeTagged Cat K R (Record.faceContent R fD) = E
  cases : EmitOccCases (Cat.plusProgram r.program) E B₀ H₀ J cl (leafCount A + leafCount J) (leafCount A)
    (Cat.flatAddr r.program pM, false) (Cat.flatAddr r.program pD, false)
  box₀ : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) B₀ (Cat.flatAddr r.program q) B
  box₁ : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) H₀ (Cat.flatAddr r.program q) B
  cl_lt : cl < leafCount A
  band : ChainStep (Cat.plusProgram r.program) E (Cat.flatAddr r.program pM) ⟨cl, 0, 0, false⟩
    ⟨leafCount A + leafCount J, 0, 0, true⟩
  cup : OccAt (Cat.plusProgram r.program) E (Cat.flatAddr r.program pM) ⟨cl, 0, 0, false⟩
  ident : ∀ Q kd, kd ∈ portOccs (Cat.plusProgram r.program) Q (Cat.flatAddr r.program pD, false) →
    OccAt (Cat.plusProgram r.program) E Q ⟨leafCount A + leafCount J, 0, kd.1, kd.2⟩
  tgt : runTgt (Cat.plusProgram r.program) E 0 =
    (runTgt (Cat.plusProgram r.program) J 0).map (shiftLB (leafCount A)) ++ [(addI A J, false)]
  emb : Embeds (Cat.plusProgram r.program) J (leafCount A) E

variable {Cat K}

section Leaves

variable {r R : Record} {fD fB kM pM pD : ℕ} {βD φD : ℕ × ℕ → ℕ × ℕ} {ND GD NB : ℕ × ℕ → Prop}
  {uD uB : ℕ × ℕ} {CED CEB : ℕ → ℕ → Prop}
  {E A B₀ H₀ J C Y Bx : CExpr P.R.signature} {cl : ℕ}
  {back fwd : ℕ × ℕ → ℕ × ℕ} {bBack bFwd : ℕ → OccBlock → OccBlock} {NewM NewC : ℕ × ℕ → Prop}

/-- A side of an old key carries the occurrences of the old diagram. -/
theorem Record.AddShape.wOcc_side_iff
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    {q p κ c k : ℕ} (hκ : κ ≠ kM) : Record.WOcc Cat K R q p (.side κ c k) ↔ Record.WOcc Cat K r q p (.side κ c k) := by
  have hs := h.kept κ hκ
  simp only [Record.WOcc, hs.cross, hs.read, hs.dual, h.prog, h.itemLenEq]

/-- **An old letter node does not occur at the sides of `kM`.** -/
theorem Record.AddShape.vacOccM
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hFR : Cat.FlatReach) (hB : Backward r.program) (hpM : ∃ c o, r.program.getD pM .empty = .letter c o)
    (hpD : r.program.getD pD .empty = .dual pM) (hDl : pD < r.program.length) :
    ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ q = pM → ∀ p c k,
      ¬ Record.WOcc Cat K R q p (.side kM c k) := by
  intro q hq hqM p c k hx
  obtain ⟨-, -, p', hp', kd, hkd, -⟩ := hx
  have hp'M : p' = pM := by
    rcases hp' with hc | ⟨d, hd⟩
    · exact (h.crossM p').mp hc
    · exact absurd hd (h.freshR p' d)
  subst hp'M
  rw [h.prog, (emit_noReach_occ (Cat := Cat) hFR hB hpM hpD hDl hq hqM _).1] at hkd
  exact List.not_mem_nil hkd

/-- **Two occurrences of a leaf of one letter on one run are one letter.** -/
theorem Record.AddShape.vacNewLeafWires
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hMl : pM < r.program.length) :
    ∀ q q', q = pM → q' = pM → ∀ p p' x y, Record.WOcc Cat K R q p x → Record.WOcc Cat K R q' p' y →
      Record.WLinked Cat K R x y → q = q' ∧ p = p' := by
  intro q q' hq hq' p p' x y hx hy _
  rw [hq] at hx; rw [hq'] at hy
  have hMl' : pM < R.program.length := by rw [h.prog]; exact hMl
  have h1 := wOcc_lt_itemLen hMl' hx
  have h2 := wOcc_lt_itemLen hMl' hy
  rw [h.lenM] at h1 h2
  exact ⟨by rw [hq, hq'], by omega⟩

/-- **The shared leaves of the new diagram are the old ones**, away from `pM`, when the item nodes are those of the
old diagram and `pM`. -/
theorem Record.AddShape.vacSharedEq
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hpM : ∃ c o, r.program.getD pM .empty = .letter c o)
    (hitems : ∀ x, x ∈ Record.itemNodes R ↔ x ∈ Record.itemNodes r ∨ x = pM) :
    ∀ q, ¬ q = pM → (Record.SharedLeaf K R q ↔ Record.SharedLeaf K r q) := by
  intro q hqM
  have hpf : Record.PortFree R q ↔ Record.PortFree r q := by
    unfold Record.PortFree; rw [h.prog, h.exprs]
  unfold Record.SharedLeaf
  rw [h.prog, hpf]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun x hx => h2 x ((hitems x).mpr (.inl hx))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x hx hr => ?_⟩
    rcases (hitems x).mp hx with hx | rfl
    · exact h2 x hx hr
    · exact hqM (progReach_letter hpM hr)

/-- **The leaf `pM` of the new crossing is not shared.** -/
theorem Record.AddShape.vacNewLeafShared
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB) :
    ¬ Record.SharedLeaf K R pM := by
  rintro ⟨-, h2⟩
  refine h2 pM ?_ (ProgReach.refl pM)
  unfold Record.itemNodes
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨(kM, pM), (h.crossM pM).mpr rfl, rfl⟩

variable (D : VacDiskShape Cat K r R fD pM pD E A B₀ H₀ J cl)
  (X : FormRunsX Cat K r J C back fwd bBack bFwd NewM NewC)
  (hC : Record.nodeTagged Cat K r (Record.faceContent r fD) = C)

include D X hC in
/-- **An old letter node occurs in the new content of `fD` at the images of its old occurrences.** -/
theorem Record.AddShape.vacOccD
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hFR : Cat.FlatReach) (hB : Backward r.program) (hpM : ∃ c o, r.program.getD pM .empty = .letter c o)
    (hpD : r.program.getD pD .empty = .dual pM) (hDl : pD < r.program.length) :
    ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ¬ q = pM → ∀ p x,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fD)) (Cat.flatAddr r.program q) p x →
      ¬ embNew (leafCount A) (leafCount J) NewM x ∧ ∃ y, OccLetter (Cat.plusProgram r.program)
        (Record.nodeTagged Cat K r (Record.faceContent r fD)) (Cat.flatAddr r.program q) p y ∧
        LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fD)) 0 y
          (back (unshiftL (leafCount A) x)) := by
  intro q hq hqM p x hx
  rw [D.content] at hx
  rw [hC]
  exact vacAdd_occOld D.cases X hFR hB hpM hpD hDl D.box₀ D.box₁ q p x hq hqM hx

/-- **An old letter node occurs in the new content of `fB` at its old occurrences.** -/
theorem Record.AddShape.vacOccB
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hBx : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) Bx (Cat.flatAddr r.program q) B) :
    ∀ q, (∃ c o, r.program.getD q .empty = .letter c o) → ∀ p x,
      OccLetter (Cat.plusProgram r.program) (Record.nodeTagged Cat K R (Record.faceContent R fB)) (Cat.flatAddr r.program q) p x →
      ¬ (leafCount Y ≤ x.1) ∧ ∃ y, OccLetter (Cat.plusProgram r.program)
        (Record.nodeTagged Cat K r (Record.faceContent r fB)) (Cat.flatAddr r.program q) p y ∧
        LinkedAt (Cat.plusProgram r.program) (Record.nodeTagged Cat K r (Record.faceContent r fB)) 0 y (id x) := by
  intro q hq p x hx
  rw [hYe] at hx
  rw [hYo]
  exact vacAdd_occB (hBx q (letter_lt_sw hq)) hx

include D X hC in
/-- **The leaf `pM` occurs in the new diagram only on created letters.** -/
theorem Record.AddShape.vacNewLeafOcc
    (h : Record.AddShape Cat K r R fD fB kM pM βD φD id id ND GD NB (fun _ => False) uD uB CED CEB)
    (hYe : Record.nodeTagged Cat K R (Record.faceContent R fB) = .tensor Y Bx)
    (hYo : Record.nodeTagged Cat K r (Record.faceContent r fB) = Y)
    (hBx : ∀ q < r.program.length, ∀ B, ¬ OccAt (Cat.plusProgram r.program) Bx (Cat.flatAddr r.program q) B)
    (hMl : pM < r.program.length) (noM : ∀ B, ¬ Record.WBlockAt Cat K r pM B) :
    ∀ p x, Record.WOcc Cat K R pM p x →
      Record.addNew fD fB kM (embNew (leafCount A) (leafCount J) NewM) (fun x => leafCount Y ≤ x.1) x := by
  intro p x hx
  cases x with
  | content f y =>
    obtain ⟨hf, ho⟩ := hx
    have hf' : f < r.faces.length := by rw [← h.len]; exact hf
    rw [h.plusW, h.prog] at ho
    obtain ⟨hp, B, hB, rfl⟩ := (occLetter_iff _ _ _ _ _).mp ho
    by_cases hD : f = fD
    · subst hD
      rw [D.content] at hB
      left
      refine ⟨rfl, Or.inl ?_⟩
      rintro ⟨h1, h2⟩
      simp only [blockLetter] at h1 h2
      rcases D.cases _ B hB with ⟨B', hB'⟩ | ⟨B', hB'⟩ | ⟨hl, -, -⟩ | ⟨hl, -, -⟩ | ⟨-, hJ⟩
      · exact D.box₀ pM hMl B' hB'
      · exact D.box₁ pM hMl B' hB'
      · have := D.cl_lt; omega
      · omega
      · by_cases hsh : Record.SharedLeaf K r pM
        · exact X.sharedNoOcc pM p _ hsh ((occLetter_iff _ _ _ _ _).mpr ⟨hp, _, hJ, rfl⟩)
        · exact noM (.content _ (bBack pM (unshiftB (leafCount A) B))) ⟨hf', by rw [hC]; exact X.block pM hMl hsh _ hJ⟩
    · by_cases hBf : f = fB
      · subst hBf
        rw [hYe] at hB
        exact absurd ⟨hf', by rw [hYo]; exact vacAdd_occAtB (hBx pM hMl) hB⟩ (noM (.content _ B))
      · rw [h.tag f hD hBf] at hB
        exact absurd ⟨hf', hB⟩ (noM (.content f B))
  | side κ c k =>
    by_cases hκ : κ = kM
    · exact hκ
    · exfalso
      have hx' := (h.wOcc_side_iff hκ).mp hx
      obtain ⟨hp, hkc, p', hp', kd, hkd, -⟩ := hx'
      exact noM (.side κ c kd.1 kd.2) ⟨hkc, p', hp', hkd⟩

end Leaves

end SymPlGH.Paper.Section14Record
