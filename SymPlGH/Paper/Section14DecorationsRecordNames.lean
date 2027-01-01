module

public import SymPlGH.Paper.Section14DecorationsRecordPaths
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStepSound
public import SymPlGH.Paper.Section14RecordPlusEntryValuesStartChains
public import SymPlGH.Paper.Section14RecordPlusRunsChainNormStarts
public import SymPlGH.Paper.Section14RecordPlusEntryValuesTurns
public import SymPlGH.Paper.Section14DecorationsRecordStarts

/-!
# The names of `D⁺` as the names of Lemma 14.47 (Section 14.10)

At a record of the run and a text tuple `y`, the names of the letters of `D⁺` are compared by the chains of letters of
the expansion: `Record.namesJ X x x' g` says that every letter of the node `X` at the occurrence `x` is joined to the
letter at its place at `x'` by a chain of letters whose transport follows the list of `g` (`BlockChainOK`), and
`Record.namesSt X x g` that the reader of the start of the run of the letter of a leaf `X` of the program, which carries
its label, is joined in this way to the letter at `x`. The lists of the leaves of Lemma 14.47 are the values of the
steps of the ribbons at their joints (`Record.stepVal`) and the values of the chains from the starts
(`Record.startVal`) (`Record.leafVals`).

`Record.names_ribbonDiagram`: these satisfy the facts of Lemma 14.45 that Lemma 14.47 reads
(`RibbonDiagram.Names`), when the chains of the descending pass are the ribbons (Lemma 14.40) and the starts of the
ribbons of the letter nodes are found (Lemma 14.46).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Paper.Decorations

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner SymPlGH.Paper.Section14Record SymPlGH.Evaluation.Odd.Record
open SymPlGH.Evaluation.Odd.Record.EvenProg (inPC outPC)

variable {P : PlusData} (Cat : PlusCatalogue P) (K : RecordKit) (r : Record) {RT : RecordDatum P.L} {G : Type}
  [Group G] (TL : LiftedLetters RT P.R.letters G) {A : G → Matrix RT.Reg RT.Reg P.L.K} {act : G → RT.Perms → RT.Perms}
  {hreaders : ∀ l a, RT.readerCount (TL.lo l a) = P.R.readerCount a}
  {τ : G → Equiv.Perm (Σ s, Fin (RT.slots s))} (hτ : SlotTwist TL A act P.R.readerCount hreaders τ) {d : ℕ}
  (code : RT.Perms ↪ Fin d) (y : List (Fin d))

/-- **The value of the joint after the piece `k` of the ribbon of `X`**: the value of the step between the last end
of the piece and the first end of the next. -/
def Record.jointVal (X k : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  match Record.chainOfF Cat K r X with
  | some C => match (C.1[k]?).bind (Record.pieceEnds Cat K r X), (C.1[k + 1]?).bind (Record.pieceEnds Cat K r X) with
    | some e, some e' => Record.stepVal Cat K TL hτ code r y X e.2 e'.1
    | _, _ => 1
  | none => 1

/-- **The lists of the leaves of Lemma 14.47 at `D⁺`**: the values of the joints of the ribbons, and the values of the
chains from the starts of the runs of the letter nodes. -/
def Record.leafVals (ℓ : ℕ) : RT.Perms ⋊[actHom hτ.act hτ.mul] G :=
  if (Nat.unpair ℓ).1 = 0 then
    Record.jointVal Cat K r TL hτ code y (Nat.unpair (Nat.unpair ℓ).2).1 (Nat.unpair (Nat.unpair ℓ).2).2
  else Record.startVal Cat K TL hτ code r y (Record.startSteps Cat K r (Nat.unpair ℓ).2)

theorem leafVals_joint (X k : ℕ) :
    Record.leafVals Cat K r TL hτ code y (jointCode X k) = Record.jointVal Cat K r TL hτ code y X k := by
  simp [Record.leafVals, jointCode]

theorem leafVals_start (X : ℕ) :
    Record.leafVals Cat K r TL hτ code y (startCode X) =
      Record.startVal Cat K TL hτ code r y (Record.startSteps Cat K r X) := by
  simp [Record.leafVals, startCode]

/-- **The comparison of the names at two occurrences of a node of `D⁺`.** -/
def Record.namesJ (X : ℕ) (x x' : Occ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] G) : Prop :=
  BlockChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
    (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y X
    (Record.occOf Cat K r x) (Record.occOf Cat K r x') (listHom hτ.act hτ.mul g)

/-- **The comparison of the label at the start of the run of a leaf `X` of the program with the name of its letter at
the occurrence `x`**, for a leaf whose letter is no colour letter (colour wires carry no labels): the reader of the
start, which carries the label, is joined to the letter at `x`. -/
def Record.namesSt (X : ℕ) (x : Occ) (g : RT.Perms ⋊[actHom hτ.act hτ.mul] G) : Prop :=
  0 < Record.flen Cat K r X → Record.LabelLeaf (Cat := Cat) (K := K) (r := r) X →
    ∃ x₀, (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
      PairChainOK TL code act (inPC TL P.X (Record.tws Cat K r)) (outPC TL P.X (Record.tws Cat K r)) P.X
        (Record.tws Cat K r) (plusPasses (Record.tws Cat K r)) 1 (Record.plusD Cat K r) y x₀
        (blockLetter (Record.tws Cat K r) X (Record.occOf Cat K r x) 0) (listHom hτ.act hτ.mul g)

section Facts

variable {Cat K r}

theorem progNode_rd_ge {i : ℕ} (hi : Cat.n0 r.program ≤ i) : (Record.ribbonDiagram Cat K r).progNode i = .empty := by
  unfold RibbonDiagram.progNode Record.ribbonDiagram
  rw [List.getD_eq_default _ _ (by simp; omega)]

theorem lt_of_slotChild_rd {i c ch : ℕ} (h : (Record.ribbonDiagram Cat K r).slotChild i c = some ch) :
    i < Cat.n0 r.program := by
  by_contra hi
  unfold RibbonDiagram.slotChild at h
  rw [progNode_rd_ge (by omega)] at h
  simp at h

theorem lt_of_leaf_rd {i : ℕ} (h : (Record.ribbonDiagram Cat K r).progNode i = .leaf) : i < Cat.n0 r.program := by
  by_contra hi
  rw [progNode_rd_ge (by omega)] at h
  cases h

theorem isLetterNode_of_leaf {i : ℕ} (h : (Record.ribbonDiagram Cat K r).progNode i = .leaf) :
    Record.isLetterNode Cat K r i = true := by
  have hi := lt_of_leaf_rd h
  rw [progNode_rd hi] at h
  unfold Record.isLetterNode
  cases hn : (Record.tws Cat K r).getD i .empty <;> rw [hn] at h <;> simp [convNode] at h ⊢

theorem occOf_mem_pathOf {X : ℕ} {x : Occ} (hx : x ∈ (Record.ribbonDiagram Cat K r).path X) :
    X < Cat.n0 r.program ∧ 0 < Record.flen Cat K r X ∧ ∃ C, Record.chainOfF Cat K r X = some C ∧
      Record.occOf Cat K r x ∈ chainPath (Record.pieceBase Cat K r X) C := by
  obtain ⟨hX, hL, C, hC⟩ := descOf_rd_ne_nil (RibbonDiagram.descOf_ne_nil_of_mem hx)
  refine ⟨hX, hL, C, hC, ?_⟩
  rw [← pathOf_eq Cat K r hC, ← path_rd hX hL]
  exact List.mem_map_of_mem hx

end Facts

variable {Cat K r TL hτ code y}

variable [RT.PrincipalReaders] (htr : Cat.TransColour) (hcov : r.Covered Cat K)
  (htyp : LetTyped P.X (Record.tws Cat K r) (Record.plusD Cat K r))
  (hpass : ∀ {X : ℕ}, X < Cat.n0 r.program → ∀ {B B' : OccBlock},
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B →
      OccAt (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X B' → ∀ {o : ℕ},
      CrossStep (Record.tws Cat K r) (Record.plusTagged Cat K r).2 X o B B' →
      ∃ l s t, (o, CExpr.table l s t) ∈ leavesFrom (Record.plusTagged Cat K r).2 0 ∧
        ∀ p < Record.flen Cat K r X, ∃ j, j < (portWordAt (Record.tws Cat K r) t).length ∧
          plusPasses (Record.tws Cat K r) l s t j ∧
          blockLetter (Record.tws Cat K r) X B' p = (o, (portWordAt (Record.tws Cat K r) s).length + j) ∧
          blockLetter (Record.tws Cat K r) X B p =
            (o, tableCont (Record.tws Cat K r) s (portWordAt (Record.tws Cat K r) s).length j))
  (hσ : ∀ x, TL.σ (P.X.letterOf (dualLetter x)) * TL.σ (P.X.letterOf x) = 1)
  (hdualL : ∀ (l : G) (x : Letter),
      TL.lo (TL.σ (P.X.letterOf x) * l) (P.X.letterOf (dualLetter x)) = RT.dual (TL.lo l (P.X.letterOf x)))
  (hds : ∀ b, RT.letterSort (RT.dual b) = RT.letterSort b)
  (hspec : ∀ X C, X < Cat.n0 r.program → 0 < Record.flen Cat K r X → Record.chainOfF Cat K r X = some C →
      Record.ChainSpec Cat K r X C)
  (hst : ∀ ℓ C, ℓ < Cat.n0 r.program → Record.isLetterNode Cat K r ℓ = true → Record.chainOfF Cat K r ℓ = some C →
      (∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a) →
      ∃ x₀, (x₀, Record.startLabel Cat K r x₀) ∈ varLetters (Record.plusD Cat K r) 0 0 ∧
        Record.StartChainOK Cat K r (Record.plusD Cat K r) (plusPasses (Record.tws Cat K r)) x₀
          (Record.startSteps Cat K r ℓ) (blockLetter (Record.tws Cat K r) ℓ C.2.1 0))
  (hfound : ∀ ℓ C, ℓ < Cat.n0 r.program → Record.LabelLeaf (Cat := Cat) (K := K) (r := r) ℓ →
      Record.chainOfF Cat K r ℓ = some C →
      ∃ a, Record.AuxEnd Cat K r a ∧ RunLinked (Record.plusTagged Cat K r).1 (Record.plusTagged Cat K r).2
        (blockLetter (Record.tws Cat K r) ℓ C.2.1 0) a)

include htr hcov htyp hpass hσ hdualL hds hspec hst hfound in
/-- **The names of `D⁺` satisfy the facts that Lemma 14.47 reads.** -/
theorem names_ribbonDiagram :
    (Record.ribbonDiagram Cat K r).Names (Record.leafVals Cat K r TL hτ code y) (Record.namesJ Cat K r TL hτ code y)
      (Record.namesSt Cat K r TL hτ code y) := by
  have hin : ∀ s, inPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (inLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  have hout : ∀ s, outPC TL P.X (Record.tws Cat K r) s = wordPerm TL.σ (outLettersC P.X (Record.tws Cat K r) s) :=
    fun _ => rfl
  refine ⟨fun Y x hx => ?_, fun Y x x' g h => ?_, fun Y x x' x'' g h hJ hJ' => ?_, fun Y k hk x x' hl hh => ?_,
    fun Q c ch hsl x hx x' hx' g hJ => ?_, fun Y hY x hx => ?_, fun Y x x' g h hSt hJ => ?_⟩
  · -- refl
    obtain ⟨hX, hL, C, hC, hm⟩ := occOf_mem_pathOf hx
    unfold Record.namesJ
    rw [map_one]
    exact BlockChainOK.refl code act _ 1 y ((occAt_plusD_iff Cat K r htr hcov hX _).mp (((hspec Y C hX hL hC).cover _).mpr hm))
  · -- symm
    unfold Record.namesJ at h ⊢
    rw [map_inv]
    exact BlockChainOK.symm code act _ h
  · -- trans
    unfold Record.namesJ at hJ hJ' ⊢
    rw [map_mul]
    exact BlockChainOK.trans code act _ hin hout hσ hdualL hds hJ hJ'
  · -- junction
    have hne : (Record.ribbonDiagram Cat K r).descOf Y ≠ [] := by
      intro he; rw [he] at hk; simp at hk
    obtain ⟨hX, hL, C, hC⟩ := descOf_rd_ne_nil hne
    have hd := descOf_rd_chain hX hL hC
    have hkC : k + 1 < C.1.length := by rw [hd] at hk; simpa using hk
    have hs1 : (Record.ribbonDiagram Cat K r).segOf Y k = pieceSeg C.1[k] := by
      rw [RibbonDiagram.segOf_eq (by rw [hd]; simp; omega)]; simp [hd]
    have hs2 : (Record.ribbonDiagram Cat K r).segOf Y (k + 1) = pieceSeg C.1[k + 1] := by
      rw [RibbonDiagram.segOf_eq (by rw [hd]; simpa using hkC)]; simp [hd]
    rw [hs1] at hl
    rw [hs2] at hh
    have hl' := congrArg (Option.map (Record.occOf Cat K r)) hl
    have hh' := congrArg (Option.map (Record.occOf Cat K r)) hh
    rw [← List.getLast?_map, segPath_rd hX hL hC (List.getElem_mem (by omega))] at hl'
    rw [← List.head?_map, segPath_rd hX hL hC (List.getElem_mem hkC)] at hh'
    obtain ⟨e, e', he, he', hoe, hoe', hsd⟩ := (hspec Y C hX hL hC).joints k hkC
    obtain ⟨e0, he0, -, hl0⟩ := (hspec Y C hX hL hC).ends C.1[k] (List.getElem_mem (by omega))
    obtain ⟨e1, he1, hh1, -⟩ := (hspec Y C hX hL hC).ends C.1[k + 1] (List.getElem_mem hkC)
    rw [he] at he0; cases he0
    rw [he'] at he1; cases he1
    rw [hl0] at hl'
    rw [hh1] at hh'
    simp only [Option.map_some, Option.some.injEq] at hl' hh'
    rw [trV_rd _ hX (by unfold Record.descR; rw [ite_of_pos_rd hL, hC]; simpa using (by omega : k < C.1.length)),
      leafVals_joint]
    have hjv : Record.jointVal Cat K r TL hτ code y Y k = Record.stepVal Cat K TL hτ code r y Y e.2 e'.1 := by
      unfold Record.jointVal
      rw [hC]
      simp only [List.getElem?_eq_getElem (by omega : k < C.1.length), List.getElem?_eq_getElem hkC,
        Option.bind_some, he, he']
    rw [hjv]
    unfold Record.namesJ
    rw [← hl', ← hh']
    obtain ⟨sd, hsd'⟩ := Option.isSome_iff_exists.mp hsd
    exact blockChainOK_stepVal Cat K TL hτ code _ htr r hcov htyp hpass hX hoe hoe' y hsd'
  · -- part
    have hQ := lt_of_slotChild_rd hsl
    obtain ⟨dd, b, hsO⟩ := slotOf_of_slotChild hQ hsl
    have hch := RibbonDiagram.slotChild_lt hsl
    obtain ⟨-, hlen⟩ := slotAt_len _ (slotAt_of_slotOf Cat K r hsO hch)
    unfold Record.namesJ at hJ ⊢
    rw [occOf_partOcc hsO, occOf_partOcc hsO]
    exact BlockChainOK.subBlock code act _ hlen hJ
  · -- start
    have hYn := lt_of_leaf_rd hY
    have hlet := isLetterNode_of_leaf hY
    rw [startEndOf_rd] at hx
    simp only [Bool.false_eq_true, ↓reduceIte] at hx
    intro hL hlab
    obtain ⟨-, -, C, hC⟩ := descOf_rd_ne_nil (RibbonDiagram.descOf_ne_nil_of_mem (List.mem_of_mem_head? hx))
    obtain ⟨x₀, hmem, hch⟩ := hst Y C hYn hlet hC (hfound Y C hYn hlab hC)
    have hocc : Record.occOf Cat K r x = C.2.1 := by
      have h1 := congrArg (Option.map (Record.occOf Cat K r)) hx
      rw [← List.head?_map, path_rd hYn hL, pathOf_eq Cat K r hC, (hspec Y C hYn hL hC).path.1] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      exact h1.symm
    refine ⟨x₀, hmem, ?_⟩
    rw [stTrV_rd _ hYn, leafVals_start, hocc]
    exact pairChainOK_startChain Cat K r TL hτ code htr hcov (by omega) htyp hpass hσ hdualL hds hspec y _ _ _ hch
      (leafEntry_of_varLetters Cat K r TL hmem)
  · -- startJ
    intro hL hF
    obtain ⟨x₀, hm, hp⟩ := hSt hL hF
    refine ⟨x₀, hm, ?_⟩
    rw [map_mul]
    exact PairChainOK.trans code act _ hin hout hσ hdualL hds hp (hJ 0 hL)

end SymPlGH.Paper.Decorations
