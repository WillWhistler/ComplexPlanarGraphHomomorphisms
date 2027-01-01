module

public import SymPlGH.Paper.Section14RecordPlusRunsMoveWBMergeRotBlocks

/-!
# Occurrences chained to the target (Lemma 14.40, the occurrences of a written content)

`TgtBlockAt c W Q TB L w R kd`: the occurrence `TB` of `Q` in the expression `c` stands, letter by letter, at the
letters of the target of `c` of the occurrence `kd` of `Q` in the port `w` of the ports `W = L ++ w :: R` of the
target. `FreshRep c Inh W Q`: every occurrence of `Q` in `c` is chained in `c` to an inherited one (`Inh`) or to
such an occurrence at the target. Every expression is one with all its occurrences inherited (`FreshRep.base`); the property
passes through a juxtaposition (`FreshRep.tensor`), and occurrences read from the leaf `o` are those read from `0`,
moved (`OccAtO.offset_iff`, `ChainO.offset`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH.NativeOwner SymPlGH.Evaluation.Odd.Record

variable {P : PlusData} (Cat : PlusCatalogue P) (ws : WordProgram)

/-- An occurrence moved by `o` leaves. -/
def shiftB (o : ℕ) (B : OccBlock) : OccBlock := ⟨B.leaf + o, B.port, B.off, B.rev⟩

/-! ## Offsets -/

section Offset

variable {n : ℕ} {S : CouponSignature n} (W : WordProgram)

theorem compPairs_offset : ∀ (c : CExpr S) (o : ℕ), compPairs W c o =
    (compPairs W c 0).map fun TS => (TS.1.map (shiftL o), TS.2.map (shiftL o))
  | .comp f g, o => by
      simp only [compPairs, Nat.zero_add, List.map_cons, List.map_append]
      rw [compPairs_offset f o, compPairs_offset g (o + leafCount f), compPairs_offset g (leafCount f),
        runTgt_offset W f o, runSrc_offset W g (o + leafCount f), runSrc_offset W g (leafCount f)]
      simp only [List.map_map]
      congr 1
      · simp only [Prod.mk.injEq]
        constructor
        · apply List.map_congr_left; intro x _; rfl
        · apply List.map_congr_left; intro x _; simp [shiftLB, shiftL, Function.comp_def]; omega
      · congr 1
        apply List.map_congr_left; intro TS _
        simp only [Function.comp_def, List.map_map, Prod.mk.injEq]
        constructor <;> (apply List.map_congr_left; intro x _; simp [shiftL]; omega)
  | .tensor f g, o => by
      simp only [compPairs, Nat.zero_add, List.map_append]
      rw [compPairs_offset f o, compPairs_offset g (o + leafCount f), compPairs_offset g (leafCount f)]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left; intro TS _
      simp only [Function.comp_def, List.map_map, Prod.mk.injEq]
      constructor <;> (apply List.map_congr_left; intro x _; simp [shiftL]; omega)
  | .occ _, _ | .read _, _ | .select _, _ | .table _ _ _, _ | .identity _, _ | .cup _, _ | .cap _, _ => rfl

end Offset

variable {Cat ws}

theorem OccAtO.offset_iff (c : CExpr P.R.signature) (o Q : ℕ) (B : OccBlock) :
    OccAtO Cat ws c o Q (shiftB o B) ↔ OccAtO Cat ws c 0 Q B := by
  unfold OccAtO
  rw [leavesFrom_offset c o]
  constructor
  · rintro ⟨e, he, h1, h2⟩
    obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
    exact ⟨e0, he0, by simp only [shiftB] at h1; omega, h2⟩
  · rintro ⟨e0, he0, h1, h2⟩
    exact ⟨(e0.1 + o, e0.2), List.mem_map.mpr ⟨e0, he0, rfl⟩, by simp [shiftB, h1], h2⟩

theorem blockLetter_shiftB (Q o : ℕ) (B : OccBlock) (p : ℕ) :
    blockLetter (Cat.plusProgram ws) Q (shiftB o B) p = shiftL o (blockLetter (Cat.plusProgram ws) Q B p) := rfl

theorem StepO.offset {c : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : StepO Cat ws c 0 Q B B') :
    StepO Cat ws c o Q (shiftB o B) (shiftB o B') := by
  obtain ⟨T, Sr, hm, hp⟩ := h
  refine ⟨T.map (shiftL o), Sr.map (shiftL o), ?_, fun p hp' => ?_⟩
  · rw [compPairs_offset]; exact List.mem_map.mpr ⟨(T, Sr), hm, rfl⟩
  · obtain ⟨k, h1, h2⟩ := hp p hp'
    refine ⟨k, ?_, ?_⟩
    · rw [List.getElem?_map, h1]; rfl
    · rw [List.getElem?_map, h2]; rfl

/-- **Chains read from the leaf `o`** are the chains read from `0`, moved. -/
theorem ChainO.offset {c : CExpr P.R.signature} {o Q : ℕ} {B B' : OccBlock} (h : ChainO Cat ws c 0 Q B B') :
    ChainO Cat ws c o Q (shiftB o B) (shiftB o B') := by
  induction h with
  | rel a b hab =>
    exact Relation.EqvGen.rel _ _ ⟨(OccAtO.offset_iff c o Q a).mpr hab.1, (OccAtO.offset_iff c o Q b).mpr hab.2.1,
      hab.2.2.offset⟩
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-! ## Occurrences at the target -/

/-- **An occurrence standing at the target** (see the head of the file). -/
def TgtBlockAt (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) (TB : OccBlock) (L : List (ℕ × Bool))
    (w : ℕ × Bool) (R : List (ℕ × Bool)) (kd : ℕ × Bool) : Prop :=
  W = L ++ w :: R ∧ kd ∈ portOccs (Cat.plusProgram ws) Q w ∧ OccAtO Cat ws c 0 Q TB ∧
    ∀ p < Cat.qLen ws Q, (tgtL (Cat.plusProgram ws) c 0)[Cat.pLen ws L + Cat.occPos ws Q kd p]? =
      some (blockLetter (Cat.plusProgram ws) Q TB p)

/-- **Every occurrence inherited or chained to the target** (see the head of the file). -/
def FreshRep (c : CExpr P.R.signature) (Inh : OccBlock → Prop) (W : List (ℕ × Bool)) (Q : ℕ) : Prop :=
  ∀ B, OccAtO Cat ws c 0 Q B → (∃ B', Inh B' ∧ ChainO Cat ws c 0 Q B B') ∨
    ∃ L w R kd TB, TgtBlockAt (Cat := Cat) (ws := ws) c W Q TB L w R kd ∧ ChainO Cat ws c 0 Q B TB

theorem FreshRep.base (c : CExpr P.R.signature) (W : List (ℕ × Bool)) (Q : ℕ) :
    FreshRep (Cat := Cat) (ws := ws) c (OccAtO Cat ws c 0 Q) W Q :=
  fun B hB => .inl ⟨B, hB, Relation.EqvGen.refl _⟩

/-- **The target blocks of identities on ports**: the occurrence at the run `i` of the identities on `W` stands at
the letters of the target there. -/
theorem tgtBlock_idRuns {c : CExpr P.R.signature} {W : List (ℕ × Bool)} {o Q : ℕ}
    (htgt : tgtL (Cat.plusProgram ws) c 0 = Cat.runsLetters ws (idRuns W o))
    (hocc : ∀ R ∈ idRuns W o, RunLeaf Cat ws c 0 R) {i : ℕ} {R : PRun} (hR : (idRuns W o)[i]? = some R)
    {kd : ℕ × Bool} (hk : kd ∈ portOccs (Cat.plusProgram ws) Q R.2.1) :
    TgtBlockAt (Cat := Cat) (ws := ws) c W Q (Cat.runBlock ws Q R kd) (W.take i) R.2.1 (W.drop (i + 1)) kd := by
  have hi : i < (idRuns W o).length := (List.getElem?_eq_some_iff.mp hR).1
  have hRi : (idRuns W o)[i] = R := (List.getElem?_eq_some_iff.mp hR).2
  have hiW : i < W.length := by rw [length_idRuns] at hi; exact hi
  have hpw : W[i] = R.2.1 := by
    have := runs_port (idRuns_ports W o) hR
    rw [List.getElem?_eq_getElem hiW] at this; exact Option.some.inj this
  refine ⟨by rw [← hpw, ← List.drop_eq_getElem_cons hiW, List.take_append_drop], hk, (hocc R (List.mem_of_getElem? hR)).occ Cat ws hk,
    fun p hp => ?_⟩
  rw [htgt, runsLetters_split Cat ws _ i hi, hRi]
  have hlen : (Cat.runsLetters ws ((idRuns W o).take i)).length = Cat.pLen ws (W.take i) := by
    rw [length_runsLetters, List.map_take, idRuns_ports]
  rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [length_runLetters]; exact runOccPos_lt Cat ws Q hk hp)]
  exact runBlock_letter Cat ws Q R hk hp

end SymPlGH.Paper.Section14Record
