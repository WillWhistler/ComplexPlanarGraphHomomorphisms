module

public import SymPlGH.Even.Direct.White.WhitePetalStateReplay
public import SymPlGH.Even.Direct.Seed.SeedReplays

/-!
# The replay of the move of a white petal: the clear and the fold

Lemma 14.11. Labelled words that replay the ribbons of
old letters of the bundled front replay those of the drawing after the clear of a transparent interior, where the loop
leaves and every remaining ribbon keeps its word (`tag4Clear_replays`); if they give the born wire its word, they replay
those of the folded drawing, where the gather keeps every ribbon outside the interior with its word and writes the born
wire, and the fold keeps every remaining ribbon with its word and writes the leg of the decoder and the host ribbon
after its corner, of physical letters (`tag4Fold_replays`). So the events of the move replay the drawing after the
move from labelled words that replay the state and agree above the base with the entrance labels of the born wires
(`tag4_replays`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The replay of the clear of a transparent interior** (Section 14): the loop leaves and every
remaining ribbon keeps its word. -/
theorem tag4Clear_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = none) {L : ℕ → LabelledWord}
    (rep : ReplaysOn T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m) L) :
    ReplaysOn T.oldLetters (T.tag4WriteClear M hostIn legs root stem fringe d base
      (T.tag4IO M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m) m)
      L := by
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = none := hω
  have C := X.petalGather_clear R FR H hω'
  obtain ⟨-,-,-,-,-,-,wuL,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  rw [wuL] at C
  obtain ⟨-,-,-,-,-,namesC,wordsC⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb (T.tag4IO M hostIn legs root stem fringe d base m)
    (T.tag4Interior M hostIn legs root stem fringe d base m)
    (cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))))
      (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))) ::
      T.tag4Outer M hostIn legs root stem fringe old d base m) C
  intro e he hold
  obtain ⟨heL,hout⟩ := (namesC e).mp he
  rw [wordsC e hout] at hold ⊢
  exact rep e heL hold

/-- **The replay of the fold** (Section 14): labelled words that replay the bundled front and give the born
wire its word replay the folded drawing. -/
theorem tag4Fold_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v)
    {ω : ℕ} (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) {L : ℕ → LabelledWord}
    (rep : ReplaysOn T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m) L)
    (born : (L (sweepName base 6 0)).map Prod.fst = [(X.vacLetter ω,true)]) :
    ReplaysOn T.oldLetters (T.tag4Folded X M hostIn legs root stem fringe d base m ω) L := by
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hω
  obtain ⟨sc,-,G,-,-⟩ := X.petalGather_fold R FR H hω'
  have gL := T.tag4Loop_gatherNodes R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb oldNP gOld
  have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v :=
    fun v hv => (gL v (mem_bigonInterior.mp hv).1).1
  obtain ⟨-,-,namesG,wordsG,wrG,-,-⟩ := X.gatherOwner_facts R FR H recInt hω'
  obtain ⟨-,-,-,-,-,-,-,-,-,names₁,words₁,-⟩ := X.fuseWrite_spec
    (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (T.tag4Interior M hostIn legs root stem fringe d base m)
    (T.tag4IO M hostIn legs root stem fringe d base m) [(sweepName base 4 1,false)] H.wf H.hn H.kinds H.ports H.nodup
    H.bd_out (by simp) H.in_names H.oldBased H.plane H.joined
  obtain ⟨-,-,-,-,-,-,wuL,-,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem
    fringe W d w hub mates base hbase Ob₁ order nb
  have G' := G
  rw [wuL] at G'
  obtain ⟨-,-,-,-,-,namesFo,wordsFo,w51,w52⟩ := T.tag4WriteFold_spec R Pone M m hostIn legs physical old
    root stem fringe W d w hub mates base hbase Ob₁ order nb X ω (sweepName base 6 0) []
    (T.tag4Interior M hostIn legs root stem fringe d base m)
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Outer M hostIn legs root stem fringe old d base m)
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) sc G'
  obtain ⟨-,-,-,-,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesSw,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have outM : ∀ k j, sweepName base k j ∉ m.2.1.map Prod.fst := fun k j => sweepName_out m base hbase k j
  -- no ribbon of the gathered drawing is named at the step `5`
  have five : ∀ e ∈ (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.1.map Prod.fst, ∀ j,
      e ≠ sweepName base 5 j := by
    intro e he j h
    subst h
    rcases (namesG _).mp he with h | h
    · obtain ⟨hL,-⟩ := (names₁ _).mp h
      rcases (namesL _).mp hL with ⟨hF,-⟩ | h | h
      · rcases namesSw _ hF with h | ⟨k,j',hk,e⟩
        · exact outM 5 j h
        · have := (inj e).1
          rcases hk with h | h <;> omega
      · have := (inj h).1; omega
      · have := (inj h).1; omega
    · have := (inj h).1; omega
  show ReplaysOn T.oldLetters (T.tag4WriteFold M hostIn legs root stem fringe d base X ω (sweepName base 6 0) []
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)) L
  intro e he hold
  rcases (namesFo e).mp he with ⟨heG,hout⟩ | rfl | rfl
  · have hw := wordsFo e (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hout ⊢
      exact ⟨hout.1,hout.2.1,hout.2.2,five e heG 1,five e heG 2⟩)
    rw [hw] at hold ⊢
    rcases (namesG e).mp heG with heF | rfl
    · obtain ⟨heL,hIO⟩ := (names₁ e).mp heF
      rw [wordsG e heF,words₁ e heL hIO] at hold ⊢
      exact rep e heL hold
    · rw [wrG]; exact born
  · exact absurd (hold _ (by rw [w51]; exact List.mem_singleton_self _)) (T.strand_notOld _)
  · exact absurd (hold _ (by rw [w52]; exact List.mem_singleton_self _)) T.physicalLetters.2.2

/-- **The events of the move of a white petal replay the drawing after the move** (for Lemma 14.13):
labelled words that replay
the ribbons of old letters of the state and read, at every slot of the sweep, the entrance label of the words `Wb` of
the born wires replay, after the events of the move, every ribbon of old letters of the drawing after the move. -/
theorem tag4_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
    (FR : X.FuseRouteTyped R) (M M' : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail =
      Ob₁ ++ [root (M.pair d)])
    (col' : M'.Coloured)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {rf : ℕ → ℕ} (F : StemFaces T M m old stem fringe rf) {ds : List ℕ}
    (cB : ChainAt M root (M.face (M.rot d)) (sweepName base 2 0) (tag4Chain M legs root d base) ds)
    (dsMem : ∀ k, k ∈ ds ↔ k ∈ M.blackDarts ∧ M.vertex k = M.vertex (M.face (M.rot d)) ∧ k ≠ M.face (M.rot d))
    (gOld : ∀ v ∈ old, T.GatherNode m v) (opp : OldOpposite T.oldLetters m) (based : T.OldBased m)
    (planar : m.toMap.IsPlanar) (kindsOld : ∀ v ∈ old, X.FuseNode m.1 (macroWord m) v)
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v) (Wb : ℕ → Word)
    (bornWords : ∀ e, base ≤ e → Wb e = bornWb (T.tag4Born X M hostIn legs root stem fringe d base m) e)
    (L : ℕ → LabelledWord) (rep : ReplaysOn T.oldLetters m L)
    (slots : ∀ k j, L (sweepName base k j) = entranceLabel Wb (sweepName base k j)) :
    ReplaysOn T.oldLetters (T.tag4Write X M hostIn legs root stem fringe d base m)
      (replayRecord L (T.tag4Events M hostIn legs root stem fringe d base m)) := by
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Write_bare X M hostIn legs root stem fringe d base m hb,
      T.tag4Events_bare M hostIn legs root stem fringe d base m hb]
    exact T.tag4Bare_replays M m (NamesOK.of_wellFormed W.wf) hostIn legs root stem fringe d base hb rep
  have nb := nb_of_not_bare hb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have wb : ∀ k j, k ≤ 4 → Wb (sweepName base k j) = [] := by
    intro k j hk
    rw [bornWords _ (sweepName_ge base k j)]
    cases hf : T.tag4Factor X M hostIn legs root stem fringe d base m with
    | none =>
      rw [T.tag4Born_clear X M hostIn legs root stem fringe d base m hb hf]
      rfl
    | some ω =>
      rw [T.tag4Born_fold X M hostIn legs root stem fringe d base m hb hf]
      have ne : (sweepName base k j == sweepName base 6 0) = false :=
        beq_false_of_ne fun h => by have := (inj h).1; omega
      simp [bornWb,List.lookup,ne]
  have fresh : ∀ k j, k ≤ 4 → L (sweepName base k j) = [] := fun k j hk => by
    rw [slots]
    simp [entranceLabel,wb k j hk]
  obtain ⟨repL,offL⟩ := T.tag4Loop_replays R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order hb L rep fresh
  cases hf : T.tag4Factor X M hostIn legs root stem fringe d base m with
  | none =>
    rw [T.tag4Write_clear X M hostIn legs root stem fringe d base m hb hf]
    exact T.tag4Clear_replays R Pone X FR M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
      Ob₁ order nb col' step F cB dsMem gOld opp based planar kindsOld typedAll hf repL
  | some ω =>
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d base m hb hf]
    refine T.tag4Fold_replays R Pone X FR M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
      Ob₁ order nb col' step F cB dsMem gOld opp based planar kindsOld typedAll hf repL ?_
    have hW : Wb (sweepName base 6 0) = [(X.vacLetter ω,true)] := by
      rw [bornWords _ (sweepName_ge base 6 0),T.tag4Born_fold X M hostIn legs root stem fringe d base m hb hf]
      simp [bornWb,List.lookup]
    rw [offL _ fun k j hk h => by have := (inj h).1; omega,slots,entranceLabel_words,hW]

end ReplayTable

end SymPlGH.Record.Direct
