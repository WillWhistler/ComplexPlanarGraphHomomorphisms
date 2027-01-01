module

public import SymPlGH.Even.Direct.Leaf.LeafWhitePetalStateReplay
public import SymPlGH.Even.Direct.Leaf.LeafBorn
public import SymPlGH.Even.Direct.UnglueLeaves
public import SymPlGH.Even.Direct.White.WhitePetalStateCore

/-!
# The history of the leaves through the move of a white petal

See Lemmas 14.11 and 14.23. The fold keeps the leaf-labelled word of every remaining ribbon: the vacuum ribbon is
re-read at its own address under a fresh name, then renamed back (`ReplayTable.leafWord_petalFold`). The gather of the
interior keeps the leaf-labelled replay when the born wire carries the letter of the current of the vacuum, labelled by
its own letter node (`ReplayTable.FoldedExtraction.leafReplaysOn_gatherWrite`), so the fold of the gathered interior
does (`ReplayTable.leafTag4Fold_replays`); with the bare petal, the bundled front and the clear of a transparent
interior, the events of the move replay the leaf-labelled ribbons of old letters of the drawing after the move
(`ReplayTable.leafTag4_replays`), and the move keeps the history of the leaves
(`ReplayTable.Shape.tag4State_leafHistory`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The fold keeps the leaf-labelled word of every remaining ribbon** (Lemmas 14.11 and 14.34): the vacuum ribbon `r`
is
re-read at its own address under the fresh name `rs`, then renamed back; every other remaining ribbon keeps its
address. -/
theorem leafWord_petalFold (m : Macro) (s : Bool) (X : T.FoldedExtraction) (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd ho : ℕ)
    (X₁ X₂ : List ℕ) (O : List MacroVertex) (nd : [rs, ℓd, ho].Nodup) (rsOut : rs ∉ m.2.1.map Prod.fst) {e : ℕ}
    (he : e ∉ [ℓ₁, la, u, ℓd, ho, rs]) :
    (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd ho X₁ X₂ [] O).leafWord e = m.leafWord e := by
  show ((T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd ho X₁ X₂ [] O).rename (Equiv.swap r rs)).leafWord e = _
  rw [Macro.leafWord_rename_swap]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at he
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := he
  by_cases her : e = r
  · subst her
    rw [Equiv.swap_apply_left]
    exact Macro.leafWord_replaceRegion_fresh m _ _ _ _ (by simpa using nd) rs (m.address e) (by simp)
      fun h' => absurd h' rsOut
  · rw [Equiv.swap_apply_of_ne_of_ne her h₆]
    exact Macro.leafWord_replaceRegion m _ _ _ _ e (by simp [h₁, h₂, her, h₃]) (by simp [h₄, h₅, h₆])

namespace FoldedExtraction

variable {T} (X : T.FoldedExtraction)

/-- **The gather of an interior keeps the leaf-labelled replay** (Lemmas 14.20 and 14.34): the fusion keeps
every remaining ribbon, and the born wire, unglued from either factor, carries the letter of its letter node. -/
theorem leafReplaysOn_gatherWrite {oldLetters : List ℕ} (m : Macro) (hm : NamesOK m) (O : List MacroVertex)
    (IO : List ℕ) (u : ℕ) (s : Bool) (ω r : ℕ) (h₁ : NamesOK (X.fuseWrite m O IO [(u,false)]))
    (hr : r ∉ (X.fuseWrite m O IO [(u,false)]).2.1.map Prod.fst) {L : ℕ → LabelledWord}
    (rep : LeafReplaysOn oldLetters m L)
    (born : L r = unglueLeaf (X.fuseWrite m O IO [(u,false)])
      ((X.fuseF m O IO [(u,false)]).letter (X.vacLetter ω) true)) :
    LeafReplaysOn oldLetters (X.gatherWrite m O IO u s ω r) L := by
  have rep₁ : LeafReplaysOn oldLetters (X.fuseWrite m O IO [(u,false)]) L :=
    (rep.extendWords hm _).replaceRegion_nil _ _ _
  cases s
  · exact leafReplaysOn_unglueWriteLast _ h₁ _ _ _ _ _ _ _ _ hr rep₁ born
  · exact leafReplaysOn_unglueWriteFirst _ h₁ _ _ _ _ _ _ _ _ hr rep₁ born

end FoldedExtraction

/-- The program after the fold is the program of the gathered drawing. -/
theorem tag4Folded_prog (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) (ω : ℕ) :
    (T.tag4Folded X M hostIn legs root stem fringe d base m ω).1 =
      (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).1 :=
  rfl

/-- **The born wire of the fold** (for Lemma 14.13): the letter node of the current of the vacuum reads its
letter in the program after the fusion of the interior, and the program of the gathered drawing is that program
followed by the nodes of the ungluing. -/
theorem tag4Fold_born [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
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
    {ω : ℕ} (hω : T.tag4Factor X M hostIn legs root stem fringe d base m = some ω) :
    (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).1.word
      ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true) = [(X.vacLetter ω,true)] ∧
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).1 =
      (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).1 ++
      unglueWords (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)])
        ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true) := by
  have recNodes : ∀ v ∈ old, T.RecordNode m v := fun v hv => (gOld v hv).1
  have oldNP : ∀ v ∈ old, T.physNode v = false := fun v hv => T.physNode_of_recordNode (gOld v hv).1
  have oldPorts : ∀ v ∈ old, ∀ p ∈ v.2, ∀ a ∈ macroWord m p.1, a.1 ∈ T.oldLetters := fun v hv => (gOld v hv).2.2.2
  have H := T.tag4Loop_fuseHyps R Pone X M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb col' step F cB dsMem recNodes oldPorts opp based planar kindsOld typedAll
  have hω' : (X.fusedNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.bankFactor (M.shore (M.pair d)) = some ω := hω
  have gL := T.tag4Loop_gatherNodes R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb oldNP gOld
  have recInt : ∀ v ∈ T.tag4Interior M hostIn legs root stem fringe d base m,
      T.RecordNode (T.tag4WriteLoop M hostIn legs root stem fringe d base m) v :=
    fun v hv => (gL v (mem_bigonInterior.mp hv).1).1
  obtain ⟨-,-,-,-,-,progG,yWord⟩ := X.gatherOwner_facts R FR H recInt hω'
  exact ⟨yWord, progG⟩

/-- **The leaf-labelled replay of the fold of a gathered interior** (for Lemma 14.13):
labelled words that replay the leaf-labelled ribbons of old letters of the bundled front and give the born wire the
letter of the current of the vacuum, labelled by its letter node, replay those of the folded drawing: the gather keeps
every ribbon outside the interior and writes the born wire, and the fold keeps every remaining ribbon with its
leaf-labelled word and writes the leg of the decoder and the host ribbon after its corner, of letters that are not
old. -/
theorem leafTag4Fold_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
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
    (rep : LeafReplaysOn T.oldLetters (T.tag4WriteLoop M hostIn legs root stem fringe d base m) L)
    (born : L (sweepName base 6 0) = unglueLeaf (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]) ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true)) :
    LeafReplaysOn T.oldLetters (T.tag4Folded X M hostIn legs root stem fringe d base m ω) L := by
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
  obtain ⟨-,-,namesG,-,-,-,-⟩ := X.gatherOwner_facts R FR H recInt hω'
  obtain ⟨-,-,wf₁,-,-,-,-,-,-,names₁,-,-⟩ := X.fuseWrite_spec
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
  -- no ribbon of the fused drawing is named at the steps `5` or `6`
  have late : ∀ e ∈ (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
      (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
      [(sweepName base 4 1,false)]).2.1.map Prod.fst, ∀ k j, 5 ≤ k → e ≠ sweepName base k j := by
    intro e he k j hk h
    subst h
    obtain ⟨hL,-⟩ := (names₁ _).mp he
    rcases (namesL _).mp hL with ⟨hF,-⟩ | h | h
    · rcases namesSw _ hF with h | ⟨k',j',hk',e⟩
      · exact outM k j h
      · have := (inj e).1
        rcases hk' with h | h <;> omega
    · have := (inj h).1; omega
    · have := (inj h).1; omega
  -- no ribbon of the gathered drawing is named at the step `5`
  have five : ∀ e ∈ (T.tag4Gathered X M hostIn legs root stem fringe d base m ω).2.1.map Prod.fst, ∀ j,
      e ≠ sweepName base 5 j := by
    intro e he j h
    rcases (namesG _).mp he with h' | h'
    · exact late e h' 5 j le_rfl h
    · rw [h'] at h
      have := (inj h).1; omega
  have repG : LeafReplaysOn T.oldLetters (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) L :=
    X.leafReplaysOn_gatherWrite _ (NamesOK.of_wellFormed H.wf) _ _ _ _ ω _ (NamesOK.of_wellFormed wf₁)
      (fun h => late _ h 6 0 (by omega) rfl) rep born
  have nd5 : [sweepName base 5 0, sweepName base 5 1, sweepName base 5 2].Nodup := by
    refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => by have := (inj h).2; omega, fun h => by have := (inj h).2; omega⟩
    · rw [List.mem_singleton]
      exact fun h => by have := (inj h).2; omega
  show LeafReplaysOn T.oldLetters (T.tag4WriteFold M hostIn legs root stem fringe d base X ω (sweepName base 6 0) []
    [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω]
    (T.tag4Gathered X M hostIn legs root stem fringe d base m ω)) L
  intro e he hold
  rcases (namesFo e).mp he with ⟨heG,hout⟩ | rfl | rfl
  · have hw := wordsFo e (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hout ⊢
      exact ⟨hout.1,hout.2.1,hout.2.2,five e heG 1,five e heG 2⟩)
    rw [hw] at hold
    have hpf := T.leafWord_petalFold (T.tag4Gathered X M hostIn legs root stem fringe d base m ω) (M.shore (M.pair d))
      X ω (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (sweepName base 6 0) (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (sweepName base 5 0) (sweepName base 5 1) (sweepName base 5 2)
      (tag4OtherLegs M legs root stem d base) [] [T.tag4FoldOwner X M hostIn legs root stem fringe d base m ω] nd5
      (fun h => five _ h 0 rfl) (e := e) (by
        simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hout ⊢
        exact ⟨hout.1,hout.2.1,hout.2.2,five e heG 1,five e heG 2,five e heG 0⟩)
    exact (repG e heG hold).trans hpf.symm
  · exact absurd (hold _ (by rw [w51]; exact List.mem_singleton_self _)) (T.strand_notOld _)
  · exact absurd (hold _ (by rw [w52]; exact List.mem_singleton_self _)) T.physicalLetters.2.2

/-- **The events of the move of a white petal replay the leaf-labelled drawing after the move** (for
Lemma 14.13): labelled words that replay the leaf-labelled ribbons of old letters of the state and carry the words `Bl`
above the base, empty on the slots of the steps `0` to `4` and, at a fold, the letter of the current of the vacuum
labelled by its letter node on the born wire, replay, after the events of the move, every leaf-labelled ribbon of old
letters of the drawing after the move. -/
theorem leafTag4_replays [CharZero K] (R : RouteTyping) (Pone : T.PhysicalOne R) (X : T.FoldedExtraction)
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
    (typedAll : ∀ v ∈ m.2.2, NodeTypedAt T R m v) (Bl : ℕ → LabelledWord)
    (bornL : ∀ ω, ¬Tag4Bare M stem fringe d → T.tag4Factor X M hostIn legs root stem fringe d base m = some ω →
      Bl (sweepName base 6 0) = unglueLeaf (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true))
    (low : ∀ k j, k ≤ 4 → Bl (sweepName base k j) = []) (L : ℕ → LabelledWord)
    (rep : LeafReplaysOn T.oldLetters m L) (slots : ∀ x, base ≤ x → L x = Bl x) :
    LeafReplaysOn T.oldLetters (T.tag4Write X M hostIn legs root stem fringe d base m)
      (replayRecord L (T.tag4Events M hostIn legs root stem fringe d base m)) := by
  by_cases hb : Tag4Bare M stem fringe d
  · rw [T.tag4Write_bare X M hostIn legs root stem fringe d base m hb,
      T.tag4Events_bare M hostIn legs root stem fringe d base m hb]
    exact T.leafTag4Bare_replays M m (NamesOK.of_wellFormed W.wf) hostIn legs root stem fringe d base hb rep
  have nb := nb_of_not_bare hb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  have fresh : ∀ k j, k ≤ 4 → L (sweepName base k j) = [] := fun k j hk =>
    (slots _ (sweepName_ge base k j)).trans (low k j hk)
  obtain ⟨repL,offL⟩ := T.leafTag4Loop_replays R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order hb L rep fresh
  cases hf : T.tag4Factor X M hostIn legs root stem fringe d base m with
  | none =>
    rw [T.tag4Write_clear X M hostIn legs root stem fringe d base m hb hf]
    exact T.leafTag4Clear_replays R Pone X FR M M' m hostIn legs physical old root stem fringe W d w hub mates base
      hbase Ob₁ order nb col' step F cB dsMem gOld opp based planar kindsOld typedAll hf repL
  | some ω =>
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d base m hb hf]
    refine T.leafTag4Fold_replays R Pone X FR M M' m hostIn legs physical old root stem fringe W d w hub mates base
      hbase Ob₁ order nb col' step F cB dsMem gOld opp based planar kindsOld typedAll hf repL ?_
    rw [offL _ fun k j hk h => by have := (inj h).1; omega, slots _ (sweepName_ge base 6 0)]
    exact bornL ω hb hf

/-- **The born leaf-labelled word of the move of a white petal** (for Lemma 14.13): at a fold, the letter of the
current of the gathered vacuum on the wire `sweepName base 6 0`, labelled by the address of its letter node; none
otherwise. -/
def tag4BornLeaf (X : T.FoldedExtraction) (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d base : ℕ) (m : Macro) :
    List (ℕ × LabelledWord) :=
  if Tag4Bare M stem fringe d then [] else
    match T.tag4Factor X M hostIn legs root stem fringe d base m with
    | some ω => [(sweepName base 6 0, unglueLeaf (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
        (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
        [(sweepName base 4 1,false)]) ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d base m)
          (T.tag4Interior M hostIn legs root stem fringe d base m) (T.tag4IO M hostIn legs root stem fringe d base m)
          [(sweepName base 4 1,false)]).letter (X.vacLetter ω) true))]
    | none => []

/-- **The move of a white petal keeps the history of the leaves** (for Lemma 14.13): at written
data of a route-typed shape with a face assignment of its stems, the events of the move are a leaf-labelled run from
the drawing of the state whose prescribed word is, at a fold, the letter of the born wire labelled by its letter node in
the program after the move, which extends that of the state. -/
theorem Shape.tag4State_leafHistory [CharZero K] (X : T.FoldedExtraction) (entrance : MacroState) (M M' : LiveMap)
    (s : MacroState) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex)
    (shape : Shape T entrance M s hostIn legs [] physical old) {d : ℕ} (w : M.WhitePetalAt d)
    (hub : M.face (M.rot d) ≠ M.pair d) {R : RouteTyping} (P : T.PhysicalOne R) (FR : X.FuseRouteTyped R)
    (typed : s.RouteTyped T R) (vacOne : ∀ s', ∀ ω ∈ T.vacua s', R.listOne ω = false)
    (vacTypes : ∀ s', ∀ ω ∈ T.vacua s', ∀ t ∈ R.types ω, t = (([] : Word),[(X.vacLetter ω,true)]))
    (vacPorts : ∀ v ∈ old, T.VacuumNode v → ∃ ω r, v = (.inl ω,[(r,false)]))
    (cupsOld : ∀ v ∈ old, ∀ vb va J₀, v.1 = .inr (.comp (.tensor vb va) J₀) →
      (∀ w, vb = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w)) ∧
        ∀ w, va = .cup w → MagicBlocks.OnWord T.oldLetters (s.1.1.word w))
    (decTyped : ∀ s', ∀ ω ∈ T.vacua s', R.listOne (X.vacDecoder ω) = false →
      (([] : Word),[(X.vacLetter ω,true),(T.L.strand s',false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels))
    (col' : M'.Coloured) (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair)
    {root : ℕ → ℕ} {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf} {rf : ℕ → ℕ}
    (W : WrittenData T M s.1 hostIn legs physical old root stem fringe) (F : StemFaces T M s.1 old stem fringe rf)
    (h : s.LeafHistory T.oldLetters) :
    (T.tag4State X M hostIn legs root stem fringe d s).LeafHistory T.oldLetters := by
  have col := W.coloured
  have sh := W.shored
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col sh
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  obtain ⟨ds,cB,dsMem,-⟩ := W.chainAt bB s.freshBase 2
  obtain ⟨Ob₁,order⟩ := W.tag4_order w hub
  have kindsOld := X.fuseNode_of_shape vacOne vacTypes shape typed vacPorts cupsOld
  have hbase : ∀ e ∈ s.1.2.1.map Prod.fst, e < s.freshBase := fun e he => s.drawingName_lt_freshBase he
  have mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W := fun W h => T.matesOn_old W h
  have gOld : ∀ v ∈ old, T.GatherNode s.1 v := fun v hv =>
    ⟨shape.oldNodes v hv,shape.oldNatural v hv,shape.normalForm v hv,shape.oldPorts v hv⟩
  have typedAll := nodeTypedAt_of_routeTyped T R s typed
  have inj : ∀ {a c e f : ℕ}, sweepName s.freshBase a c = sweepName s.freshBase e f → a = e ∧ c = f := fun h =>
    sweepName_injective s.freshBase h
  -- the run of the move, with the born leaf-labelled word prescribed above the base
  set Bl : ℕ → LabelledWord := fun x =>
    ((T.tag4BornLeaf X M hostIn legs root stem fringe d s.freshBase s.1).lookup x).getD [] with hBl
  have run : LeafRun T.oldLetters (fun x => s.freshBase ≤ x) (fun _ => False) Bl s.1
      (T.tag4Write X M hostIn legs root stem fringe d s.freshBase s.1)
      (T.tag4Events M hostIn legs root stem fringe d s.freshBase s.1) := by
    intro L rep hA
    refine ⟨T.leafTag4_replays R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub mates s.freshBase
      hbase Ob₁ order col' step F cB dsMem gOld shape.opposite shape.oldBased shape.plane.planar kindsOld typedAll Bl
      (fun ω hb hf => ?_) (fun k j hk => ?_) L rep hA, fun _ h => h.elim⟩
    · simp only [hBl, tag4BornLeaf, hb, hf, ↓reduceIte, List.lookup, beq_self_eq_true, Option.getD_some]
    · simp only [hBl, tag4BornLeaf]
      split_ifs
      · rfl
      · split
        · have ne : (sweepName s.freshBase k j == sweepName s.freshBase 6 0) = false :=
            beq_false_of_ne fun h => by have := (inj h).1; omega
          simp only [List.lookup, ne, Option.getD_none]
        · rfl
  unfold tag4State
  by_cases hb : Tag4Bare M stem fringe d
  · have hB : T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1 = [] :=
      T.tag4Born_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb
    have hBl₀ : ∀ x, Bl x = [] := fun x => by simp only [hBl, tag4BornLeaf, ite_eq_left hb]; rfl
    obtain ⟨-,-,-,-,prog,-⟩ := T.tag4Bare_facts R P M M' s.1 hostIn legs physical old root stem fringe W d w hub mates
      s.freshBase hbase Ob₁ order hb col' sh' step gOld shape.opposite shape.oldBased shape.plane.planar
    rw [hB]
    refine h.afterBorn (startsBelow_of_named shape.strands) [] Bl (fun p hp => absurd hp List.not_mem_nil)
      List.nodup_nil (fun x _ => ?_) (fun x _ t ht => ?_) run ?_
    · rw [hBl₀]
      rfl
    · rw [hBl₀] at ht
      exact absurd ht List.not_mem_nil
    rw [T.tag4Write_bare X M hostIn legs root stem fringe d s.freshBase s.1 hb]
    exact prog.imp fun _ e => e.1
  have nb := nb_of_not_bare hb
  cases hf : T.tag4Factor X M hostIn legs root stem fringe d s.freshBase s.1 with
  | none =>
    have hB : T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1 = [] :=
      T.tag4Born_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
    have hBl₀ : ∀ x, Bl x = [] := fun x => by simp only [hBl, tag4BornLeaf, ite_eq_right hb, hf]; rfl
    obtain ⟨-,-,-,-,prog,-⟩ := T.tag4Clear_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub
      mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased
      shape.plane.planar kindsOld typedAll hf
    rw [hB]
    refine h.afterBorn (startsBelow_of_named shape.strands) [] Bl (fun p hp => absurd hp List.not_mem_nil)
      List.nodup_nil (fun x _ => ?_) (fun x _ t ht => ?_) run ?_
    · rw [hBl₀]
      rfl
    · rw [hBl₀] at ht
      exact absurd ht List.not_mem_nil
    rw [T.tag4Write_clear X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
    exact prog.imp fun _ e => e.1
  | some ω =>
    have hB : T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1 =
        [(sweepName s.freshBase 6 0,[(X.vacLetter ω,true)])] :=
      T.tag4Born_fold X M hostIn legs root stem fringe d s.freshBase s.1 hb hf
    obtain ⟨yWord, progG⟩ := T.tag4Fold_born R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub
      mates s.freshBase hbase Ob₁ order nb col' step F cB dsMem gOld shape.opposite shape.oldBased
      shape.plane.planar kindsOld typedAll hf
    obtain ⟨-,-,-,-,-,prog,-⟩ := T.tag4Fold_facts R P X FR M M' s.1 hostIn legs physical old root stem fringe W d w hub
      mates s.freshBase hbase Ob₁ order nb col' sh' step F cB dsMem gOld shape.opposite shape.oldBased
      shape.plane.planar kindsOld typedAll decTyped hf
    have hL : T.tag4BornLeaf X M hostIn legs root stem fringe d s.freshBase s.1 =
        [(sweepName s.freshBase 6 0, unglueLeaf (X.fuseWrite (T.tag4WriteLoop M hostIn legs root stem fringe d
          s.freshBase s.1) (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
          (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1) [(sweepName s.freshBase 4 1,false)])
          ((X.fuseF (T.tag4WriteLoop M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4Interior M hostIn legs root stem fringe d s.freshBase s.1)
            (T.tag4IO M hostIn legs root stem fringe d s.freshBase s.1)
            [(sweepName s.freshBase 4 1,false)]).letter (X.vacLetter ω) true))] := by
      simp only [tag4BornLeaf, hb, hf, ↓reduceIte]
    have bmap : (T.tag4BornLeaf X M hostIn legs root stem fringe d s.freshBase s.1).map
        (fun p => (p.1, p.2.map Prod.fst)) = T.tag4Born X M hostIn legs root stem fringe d s.freshBase s.1 := by
      rw [hL, hB]
      simp only [List.map_cons, List.map_nil, unglueLeaf, yWord]
      rfl
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf] at run
    rw [T.tag4Write_folded X M hostIn legs root stem fringe d s.freshBase s.1 hb hf]
    refine h.afterBorn (startsBelow_of_named shape.strands) _ Bl (fun p hp => ?_) (by rw [hB]; simp)
      (fun x _ => ?_) (fun x _ t ht => ?_) run (prog.imp fun _ e => e.1)
    · rw [hB, List.mem_singleton] at hp
      rw [hp]
      exact sweepName_ge _ 6 0
    · simp only [hBl, bornWb]
      rw [← bmap, lookup_getD_map_fst]
    · simp only [hBl] at ht
      obtain ⟨p, hp, htp⟩ := mem_of_mem_lookup_getD ht
      rw [hL, List.mem_singleton] at hp
      subst hp
      rw [T.tag4Folded_prog, progG]
      have hfw := unglueLeaf_forward _ _ [] t htp
      rwa [List.append_nil] at hfw

end ReplayTable

end SymPlGH.Record.Direct
