module

public import SymPlGH.Even.Direct.White.WhitePetalNextSeparate
public import SymPlGH.Even.Direct.White.WhitePetalCopyRot

/-!
# The state after the move of a white leaf petal writes the live map after the cut

See Section 14. After the fold of the petal the drawing writes
the live map after the cut (`tag4WriteFold_written`): the corner `P_j` keeps its leg on the hub COPY node with an empty
stem and reads the host ribbon after the corner of the decoder; the dart before `pair d` receives the shifted passed
leaves and the leaf of the decoder of the gathered vacuum; every other dart at the hub receives a moved strip of the
clearing of the stem of `P_j`; every other survivor keeps its material. The gather keeps the words of the ribbons
outside the petal, and the interior before the gather consists of old nodes. With no vacuum gathered the loop leaves and
the same holds without the leaf of the decoder (`tag4WriteClear_written`). The input word of the decoder of a gathered
vacuum is the dual letter of a current based at the source one.

* `not_mem_rest_of_twice`, `ReplayTable.tag4Gather_out5`, `ReplayTable.tag4Fold_keepR`,
  `ReplayTable.tag4WriteFold_written`, `ReplayTable.tag4Clear_keepR`, `ReplayTable.tag4WriteClear_written`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- A ribbon with two ports in a region of a well-formed drawing has no port in the rest. -/
theorem not_mem_rest_of_twice {m : Macro} (wf : m.WellFormed) {A Z : List MacroVertex} (hn : m.2.2.Perm (A ++ Z))
    {e : ℕ} (two : 2 ≤ (portList A).count e) : e ∉ portList Z := by
  intro h
  have := count_le_two wf hn.symm.subperm e
  rw [portList_append,List.count_append] at this
  have := List.count_pos_iff.mpr h
  omega

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The names of the fold are fresh in the gathered drawing. -/
theorem tag4Gather_out5 (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (mG : Macro)
    (names : ∀ e ∈ mG.2.1.map Prod.fst, e ∈ (T.tag4WriteLoop M hostIn legs root stem fringe d base m).2.1.map Prod.fst ∨
      ∃ j, e = sweepName base 6 j) :
    ∀ j, sweepName base 5 j ∉ mG.2.1.map Prod.fst := by
  obtain ⟨-,-,-,-,namesL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates
    base hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,-,namesF,-⟩ := T.tag4WriteSwept_loop R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  have inj : ∀ {a c e f : ℕ}, sweepName base a c = sweepName base e f → a = e ∧ c = f := fun h =>
    sweepName_injective base h
  intro j h
  rcases names _ h with h | ⟨j',h⟩
  · rcases (namesL _).mp h with ⟨hF,-⟩ | h | h
    · rcases namesF _ hF with h | ⟨k,j',hk,h⟩
      · exact sweepName_out m base hbase 5 j h
      · have := (inj h).1; rcases hk with rfl | rfl <;> omega
    · have := (inj h).1; omega
    · have := (inj h).1; omega
  · have := (inj h).1; omega

/-- **The fold keeps the words of the material after the move**: the material after the move away from the region of
the fold lies in the rest of the gathered drawing, whose words the gather keeps. -/
theorem tag4Fold_keepR (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (X : T.FoldedExtraction) (ω r : ℕ) (IO : List ℕ) (Oold O Z : List MacroVertex) (mG : Macro) (sc : Kˣ)
    (G : T.PetalGather R (T.tag4WriteLoop M hostIn legs root stem fringe d base m) mG (M.shore (M.pair d)) X ω
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) IO Oold O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) base sc)
    (keepRest : ∀ e ∈ portList Z,
      macroWord mG e = macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e)
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (Oold ++ Oout)) :
    (∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG) e =
        macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e) ∧
    r ∉ portList Z ∧ (∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base), e ∈ portList Z) := by
  obtain ⟨-,-,-,-,-,-,wordsF,-⟩ := T.tag4WriteFold_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb X ω r IO Oold O Z mG sc G
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outerZ : (T.tag4LoopOuter M hostIn legs root stem fringe old d base m).Perm (Oold ++ Z) := by
    have h := region.symm.trans G.before
    rw [List.append_assoc] at h
    exact (List.perm_append_left_iff _).mp h
  have Zp : Z.Perm (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base ++ Oout) :=
    (List.perm_append_left_iff Oold).mp (outerZ.symm.trans
      (T.tag4Outer_split M m hostIn legs physical old root stem fringe W d base w Oold Oout split))
  have inZ : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base), e ∈ portList Z := by
    intro e he
    refine ((Zp.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).symm.subset ?_)
    show e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base ++ Oout)
    rw [portList_append]; exact List.mem_append_left _ he
  have pf := T.portList_foldRegion (M.shore (M.pair d)) ω
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
    (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) [] O
  have uO : (portList O).count (sweepName base 4 1) ≥ 1 :=
    List.count_pos_iff.mpr (G.interior.ports.symm.subset (by simp))
  have rO : (portList O).count r ≥ 1 := List.count_pos_iff.mpr (G.interior.ports.symm.subset (by simp))
  have out5 := T.tag4Gather_out5 R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb mG G.names
  have twice := fun x (hx : 2 ≤ (portList (T.foldRegion (M.shore (M.pair d)) ω
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) [] O)).count x) =>
    not_mem_rest_of_twice G.wf G.after hx
  have n₁ := twice (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (by rw [pf]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have n₂ := twice (tag4LoopLeg M legs root stem d base)
    (by rw [pf]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have n₃ := twice (sweepName base 4 1)
    (by rw [pf]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have n₄ := twice r
    (by rw [pf]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have ZG : ∀ e ∈ portList Z, e ∈ mG.2.1.map Prod.fst := fun e he =>
    mG.portList_mem G.wf ((List.sublist_append_right _ _).subperm.trans G.after.symm.subperm) he
  refine ⟨fun e he => ?_,n₄,inZ⟩
  have eZ := inZ e he
  rw [wordsF e ?_,keepRest e eZ]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  refine ⟨fun h => n₁ (h ▸ eZ),fun h => n₂ (h ▸ eZ),fun h => n₃ (h ▸ eZ),fun h => out5 1 (h ▸ ZG e eZ),
    fun h => out5 2 (h ▸ ZG e eZ)⟩

/-- **The state after the fold of a white petal writes the live map after the cut** (for Lemma 14.13):
when the gather keeps the words of the ribbons outside the petal and the interior before the gather consists of old
nodes, the folded drawing is the written data of the live map after the cut, with the leaf of the decoder of the
gathered vacuum at the dart before `pair d`. -/
theorem tag4WriteFold_written (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (X : T.FoldedExtraction) (ω r : ℕ) (IO : List ℕ) (Oold O Z : List MacroVertex) (mG : Macro) (sc : Kˣ)
    (G : T.PetalGather R (T.tag4WriteLoop M hostIn legs root stem fringe d base m) mG (M.shore (M.pair d)) X ω
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) r (tag4LoopIn M hostIn stem fringe d)
      (hostName (M.name (M.face (M.rot d)))) (tag4OtherLegs M legs root stem d base) IO Oold O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))) base sc)
    (keepRest : ∀ e ∈ portList Z,
      macroWord mG e = macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e)
    (based : PathChain T.letterPath 1 [(X.vacLetter ω,true)])
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (Oold ++ Oout))
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG)
      (hostIn4 M hostIn d (sweepName base 5 2)) (legs4 M legs root stem d base)
      (T.physical4 M M' hostIn legs root stem fringe d base
        [T.vacLeaf X (M.shore (M.pair d)) ω r (sweepName base 5 1) (tag4LoopIn M hostIn stem fringe d)
          (sweepName base 5 2)])
      (Oout ++ O.map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))
      (root4 M legs root stem d base) (stem4 M legs root stem d base)
      (fringe4 M hostIn stem fringe d base
        [T.vacLeaf X (M.shore (M.pair d)) ω r (sweepName base 5 1) (tag4LoopIn M hostIn stem fringe d)
          (sweepName base 5 2)]) := by
  obtain ⟨-,wfF,-,-,-,-,wordsF,wℓd,wh⟩ := T.tag4WriteFold_spec R Pone M m hostIn legs physical old root stem fringe W d
    w hub mates base hbase Ob₁ order nb X ω r IO Oold O Z mG sc G
  obtain ⟨keepR,rZ,inZ⟩ := T.tag4Fold_keepR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb X ω r IO Oold O Z mG sc G keepRest Oout split
  obtain ⟨-,-,-,w₂L,-,wbL,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have D := G.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at D
  obtain ⟨⟨-,d₂,-,-,d₅,-,d₇⟩,⟨e₁,-,-,e₄,-,e₆⟩,⟨f₁,-,-,-,-⟩,⟨-,g₂,-,g₄⟩,-,-,-⟩ := D
  have bNames := W.names_of_black T bB
  have low5 : ∀ e ∈ m.2.1.map Prod.fst, ∀ j, e ≠ sweepName base 5 j := fun e he j h => by
    have := hbase e he; have := sweepName_ge base 5 j; omega
  have ℓ₂m : linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d))) ∈ m.2.1.map Prod.fst := by
    rw [W.ends _ bB]; exact bNames.1
  have hb₂ : macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG)
      (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [← W.ends _ bB,wordsF _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨Ne.symm d₅,Ne.symm e₄,Ne.symm g₂,low5 _ ℓ₂m 1,low5 _ ℓ₂m 2⟩),G.keepWords _ (by simp)]
    exact w₂L
  have hbo : macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG)
      (hostName (M.name (M.face (M.rot d)))) = [(T.L.host,false)] := by
    rw [wordsF _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨Ne.symm d₇,Ne.symm e₆,Ne.symm g₄,low5 _ bNames.2 1,low5 _ bNames.2 2⟩),G.keepWords _ (by simp)]
    exact wbL
  have out5 := T.tag4Gather_out5 R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb mG G.names
  have rG : r ∈ mG.2.1.map Prod.fst := by
    have hv : vacuumNode ω r ∈ mG.2.2 := G.after.symm.subset (by simp [foldRegion])
    simpa [Macro.ribbonNames] using G.wf.ports _ hv (r,false) (by simp [vacuumNode])
  have hr : macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG) r =
      [(X.vacLetter ω,true)] := by
    rw [wordsF _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨Ne.symm d₂,Ne.symm e₁,f₁,fun h => out5 1 (h ▸ rG),fun h => out5 2 (h ▸ rG)⟩),G.wr]
  set vl := T.vacLeaf X (M.shore (M.pair d)) ω r (sweepName base 5 1) (tag4LoopIn M hostIn stem fringe d)
    (sweepName base 5 2) with hvl
  have extLeaves : ∀ f ∈ [vl], f.decoder ∈ T.decoders f.shore ∧ (∀ l ∈ f.links, l.2.2.2 = true) ∧
      ChainWords (macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG)) T.oldLetters
        T.letterPath (T.L.strand f.shore) f.leg f.links ∧
      (∀ a ∈ macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG) f.input,
        a.1 ∈ T.oldLetters) ∧
      PathChain T.letterPath 1 (macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG)
        f.input) := by
    intro f hf
    rw [List.mem_singleton] at hf
    subst hf
    refine ⟨X.decoderMem _ ω G.vacuum,fun l hl => absurd hl List.not_mem_nil,
      ⟨fun e he => ?_,fun l hl => absurd hl List.not_mem_nil⟩,?_,?_⟩
    · simp only [hvl,vacLeaf,linkLegs,List.mem_singleton] at he
      rw [he]; exact wℓd
    · show ∀ a ∈ macroWord _ r, a.1 ∈ T.oldLetters
      rw [hr]; intro a ha
      rw [List.mem_singleton] at ha; subst ha
      exact X.letterOld _ ω G.vacuum
    · show PathChain T.letterPath 1 (macroWord _ r)
      rw [hr]; exact based
  have extOld : ∀ f ∈ [vl], ∀ y ∈ leafOld f, y ∉ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base) := by
    intro f hf y hy hR
    rw [List.mem_singleton] at hf
    subst hf
    simp only [hvl,vacLeaf,leafOld,List.flatMap_nil,List.mem_singleton] at hy
    exact rZ (hy ▸ inZ y hR)
  have extNd : ([vl].flatMap leafOld).Nodup := by simp [hvl,vacLeaf,leafOld]
  obtain ⟨sO,sY,sA,sL⟩ := T.tag4_separate R Pone M M' m hostIn legs physical old root stem fringe W d w hub base hbase
    Ob₁ order col' step [vl] extOld extNd
  have wL := T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb
  have keepF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord (T.tag4WriteFold M hostIn legs root stem fringe d base X ω r IO O mG) e =
        macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (keepR e he).trans (wL e he).2.2
  exact { wf := wfF
          coloured := col'
          shored := sh'
          nodes := T.tag4WriteFold_layout R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
            hbase Ob₁ order nb X ω r IO Oold O Z mG sc G Oout split col' step
          phys := List.Perm.refl _
          ends := T.ends4 M M' m hostIn legs physical old root stem fringe W d base w step
          copyLegs := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
          copy_rot := copyRot4 W.coloured col' W.shored w hub step stem base W.copy_rot
            (fun i hi j hj e => W.root_inj hi hj e)
          paths := T.paths4 R Pone M M' m hostIn legs physical old root stem fringe W d base w hub hbase step [vl]
            (sweepName base 5 2) ⟨rfl,rfl⟩
          chains := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ keepF hb₂
          leaves := T.leaves4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ keepF [vl] extLeaves
          hostWord := T.host_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
            step _ keepF hbo
          hostOutWord := T.host_out_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
            hbase Ob₁ order step _ keepF [vl] (fun f hf => by
              rw [List.mem_singleton] at hf; subst hf; exact wh)
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

/-- **The loop around a transparent interior keeps the words of the material after the move.** -/
theorem tag4Clear_keepR (R : RouteTyping) (Pone : T.PhysicalOne R) (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ)
    (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (IO : List ℕ) (O Z : List MacroVertex)
    (C : T.PetalClearInterior (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) IO O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))))
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (O ++ Oout)) :
    (∀ e ∈ portList Z, macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m) e =
        macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e) ∧
    (∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
        T.tag4LoopPhysical M hostIn legs root stem fringe d base), e ∈ portList Z) ∧
    hostName (M.name (M.face (M.rot d))) ∈ portList Z := by
  obtain ⟨-,wfL,-⟩ := T.tag4WriteLoop_spec R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb
  obtain ⟨-,-,-,-,-,-,wordsC⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb IO O Z C
  have region := T.tag4WriteLoop_region R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase
    Ob₁ order nb
  have outerO := T.tag4Outer_split M m hostIn legs physical old root stem fringe W d base w O Oout split
  have hn := C.hn
  -- the rest of the bundled drawing holds the material after the move
  have Zp : Z.Perm (cornerNode (T.L.corner (M.shore (M.pair d))) (linkEnd (root (M.face (M.rot d)))
      (stem (M.face (M.rot d)))) (tag4LoopIn M hostIn stem fringe d) (hostName (M.name (M.face (M.rot d)))) ::
      (T.petalRestPhys M hostIn legs root stem fringe d ++ T.tag4LoopPhysical M hostIn legs root stem fringe d base ++
        Oout)) := by
    unfold clearRegion at hn
    rw [List.perm_iff_count]; intro v
    have c₀ := (region.symm.trans hn).count_eq v
    have c₁ := outerO.count_eq v
    simp only [List.count_append,List.count_cons,List.count_nil] at c₀ c₁ ⊢
    omega
  have inZ : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base), e ∈ portList Z := by
    intro e he
    refine ((Zp.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).symm.subset ?_)
    show e ∈ portList (_ :: (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base ++ Oout))
    rw [portList_cons,portList_append]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  have pc := T.portList_clearRegion (M.shore (M.pair d))
    (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
    (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) [] O
  have uO : (portList O).count (sweepName base 4 1) ≥ 1 :=
    List.count_pos_iff.mpr (C.interior.ports.symm.subset (by simp))
  have twice := fun x (hx : 2 ≤ (portList (T.clearRegion (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) [] O)).count x) =>
    not_mem_rest_of_twice wfL C.hn hx
  have n₁ := twice (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
    (by rw [pc]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have n₂ := twice (tag4LoopLeg M legs root stem d base)
    (by rw [pc]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have n₃ := twice (sweepName base 4 1)
    (by rw [pc]; simp only [List.count_append,List.count_cons,List.count_nil,beq_self_eq_true,↓reduceIte]; omega)
  have boZ : hostName (M.name (M.face (M.rot d))) ∈ portList Z := by
    refine ((Zp.flatMap_right fun v : MacroVertex => v.2.map Prod.fst).symm.subset ?_)
    show _ ∈ portList (_ :: _)
    rw [portList_cons]
    exact List.mem_append_left _ (by simp [cornerNode])
  refine ⟨fun e eZ => ?_,inZ,boZ⟩
  refine wordsC e ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
  exact ⟨fun h => n₁ (h ▸ eZ),fun h => n₂ (h ▸ eZ),fun h => n₃ (h ▸ eZ)⟩

/-- **The state after the loop around a transparent interior leaves writes the live map after the
cut** (for Lemma 14.13): when the interior consists of old nodes of the bundled drawing, the drawing is the written
data of the live map after the cut, the corner `P_j` reading the host ribbon read by the fused corner. -/
theorem tag4WriteClear_written (R : RouteTyping) (Pone : T.PhysicalOne R) (M M' : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink)
    (fringe : ℕ → List FringeLeaf) (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ)
    (w : M.WhitePetalAt d) (hub : M.face (M.rot d) ≠ M.pair d)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W)
    (base : ℕ) (hbase : ∀ e ∈ m.2.1.map Prod.fst, e < base) (Ob₁ : List ℕ)
    (order : (rotateAt (root (M.face (M.rot d))) (legs (M.vertex (M.face (M.rot d))))).tail = Ob₁ ++ [root (M.pair d)])
    (nb : fringe (M.pair d) ≠ [] ∨ fringe (M.rot d) ≠ [] ∨ stem (M.pair d) ≠ [] ∨ stem (M.face (M.rot d)) ≠ [])
    (IO : List ℕ) (O Z : List MacroVertex)
    (C : T.PetalClearInterior (T.tag4WriteLoop M hostIn legs root stem fringe d base m) (M.shore (M.pair d))
      (linkEnd (tag4LoopLeg M legs root stem d base) (tag4LoopLinks M hostIn legs root stem fringe d base))
      (linkEnd (root (M.face (M.rot d))) (stem (M.face (M.rot d)))) (tag4LoopLeg M legs root stem d base)
      (sweepName base 4 1) (sweepName base 4 0) (tag4OtherLegs M legs root stem d base) IO O Z
      (crossWord (macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m))
        (chainCross (tag4LoopLinks M hostIn legs root stem fringe d base))))
    (Oout : List MacroVertex)
    (split : (old.map (renameNode (mergeRename (stemPairs (hostIn (M.rot d)) (hostName (M.name (M.rot d)))
      (stem (M.rot d))))) ++ T.tag4Junctions M hostIn legs root stem fringe d base m).Perm (O ++ Oout))
    (col' : M'.Coloured)
    (sh' : ∀ i < M'.count, M'.shore (M'.rot i) = M'.shore i ∧ M'.shore (M'.pair i) = !M'.shore i)
    (step : M.CutStep M' (dartCrosswalk M.count (M.vertexErased d)) (fun o => M.vertexSplice d (M.rot o)) M.pair) :
    WrittenData T M' (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m)
      (hostIn4 M hostIn d (tag4LoopIn M hostIn stem fringe d)) (legs4 M legs root stem d base)
      (T.physical4 M M' hostIn legs root stem fringe d base [])
      (Oout ++ O.map (renameNode (loopRename (sweepName base 4 1) (sweepName base 4 0))))
      (root4 M legs root stem d base) (stem4 M legs root stem d base) (fringe4 M hostIn stem fringe d base []) := by
  obtain ⟨-,wfC,-,-,-,-,wordsC⟩ := T.tag4WriteClear_spec R Pone M m hostIn legs physical old root stem fringe W d w hub
    mates base hbase Ob₁ order nb IO O Z C
  obtain ⟨keepZ,inZ,boZ⟩ := T.tag4Clear_keepR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base
    hbase Ob₁ order nb IO O Z C Oout split
  have keepR : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m) e =
        macroWord (T.tag4WriteLoop M hostIn legs root stem fringe d base m) e := fun e he => keepZ e (inZ e he)
  obtain ⟨-,-,-,w₂L,-,wbL,-⟩ := T.tag4WriteLoop_words R Pone M m hostIn legs physical old root stem fringe W d w
    hub mates base hbase Ob₁ order nb
  have col := W.coloured
  obtain ⟨-,-,blt,-,-,bb,-,-,-,-,-,-,-,-,-,-,-⟩ := w.facts col W.shored
  have bB : M.face (M.rot d) ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨blt,bb⟩
  have D := C.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at D
  obtain ⟨⟨-,-,-,d₄⟩,⟨-,-,e₃⟩,⟨-,f₂⟩,-⟩ := D
  have hb₂ : macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m)
      (legName (M.name (M.face (M.rot d)))) = [(T.L.strand (M.shore (M.pair d)),false)] := by
    rw [← W.ends _ bB,wordsC _ (by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or]
      exact ⟨Ne.symm d₄,Ne.symm e₃,Ne.symm f₂⟩)]
    exact w₂L
  have hbo : macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m)
      (hostName (M.name (M.face (M.rot d)))) = [(T.L.host,false)] := (keepZ _ boZ).trans wbL
  obtain ⟨sO,sY,sA,sL⟩ := T.tag4_separate R Pone M M' m hostIn legs physical old root stem fringe W d w hub base hbase
    Ob₁ order col' step [] (fun f hf => absurd hf List.not_mem_nil) List.nodup_nil
  have wL := T.tag4Loop_wordsR R Pone M m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
    order nb
  have keepF : ∀ e ∈ portList (T.petalRestPhys M hostIn legs root stem fringe d ++
      T.tag4LoopPhysical M hostIn legs root stem fringe d base),
      macroWord (T.tag4WriteClear M hostIn legs root stem fringe d base IO O m) e =
        macroWord (T.tag4WriteSwept M hostIn legs root stem fringe d base m) e := fun e he =>
    (keepR e he).trans (wL e he).2.2
  exact { wf := wfC
          coloured := col'
          shored := sh'
          nodes := T.tag4WriteClear_layout R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
            hbase Ob₁ order nb IO O Z C Oout split col' step
          phys := List.Perm.refl _
          ends := T.ends4 M M' m hostIn legs physical old root stem fringe W d base w step
          copyLegs := T.copy_legs4 M M' m hostIn legs physical old root stem fringe W d base w hub Ob₁ order col' step
          copy_rot := copyRot4 W.coloured col' W.shored w hub step stem base W.copy_rot
            (fun i hi j hj e => W.root_inj hi hj e)
          paths := T.paths4 R Pone M M' m hostIn legs physical old root stem fringe W d base w hub hbase step []
            (tag4LoopIn M hostIn stem fringe d) rfl
          chains := T.chains4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ keepF hb₂
          leaves := T.leaves4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase Ob₁
            order step _ keepF [] (fun f hf => absurd hf List.not_mem_nil)
          hostWord := T.host_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base hbase
            step _ keepF hbo
          hostOutWord := T.host_out_word4 R Pone M M' m hostIn legs physical old root stem fringe W d w hub mates base
            hbase Ob₁ order step _ keepF [] (fun f hf => absurd hf List.not_mem_nil)
          stemOld := sO
          stemYs := sY
          stemsApart := sA
          leafOlds := sL }

end ReplayTable

end SymPlGH.Record.Direct
