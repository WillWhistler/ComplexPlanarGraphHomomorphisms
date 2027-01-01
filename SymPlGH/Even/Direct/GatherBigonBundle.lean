module

public import SymPlGH.Even.Direct.GatherBigonOwner
public import SymPlGH.Even.Direct.JunctionNatural
public import SymPlGH.Even.Direct.JunctionTyped
public import SymPlGH.Even.Direct.Tag3.Tag3ClearNatural

/-!
# The gathered interior of a white bigon read as one chord

Theorem 14.10 and Lemma 14.23. After the fusions and the
exits of the gather, the stem of `Q` is a chain of strips read from the root and the interior reads `u` and the first
sides of the links once each (`GatherAt`). The bundling from the corner of `Q` reads the bigon as one chord again: its
interior is the gathered interior and the unbundling junction, which reads the first sides of the links and the new
bundle (`GatherAt.bundle_chordAt`), attached to the inner sides, and natural for a passage when the gathered interior is
(`GatherAt.bundle_natural`): the junction is the genuine cup of the concatenated word of the crossings, of old letters.
A node keeps its value when the program is extended
and its ports keep their words (`isNaturalState_nodeState_keep`); a run keeps the words at the ports of the nodes it
keeps (`GatherFacts.portWords`), so it keeps them natural (`GatherFacts.natural`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

variable {K : Type} [Field K] [StarRing K] {T : ReplayTable K}

/-- **A node natural for a passage stays so** when the program is extended and its ports keep their words. -/
theorem isNaturalState_nodeState_keep {m m' : Macro} {v : MacroVertex} {s : Bool}
    (nat : IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m)))
      (nodeState T.alphabet m.1 (macroWord m) v))
    (ext : ∃ more : WordProgram, m'.1 = m.1 ++ more) (within : ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length)
    (pw : ∀ p ∈ v.2, macroWord m' p.1 = macroWord m p.1) :
    IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord m')))
      (nodeState T.alphabet m'.1 (macroWord m') v) := by
  obtain ⟨more, hm⟩ := ext
  have pwf : v.2.flatMap (portWord (macroWord m')) = v.2.flatMap (portWord (macroWord m)) :=
    List.flatMap_congr fun p hp => by simp only [portWord, pw p hp]
  obtain ⟨k, ps⟩ := v
  cases k with
  | inl l =>
    show IsNaturalState T.alphabet.dim T.q (T.pass s) (ps.flatMap (portWord (macroWord m')))
      (fun y => T.alphabet.coupon l [] (ps.flatMap (portWord (macroWord m'))) y [])
    rw [pwf]
    exact nat
  | inr recipe =>
    show IsNaturalState T.alphabet.dim T.q (T.pass s) (ps.flatMap (portWord (macroWord m')))
      (fun y => recipe.eval T.alphabet m'.1 y [])
    rw [pwf, hm, Expr.eval_append T.alphabet m.1 more recipe (within recipe rfl)]
    exact nat

namespace ReplayTable.FoldedExtraction

variable {X : T.FoldedExtraction}

/-- **A run keeps the words at the ports of the nodes it keeps**: the ports of a node of the data before the run are
not slots of the run. -/
theorem GatherFacts.portWords {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b k₀ D₀.m) {v : MacroVertex} (hv₀ : v ∈ D₀.m.2.2)
    (hv : v ∈ D.m.2.2) : ∀ p ∈ v.2, macroWord D.m p.1 = macroWord D₀.m p.1 := by
  intro p hp
  rcases G.record.kept p.1 (G.written.wf.ports v hv p hp) with ⟨-, hw⟩ | ⟨k, j, hk, -, e⟩
  · exact hw
  · exact absurd e (ne_sweepName_of_before ((slots₀ p.1 (wf₀.ports v hv₀ p hp)).imp_right
      fun ⟨k', j', a, e'⟩ => ⟨k', j', by omega, e'⟩) j)

/-- **A run keeps a node natural for a passage** when it keeps the node: its ports keep their words and the program is
extended. -/
theorem GatherFacts.natural {ws : WordProgram} {M : LiveMap} {D₀ D : ClearData} {b k₀ kk e₀ : ℕ}
    {B : ℕ → LabelledWord} {E : List WiringEvent} {sc : K} (G : X.GatherFacts ws M D₀ D b k₀ kk e₀ B E sc)
    (wf₀ : D₀.m.WellFormed) (slots₀ : SlotsBelow b k₀ D₀.m) {v : MacroVertex} (hv₀ : v ∈ D₀.m.2.2)
    (hv : v ∈ D.m.2.2) {s : Bool}
    (nat : IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord D₀.m)))
      (nodeState T.alphabet D₀.m.1 (macroWord D₀.m) v)) :
    IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord D.m)))
      (nodeState T.alphabet D.m.1 (macroWord D.m) v) := by
  obtain ⟨more, hm, -⟩ := G.record.prog
  exact isNaturalState_nodeState_keep nat ⟨more, hm⟩ (fun recipe hr => wf₀.recipes v hv₀ recipe hr)
    (G.portWords wf₀ slots₀ hv₀ hv)

end ReplayTable.FoldedExtraction

/-- **The gathered interior before the bundling of the stem of `Q`** (Section 14): the stems and fringe of
the bigon those of a chord but for the stem of `Q`, a chain of strips read from the root; the nodes `Oi` of the
interior, each with a port, read `u` unflagged and the first sides of the links of `Q` flagged, each once. -/
structure GatherAt (M : LiveMap) (D : ClearData) (d e₁ u : ℕ) (Oi : List MacroVertex) : Prop where
  stemP : D.stem (M.bigonP d) = [(e₁,u,legName (M.name (M.bigonP d)),true)]
  bareP : D.stem (M.face (M.bigonQ d)) = []
  bareQ : D.stem (M.face (M.bigonP d)) = []
  fringeP : D.fringe (M.bigonP d) = []
  fringeQ : D.fringe (M.bigonQ d) = []
  ne : D.stem (M.bigonQ d) ≠ []
  flags : ∀ l ∈ D.stem (M.bigonQ d), l.2.2.2 = false
  interior : Oi.Subperm D.old
  ports : (Oi.flatMap Prod.snd).Perm ((u,false) :: (D.stem (M.bigonQ d)).map fun l => (l.1,true))
  hasPort : ∀ v ∈ Oi, v.2 ≠ []

/-- The unbundling junction of a bundling from the corner of `Q`: it reads the first sides of the links of `Q` and the
new bundle. -/
def gatherJunction (M : LiveMap) (D : ClearData) (d b kk e₀ : ℕ) : MacroVertex :=
  unbundleNode e₀ (D.m.crossAt (chainCross (revLinks (D.root (M.bigonQ d)) (D.stem (M.bigonQ d)))))
    (sweepName b kk 3) (chainPartner (revLinks (D.root (M.bigonQ d)) (D.stem (M.bigonQ d))))
    (chainCross (revLinks (D.root (M.bigonQ d)) (D.stem (M.bigonQ d))))

/-- The ribbons of the unbundling junction: the first sides of the links of `Q`, last first, and the new bundle. -/
theorem gatherJunction_names {M : LiveMap} {D : ClearData} {d : ℕ} (b kk e₀ : ℕ)
    (flags : ∀ l ∈ D.stem (M.bigonQ d), l.2.2.2 = false)
    (nd : ((D.stem (M.bigonQ d)).map linkInner).Nodup) :
    (gatherJunction M D d b kk e₀).2.map Prod.fst =
      ((D.stem (M.bigonQ d)).map (·.1)).reverse ++ [sweepName b kk 3] := by
  set L := revLinks (D.root (M.bigonQ d)) (D.stem (M.bigonQ d)) with hL
  obtain ⟨hout, hin⟩ := revLinks_outer (D.root (M.bigonQ d)) (D.stem (M.bigonQ d))
  have ndL : (L.map linkOuter).Nodup := by rw [hout]; exact List.nodup_reverse.mpr nd
  have outerQ : (D.stem (M.bigonQ d)).map linkOuter = (D.stem (M.bigonQ d)).map (·.1) :=
    List.map_congr_left fun l hl => by simp [linkOuter, flags l hl]
  show ((chainCross L).map (fun p => (chainPartner L p.1, p.2)) ++ [(sweepName b kk 3, true)]).map Prod.fst = _
  rw [List.map_append, List.map_map]
  congr 1
  rw [← outerQ, ← hin, chainCross, List.map_map]
  exact List.map_congr_left fun l hl => by simp [chainPartner_outer L ndL l hl]

/-- **The bundling from the corner of `Q` reads the gathered bigon as one chord** (Section 14): the
stem of `Q` is the new strip, the interior is the gathered interior and the unbundling junction, reading the first sides
of the old links twice and `u` and the new bundle once, every node attached to `u` or to the new bundle. -/
theorem GatherAt.bundle_chordAt {M : LiveMap} {D : ClearData} (hW : D.Written T M) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u : ℕ} {Oi : List MacroVertex} (H : GatherAt M D d e₁ u Oi) (b kk e₀ : ℕ) :
    ChordAt M (T.bundleCornerD M D (M.bigonQ d) b kk e₀).old (T.bundleCornerD M D (M.bigonQ d) b kk e₀).stem
        (T.bundleCornerD M D (M.bigonQ d) b kk e₀).fringe d e₁ u (sweepName b kk 3) (sweepName b kk 4)
        ((D.stem (M.bigonQ d)).map (·.1)) (Oi ++ [gatherJunction M D d b kk e₀]) ∧
      ∀ v ∈ Oi ++ [gatherJunction M D d b kk e₀], ∃ q ∈ v.2,
        NamesLinked (Oi ++ [gatherJunction M D d b kk e₀]) u q.1 ∨
          NamesLinked (Oi ++ [gatherJunction M D d b kk e₀]) (sweepName b kk 3) q.1 := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  have col := W.coloured
  obtain ⟨⟨-, qB, -, -⟩, -, nd4, -⟩ := bg.byShore col W.shored
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at nd4
  obtain ⟨⟨pq, pfp, pfq⟩, ⟨qfp, qfq⟩, -⟩ := nd4
  set Jin := gatherJunction M D d b kk e₀ with hJin
  set IO' := (D.stem (M.bigonQ d)).map (·.1) with hIO'
  have ndY := W.stemYs (M.bigonQ d) qB
  have ndIn : ((D.stem (M.bigonQ d)).map linkInner).Nodup :=
    List.Nodup.of_append_right ((chainYs_outer_inner _).nodup_iff.mp ndY)
  have jNames := gatherJunction_names (D := D) (d := d) b kk e₀ H.flags ndIn
  have stemOf : ∀ k, (T.bundleCornerD M D (M.bigonQ d) b kk e₀).stem k =
      bundledStem D.stem (M.bigonQ d) (sweepName b kk 3, sweepName b kk 4, legName (M.name (M.bigonQ d)), false) k :=
    fun _ => rfl
  have off : ∀ k, k ≠ M.bigonQ d → (T.bundleCornerD M D (M.bigonQ d) b kk e₀).stem k = D.stem k := fun k hk => by
    rw [stemOf]; simp [bundledStem, hk]
  have portsI : (portList Oi).Perm (u :: IO') := by
    have h1 : portList Oi = (Oi.flatMap Prod.snd).map Prod.fst := by simp [portList, List.map_flatMap]
    rw [h1]
    refine (H.ports.map Prod.fst).trans ?_
    simp [hIO', List.map_map, Function.comp_def]
  have portsJ : portList [Jin] = IO'.reverse ++ [sweepName b kk 3] := by
    simp only [portList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact jNames
  refine ⟨⟨?_, ?_, ?_, ?_, H.fringeP, H.fringeQ, ?_, ?_⟩, fun v hv => ?_⟩
  · rw [off _ pq]; exact H.stemP
  · rw [stemOf]; simp [bundledStem]
  · rw [off _ fun h => qfq h.symm]; exact H.bareP
  · rw [off _ fun h => qfp h.symm]; exact H.bareQ
  · exact H.interior.append (List.singleton_sublist.mpr (by simp [bundleCornerD, bundleJunctions, hJin,
      gatherJunction])).subperm
  · have e : portList (Oi ++ [Jin]) = portList Oi ++ portList [Jin] := by simp [portList]
    rw [e, portsJ]
    refine (portsI.append_right _).trans ?_
    rw [List.perm_iff_count]
    intro z
    simp only [List.cons_append, List.count_cons, List.count_append, List.count_reverse, List.count_nil]
    split_ifs <;> omega
  · rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (H.hasPort v hv)
      refine ⟨q, hq, ?_⟩
      have hq' := H.ports.subset (List.mem_flatMap.mpr ⟨v, hv, hq⟩)
      rcases List.mem_cons.mp hq' with rfl | hq'
      · exact Or.inl .refl
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hq'
        right
        refine .single ⟨Jin, List.mem_append_right _ (List.mem_singleton_self _), ?_, ?_⟩
        · rw [jNames]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · rw [jNames]; exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_map_of_mem hl))
    · rw [List.mem_singleton.mp hv]
      exact ⟨(sweepName b kk 3, true), by simp [hJin, gatherJunction, unbundleNode], Or.inr .refl⟩

/-- **The interior read as one chord after the bundling is natural** for the passage of a strand
Lemmas 14.20 and 14.23: the gathered interior keeps the words at its ports, and the unbundling
junction is the genuine cup of the
concatenated word of the crossings of the stem, which carries old letters. -/
theorem GatherAt.bundle_natural {M : LiveMap} {D : ClearData} (hW : D.Written T M) {d : ℕ} (bg : M.WhiteBigonAt d)
    {e₁ u : ℕ} {Oi : List MacroVertex} (H : GatherAt M D d e₁ u Oi) {b kk e₀ : ℕ} (slots : SlotsBelow b kk D.m)
    (empty : D.m.1.word e₀ = []) (helen : e₀ < D.m.1.length) (s : Bool)
    (nat : ∀ v ∈ Oi, IsNaturalState T.alphabet.dim T.q (T.pass s) (v.2.flatMap (portWord (macroWord D.m)))
      (nodeState T.alphabet D.m.1 (macroWord D.m) v)) :
    ∀ v ∈ Oi ++ [gatherJunction M D d b kk e₀], IsNaturalState T.alphabet.dim T.q (T.pass s)
      (v.2.flatMap (portWord (macroWord (T.bundleCornerD M D (M.bigonQ d) b kk e₀).m)))
      (nodeState T.alphabet (T.bundleCornerD M D (M.bigonQ d) b kk e₀).m.1
        (macroWord (T.bundleCornerD M D (M.bigonQ d) b kk e₀).m) v) := by
  have W : WrittenData T M D.m D.hostIn D.legs (T.stemPhysical M D.root D.stem D.fringe) D.old D.root D.stem
      D.fringe := hW
  obtain ⟨⟨pB, qB, -, -⟩, -, -, -⟩ := bg.byShore W.coloured W.shored
  set Q := M.bigonQ d with hQ
  set L := revLinks (D.root Q) (D.stem Q) with hL
  set ξ := chainCross L with hξ
  set D' := T.bundleCornerD M D Q b kk e₀ with hD'
  have BB' : sweepName b kk 3 ≠ sweepName b kk 4 := fun e => by have := (sweepName_injective b e).2; omega
  obtain ⟨-, -, -, -, words', wB, -⟩ := T.bundleCorner_written M D.m D.hostIn D.legs _ D.old D.root D.stem D.fringe W qB
    H.ne (sweepName b kk 3) (sweepName b kk 4) e₀ (slots.fresh 3) (slots.fresh 4) BB' empty helen
  have prog : D'.m.1 = D.m.1 ++ crossNodes D.m.address D.m.1.length ξ := rfl
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have legsApart := (W.innerLegs_apart qB).2.2
  -- the `Y` ribbons of the stems keep their words
  have keepY : ∀ k ∈ M.blackDarts, ∀ y ∈ chainYs (D.stem k), macroWord D'.m y = macroWord D.m y := by
    intro k hk y hy
    exact words' y (stem_in k hk y (List.mem_append_right _ hy)) fun hl => (legsApart y hl).2.1 k hk hy
  have cw := W.chains Q qB
  have cwL := revLinks_chainWords cw
  have ysL : ∀ l ∈ L, l.1 ∈ chainYs (D.stem Q) ∧ l.2.1 ∈ chainYs (D.stem Q) := by
    intro l hl
    obtain ⟨l₀, hl₀, e1, e2, -⟩ := mem_revLinks _ _ l hl
    rw [e1, e2]
    exact ⟨List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩, List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩⟩
  have outerIn : ∀ l ∈ L, linkOuter l ∈ chainYs (D.stem Q) := fun l hl => by
    rcases linkOuter_mem l with h | h <;> rw [h]
    · exact (ysL l hl).1
    · exact (ysL l hl).2
  have innerIn : ∀ l ∈ L, linkInner l ∈ chainYs (D.stem Q) := fun l hl => by
    rcases linkInner_mem l with h | h <;> rw [h]
    · exact (ysL l hl).1
    · exact (ysL l hl).2
  have xiIn : ∀ e ∈ ξ.map Prod.fst, e ∈ chainYs (D.stem Q) := by
    intro e he
    simp only [hξ, chainCross, List.map_map, List.mem_map, Function.comp_def] at he
    obtain ⟨l, hl, rfl⟩ := he
    exact outerIn l hl
  have crossSame : crossWord (macroWord D'.m) ξ = crossWord (macroWord D.m) ξ :=
    List.flatMap_congr fun p hp => by
      simp only [portWord, keepY Q qB p.1 (xiIn p.1 (List.mem_map_of_mem hp))]
  have ndY := W.stemYs Q qB
  have ndIn : ((D.stem Q).map linkInner).Nodup :=
    List.Nodup.of_append_right ((chainYs_outer_inner _).nodup_iff.mp ndY)
  have ndL : (L.map linkOuter).Nodup := by
    rw [(revLinks_outer (D.root Q) (D.stem Q)).1]
    exact List.nodup_reverse.mpr ndIn
  have empty' : D'.m.1.word e₀ = [] := by rw [prog, WordProgram.word_append _ _ helen]; exact empty
  have hw : D'.m.1.word (D.m.crossAt ξ) = crossWord (macroWord D'.m) ξ := by
    rw [crossSame]
    exact word_crossAt' D.m (NamesOK.of_wellFormed W.wf) ξ fun e he =>
      stem_in Q qB e (List.mem_append_right _ (xiIn e he))
  have wB' : macroWord D'.m (sweepName b kk 3) = crossWord (macroWord D'.m) ξ := by rw [crossSame]; exact wB
  have wσ : ∀ e ∈ ξ.map Prod.fst, macroWord D'.m (chainPartner L e) = macroWord D'.m e := by
    intro e he
    simp only [hξ, chainCross, List.map_map, List.mem_map, Function.comp_def] at he
    obtain ⟨l, hl, rfl⟩ := he
    rw [chainPartner_outer L ndL l hl, keepY Q qB _ (innerIn l hl), keepY Q qB _ (outerIn l hl)]
    obtain ⟨we, -, -⟩ := cwL.2 l hl
    rcases linkInner_mem l with h | h <;> rcases linkOuter_mem l with h' | h' <;> rw [h, h'] <;> simp [we]
  have RT := unbundleNode_typed D'.m.1 (macroWord D'.m) e₀ (D.m.crossAt ξ) (sweepName b kk 3) (chainPartner L) ξ
    empty' hw wB' wσ
  have oldX : ∀ a ∈ D'.m.1.word (D.m.crossAt ξ), a.1 ∈ T.oldLetters := by
    intro a ha
    rw [hw, crossSame] at ha
    obtain ⟨p, hp, hap⟩ := List.mem_flatMap.mp ha
    have old := chainCross_old cwL p.1 (List.mem_map_of_mem hp)
    obtain ⟨e, bb⟩ := p
    cases bb
    · exact old a hap
    · simp only [portWord, ↓reduceIte, WordNode.dualWord, List.mem_reverse, List.mem_map] at hap
      obtain ⟨c, hc, rfl⟩ := hap
      exact old c hc
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · -- the gathered interior keeps the words at its ports
    have vOld : v ∈ D.old := H.interior.subset hv
    have vD : v ∈ D.m.2.2 := W.nodes.symm.subset (List.mem_append_right _ vOld)
    refine isNaturalState_nodeState_keep (nat v hv) ⟨_, prog⟩ (fun recipe hr => W.wf.recipes v vD recipe hr)
      fun p hp => ?_
    have hp' := H.ports.subset (List.mem_flatMap.mpr ⟨v, hv, hp⟩)
    rcases List.mem_cons.mp hp' with rfl | hp'
    · exact keepY _ pB u (by rw [H.stemP]; simp [chainYs])
    · obtain ⟨l, hl, e⟩ := List.mem_map.mp hp'
      rw [← e]
      exact keepY Q qB l.1 (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
  · -- the unbundling junction is the genuine cup of the concatenated word
    rw [List.mem_singleton.mp hv]
    show IsNaturalState T.alphabet.dim T.q (T.pass s)
      ((unbundleNode e₀ (D.m.crossAt ξ) (sweepName b kk 3) (chainPartner L) ξ).2.flatMap (portWord (macroWord D'.m)))
      (fun y => (junctionRecipe e₀ (D.m.crossAt ξ)).eval T.alphabet D'.m.1 y [])
    rw [← RT.2.2]
    have e : (fun y => (junctionRecipe e₀ (D.m.crossAt ξ)).eval T.alphabet D'.m.1 y []) =
        fun y => (Expr.cup (D.m.crossAt ξ)).eval T.alphabet D'.m.1 y [] :=
      funext fun y => junctionRecipe_eval T.alphabet D'.m.1 e₀ _ empty' y
    rw [e]
    exact isNaturalState_of_map (T.junctionRecipe_natural D'.m.1 _ oldX T.q (T.pass s) (Or.inl ⟨s, rfl, rfl⟩))

end SymPlGH.Record.Direct
