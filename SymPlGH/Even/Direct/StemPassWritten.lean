module

public import SymPlGH.Even.Direct.StemPassSep
public import SymPlGH.Even.Direct.CopyRotCut
public import SymPlGH.Even.Direct.White.WhiteBigonChordNext
public import SymPlGH.Even.Direct.Bigon.BigonTypedClear

/-!
# The written drawing after the corner of a black dart passes its interval

See Section 14. The corner of a black dart `i` passes the fringe leaves after
it (`passOpt`): the leaves move before the corner, onto the end of the host interval of the dart `j = pair (rotBefore i)`
before `i` in the black face, their old ribbons renamed; the stem of `i` gets one strip at its corner end; the two
junctions of the pass join the old nodes. The pass leaves the corner reading the new leg `g` and writing the end `b` of
the passed path; the exchange of `g` with the corner leg and of `b` with the host ribbon written by the corner
(`passSwap`) restores the names of the corners, so the drawing after the step writes the same live map
(`passCorner_written`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-- The exchange of names after a corner pass: the new leg `g` with the corner leg `ℓ`, the host ribbon `h` written by
the corner with the end `b` of the passed path. -/
def passSwap (g ℓ h b : ℕ) (e : ℕ) : ℕ := Equiv.swap h b (Equiv.swap g ℓ e)

/-- The pass swap is injective. -/
theorem passSwap_injective (g ℓ h b : ℕ) : Function.Injective (passSwap g ℓ h b) := fun _ _ e =>
  (Equiv.swap g ℓ).injective ((Equiv.swap h b).injective e)

/-- The host ribbons read by the corners after the pass of the corner of `i`. -/
def passedHostIn (M : LiveMap) (hostIn : ℕ → ℕ) (i k : ℕ) : ℕ :=
  if k = i then hostIn (M.face i) else if k = M.face i then hostName (M.name i) else hostIn k

/-- The fringe leaves after the pass of the corner of `i`: none after `i`, the passed leaves, their old ribbons renamed
by `σ`, at the end of the interval of the dart before `i`. -/
def passedFringe (M : LiveMap) (hostIn : ℕ → ℕ) (fringe : ℕ → List FringeLeaf) (σ : ℕ → ℕ) (i k : ℕ) :
    List FringeLeaf :=
  if k = i then [] else if k = M.pair (M.rotBefore i) then
    fringe k ++ shiftPath (hostIn i) (hostIn (M.face i)) ((fringe i).map (renameLeaf σ)) else fringe k

/-- The stems after the pass of the corner of `i`: the strip of the pass at the corner end of the stem of `i`, the old
corner leg renamed `g`. -/
def passedStem (stem : ℕ → List StripLink) (i g ℓ B B' k : ℕ) : List StripLink :=
  if k = i then (stem i ++ [(B,B',g,true)]).map (renameLink (Equiv.swap g ℓ)) else stem k

/-- Renaming a strip node renames its four ports. -/
theorem renameNode_stripNode_eq (σ : ℕ → ℕ) (label a b c d : ℕ) :
    renameNode σ (stripNode label a b c d) = stripNode label (σ a) (σ b) (σ c) (σ d) := by
  simp [renameNode, stripNode]

/-- **The words of a renamed chain**: renaming the ribbons keeps the chain words when the words are carried along. -/
theorem chainWords_rename {word word' : ℕ → Word} {letters : List ℕ} {lp : ℕ → ℕ × ℕ} {x prev : ℕ}
    {links : List StripLink} (ρ : ℕ → ℕ) (hw : ∀ e ∈ linkLegs prev links ++ chainYs links, word' (ρ e) = word e)
    (cw : ChainWords word letters lp x prev links) : ChainWords word' letters lp x (ρ prev) (links.map (renameLink ρ)) := by
  refine ⟨fun e he => ?_, fun l hl => ?_⟩
  · have := linkLegs_renameAll ρ prev links
    have e₁ : links.map (renameLink ρ) = links.map (fun l => (ρ l.1, ρ l.2.1, ρ l.2.2.1, l.2.2.2)) := rfl
    rw [e₁, this] at he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    rw [hw e' (List.mem_append_left _ he')]; exact cw.1 e' he'
  · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨w₁, w₂, w₃⟩ := cw.2 l' hl'
    simp only [renameLink]
    rw [hw _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l', hl', by simp⟩)),
      hw _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l', hl', by simp⟩))]
    exact ⟨w₁, w₂, w₃⟩

/-- The host ribbons read by the leaves of a path are its start and the host ribbons written by its leaves. -/
theorem hostPath_hostIn_outs : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b →
    ∀ f ∈ fs, f.hostIn = a ∨ f.hostIn ∈ fs.map FringeLeaf.hostOut
  | [], _, _, _, f, hf => absurd hf List.not_mem_nil
  | g :: fs, a, b, ⟨hin, path⟩, f, hf => by
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl hin
      · rcases hostPath_hostIn_outs fs g.hostOut b path f hf with h | h
        · exact Or.inr (by rw [h]; exact List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-- The end of a nonempty path is the host ribbon written by one of its leaves. -/
theorem hostPath_finish_mem : ∀ (fs : List FringeLeaf) (a b : ℕ), HostPath a fs b → fs ≠ [] →
    b ∈ fs.map FringeLeaf.hostOut
  | [], _, _, _, ne => absurd rfl ne
  | [f], _, b, ⟨_, path⟩, _ => by simp only [HostPath] at path; simp [path]
  | f :: g :: rest, _, b, ⟨_, path⟩, _ =>
      List.mem_cons_of_mem _ (hostPath_finish_mem (g :: rest) f.hostOut b path (List.cons_ne_nil _ _))

/-- A fringe leaf whose decoder input, leg and strips are fixed by `ρ`. -/
def LeafFixed (ρ : ℕ → ℕ) (f : FringeLeaf) : Prop :=
  ρ f.input = f.input ∧ ρ f.leg = f.leg ∧ ∀ l ∈ f.links, ρ l.1 = l.1 ∧ ρ l.2.1 = l.2.1 ∧ ρ l.2.2.1 = l.2.2.1

/-- Renaming the links by a map fixing their names leaves them unchanged. -/
theorem links_renameAll_fixed (ρ : ℕ → ℕ) (links : List StripLink)
    (h : ∀ l ∈ links, ρ l.1 = l.1 ∧ ρ l.2.1 = l.2.1 ∧ ρ l.2.2.1 = l.2.2.1) :
    links.map (fun l => (ρ l.1, ρ l.2.1, ρ l.2.2.1, l.2.2.2)) = links := by
  conv_rhs => rw [← List.map_id links]
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨a, b, c⟩ := h l hl
  obtain ⟨y₁, y₂, n, fr⟩ := l
  simp only at a b c
  simp [a, b, c]

/-- **A shifted path renamed**: renaming a shifted path changes only its last host ribbon when the renaming fixes its
start, the decoders, legs and strips of its leaves, and its inner host ribbons. -/
theorem shiftPath_renameAll (ρ : ℕ → ℕ) (h : ℕ) : ∀ (L : List FringeLeaf) (a : ℕ), (∀ f ∈ L, LeafFixed ρ f) →
    (∀ f ∈ L.dropLast, ρ f.hostOut = f.hostOut) → (∀ f ∈ L.tail, ρ f.hostIn = f.hostIn) → ρ a = a →
    (shiftPath a h L).map (FringeLeaf.renameAll ρ) = shiftPath a (ρ h) L
  | [], _, _, _, _, _ => rfl
  | [f], a, fx, _, _, ra => by
      obtain ⟨i₁, i₂, i₃⟩ := fx f List.mem_cons_self
      simp only [shiftPath, List.map_cons, List.map_nil, FringeLeaf.renameAll, List.cons.injEq, and_true]
      rw [links_renameAll_fixed ρ f.links i₃, i₁, i₂, ra]
  | f :: g :: rest, a, fx, fo, fi, ra => by
      obtain ⟨i₁, i₂, i₃⟩ := fx f List.mem_cons_self
      have ho : ρ f.hostOut = f.hostOut := fo f (by simp)
      have hg : ρ g.hostIn = g.hostIn := fi g (by simp)
      have ih := shiftPath_renameAll ρ h (g :: rest) g.hostIn (fun f' hf' => fx f' (List.mem_cons_of_mem _ hf'))
        (fun f' hf' => fo f' (by
          rcases rest with _ | ⟨r, rest'⟩
          · simp at hf'
          · simp only [List.dropLast_cons_cons] at hf' ⊢
            exact List.mem_cons_of_mem _ hf'))
        (fun f' hf' => fi f' (by simpa using List.mem_cons_of_mem _ hf')) hg
      simp only [shiftPath, List.map_cons]
      rw [ih]
      congr 1
      simp only [FringeLeaf.renameAll]
      rw [links_renameAll_fixed ρ f.links i₃, i₁, i₂, ra, ho]

/-- A shifted path keeps the decoders, inputs, legs and strips of its leaves. -/
theorem shiftPath_fields (h : ℕ) : ∀ (L : List FringeLeaf) (a : ℕ),
    (shiftPath a h L).map (fun f => (f.shore, f.decoder, f.input, f.leg, f.links)) =
      L.map (fun f => (f.shore, f.decoder, f.input, f.leg, f.links))
  | [], _ => rfl
  | [f], _ => rfl
  | f :: g :: rest, a => by
      simp only [shiftPath, List.map_cons]
      rw [shiftPath_fields h (g :: rest) g.hostIn]
      simp

/-- Renaming the `y`-names of the links keeps the legs. -/
alias linkLegs_renameYs := SymPlGH.Record.Direct.linkLegs_rename

/-- A flat map that is empty off one element of a list of distinct elements is the map at that element. -/
theorem flatMap_single_perm {α : Type} (g : ℕ → List α) (L : List ℕ) (ndL : L.Nodup) {x : ℕ} (hx : x ∈ L)
    (off : ∀ k ∈ L, k ≠ x → g k = []) : (L.flatMap g).Perm (g x) := by
  have := flatMap_perm_of_sub g L [x] ndL (List.nodup_singleton _) (by simpa using hx)
    (fun k hk hk' => off k hk (by simpa using hk'))
  simpa using this

/-- Two renamings of a drawing are one renaming. -/
theorem Macro.rename_rename (m : Macro) (σ σ' : ℕ → ℕ) : (m.rename σ).rename σ' = m.rename (fun e => σ' (σ e)) := by
  simp only [Macro.rename, List.map_map, Function.comp_def, renameNode_renameNode]

/-- **A renaming keeps the replay** when it fixes every ribbon of old letters. -/
theorem ReplaysOn.rename {oldLetters : List ℕ} {m : Macro} {L : ℕ → LabelledWord} (rep : ReplaysOn oldLetters m L)
    (ρ : ℕ → ℕ) (inj : Function.Injective ρ)
    (fix : ∀ e ∈ m.2.1.map Prod.fst, (∀ x ∈ macroWord m e, x.1 ∈ oldLetters) → ρ e = e) :
    ReplaysOn oldLetters (m.rename ρ) L := by
  intro e he hold
  have hn : (m.rename ρ).2.1.map Prod.fst = (m.2.1.map Prod.fst).map ρ := by
    simp [Macro.rename, Function.comp_def]
  rw [hn] at he
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
  rw [macroWord_rename inj m e₁] at hold ⊢
  rw [fix e₁ he₁ hold]
  exact rep e₁ he₁ hold

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner of a black dart and its fringe leaves first among the nodes of written data**, followed by the other
corners, the COPY nodes, the strips, the other fringe leaves and the old nodes. -/
theorem _root_.SymPlGH.Record.Direct.WrittenData.nodes_perm_corner_first {M : LiveMap} {m : Macro}
    {hostIn : ℕ → ℕ} {legs : ℕ → List ℕ} {physical old : List MacroVertex} {root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {fringe : ℕ → List FringeLeaf}
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts) :
    m.2.2.Perm ((cornerNode (T.L.corner (M.shore i)) (legName (M.name i)) (hostIn i) (hostName (M.name i)) ::
      (fringe i).flatMap (FringeLeaf.nodes T)) ++
      ((M.blackDarts.filter fun k => decide (k ≠ i)).map (M.cornerOf T.L hostIn) ++ M.copies T.L legs ++
        M.blackDarts.flatMap (fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k)) ++
        (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k => (fringe k).flatMap (FringeLeaf.nodes T)) ++
        old)) := by
  set CO := (M.blackDarts.filter fun k => decide (k ≠ i)).map (M.cornerOf T.L hostIn) with hCO
  set ST := M.blackDarts.flatMap (fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k)) with hST
  set LV := (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k => (fringe k).flatMap (FringeLeaf.nodes T))
    with hLV
  have sp := perm_split M.blackDarts [i] M.blackDarts_nodup (List.nodup_singleton _) (by simpa using hi)
  have e : (M.blackDarts.filter fun k => decide (k ∉ [i])) = M.blackDarts.filter fun k => decide (k ≠ i) := by
    congr 1; funext k; simp
  rw [e] at sp
  have cornersSplit : (M.corners T.L hostIn).Perm (M.cornerOf T.L hostIn i :: CO) :=
    (sp.map (M.cornerOf T.L hostIn)).trans (by simp [hCO, LiveMap.cornerOf])
  have physSplit : physical.Perm (ST ++ ((fringe i).flatMap (FringeLeaf.nodes T) ++ LV)) := by
    refine W.phys.trans ?_
    refine (flatMap_append_perm _ _ _).trans (List.Perm.append_left _ ?_)
    refine (sp.flatMap_right _).trans ?_
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hLV]
    exact List.Perm.refl _
  refine W.nodes.trans ?_
  have big := (((cornersSplit.append (List.Perm.refl (M.copies T.L legs))).append
    (List.Perm.refl (([] : List (List ℕ)).map (copyNode T.L)))).append physSplit).append (List.Perm.refl old)
  refine big.trans ?_
  have ec : M.cornerOf T.L hostIn i =
      cornerNode (T.L.corner (M.shore i)) (legName (M.name i)) (hostIn i) (hostName (M.name i)) := rfl
  rw [List.perm_iff_count]; intro z
  simp only [ec, List.map_nil, List.append_nil, List.count_append, List.count_cons]
  omega

set_option maxHeartbeats 3200000 in
/-- **The pass of the corner of a black dart over its interval** (Section 14): value, the written
drawing after the step, the words of its ribbons, and the typing of the route (a typed step, Theorem 14.1). -/
theorem passCorner_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
    (physical old : List MacroVertex) (root : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) {i : ℕ} (hi : i ∈ M.blackDarts)
    (hfs : fringe i ≠ []) (σ : ℕ → ℕ) (g B B' e₀ : ℕ)
    (freshNew : ∀ x ∈ ((fringe i).flatMap leafOld).map σ ++ [g,B,B'], x ∉ m.2.1.map Prod.fst)
    (ndFresh : (((fringe i).flatMap leafOld).map σ ++ [g,B,B']).Nodup)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    let ℓ := legName (M.name i)
    let h := hostName (M.name i)
    let b := hostIn (M.face i)
    let m₁ := T.passOpt m (M.shore i) σ (fringe i) ℓ (hostIn i) b h g B B' e₀
    let m' := m₁.rename (passSwap g ℓ h b)
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧
      WrittenData T M m' (passedHostIn M hostIn i) (fun v => (legs v).map (Equiv.swap g ℓ))
        (T.stemPhysical M (fun k => Equiv.swap g ℓ (root k)) (passedStem stem i g ℓ B B')
          (passedFringe M hostIn fringe σ i))
        (old ++ [bundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B' (pathCrossings (fringe i)),
          unbundleNode e₀ (m.crossAt (pathCrossings (fringe i))) B σ (pathCrossings (fringe i))])
        (fun k => Equiv.swap g ℓ (root k)) (passedStem stem i g ℓ B B') (passedFringe M hostIn fringe σ i) ∧
      WordsVia m m' (fun e w => (∃ e' ∈ (fringe i).flatMap leafOld, e = σ e' ∧ w = macroWord m e') ∨
        (e = g ∧ w = macroWord m ℓ) ∨ ((e = B ∨ e = B') ∧ w = crossWord (macroWord m) (pathCrossings (fringe i)))) ∧
      (∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ ((fringe i).flatMap leafOld).map σ ++ [g,B,B']) ∧
      (m'.1.length ≥ m.1.length ∧ ∀ x < m.1.length, m'.1.word x = m.1.word x) ∧
      (m.toMap.IsPlanar → m'.toMap.IsPlanar) ∧
      m'.1 = m.1 ++ crossNodes m.address m.1.length (pathCrossings (fringe i)) ∧
      (OldOpposite T.oldLetters m → OldOpposite T.oldLetters m') ∧
      (∀ tmp : ℕ → ℕ, Function.Injective tmp → ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L →
        (∀ j, L (tmp j) = []) → L B = [] → L B' = [] → (∀ e ∈ (fringe i).flatMap leafOld, L (σ e) = []) →
        (∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ (fringe i).flatMap leafOld, tmp j ≠ σ e) →
        ReplaysOn T.oldLetters m'
          (replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B')) ∧
        ∀ x, x ≠ B → x ≠ B' → x ∉ ((fringe i).flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
          replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B') x = L x) ∧
      ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R m m' := by
  intro ℓ h b m₁ m'
  have col := W.coloured
  have sh := W.shored
  obtain ⟨ilt, ib⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨ndPath, ℓOld, aOld, chainOut, inI, inOld, inℓ⟩ := W.passSep hi
  have hend : linkEnd (root i) (stem i) = ℓ := W.ends i hi
  rw [hend] at ℓOld inℓ
  set fs := fringe i with hfs'
  set a := hostIn i with ha
  -- the layout before the pass
  set CO := (M.blackDarts.filter fun k => decide (k ≠ i)).map (M.cornerOf T.L hostIn) with hCO
  set ST := M.blackDarts.flatMap (fun k => linkNodes (T.strip (M.shore k)) (root k) (stem k)) with hST
  set LV := (M.blackDarts.filter fun k => decide (k ≠ i)).flatMap (fun k => (fringe k).flatMap (FringeLeaf.nodes T))
    with hLV
  set Y := CO ++ M.copies T.L legs ++ ST ++ LV ++ old with hY
  have hn : m.2.2.Perm ((cornerNode (T.L.corner (M.shore i)) (linkEnd (root i) (stem i)) a (hostName (M.name i)) ::
      fs.flatMap (FringeLeaf.nodes T)) ++ Y) := by
    rw [hend]
    exact W.nodes_perm_corner_first T hi
  have path : HostPath (hostName (M.name i)) fs b := W.paths i hi
  have shapes : ∀ f ∈ fs, T.LeafShape (macroWord m) f := fun f hf =>
    ⟨(W.leaves i hi f hf).1, (W.leaves i hi f hf).2.1, (W.leaves i hi f hf).2.2.1, (W.leaves i hi f hf).2.2.2.1⟩
  have wax : macroWord m a = [(T.L.host,false)] :=
    hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord i hi
  have legsIn : ∀ e ∈ linkLegs (root i) (stem i) ++ chainYs (stem i), e ∈ m.2.1.map Prod.fst := (W.stem_in hi).1
  obtain ⟨v₁, wf₁, n₁, kept₁, names₁, cw₁, wh₁, pl₁, pw₁⟩ := T.passOpt_spec m W.wf (M.shore i) σ fs (root i) (stem i)
    a (hostName (M.name i)) b g B B' e₀ Y hn path ndPath shapes (fun f hf => W.hostOutWord i hi f hf)
    (fun f hf => (W.leaves i hi f hf).2.2.2.2) (W.hostWord i hi) wax (by rw [hend]; exact ℓOld) aOld freshNew ndFresh
    (W.chains i hi) legsIn chainOut empty helen (fun W h => T.matesOn_old W h)
  have opp₁ : OldOpposite T.oldLetters m → OldOpposite T.oldLetters m₁ := by
    intro opp
    have o := T.passOpt_opposite m W.wf opp (M.shore i) σ fs (root i) (stem i) a (hostName (M.name i)) b g B B' e₀ Y hn
      path ndPath shapes (fun f hf => W.hostOutWord i hi f hf) (W.hostWord i hi) freshNew ndFresh (W.chains i hi)
    rw [hend] at o
    exact o
  rw [hend] at n₁ kept₁ names₁ cw₁ wh₁ v₁ wf₁ pl₁ pw₁
  have ndWords : (((fs.flatMap leafOld).map σ) ++ (g :: B :: B' :: (hostName (M.name i) :: pathInternal fs))).Nodup := by
    have ndC := ndPath.sublist ((pathInternal_sublist fs).cons_cons _)
    have e : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hostName (M.name i) :: pathInternal fs))) =
        (((fs.flatMap leafOld).map σ ++ [g,B,B'])) ++ (hostName (M.name i) :: pathInternal fs) := by simp
    rw [e]
    refine List.nodup_append.mpr ⟨ndFresh, ndC, fun x hx y hy e => ?_⟩
    subst e
    exact freshNew x hx (inI x hy)
  obtain ⟨-, words₁⟩ := T.passOpt_words m (NamesOK.of_wellFormed W.wf) (M.shore i) σ fs ℓ a b (hostName (M.name i)) g B B'
    e₀ freshNew ndWords inI inOld inℓ
  set ρ := passSwap g ℓ (hostName (M.name i)) b with hρ
  have injρ : Function.Injective ρ := passSwap_injective _ _ _ _
  refine ⟨v₁.trans (macroDenote_rename T.alphabet injρ m₁).symm, ?_⟩
  -- the names exchanged
  have stem_in := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).1
  have leafIn := fun k (hk : k ∈ M.blackDarts) => (W.stem_in hk).2
  have namesB := fun k (hk : k ∈ M.blackDarts) => W.names_of_black T hk
  have gNot : ∀ x ∈ m.2.1.map Prod.fst, x ≠ g := fun x hx e => freshNew g (by simp) (e ▸ hx)
  have bMem : b ∈ fs.map FringeLeaf.hostOut := hostPath_finish_mem fs _ _ path hfs
  have bRib : b ∈ fs.flatMap leafRibbons := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp bMem
    exact List.mem_flatMap.mpr ⟨f, hf, e ▸ List.mem_cons_self⟩
  have bIn : b ∈ m.2.1.map Prod.fst := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp bMem
    exact e ▸ leafIn i hi f hf _ List.mem_cons_self
  have hIn : hostName (M.name i) ∈ m.2.1.map Prod.fst := (namesB i hi).2
  have gℓ : g ≠ ℓ := fun e => gNot ℓ inℓ e.symm
  have gh : g ≠ hostName (M.name i) := fun e => gNot _ hIn e.symm
  have gb : g ≠ b := fun e => gNot b bIn e.symm
  have ℓh : ℓ ≠ hostName (M.name i) := fun e => ℓOld (e ▸ List.mem_cons_self)
  have ℓb : ℓ ≠ b := fun e => ℓOld (List.mem_cons_of_mem _ (e ▸ bRib))
  have hb' : hostName (M.name i) ≠ b := fun e => (List.nodup_cons.mp ndPath).1 (e ▸ bRib)
  have ρoff : ∀ x, x ≠ g → x ≠ ℓ → x ≠ hostName (M.name i) → x ≠ b → ρ x = x := by
    intro x x1 x2 x3 x4
    simp only [hρ, passSwap, Equiv.swap_apply_of_ne_of_ne x1 x2, Equiv.swap_apply_of_ne_of_ne x3 x4]
  have ρg : ρ g = ℓ := by
    simp only [hρ, passSwap, Equiv.swap_apply_left]; exact Equiv.swap_apply_of_ne_of_ne ℓh ℓb
  have ρℓ : ρ ℓ = g := by
    simp only [hρ, passSwap, Equiv.swap_apply_right]; exact Equiv.swap_apply_of_ne_of_ne gh gb
  have ρh : ρ (hostName (M.name i)) = b := by
    simp only [hρ, passSwap, Equiv.swap_apply_of_ne_of_ne (Ne.symm gh) (Ne.symm ℓh), Equiv.swap_apply_left]
  have ρb : ρ b = hostName (M.name i) := by
    simp only [hρ, passSwap, Equiv.swap_apply_of_ne_of_ne (Ne.symm gb) (Ne.symm ℓb), Equiv.swap_apply_right]
  have ρswap : ∀ x, x ≠ hostName (M.name i) → x ≠ b → ρ x = Equiv.swap g ℓ x := by
    intro x x3 x4
    by_cases e₁ : x = g
    · subst e₁; rw [ρg, Equiv.swap_apply_left]
    by_cases e₂ : x = ℓ
    · subst e₂; rw [ρℓ, Equiv.swap_apply_right]
    rw [ρoff x e₁ e₂ x3 x4, Equiv.swap_apply_of_ne_of_ne e₁ e₂]
  -- the slots of the written drawing
  have col := W.coloured
  obtain ⟨ndG, sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' e hk hj hk' hj' n h h' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') n h h'
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ℓP : ℓ ∈ P (0,i) := by rw [← hend]; exact linkEnd_mem _ _
  have hP1 : hostName (M.name i) ∈ P (1,i) := List.mem_cons_self
  have bP1 : b ∈ P (1,i) := List.mem_cons_of_mem _ bMem
  have slotNames : ∀ c k x, c < 3 → k ∈ M.blackDarts → x ∈ P (c,k) → x ∈ m.2.1.map Prod.fst := by
    intro c k x hc hk hx
    rcases c with _ | _ | _ | c
    · exact stem_in k hk x (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact (namesB k hk).2
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
        exact leafIn k hk f hf _ List.mem_cons_self
    · obtain ⟨f, hf, hx'⟩ := List.mem_flatMap.mp hx
      exact leafIn k hk f hf x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx')))
    · omega
  have avoidSlot : ∀ c k x, c < 3 → k ∈ M.blackDarts → (c,k) ≠ (0,i) → (c,k) ≠ (1,i) → x ∈ P (c,k) → ρ x = x := by
    intro c k x hc hk n0 n1 hx
    refine ρoff x (gNot x (slotNames c k x hc hk hx)) (fun e => ?_) (fun e => ?_) (fun e => ?_)
    · exact apart c k 0 i x hc hk (by omega) hi n0 hx (e ▸ ℓP)
    · exact apart c k 1 i x hc hk (by omega) hi n1 hx (e ▸ hP1)
    · exact apart c k 1 i x hc hk (by omega) hi n1 hx (e ▸ bP1)
  have avoidO : ∀ x ∈ O, x ∈ m.2.1.map Prod.fst → ρ x = x := by
    intro x hx hm
    refine ρoff x (gNot x hm) (fun e => ?_) (fun e => ?_) (fun e => ?_)
    · exact GO 0 i x (by omega) hi (e ▸ ℓP) hx
    · exact GO 1 i x (by omega) hi (e ▸ hP1) hx
    · exact GO 1 i x (by omega) hi (e ▸ bP1) hx
  have avoidP0 : ∀ k ∈ M.blackDarts, ∀ x ∈ P (0,k), ρ x = Equiv.swap g ℓ x := by
    intro k hk x hx
    refine ρswap x (fun e => ?_) (fun e => ?_)
    · exact apart 0 k 1 i x (by omega) hk (by omega) hi (by simp) hx (e ▸ hP1)
    · exact apart 0 k 1 i x (by omega) hk (by omega) hi (by simp) hx (e ▸ bP1)
  -- the host ribbon read by every corner is a host ribbon of the dart before it
  have hostInSlot : ∀ k ∈ M.blackDarts, hostIn k ∈ P (1, M.pair (M.rotBefore k)) := by
    intro k hk
    obtain ⟨jB, fj⟩ := col.face_prev hk
    have pth := W.paths _ jB
    rw [fj] at pth
    rcases hostPath_end _ _ _ pth with e | ⟨f, hf, e⟩
    · rw [e]; exact List.mem_cons_self
    · rw [e]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  obtain ⟨jB, fj⟩ := col.face_prev hi
  have fine : M.face i ≠ i := face_pred_ne col sh ilt
  have ji : M.pair (M.rotBefore i) ≠ i := by
    intro e; apply fine; have := fj; rw [e] at this; exact this
  have fiB : M.face i ∈ M.blackDarts := (M.mem_blackDarts _).mpr ⟨col.face_lt i ilt, by rw [col.blackFace i ilt]; exact ib⟩
  -- the ports of the three exchanged ribbons
  rw [hend] at hn
  set C0 := cornerNode (T.L.corner (M.shore i)) ℓ a (hostName (M.name i)) with hC0
  have split : ∀ e, (portList m.2.2).count e = (portList [C0]).count e + (portList (fs.flatMap (FringeLeaf.nodes T))).count e +
      (portList CO).count e + (portList (M.copies T.L legs)).count e + (portList ST).count e + (portList LV).count e +
      (portList old).count e := by
    intro e
    have := (hn.flatMap_right fun v => v.2.map Prod.fst).count_eq e
    simp only [hY, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.count_append] at this
    simp only [portList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show (m.2.2.flatMap fun v => v.2.map Prod.fst) = portList m.2.2 from rfl] at this
    simp only [portList] at this ⊢
    omega
  have two : ∀ e ∈ m.2.1.map Prod.fst, (portList m.2.2).count e = 2 := fun e he => W.wf.twice e he
  have inFs : ∀ f ∈ fs, f.hostIn ∈ portList (fs.flatMap (FringeLeaf.nodes T)) ∧
      f.hostOut ∈ portList (fs.flatMap (FringeLeaf.nodes T)) := by
    intro f hf
    have sub : ∀ x ∈ portList (FringeLeaf.nodes T f), x ∈ portList (fs.flatMap (FringeLeaf.nodes T)) := by
      intro x hx
      rw [portList_flatMap]
      exact List.mem_flatMap.mpr ⟨f, hf, hx⟩
    exact ⟨sub _ ((leafNodes_portList T f).symm.subset List.mem_cons_self),
      sub _ ((leafNodes_portList T f).symm.subset (List.mem_cons_of_mem _ List.mem_cons_self))⟩
  have hFs : hostName (M.name i) ∈ portList (fs.flatMap (FringeLeaf.nodes T)) := by
    obtain ⟨f₀, fs₀, hfs₀⟩ := List.exists_cons_of_ne_nil hfs
    have p0 := path
    rw [hfs₀] at p0
    have := (inFs f₀ (by rw [hfs₀]; exact List.mem_cons_self)).1
    rwa [p0.1] at this
  have bFs : b ∈ portList (fs.flatMap (FringeLeaf.nodes T)) := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp bMem
    exact e ▸ (inFs f hf).2
  have bCO : b ∈ portList CO := by
    have hc : M.cornerOf T.L hostIn (M.face i) ∈ CO :=
      List.mem_map.mpr ⟨M.face i, List.mem_filter.mpr ⟨fiB, by simpa using fine⟩, rfl⟩
    rw [portList]
    exact List.mem_flatMap.mpr ⟨_, hc, by simp only [LiveMap.cornerOf, cornerNode, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false]; exact Or.inr (Or.inl rfl)⟩
  have ℓCopies : ℓ ∈ portList (M.copies T.L legs) ++ portList ST := by
    by_cases hs : stem i = []
    · refine List.mem_append_left _ ?_
      have hr : root i = ℓ := by rw [← hend, hs]; rfl
      have vi : M.vertex i ∈ M.vertexReps := col.vertex_mem_reps i ilt
      have legIn : root i ∈ legs (M.vertex i) := (W.copyLegs _ vi).symm.subset
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨hi, by simp⟩))
      rw [portList]
      refine List.mem_flatMap.mpr ⟨copyNode T.L (legs (M.vertex i)), List.mem_map_of_mem vi, ?_⟩
      rw [ports_copyNode, ← hr]; exact legIn
    · refine List.mem_append_right _ ?_
      have hc := linkNodes_cover (T.strip (M.shore i)) (root i) (stem i) ℓ (List.mem_append_right _ (by
        obtain ⟨⟨y₁, y₂, nx, fr⟩, rest₀, hst⟩ := List.exists_cons_of_ne_nil hs
        rw [← hend, hst]; simp only [linkLegs, linkEnd, List.tail_cons]; exact linkEnd_mem _ _))
      rw [hST, portList_flatMap]
      exact List.mem_flatMap.mpr ⟨i, hi, hc⟩
  have c0h : 0 < (portList [C0]).count (hostName (M.name i)) := List.count_pos_iff.mpr (by simp [hC0, portList, cornerNode])
  have c0ℓ : 0 < (portList [C0]).count ℓ := List.count_pos_iff.mpr (by simp [hC0, portList, cornerNode])
  have offH := two _ hIn
  have offB := two _ bIn
  have offL := two _ inℓ
  rw [split] at offH offB offL
  have fsH := List.count_pos_iff.mpr hFs
  have fsB := List.count_pos_iff.mpr bFs
  have coB := List.count_pos_iff.mpr bCO
  have cpL : 0 < (portList (M.copies T.L legs)).count ℓ + (portList ST).count ℓ := by
    rcases List.mem_append.mp ℓCopies with h' | h'
    · have := List.count_pos_iff.mpr h'; omega
    · have := List.count_pos_iff.mpr h'; omega
  have zeroOf : ∀ (X : List MacroVertex) (e : ℕ), (portList X).count e = 0 → ∀ v ∈ X, ∀ p ∈ v.2, p.1 ≠ e := by
    intro X e hz v hv p hp hpe
    have : e ∈ portList X := by
      rw [portList]; exact List.mem_flatMap.mpr ⟨v, hv, hpe ▸ List.mem_map_of_mem hp⟩
    exact (List.count_eq_zero.mp hz) this
  have fixOf : ∀ (X : List MacroVertex), (∀ v ∈ X, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst) →
      (portList X).count ℓ = 0 → (portList X).count (hostName (M.name i)) = 0 → (portList X).count b = 0 →
      X.map (renameNode ρ) = X := by
    intro X hm z₁ z₂ z₃
    conv_rhs => rw [← List.map_id X]
    refine List.map_congr_left fun v hv => renameNode_eq_self ρ v fun p hp => ?_
    exact ρoff p.1 (gNot _ (hm v hv p hp)) (zeroOf X ℓ z₁ v hv p hp) (zeroOf X _ z₂ v hv p hp) (zeroOf X b z₃ v hv p hp)
  have nodeNames : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => W.wf.ports v hv p hp
  have inM : ∀ X : List MacroVertex, (∀ v ∈ X, v ∈ m.2.2) → ∀ v ∈ X, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst :=
    fun X hX v hv p hp => nodeNames v (hX v hv) p hp
  have yIn : ∀ v ∈ Y, v ∈ m.2.2 := fun v hv => hn.symm.subset (List.mem_append_right _ hv)
  have oldFix : old.map (renameNode ρ) = old :=
    fixOf old (inM old fun v hv => yIn v (by simp [hY, hv])) (by omega) (by omega) (by omega)
  have lvFix : LV.map (renameNode ρ) = LV :=
    fixOf LV (inM LV fun v hv => yIn v (by simp [hY, hv])) (by omega) (by omega) (by omega)
  -- the corners other than `i`
  have coRen : CO.map (renameNode ρ) =
      (M.blackDarts.filter fun k => decide (k ≠ i)).map (M.cornerOf T.L (passedHostIn M hostIn i)) := by
    rw [hCO, List.map_map]
    refine List.map_congr_left fun k hk => ?_
    obtain ⟨hk', ki'⟩ := List.mem_filter.mp hk
    have ki : k ≠ i := of_decide_eq_true ki'
    simp only [Function.comp_apply, LiveMap.cornerOf, renameNode_cornerNode]
    have l0 : legName (M.name k) ∈ P (0,k) := by rw [← W.ends k hk']; exact linkEnd_mem _ _
    rw [avoidSlot 0 k _ (by omega) hk' (by simp [ki]) (by simp) l0,
      avoidSlot 1 k _ (by omega) hk' (by simp) (by simp [ki]) List.mem_cons_self]
    congr 1
    by_cases kf : k = M.face i
    · subst kf
      simp only [passedHostIn, ki, ↓reduceIte]
      exact ρb
    · have pk : M.pair (M.rotBefore k) ≠ i := fun e => kf (by
        have := (col.face_prev hk').2; rw [e] at this; exact this.symm)
      simp only [passedHostIn, ki, kf, ↓reduceIte]
      exact avoidSlot 1 _ _ (by omega) (col.face_prev hk').1 (by simp) (by simp [pk]) (hostInSlot k hk')
  -- the COPY nodes
  have cpRen : (M.copies T.L legs).map (renameNode ρ) = M.copies T.L (fun v => (legs v).map (Equiv.swap g ℓ)) := by
    unfold LiveMap.copies
    rw [List.map_map]
    refine List.map_congr_left fun v hv => ?_
    simp only [Function.comp_apply, renameNode_copyNode]
    congr 1
    refine List.map_congr_left fun x hx => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ((W.copyLegs v hv).subset hx)
    exact avoidP0 k (List.mem_filter.mp hk).1 _ (head_mem_linkLegs _ _)
  -- the stems
  have oHB : ∀ x ∈ O, x ≠ hostName (M.name i) ∧ x ≠ b := fun x hx =>
    ⟨fun e => GO 1 i x (by omega) hi (e ▸ hP1) hx, fun e => GO 1 i x (by omega) hi (e ▸ bP1) hx⟩
  have p0HB : ∀ k ∈ M.blackDarts, ∀ x ∈ P (0,k), x ≠ hostName (M.name i) ∧ x ≠ b := fun k hk x hx =>
    ⟨fun e => apart 0 k 1 i x (by omega) hk (by omega) hi (by simp) hx (e ▸ hP1),
     fun e => apart 0 k 1 i x (by omega) hk (by omega) hi (by simp) hx (e ▸ bP1)⟩
  have linkSwap : ∀ k ∈ M.blackDarts, ∀ l ∈ stem k,
      (ρ l.1, ρ l.2.1, ρ l.2.2.1, l.2.2.2) = renameLink (Equiv.swap g ℓ) l := by
    intro k hk l hl
    have y₁ : l.1 ∈ O := List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
    have y₂ : l.2.1 ∈ O := List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
    have nx : l.2.2.1 ∈ P (0,k) := by
      have : l.2.2.1 ∈ (linkLegs (root k) (stem k)).tail := by
        rw [linkLegs_tail_map]; exact List.mem_map_of_mem hl
      exact List.mem_of_mem_tail this
    simp only [renameLink]
    rw [ρswap _ (oHB _ y₁).1 (oHB _ y₁).2, ρswap _ (oHB _ y₂).1 (oHB _ y₂).2,
      ρswap _ (p0HB k hk _ nx).1 (p0HB k hk _ nx).2]
  have stRen : ST.map (renameNode ρ) = M.blackDarts.flatMap (fun k =>
      linkNodes (T.strip (M.shore k)) (Equiv.swap g ℓ (root k)) ((stem k).map (renameLink (Equiv.swap g ℓ)))) := by
    rw [hST, List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    rw [linkNodes_renameAll, avoidP0 k hk _ (head_mem_linkLegs _ _)]
    congr 1
    exact List.map_congr_left fun l hl => linkSwap k hk l hl
  -- the passed leaves
  have ρa : ρ a = a := avoidSlot 1 _ a (by omega) jB (by simp) (by simp [ji]) (hostInSlot i hi)
  have σNe : ∀ x ∈ (fs.flatMap leafOld).map σ, ρ x = x := by
    intro x hx
    have xn : x ∉ m.2.1.map Prod.fst := freshNew x (List.mem_append_left _ hx)
    have xg : x ≠ g := fun e => (List.nodup_append.mp ndFresh).2.2 x hx g (by simp) e
    exact ρoff x xg (fun e => xn (e ▸ inℓ)) (fun e => xn (e ▸ hIn)) (fun e => xn (e ▸ bIn))
  have hoSplit : fs.map FringeLeaf.hostOut = (fs.map FringeLeaf.hostOut).dropLast ++ [b] := by
    obtain ⟨f₀, fs₀, hfs₀⟩ := List.exists_cons_of_ne_nil hfs
    have ins := hostPath_ins fs _ _ path
    rw [hfs₀] at ins ⊢
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at ins
    rw [List.map_cons, ← ins.2, List.dropLast_concat]
  have innerFix : ∀ x ∈ (fs.map FringeLeaf.hostOut).dropLast, ρ x = x := by
    intro x hx
    have xmem : x ∈ fs.map FringeLeaf.hostOut := List.dropLast_subset _ hx
    have xP : x ∈ P (1,i) := List.mem_cons_of_mem _ xmem
    have nd1 : (P (1,i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 1 i (by omega) hi)
    have xh : x ≠ hostName (M.name i) := fun e => (List.nodup_cons.mp nd1).1 (e ▸ xmem)
    have xb : x ≠ b := by
      intro e
      have ndo := (List.nodup_cons.mp nd1).2
      rw [hoSplit] at ndo
      exact (List.nodup_append.mp ndo).2.2 x hx b (List.mem_singleton_self _) e
    exact ρoff x (gNot x (slotNames 1 i x (by omega) hi xP))
      (fun e => apart 1 i 0 i x (by omega) hi (by omega) hi (by simp) xP (e ▸ ℓP)) xh xb
  have legP2 : ∀ f ∈ fs, ∀ x ∈ linkLegs f.leg f.links, x ∈ P (2,i) := fun f hf x hx =>
    List.mem_flatMap.mpr ⟨f, hf, hx⟩
  have fixLeaf : ∀ f ∈ fs.map (renameLeaf σ), LeafFixed ρ f := by
    intro f hf
    obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
    have inσ : ∀ e ∈ leafOld f₀, σ e ∈ (fs.flatMap leafOld).map σ := fun e he =>
      List.mem_map_of_mem (List.mem_flatMap.mpr ⟨f₀, hf₀, he⟩)
    refine ⟨σNe _ (inσ _ List.mem_cons_self), avoidSlot 2 i _ (by omega) hi (by simp) (by simp)
      (legP2 f₀ hf₀ _ (head_mem_linkLegs _ _)), fun l hl => ?_⟩
    obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
    have y₁ : l₀.1 ∈ leafOld f₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
    have y₂ : l₀.2.1 ∈ leafOld f₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
    have nx : l₀.2.2.1 ∈ linkLegs f₀.leg f₀.links := by
      have : l₀.2.2.1 ∈ (linkLegs f₀.leg f₀.links).tail := by rw [linkLegs_tail_map]; exact List.mem_map_of_mem hl₀
      exact List.mem_of_mem_tail this
    exact ⟨σNe _ (inσ _ y₁), σNe _ (inσ _ y₂),
      avoidSlot 2 i _ (by omega) hi (by simp) (by simp) (legP2 f₀ hf₀ _ nx)⟩
  have tailIns : ∀ f ∈ (fs.map (renameLeaf σ)).tail, f.hostIn ∈ (fs.map FringeLeaf.hostOut).dropLast := by
    intro f hf
    obtain ⟨f₀, fs₀, hfs₀⟩ := List.exists_cons_of_ne_nil hfs
    have ins := hostPath_ins fs _ _ path
    rw [hfs₀] at ins hf
    simp only [List.map_cons, List.cons_append, List.cons.injEq] at ins
    have e₂ := ins.2
    have hd : (fs₀.map FringeLeaf.hostIn) = (f₀.hostOut :: fs₀.map FringeLeaf.hostOut).dropLast := by
      rw [← e₂, List.dropLast_concat]
    simp only [List.map_cons, List.tail_cons] at hf
    obtain ⟨f₁, hf₁, rfl⟩ := List.mem_map.mp hf
    have : f₁.hostIn ∈ fs₀.map FringeLeaf.hostIn := List.mem_map_of_mem hf₁
    rw [hd] at this
    simpa [renameLeaf, hfs₀] using this
  have shiftRen : ((shiftPath a (hostName (M.name i)) (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T)).map
      (renameNode ρ) = (shiftPath a b (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T) := by
    rw [List.map_flatMap]
    have e₁ : ∀ f, (FringeLeaf.nodes T f).map (renameNode ρ) = FringeLeaf.nodes T (f.renameAll ρ) :=
      fun f => fringeNodes_renameAll T ρ f
    simp only [e₁]
    rw [← List.flatMap_map (f := FringeLeaf.renameAll ρ)]
    rw [shiftPath_renameAll ρ _ _ a fixLeaf (fun f hf => by
        have : f.hostOut ∈ (fs.map FringeLeaf.hostOut).dropLast := by
          rw [← List.map_dropLast] at hf ⊢
          obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf
          exact List.mem_map.mpr ⟨f₀, hf₀, rfl⟩
        exact innerFix _ this)
      (fun f hf => innerFix _ (tailIns f hf)) ρa, ρh]
  -- the junctions, the strip and the corner of the pass
  have ndF := ndFresh
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at ndF
  obtain ⟨-, ⟨⟨gB, gB'⟩, BB'⟩, apartF⟩ := ndF
  have BNew : B ∉ m.2.1.map Prod.fst := freshNew B (by simp)
  have B'New : B' ∉ m.2.1.map Prod.fst := freshNew B' (by simp)
  have ρB : ρ B = B := ρoff B (Ne.symm gB) (fun e => BNew (e ▸ inℓ)) (fun e => BNew (e ▸ hIn)) (fun e => BNew (e ▸ bIn))
  have ρB' : ρ B' = B' :=
    ρoff B' (Ne.symm gB') (fun e => B'New (e ▸ inℓ)) (fun e => B'New (e ▸ hIn)) (fun e => B'New (e ▸ bIn))
  have oldLeaf : ∀ e ∈ fs.flatMap leafOld, ρ e = e := fun e he =>
    avoidO e (List.mem_flatMap.mpr ⟨i, hi, List.mem_append_right _ he⟩) (inOld e he)
  set J := [bundleNode e₀ (m.crossAt (pathCrossings fs)) B' (pathCrossings fs),
    unbundleNode e₀ (m.crossAt (pathCrossings fs)) B σ (pathCrossings fs)] with hJ
  have jFix : J.map (renameNode ρ) = J := by
    rw [hJ]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    have crossOld : ∀ p ∈ pathCrossings fs, p.1 ∈ fs.flatMap leafOld := fun p hp =>
      (pathCrossings_perm fs).subset (List.mem_map_of_mem hp)
    refine ⟨renameNode_eq_self ρ _ fun p hp => ?_, renameNode_eq_self ρ _ fun p hp => ?_⟩
    · simp only [bundleNode, List.mem_cons, List.mem_map, List.mem_reverse] at hp
      rcases hp with rfl | ⟨q, hq, rfl⟩
      · exact ρB'
      · exact oldLeaf _ (crossOld q hq)
    · simp only [unbundleNode, List.mem_append, List.mem_map, List.mem_singleton] at hp
      rcases hp with ⟨q, hq, rfl⟩ | rfl
      · exact σNe _ (List.mem_map_of_mem (crossOld q hq))
      · exact ρB
  have peRen : (T.passExtra m σ fs a (hostName (M.name i)) B B' e₀).map (renameNode ρ) =
      J ++ (shiftPath a b (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T) := by
    simp only [passExtra, hfs, ↓reduceIte, List.map_append]
    rw [← hJ, jFix, shiftRen]
  have psRen : (T.passStrip (M.shore i) fs ℓ g B B').map (renameNode ρ) =
      [stripNode (T.strip (M.shore i)) g B B' ℓ] := by
    simp only [passStrip, hfs, ↓reduceIte, List.map_cons, List.map_nil, renameNode_stripNode_eq, ρℓ, ρg, ρB, ρB']
  have crRen : renameNode ρ (cornerNode (T.L.corner (M.shore i)) (linkEnd (root i) (passLinks fs (stem i) g B B'))
      (passIn fs a (hostName (M.name i))) b) = M.cornerOf T.L (passedHostIn M hostIn i) i := by
    rw [linkEnd_passLinks]
    simp only [hfs, ↓reduceIte, passIn, renameNode_cornerNode, ρg, ρh, ρb]
    simp [LiveMap.cornerOf, passedHostIn, LiveMap.cornerLabel_eq]
    rfl
  -- the stems after the step
  have stemFix : ∀ k ∈ M.blackDarts, k ≠ i → (stem k).map (renameLink (Equiv.swap g ℓ)) = stem k := by
    intro k hk ki
    conv_rhs => rw [← List.map_id (stem k)]
    refine List.map_congr_left fun l hl => ?_
    have y₁ : l.1 ∈ O := List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
    have y₂ : l.2.1 ∈ O := List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
    have nx : l.2.2.1 ∈ P (0,k) := by
      have : l.2.2.1 ∈ (linkLegs (root k) (stem k)).tail := by
        rw [linkLegs_tail_map]; exact List.mem_map_of_mem hl
      exact List.mem_of_mem_tail this
    have m₁ : l.1 ∈ m.2.1.map Prod.fst := stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩))
    have m₂ : l.2.1 ∈ m.2.1.map Prod.fst := stem_in k hk _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩))
    have s₁ : Equiv.swap g ℓ l.1 = l.1 :=
      Equiv.swap_apply_of_ne_of_ne (gNot _ m₁) (fun e => GO 0 i _ (by omega) hi (e ▸ ℓP) y₁)
    have s₂ : Equiv.swap g ℓ l.2.1 = l.2.1 :=
      Equiv.swap_apply_of_ne_of_ne (gNot _ m₂) (fun e => GO 0 i _ (by omega) hi (e ▸ ℓP) y₂)
    have s₃ : Equiv.swap g ℓ l.2.2.1 = l.2.2.1 :=
      Equiv.swap_apply_of_ne_of_ne (gNot _ (slotNames 0 k _ (by omega) hk nx))
        (fun e => apart 0 k 0 i _ (by omega) hk (by omega) hi (by simp [ki]) nx (e ▸ ℓP))
    obtain ⟨y₁', y₂', n', fr⟩ := l
    simp only at s₁ s₂ s₃
    simp [renameLink, s₁, s₂, s₃]
  have stemsP : (M.blackDarts.flatMap fun k => linkNodes (T.strip (M.shore k)) (Equiv.swap g ℓ (root k))
      (passedStem stem i g ℓ B B' k)).Perm ((M.blackDarts.flatMap fun k => linkNodes (T.strip (M.shore k))
        (Equiv.swap g ℓ (root k)) ((stem k).map (renameLink (Equiv.swap g ℓ)))) ++
          [stripNode (T.strip (M.shore i)) g B B' ℓ]) := by
    have e₁ : ∀ k ∈ M.blackDarts, linkNodes (T.strip (M.shore k)) (Equiv.swap g ℓ (root k)) (passedStem stem i g ℓ B B' k) =
        linkNodes (T.strip (M.shore k)) (Equiv.swap g ℓ (root k)) ((stem k).map (renameLink (Equiv.swap g ℓ))) ++
          (if k = i then [stripNode (T.strip (M.shore i)) g B B' ℓ] else []) := by
      intro k hk
      by_cases ki : k = i
      · rw [ki]
        simp only [passedStem, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
        have rl : renameLink (Equiv.swap g ℓ) (B, B', g, true) = (B, B', ℓ, true) := by
          simp only [renameLink, Equiv.swap_apply_left]
          rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm gB) (fun e => BNew (e ▸ inℓ)),
            Equiv.swap_apply_of_ne_of_ne (Ne.symm gB') (fun e => B'New (e ▸ inℓ))]
        rw [rl, linkNodes_append_single]
        have le := linkEnd_renameAll (Equiv.swap g ℓ) (root i) (stem i)
        rw [hend, Equiv.swap_apply_right] at le
        have le' : linkEnd (Equiv.swap g ℓ (root i)) ((stem i).map (renameLink (Equiv.swap g ℓ))) = g := le
        rw [le']
      · simp only [passedStem, ki, ↓reduceIte, List.append_nil]
        rw [stemFix k hk ki]
    rw [List.flatMap_congr e₁]
    refine (flatMap_append_perm _ _ _).trans (List.Perm.append_left _ ?_)
    refine (flatMap_single_perm (fun x => if x = i then [stripNode (T.strip (M.shore i)) g B B' ℓ] else [])
      M.blackDarts M.blackDarts_nodup hi (fun k _ ki => by simp [ki])).trans (List.Perm.of_eq (by simp))
  -- the fringe leaves after the step
  set SH := (shiftPath a b (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T) with hSH
  have fringesP : (M.blackDarts.flatMap fun k => (passedFringe M hostIn fringe σ i k).flatMap (FringeLeaf.nodes T)).Perm
      (LV ++ SH) := by
    have e₂ : ∀ k ∈ M.blackDarts, (passedFringe M hostIn fringe σ i k).flatMap (FringeLeaf.nodes T) =
        (if k ≠ i then (fringe k).flatMap (FringeLeaf.nodes T) else []) ++
          (if k = M.pair (M.rotBefore i) then SH else []) := by
      intro k hk
      by_cases ki : k = i
      · rw [ki]; simp [passedFringe, Ne.symm ji]
      · by_cases kj : k = M.pair (M.rotBefore i)
        · rw [kj]; simp [passedFringe, ji, List.flatMap_append, hSH, ha, hfs']; rfl
        · simp [passedFringe, ki, kj]
    rw [List.flatMap_congr e₂]
    refine (flatMap_append_perm _ _ _).trans ?_
    rw [flatMap_ite_eq_filter (fun k => k ≠ i)]
    refine List.Perm.append (List.Perm.of_eq (by rw [hLV])) ?_
    exact (flatMap_single_perm (fun x => if x = M.pair (M.rotBefore i) then SH else []) M.blackDarts
      M.blackDarts_nodup jB (fun k _ kj => by simp [kj])).trans (List.Perm.of_eq (by simp))
  have cornersSplit' : (M.corners T.L (passedHostIn M hostIn i)).Perm (M.cornerOf T.L (passedHostIn M hostIn i) i ::
      (M.blackDarts.filter fun k => decide (k ≠ i)).map (M.cornerOf T.L (passedHostIn M hostIn i))) := by
    have sp := perm_split M.blackDarts [i] M.blackDarts_nodup (List.nodup_singleton _) (by simpa using hi)
    have e : (M.blackDarts.filter fun k => decide (k ∉ [i])) = M.blackDarts.filter fun k => decide (k ≠ i) := by
      congr 1; funext k; simp
    rw [e] at sp
    exact (sp.map (M.cornerOf T.L (passedHostIn M hostIn i))).trans (by simp [LiveMap.corners, LiveMap.cornerOf])
  -- the words after the step
  have wf₁' : m₁.WellFormed := wf₁
  have in₁ : ∀ v ∈ m₁.2.2, ∀ p ∈ v.2, p.1 ∈ m₁.2.1.map Prod.fst := fun v hv p hp => wf₁'.ports v hv p hp
  have notFresh : ∀ x ∈ m.2.1.map Prod.fst, x ∉ ((fs.flatMap leafOld).map σ ++ [g,B,B']) := fun x hx h =>
    freshNew x h hx
  have wordOld : ∀ x ∈ m.2.1.map Prod.fst, x ∈ m₁.2.1.map Prod.fst → macroWord m₁ x = macroWord m x := by
    intro x hx hx₁
    rcases words₁ x hx₁ with ⟨-, hw⟩ | ⟨e', he', rfl, -⟩ | ⟨rfl, -⟩ | ⟨hB, -⟩
    · exact hw
    · exact absurd (List.mem_append_left _ (List.mem_map_of_mem he')) (notFresh _ hx)
    · exact absurd (by simp) (notFresh _ hx)
    · rcases hB with rfl | rfl
      · exact absurd (by simp) (notFresh _ hx)
      · exact absurd (by simp) (notFresh _ hx)
  have wordM' : ∀ x, macroWord m' (ρ x) = macroWord m₁ x := fun x => macroWord_rename injρ m₁ x
  have wordFix : ∀ x, ρ x = x → macroWord m' x = macroWord m₁ x := fun x hx => by
    have := wordM' x; rwa [hx] at this
  have yIn₁ : ∀ v ∈ Y, v ∈ m₁.2.2 := fun v hv => n₁.symm.subset (List.mem_append_left _ hv)
  have shIn₁ : ∀ v ∈ (shiftPath a (hostName (M.name i)) (fs.map (renameLeaf σ))).flatMap (FringeLeaf.nodes T),
      v ∈ m₁.2.2 := by
    intro v hv
    refine n₁.symm.subset (List.mem_append_right _ (List.mem_append_left _ ?_))
    simp only [passExtra, hfs, ↓reduceIte]
    exact List.mem_append_right _ hv
  have σInj : ∀ x ∈ fs.flatMap leafOld, ∀ y ∈ fs.flatMap leafOld, σ x = σ y → x = y := by
    have nd := (List.nodup_append.mp ndFresh).1
    exact fun x hx y hy e => List.inj_on_of_nodup_map nd hx hy e
  have wordσ : ∀ e ∈ fs.flatMap leafOld, σ e ∈ m₁.2.1.map Prod.fst → macroWord m₁ (σ e) = macroWord m e := by
    intro e he hm
    have hσ : σ e ∈ (fs.flatMap leafOld).map σ := List.mem_map_of_mem he
    rcases words₁ _ hm with ⟨hm', -⟩ | ⟨e', he', ee, hw⟩ | ⟨hg, -⟩ | ⟨hB, -⟩
    · exact absurd hm' (freshNew _ (List.mem_append_left _ hσ))
    · have := σInj e he e' he' ee; subst this; exact hw
    · exact absurd hg (fun h => (List.nodup_append.mp ndFresh).2.2 _ hσ g (by simp) h)
    · rcases hB with h | h
      · exact absurd h (fun h' => (List.nodup_append.mp ndFresh).2.2 _ hσ B (by simp) h')
      · exact absurd h (fun h' => (List.nodup_append.mp ndFresh).2.2 _ hσ B' (by simp) h')
  have rootFix : ∀ k ∈ M.blackDarts, k ≠ i → Equiv.swap g ℓ (root k) = root k := fun k hk ki =>
    Equiv.swap_apply_of_ne_of_ne (gNot _ (stem_in k hk _ (List.mem_append_left _ (head_mem_linkLegs _ _))))
      (fun e => apart 0 k 0 i _ (by omega) hk (by omega) hi (by simp [ki]) (head_mem_linkLegs _ _) (e ▸ ℓP))
  have keptOld : ∀ x ∈ m.2.1.map Prod.fst, ρ x = x → (∃ v ∈ Y, ∃ p ∈ v.2, p.1 = x) → macroWord m' x = macroWord m x := by
    intro x hx hρx ⟨v, hv, p, hp, e⟩
    rw [wordFix x hρx, wordOld x hx (e ▸ in₁ v (yIn₁ v hv) p hp)]
  have hnodes : m'.2.2.Perm (M.corners T.L (passedHostIn M hostIn i) ++
      M.copies T.L (fun v => (legs v).map (Equiv.swap g ℓ)) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      T.stemPhysical M (fun k => Equiv.swap g ℓ (root k)) (passedStem stem i g ℓ B B')
        (passedFringe M hostIn fringe σ i) ++ (old ++ J)) := by
    have hm' : m'.2.2 = m₁.2.2.map (renameNode ρ) := rfl
    rw [hm']
    refine (n₁.map (renameNode ρ)).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, hY]
    rw [coRen, cpRen, stRen, lvFix, oldFix, peRen, psRen, crRen]
    have physP := (flatMap_append_perm _ _ M.blackDarts).trans (stemsP.append fringesP)
    have big := (((cornersSplit'.append (List.Perm.refl (M.copies T.L fun v => (legs v).map (Equiv.swap g ℓ)))).append
      (List.Perm.refl (([] : List (List ℕ)).map (copyNode T.L)))).append physP).append (List.Perm.refl (old ++ J))
    refine List.Perm.trans ?_ big.symm
    rw [List.perm_iff_count]; intro z
    simp only [List.count_append, List.count_cons, List.count_nil, List.map_nil, List.append_nil]
    omega
  -- the ribbons of the drawing after the step
  have wf' : m'.WellFormed := Macro.wellFormed_rename m₁ wf₁ ρ injρ
  have portM' : ∀ v, v ∈ M.corners T.L (passedHostIn M hostIn i) ++
      M.copies T.L (fun v => (legs v).map (Equiv.swap g ℓ)) ++ ([] : List (List ℕ)).map (copyNode T.L) ++
      T.stemPhysical M (fun k => Equiv.swap g ℓ (root k)) (passedStem stem i g ℓ B B')
        (passedFringe M hostIn fringe σ i) ++ (old ++ J) → ∀ p ∈ v.2, p.1 ∈ m'.2.1.map Prod.fst :=
    fun v hv p hp => wf'.ports v (hnodes.symm.subset hv) p hp
  have memM₁ : ∀ x, ρ x = x → x ∈ m'.2.1.map Prod.fst → x ∈ m₁.2.1.map Prod.fst := by
    intro x hx hm
    have e : m'.2.1.map Prod.fst = (m₁.2.1.map Prod.fst).map ρ := by
      show (m₁.2.1.map fun r => (ρ r.1, r.2)).map Prod.fst = _
      simp [Function.comp_def]
    rw [e] at hm
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp hm
    rw [← injρ (hyx.trans hx.symm)]; exact hy
  have shiftedPorts : ∀ f ∈ shiftPath a b (fs.map (renameLeaf σ)), ∀ x ∈ leafRibbons f,
      x ∈ m'.2.1.map Prod.fst := by
    intro f hf x hx
    have hv : ∀ v ∈ FringeLeaf.nodes T f, v ∈ T.stemPhysical M (fun k => Equiv.swap g ℓ (root k))
        (passedStem stem i g ℓ B B') (passedFringe M hostIn fringe σ i) := by
      intro v hv
      refine List.mem_flatMap.mpr ⟨M.pair (M.rotBefore i), jB, List.mem_append_right _ ?_⟩
      simp only [passedFringe, ji, ↓reduceIte]
      exact List.mem_flatMap.mpr ⟨f, List.mem_append_right _ hf, hv⟩
    have hx' := leafRibbons_ports T f x hx
    rw [portList] at hx'
    obtain ⟨v, hvn, hpv⟩ := List.mem_flatMap.mp hx'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpv
    exact portM' v (List.mem_append_left _ (List.mem_append_right _ (hv v hvn))) p hp
  have notInternalSlot : ∀ c k x, c < 3 → k ∈ M.blackDarts → (c,k) ≠ (1,i) → (c,k) ≠ (2,i) → x ∈ P (c,k) →
      x ∉ hostName (M.name i) :: pathInternal fs := by
    intro c k x hc hk n1 n2 hx hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact apart c k 1 i _ hc hk (by omega) hi n1 hx hP1
    · rcases pathInternal_slots fs _ hI with h' | h'
      · exact apart c k 1 i _ hc hk (by omega) hi n1 hx (List.mem_cons_of_mem _ h')
      · exact apart c k 2 i _ hc hk (by omega) hi n2 hx h'
  have notInternalO : ∀ x ∈ O, x ∉ hostName (M.name i) :: pathInternal fs := by
    intro x hx hI
    rcases List.mem_cons.mp hI with rfl | hI
    · exact GO 1 i _ (by omega) hi hP1 hx
    · rcases pathInternal_slots fs _ hI with h' | h'
      · exact GO 1 i _ (by omega) hi (List.mem_cons_of_mem _ h') hx
      · exact GO 2 i _ (by omega) hi h' hx
  have keptLeaf : ∀ k ∈ M.blackDarts, k ≠ i → ∀ f ∈ fringe k, ∀ x ∈ leafRibbons f,
      macroWord m' x = macroWord m x := by
    intro k hk ki f hf x hx
    have xm := leafIn k hk f hf x hx
    have cls : (x ∈ P (1,k) ∨ x ∈ P (2,k)) ∨ x ∈ O := by
      rcases mem_leafRibbons hx with h' | h' | h'
      · exact Or.inl (Or.inl (h' ▸ List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))
      · exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨f, hf, h'⟩))
      · exact Or.inr (List.mem_flatMap.mpr ⟨k, hk, List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, h'⟩)⟩)
    have ⟨ρx, nI⟩ : ρ x = x ∧ x ∉ hostName (M.name i) :: pathInternal fs := by
      rcases cls with (h' | h') | h'
      · exact ⟨avoidSlot 1 k x (by omega) hk (by simp) (by simp [ki]) h',
          notInternalSlot 1 k x (by omega) hk (by simp [ki]) (by simp) h'⟩
      · exact ⟨avoidSlot 2 k x (by omega) hk (by simp) (by simp) h',
          notInternalSlot 2 k x (by omega) hk (by simp) (by simp [ki]) h'⟩
      · exact ⟨avoidO x h' xm, notInternalO x h'⟩
    rw [wordFix x ρx, (kept₁ x xm nI).2]
  have shiftWord : ∀ f ∈ shiftPath a b (fs.map (renameLeaf σ)), ∃ g₀ ∈ fs,
      f.shore = g₀.shore ∧ f.decoder = g₀.decoder ∧ f.input = σ g₀.input ∧ f.leg = g₀.leg ∧
      f.links = g₀.links.map (fun l => (σ l.1, σ l.2.1, l.2.2.1, l.2.2.2)) ∧ (f.hostOut = b ∨ f.hostOut = g₀.hostOut) := by
    intro f hf
    obtain ⟨f₀, hf₀, x, y, rfl, hy⟩ := mem_shiftPath b _ a f hf
    obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hf₀
    exact ⟨g₀, hg₀, rfl, rfl, rfl, rfl, rfl, hy⟩
  -- the `Y` ribbons of the stems and the old ribbons of the leaves after the step
  have ysP : ∀ k ∈ M.blackDarts, ((passedStem stem i g ℓ B B' k).flatMap fun l => [l.1, l.2.1]) =
      if k = i then chainYs (stem i) ++ [B, B'] else chainYs (stem k) := by
    intro k hk
    by_cases ki : k = i
    · rw [ki]
      simp only [passedStem, ↓reduceIte, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_map, renameLink]
      have hB1 : Equiv.swap g ℓ B = B := Equiv.swap_apply_of_ne_of_ne (Ne.symm gB) (fun e => BNew (e ▸ inℓ))
      have hB2 : Equiv.swap g ℓ B' = B' := Equiv.swap_apply_of_ne_of_ne (Ne.symm gB') (fun e => B'New (e ▸ inℓ))
      rw [hB1, hB2]
      congr 1
      refine List.flatMap_congr fun l hl => ?_
      have y₁ : l.1 ∈ O := List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
      have y₂ : l.2.1 ∈ O := List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)⟩
      have m₁' := stem_in i hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, (by simp : l.1 ∈ [l.1, l.2.1])⟩))
      have m₂' := stem_in i hi _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l, hl, (by simp : l.2.1 ∈ [l.1, l.2.1])⟩))
      rw [Equiv.swap_apply_of_ne_of_ne (gNot _ m₁') (fun e => GO 0 i _ (by omega) hi (e ▸ ℓP) y₁),
        Equiv.swap_apply_of_ne_of_ne (gNot _ m₂') (fun e => GO 0 i _ (by omega) hi (e ▸ ℓP) y₂)]
    · simp [passedStem, ki, chainYs]
  have lfP : ∀ j ∈ M.blackDarts, ∀ f ∈ passedFringe M hostIn fringe σ i j,
      (j ≠ i ∧ f ∈ fringe j) ∨ ∃ g₀ ∈ fs, leafOld f = (leafOld g₀).map σ := by
    intro j hj f hf
    by_cases ji' : j = i
    · rw [ji'] at hf; simp [passedFringe] at hf
    by_cases jj : j = M.pair (M.rotBefore i)
    · rw [jj] at hf; simp only [passedFringe, ji, ↓reduceIte, List.mem_append] at hf
      rcases hf with h' | h'
      · exact Or.inl ⟨ji', by rw [jj]; exact h'⟩
      · obtain ⟨g₀, hg₀, -, -, e3, -, e5, -⟩ := shiftWord f h'
        refine Or.inr ⟨g₀, hg₀, ?_⟩
        simp only [leafOld, e3, e5, List.map_cons, List.flatMap_map, List.map_flatMap]
        congr 1
    · exact Or.inl ⟨ji', by simpa [passedFringe, ji', jj] using hf⟩
  have σFresh : ∀ x ∈ (fs.flatMap leafOld).map σ, x ∉ m.2.1.map Prod.fst := fun x hx =>
    freshNew x (List.mem_append_left _ hx)
  have σB : ∀ x ∈ (fs.flatMap leafOld).map σ, x ≠ B ∧ x ≠ B' := fun x hx =>
    ⟨fun e => (List.nodup_append.mp ndFresh).2.2 x hx B (by simp) e,
     fun e => (List.nodup_append.mp ndFresh).2.2 x hx B' (by simp) e⟩
  have leafOldM : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ x ∈ leafOld f, x ∈ m.2.1.map Prod.fst := fun j hj f hf x hx =>
    leafIn j hj f hf x (leafOld_mem_ribbons f x hx)
  -- the ribbons after the step: kept with their words, or the renamed olds, the new corner leg and the bundles
  have wl : macroWord m ℓ = [(T.L.strand (M.shore i),false)] := by
    rw [← hend]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
  have wb₀ : macroWord m b = [(T.L.host,false)] :=
    hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord _ fiB
  have namesCls : WordsVia m m' (fun e w => (∃ e' ∈ (fringe i).flatMap leafOld, e = σ e' ∧ w = macroWord m e') ∨
      (e = g ∧ w = macroWord m ℓ) ∨ ((e = B ∨ e = B') ∧ w = crossWord (macroWord m) (pathCrossings (fringe i)))) := by
    intro e he
    have e₀' : m'.2.1.map Prod.fst = (m₁.2.1.map Prod.fst).map ρ := by
      show (m₁.2.1.map fun r => (ρ r.1, r.2)).map Prod.fst = _
      simp [Function.comp_def]
    rw [e₀'] at he
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
    rcases words₁ e₁ he₁ with ⟨hm, hw⟩ | ⟨e', he', rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨hB, hw⟩
    · by_cases h1 : e₁ = ℓ
      · subst h1; right; right; left; exact ⟨ρℓ, by rw [wordM', hw]⟩
      by_cases h2 : e₁ = hostName (M.name i)
      · subst h2; left
        exact ⟨by rw [ρh]; exact bIn, by rw [wordM', hw, W.hostWord i hi, ρh, wb₀]⟩
      by_cases h3 : e₁ = b
      · subst h3; left
        exact ⟨by rw [ρb]; exact hIn, by rw [wordM', hw, wb₀, ρb, W.hostWord i hi]⟩
      · have h0 : e₁ ≠ g := gNot e₁ hm
        have hρ := ρoff e₁ h0 h1 h2 h3
        left
        exact ⟨by rw [hρ]; exact hm, by rw [wordM', hρ, hw]⟩
    · right; left
      exact ⟨e', he', σNe _ (List.mem_map_of_mem he'), by rw [wordM', hw]⟩
    · left; exact ⟨by rw [ρg]; exact inℓ, by rw [wordM', hw, ρg]⟩
    · rcases hB with rfl | rfl
      · right; right; right; exact ⟨Or.inl ρB, by rw [wordM', hw]⟩
      · right; right; right; exact ⟨Or.inr ρB', by rw [wordM', hw]⟩
  have namesSub : ∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨
      e ∈ ((fringe i).flatMap leafOld).map σ ++ [g,B,B'] := by
    intro e he
    have e₀' : m'.2.1.map Prod.fst = (m₁.2.1.map Prod.fst).map ρ := by
      show (m₁.2.1.map fun r => (ρ r.1, r.2)).map Prod.fst = _
      simp [Function.comp_def]
    rw [e₀'] at he
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
    rcases names₁ e₁ he₁ with hm | hf
    · by_cases h1 : e₁ = ℓ
      · subst h1; right; rw [ρℓ]; simp
      by_cases h2 : e₁ = hostName (M.name i)
      · subst h2; left; rw [ρh]; exact bIn
      by_cases h3 : e₁ = b
      · subst h3; left; rw [ρb]; exact hIn
      · left; rw [ρoff e₁ (gNot e₁ hm) h1 h2 h3]; exact hm
    · by_cases h1 : e₁ = g
      · subst h1; left; rw [ρg]; exact inℓ
      · have hn1 : e₁ ∉ m.2.1.map Prod.fst := freshNew e₁ hf
        right
        rw [ρoff e₁ h1 (fun e => hn1 (e ▸ inℓ)) (fun e => hn1 (e ▸ hIn)) (fun e => hn1 (e ▸ bIn))]
        exact hf
  have progs : m'.1.length ≥ m.1.length ∧ ∀ x < m.1.length, m'.1.word x = m.1.word x := ⟨pl₁, pw₁⟩
  have planar' : m.toMap.IsPlanar → m'.toMap.IsPlanar := by
    intro planar
    have p₁ : m₁.toMap.IsPlanar := T.passOpt_isPlanar m W.wf (M.shore i) σ fs ℓ a b (hostName (M.name i)) g B B' e₀ Y
      hn path ndPath (fun f hf => (W.leaves i hi f hf).2.1) ℓOld aOld freshNew ndFresh planar
    exact Macro.rename_isPlanar m₁ wf₁ ρ injρ p₁
  have progEq : m'.1 = m.1 ++ crossNodes m.address m.1.length (pathCrossings (fringe i)) := by
    show (T.passOpt m (M.shore i) σ fs ℓ a b (hostName (M.name i)) g B B' e₀).1 = _
    unfold passOpt
    simp only [hfs, ↓reduceIte]
    rfl
  have opp' : OldOpposite T.oldLetters m → OldOpposite T.oldLetters m' := fun opp => by
    have o₂ := ((opp₁ opp).rename_swap g ℓ).rename_swap (hostName (M.name i)) b
    rw [Macro.rename_rename] at o₂
    exact o₂
  -- the replay of the step: the renamed ribbons carry letters that are not old
  have oldOld : ∀ e ∈ fs.flatMap leafOld, ∀ x ∈ macroWord m e, x.1 ∈ T.oldLetters := W.leafOld_old hi
  have notOld : ∀ w : Word, (w = [(T.L.strand (M.shore i),false)] ∨ w = [(T.L.host,false)]) →
      ¬ ∀ x ∈ w, x.1 ∈ T.oldLetters := by
    intro w hw hall
    rcases hw with rfl | rfl
    · exact T.strand_notOld _ (hall _ (List.mem_singleton_self _))
    · exact T.physicalLetters.2.2 (hall _ (List.mem_singleton_self _))
  have fixOld : ∀ e ∈ m₁.2.1.map Prod.fst, (∀ x ∈ macroWord m₁ e, x.1 ∈ T.oldLetters) → ρ e = e := by
    intro e he hold
    by_cases e1 : e = g
    · rw [e1] at he hold
      exfalso
      rcases words₁ g he with ⟨hm, -⟩ | ⟨e', he', eq, -⟩ | ⟨-, hw⟩ | ⟨hB, -⟩
      · exact gNot g hm rfl
      · exact (List.nodup_append.mp ndFresh).2.2 _ (List.mem_map_of_mem he') g (by simp) eq.symm
      · rw [hw, wl] at hold; exact notOld _ (Or.inl rfl) hold
      · rcases hB with e | e
        · exact gB e
        · exact gB' e
    by_cases e2 : e = ℓ
    · rw [e2] at he hold; exfalso
      rw [wordOld ℓ inℓ he, wl] at hold; exact notOld _ (Or.inl rfl) hold
    by_cases e3 : e = hostName (M.name i)
    · rw [e3] at he hold; exfalso
      rw [wordOld _ hIn he, W.hostWord i hi] at hold; exact notOld _ (Or.inr rfl) hold
    by_cases e4 : e = b
    · rw [e4] at he hold; exfalso
      rw [wordOld _ bIn he, wb₀] at hold; exact notOld _ (Or.inr rfl) hold
    exact ρoff e e1 e2 e3 e4
  have replay' : ∀ tmp : ℕ → ℕ, Function.Injective tmp → ∀ L : ℕ → LabelledWord, ReplaysOn T.oldLetters m L →
      (∀ j, L (tmp j) = []) → L B = [] → L B' = [] → (∀ e ∈ (fringe i).flatMap leafOld, L (σ e) = []) →
      (∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ (fringe i).flatMap leafOld, tmp j ≠ σ e) →
      ReplaysOn T.oldLetters m'
        (replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B')) ∧
      ∀ x, x ≠ B → x ≠ B' → x ∉ ((fringe i).flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
        replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B') x = L x := by
    intro tmp inj L rep freshT freshB freshB' freshσ tmpOut
    have ℓWord : ∃ x ∈ macroWord m ℓ, x.1 ∉ T.oldLetters :=
      ⟨_, by rw [wl]; exact List.mem_singleton_self _, T.strand_notOld _⟩
    obtain ⟨rep₁, off⟩ := T.replaysOn_passOpt m (NamesOK.of_wellFormed W.wf) (M.shore i) σ fs ℓ a b
      (hostName (M.name i)) g B B' e₀ freshNew ndWords inI inOld inℓ ℓWord oldOld tmp inj L rep freshT freshB freshB'
      freshσ tmpOut
    have e₂ : (if fs = [] then ([] : List WiringEvent) else
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B') =
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B' := by simp [hfs]
    rw [e₂] at rep₁ off
    exact ⟨rep₁.rename ρ injρ fixOld, off⟩
  have typed' : ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R m m' := fun R P =>
    (T.typedStep_passOpt R P m W.wf (M.shore i) σ fs ℓ a b (hostName (M.name i)) g B B' e₀ Y hn path ndPath
      (fun f hf => (W.leaves i hi f hf).1) ℓOld aOld freshNew ndWords empty helen).trans T
      (typedStep_rename T R m₁ ρ injρ)
  refine ⟨?_, namesCls, namesSub, progs, planar', progEq, opp', replay', typed'⟩
  refine {
    wf := Macro.wellFormed_rename m₁ wf₁ ρ injρ
    coloured := col
    shored := sh
    nodes := hnodes
    phys := List.Perm.refl _
    ends := fun k hk => ?_
    copyLegs := fun u hu => ?_
    copy_rot := copyRot_map W.copy_rot (Equiv.swap g ℓ)
    paths := fun k hk => ?_
    chains := fun k hk => ?_
    leaves := fun k hk f hf => ?_
    hostWord := fun k hk => ?_
    hostOutWord := fun k hk f hf => ?_
    stemOld := fun k hk j hj f hf z hz => ?_
    stemYs := fun k hk => ?_
    stemsApart := fun k hk j hj vne z hz => ?_
    leafOlds := ?_ }
  · -- the corner legs
    by_cases ki : k = i
    · rw [ki]
      simp only [passedStem, ↓reduceIte]
      have := linkEnd_renameAll (Equiv.swap g ℓ) (root i) (stem i ++ [(B, B', g, true)])
      rw [linkEnd_append_single B B' g true (root i) (stem i), Equiv.swap_apply_left] at this
      exact this
    · simp only [passedStem, ki, ↓reduceIte]
      rw [rootFix k hk ki]; exact W.ends k hk
  · -- the COPY legs
    have := (W.copyLegs u hu).map (Equiv.swap g ℓ)
    simpa [List.map_map, Function.comp_def] using this
  · -- the host paths
    have faceInj : ∀ x y, x < M.count → y < M.count → M.face x = M.face y → x = y := by
      intro x y hx hy e
      have e' : M.pair x = M.pair y := col.rotInj _ (col.pairLt x hx) _ (col.pairLt y hy) e
      rw [← col.pairPair x hx, e', col.pairPair y hy]
    obtain ⟨klt, -⟩ := (M.mem_blackDarts k).mp hk
    obtain ⟨jlt, -⟩ := (M.mem_blackDarts _).mp jB
    by_cases ki : k = i
    · rw [ki]
      simp only [passedFringe, ↓reduceIte, passedHostIn, fine, HostPath]
    · by_cases kj : k = M.pair (M.rotBefore i)
      · rw [kj]
        simp only [passedFringe, ji, ↓reduceIte, fj, passedHostIn]
        have pj := W.paths _ jB
        rw [fj] at pj
        exact hostPath_append _ _ _ _ _ pj (hostPath_shift b (fs.map (renameLeaf σ)) _ _ a (by simpa using hfs)
          (hostPath_rename σ fs _ _ path))
      · have fk : M.face k ≠ i := fun e => kj (faceInj _ _ klt jlt (by rw [e, fj]))
        have fk' : M.face k ≠ M.face i := fun e => ki (faceInj _ _ klt ilt e)
        simp only [passedFringe, ki, kj, ↓reduceIte, passedHostIn, fk, fk']
        exact W.paths k hk
  · -- the stems carry their words
    by_cases ki : k = i
    · rw [ki]
      simp only [passedStem, ↓reduceIte]
      have pl : passLinks fs (stem i) g B B' = stem i ++ [(B, B', g, true)] := by simp [passLinks, hfs]
      rw [pl] at cw₁
      refine chainWords_rename (Equiv.swap g ℓ) (fun e he => ?_) cw₁
      have notHB : e ≠ hostName (M.name i) ∧ e ≠ b := by
        rw [linkLegs_append_single, chainYs_append'] at he
        simp only [chainYs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append,
          List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with (he | rfl) | (he | rfl | rfl)
        · exact p0HB i hi e he
        · exact ⟨gh, gb⟩
        · exact oHB e (List.mem_flatMap.mpr ⟨i, hi, List.mem_append_left _ he⟩)
        · exact ⟨fun e => BNew (e ▸ hIn), fun e => BNew (e ▸ bIn)⟩
        · exact ⟨fun e => B'New (e ▸ hIn), fun e => B'New (e ▸ bIn)⟩
      rw [← ρswap e notHB.1 notHB.2, wordM']
    · simp only [passedStem, ki, ↓reduceIte]
      rw [rootFix k hk ki]
      refine chainWords_congr _ _ _ _ _ _ _ (fun e he => ?_) (W.chains k hk)
      have em := stem_in k hk e he
      have nI : e ∉ hostName (M.name i) :: pathInternal fs := by
        intro hI
        rcases List.mem_append.mp he with h' | h'
        · rcases List.mem_cons.mp hI with rfl | hI
          · exact apart 0 k 1 i _ (by omega) hk (by omega) hi (by simp) h' hP1
          · rcases pathInternal_slots fs _ hI with h'' | h''
            · exact apart 0 k 1 i _ (by omega) hk (by omega) hi (by simp) h' (List.mem_cons_of_mem _ h'')
            · exact apart 0 k 2 i _ (by omega) hk (by omega) hi (by simp) h' h''
        · have eO : e ∈ O := List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ h'⟩
          rcases List.mem_cons.mp hI with rfl | hI
          · exact GO 1 i _ (by omega) hi hP1 eO
          · rcases pathInternal_slots fs _ hI with h'' | h''
            · exact GO 1 i _ (by omega) hi (List.mem_cons_of_mem _ h'') eO
            · exact GO 2 i _ (by omega) hi h'' eO
      have ρe : ρ e = e := by
        rcases List.mem_append.mp he with h' | h'
        · rw [avoidP0 k hk e h']
          exact Equiv.swap_apply_of_ne_of_ne (gNot e em)
            (fun e' => apart 0 k 0 i _ (by omega) hk (by omega) hi (by simp [ki]) h' (e' ▸ ℓP))
        · exact avoidO e (List.mem_flatMap.mpr ⟨k, hk, List.mem_append_left _ h'⟩) em
      rw [wordFix e ρe, (kept₁ e em nI).2]
  · -- the fringe leaves
    by_cases ki : k = i
    · rw [ki] at hf; simp [passedFringe] at hf
    have hf' : f ∈ fringe k ∨ f ∈ shiftPath a b (fs.map (renameLeaf σ)) := by
      by_cases kj : k = M.pair (M.rotBefore i)
      · rw [kj] at hf; simp only [passedFringe, ji, ↓reduceIte, List.mem_append] at hf
        rcases hf with h' | h'
        · left; rw [kj]; exact h'
        · right; exact h'
      · left; simpa [passedFringe, ki, kj] using hf
    rcases hf' with hf' | hf'
    · obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves k hk f hf'
      have kl := keptLeaf k hk ki f hf'
      have inL : ∀ e ∈ linkLegs f.leg f.links ++ chainYs f.links, e ∈ leafRibbons f := by
        intro e he
        simp only [leafRibbons,List.mem_cons,List.mem_append]
        rcases List.mem_append.mp he with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      have inputIn : f.input ∈ leafRibbons f := List.mem_cons_of_mem _ List.mem_cons_self
      refine ⟨d₁, d₂, chainWords_congr _ _ _ _ _ _ _ (fun e he => kl e (inL e he)) d₃, ?_, ?_⟩
      · rw [kl _ inputIn]; exact d₄
      · rw [kl _ inputIn]; exact d₅
    · obtain ⟨g₀, hg₀, e1, e2, e3, e4, e5, -⟩ := shiftWord f hf'
      obtain ⟨d₁,d₂,d₃,d₄,d₅⟩ := W.leaves i hi g₀ hg₀
      have inSh := shiftedPorts f hf'
      have oldF : leafOld f = (leafOld g₀).map σ := by
        simp only [leafOld, e3, e5, List.map_cons, List.flatMap_map, List.map_flatMap]
        congr 1
      have wSig : ∀ e ∈ leafOld g₀, macroWord m' (σ e) = macroWord m e := by
        intro e he
        have heo : e ∈ fs.flatMap leafOld := List.mem_flatMap.mpr ⟨g₀, hg₀, he⟩
        have hσ := σNe _ (List.mem_map_of_mem heo)
        have hmem : σ e ∈ m'.2.1.map Prod.fst :=
          inSh (σ e) (leafOld_mem_ribbons f _ (by rw [oldF]; exact List.mem_map_of_mem he))
        rw [wordFix _ hσ, wordσ e heo (memM₁ _ hσ hmem)]
      have wLeg : ∀ e ∈ linkLegs g₀.leg g₀.links, macroWord m' e = macroWord m e := by
        intro e he
        have hP : e ∈ P (2,i) := legP2 g₀ hg₀ e he
        have hρe := avoidSlot 2 i e (by omega) hi (by simp) (by simp) hP
        have hm' : e ∈ m'.2.1.map Prod.fst := by
          refine inSh e ?_
          simp only [leafRibbons, List.mem_cons, List.mem_append]
          refine Or.inr (Or.inr (Or.inl ?_))
          rw [e4, e5, linkLegs_renameYs]; exact he
        rw [wordFix _ hρe, wordOld e (slotNames 2 i e (by omega) hi hP) (memM₁ _ hρe hm')]
      refine ⟨by rw [e1, e2]; exact d₁, ?_, ?_, ?_, ?_⟩
      · rw [e5]; intro l hl; obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl; exact d₂ l₀ hl₀
      · rw [e1, e4, e5]
        refine ⟨fun e he => ?_, fun l hl => ?_⟩
        · rw [linkLegs_renameYs] at he; rw [wLeg e he]; exact d₃.1 e he
        · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
          have y₁ : l₀.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
          have y₂ : l₀.2.1 ∈ leafOld g₀ := List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨l₀, hl₀, by simp⟩)
          simp only
          rw [wSig _ y₁, wSig _ y₂]; exact d₃.2 l₀ hl₀
      · rw [e3, wSig _ List.mem_cons_self]; exact d₄
      · rw [e3, wSig _ List.mem_cons_self]; exact d₅
  · -- the host ribbons written by the corners
    by_cases ki : k = i
    · rw [ki]
      have := wordM' b
      rw [ρb] at this
      have bC : b ∈ m₁.2.1.map Prod.fst := by
        have hc : M.cornerOf T.L hostIn (M.face i) ∈ Y := by
          simp only [hY, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inl (List.mem_map.mpr ⟨M.face i, List.mem_filter.mpr
            ⟨fiB, by simpa using fine⟩, rfl⟩))))
        exact in₁ _ (yIn₁ _ hc) (b, false) (by
          simp only [LiveMap.cornerOf, cornerNode, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, and_true]
          exact Or.inr (Or.inl rfl))
      rw [this, wordOld b bIn bC]
      exact hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord _ fiB
    · have hP : hostName (M.name k) ∈ P (1,k) := List.mem_cons_self
      rw [wordFix _ (avoidSlot 1 k _ (by omega) hk (by simp) (by simp [ki]) hP),
        (kept₁ _ (namesB k hk).2 (notInternalSlot 1 k _ (by omega) hk (by simp [ki]) (by simp) hP)).2]
      exact W.hostWord k hk
  · -- the host ribbons written by the fringe leaves
    have wb : macroWord m' b = [(T.L.host,false)] := by
      have := wordM' (hostName (M.name i))
      rw [ρh] at this
      rw [this]
      simpa [passIn, hfs] using wh₁
    by_cases ki : k = i
    · rw [ki] at hf; simp [passedFringe] at hf
    have hf' : f ∈ fringe k ∨ f ∈ shiftPath a b (fs.map (renameLeaf σ)) := by
      by_cases kj : k = M.pair (M.rotBefore i)
      · rw [kj] at hf; simp only [passedFringe, ji, ↓reduceIte, List.mem_append] at hf
        rcases hf with h' | h'
        · left; rw [kj]; exact h'
        · right; exact h'
      · left; simpa [passedFringe, ki, kj] using hf
    rcases hf' with hf' | hf'
    · rw [keptLeaf k hk ki f hf' _ List.mem_cons_self]; exact W.hostOutWord k hk f hf'
    · obtain ⟨g₀, hg₀, -, -, -, -, -, hy⟩ := shiftWord f hf'
      rcases hy with hy | hy
      · rw [hy]; exact wb
      · by_cases yb : g₀.hostOut = b
        · rw [hy, yb]; exact wb
        · have hP : g₀.hostOut ∈ P (1,i) := List.mem_cons_of_mem _ (List.mem_map_of_mem hg₀)
          have nd1 : (P (1,i)).Nodup := (List.nodup_flatMap.mp ndG).1 _ (slotIn 1 i (by omega) hi)
          have ρy : ρ g₀.hostOut = g₀.hostOut :=
            ρoff _ (gNot _ (slotNames 1 i _ (by omega) hi hP))
              (fun e => apart 1 i 0 i _ (by omega) hi (by omega) hi (by simp) hP (e ▸ ℓP))
              (fun e => (List.nodup_cons.mp nd1).1 (e ▸ List.mem_map_of_mem hg₀)) yb
          have ym : g₀.hostOut ∈ m'.2.1.map Prod.fst := by rw [← hy]; exact shiftedPorts f hf' _ List.mem_cons_self
          rw [hy, wordFix _ ρy, wordOld _ (slotNames 1 i _ (by omega) hi hP) (memM₁ _ ρy ym)]
          exact W.hostOutWord i hi g₀ hg₀
  · -- the `Y` ribbons of the stems are not old ribbons of the leaves
    rw [ysP k hk] at hz
    change z ∉ leafOld f
    rcases lfP j hj f hf with ⟨-, hf'⟩ | ⟨g₀, hg₀, hlo⟩
    · by_cases ki : k = i
      · simp only [ki, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | rfl | rfl
        · rw [← ki] at hz; exact W.stemOld k hk j hj f hf' z hz
        · exact fun h' => BNew (leafOldM j hj f hf' _ h')
        · exact fun h' => B'New (leafOldM j hj f hf' _ h')
      · simp only [ki, ↓reduceIte] at hz
        exact W.stemOld k hk j hj f hf' z hz
    · rw [hlo]
      intro h'
      have hσ : z ∈ (fs.flatMap leafOld).map σ := by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h'
        exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨g₀, hg₀, he⟩)
      by_cases ki : k = i
      · simp only [ki, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | rfl | rfl
        · exact σFresh z hσ (stem_in i hi z (List.mem_append_right _ hz))
        · exact (σB _ hσ).1 rfl
        · exact (σB _ hσ).2 rfl
      · simp only [ki, ↓reduceIte] at hz
        exact σFresh z hσ (stem_in k hk z (List.mem_append_right _ hz))
  · -- the `Y` ribbons of one stem are distinct
    rw [ysP k hk]
    by_cases ki : k = i
    · simp only [ki, ↓reduceIte]
      refine List.nodup_append.mpr ⟨W.stemYs i hi, by simp [BB'], fun x hx y hy e => ?_⟩
      subst e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact BNew (stem_in i hi _ (List.mem_append_right _ hx))
      · exact B'New (stem_in i hi _ (List.mem_append_right _ hx))
    · simp only [ki, ↓reduceIte]; exact W.stemYs k hk
  · -- stems at different vertices share no `Y` ribbon
    rw [ysP k hk] at hz
    rw [ysP j hj]
    by_cases ki : k = i
    · have ji' : j ≠ i := fun e => vne (by rw [ki, e])
      simp only [ki, ji', ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with hz | rfl | rfl
      · rw [← ki] at hz; exact W.stemsApart k hk j hj vne z hz
      · exact fun h' => BNew (stem_in j hj _ (List.mem_append_right _ h'))
      · exact fun h' => B'New (stem_in j hj _ (List.mem_append_right _ h'))
    · simp only [ki, ↓reduceIte] at hz
      by_cases ji' : j = i
      · simp only [ji', ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
        have zm := stem_in k hk z (List.mem_append_right _ hz)
        refine ⟨fun h' => W.stemsApart k hk j hj vne z hz (by rw [ji']; exact h'),
          fun e => BNew (e ▸ zm), fun e => B'New (e ▸ zm)⟩
      · simp only [ji', ↓reduceIte]
        exact W.stemsApart k hk j hj vne z hz
  · -- the old ribbons of all leaves are distinct
    have e₃ : ∀ k ∈ M.blackDarts, (passedFringe M hostIn fringe σ i k).flatMap leafOld =
        (if k ≠ i then (fringe k).flatMap leafOld else []) ++
          (if k = M.pair (M.rotBefore i) then (fs.flatMap leafOld).map σ else []) := by
      intro k hk
      by_cases ki : k = i
      · rw [ki]; simp [passedFringe, Ne.symm ji]
      · by_cases kj : k = M.pair (M.rotBefore i)
        · rw [kj]
          simp only [passedFringe, ji, ↓reduceIte, List.flatMap_append, ne_eq, not_false_eq_true]
          rw [leafOld_shift, leafOld_rename]
        · simp [passedFringe, ki, kj]
    have goalEq : (M.blackDarts.flatMap fun k => (passedFringe M hostIn fringe σ i k).flatMap fun f =>
        f.input :: f.links.flatMap fun l => [l.1, l.2.1]) =
        M.blackDarts.flatMap fun k => (passedFringe M hostIn fringe σ i k).flatMap leafOld := rfl
    rw [goalEq, List.flatMap_congr e₃]
    have p₁ := flatMap_append_perm (fun k => if k ≠ i then (fringe k).flatMap leafOld else [])
      (fun k => if k = M.pair (M.rotBefore i) then (fs.flatMap leafOld).map σ else []) M.blackDarts
    rw [flatMap_ite_eq_filter (fun k => k ≠ i)] at p₁
    have p₂ : (M.blackDarts.flatMap fun x => if x = M.pair (M.rotBefore i) then (fs.flatMap leafOld).map σ else
        []).Perm ((fs.flatMap leafOld).map σ) := by
      have := flatMap_single_perm (fun x => if x = M.pair (M.rotBefore i) then (fs.flatMap leafOld).map σ else [])
        M.blackDarts M.blackDarts_nodup jB (fun k _ kj => by simp [kj])
      simpa using this
    refine (p₁.trans (List.Perm.append_left _ p₂)).nodup_iff.mpr ?_
    obtain ⟨h₁, h₂⟩ := List.nodup_flatMap.mp W.leafOlds
    refine List.nodup_append.mpr ⟨List.nodup_flatMap.mpr ⟨fun x hx => h₁ x (List.mem_filter.mp hx).1,
      h₂.sublist List.filter_sublist⟩, (List.nodup_append.mp ndFresh).1, fun x hx y hy e => ?_⟩
    subst e
    obtain ⟨k, hk, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, hx''⟩ := List.mem_flatMap.mp hx'
    exact σFresh x hy (leafOldM k (List.mem_filter.mp hk).1 f hf x hx'')

end ReplayTable

end SymPlGH.Record.Direct
