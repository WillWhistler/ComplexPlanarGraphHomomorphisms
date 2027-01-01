module

public import SymPlGH.Even.Direct.Leaf.LeafStepReplay
public import SymPlGH.Even.Direct.StemPassWritten

/-!
# The leaf-labelled words of the pass of the corner of a black dart

Lemmas 14.7, 14.8, 14.34 and 14.37 and Theorem 14.10. The pass of the corner of a black dart over
its interval, followed by the exchange of names
`passSwap`, gives every ribbon of the new drawing a leaf-labelled word: a ribbon kept with its name keeps it, a renamed
old ribbon of a passed leaf reads that of its original, the old corner leg (renamed `g`) its own, the two bundles the
concatenated leaf-labelled word of the crossings of the path. The exchange also exchanges the two host ribbons `h` and
`b` around the passed interval; they carry the host letter at two distinct letter nodes, so the new `b` carries the
leaf-labelled word of the old `h` and the new `h` that of the old `b`. The labelled replay of the events of the pass
reproduces the leaf-labelled ribbons of old letters (`leafPassCorner_written`, with the other conjuncts of
`passCorner_written`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The pass of the corner of a black dart over its interval, with the leaf-labelled words**
(Lemmas 14.7, 14.8, 14.34 and 14.37 and Theorem 14.10): value, the written drawing after the step, the leaf-labelled
words of its ribbons (the exchanged host ribbons `b` and `h` carry each other's), and the labelled
replay of its events. -/
theorem leafPassCorner_written (M : LiveMap) (m : Macro) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ)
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
      LeafWordsVia m m' (fun e w => (∃ e' ∈ (fringe i).flatMap leafOld, e = σ e' ∧ w = m.leafWord e') ∨
        (e = g ∧ w = m.leafWord ℓ) ∨
        ((e = B ∨ e = B') ∧ w = (pathCrossings (fringe i)).flatMap (crossLabelled m.leafWord)) ∨
        (e = b ∧ w = m.leafWord h) ∨ (e = h ∧ w = m.leafWord b)) ∧
      (∀ e ∈ m'.2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ ((fringe i).flatMap leafOld).map σ ++ [g,B,B']) ∧
      (m'.1.length ≥ m.1.length ∧ ∀ x < m.1.length, m'.1.word x = m.1.word x) ∧
      (m.toMap.IsPlanar → m'.toMap.IsPlanar) ∧
      m'.1 = m.1 ++ crossNodes m.address m.1.length (pathCrossings (fringe i)) ∧
      (OldOpposite T.oldLetters m → OldOpposite T.oldLetters m') ∧
      (∀ tmp : ℕ → ℕ, Function.Injective tmp → ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m L →
        (∀ j, L (tmp j) = []) → L B = [] → L B' = [] → (∀ e ∈ (fringe i).flatMap leafOld, L (σ e) = []) →
        (∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ (fringe i).flatMap leafOld, tmp j ≠ σ e) →
        LeafReplaysOn T.oldLetters m'
          (replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B')) ∧
        ∀ x, x ≠ B → x ≠ B' → x ∉ ((fringe i).flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
          replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ (fringe i) B B') x = L x) ∧
      ∀ R : RouteTyping, T.PhysicalOne R → TypedStep T R m m' := by
  have C := T.passCorner_written M m hostIn legs physical old root stem fringe W hi hfs σ g B B' e₀ freshNew ndFresh
    empty helen
  obtain ⟨v, W', -, namesSub, progs, planar, progEq, opp, -, typed⟩ := C
  intro ℓ h b m₁ m'
  have col := W.coloured
  obtain ⟨ilt, ib⟩ := (M.mem_blackDarts i).mp hi
  obtain ⟨ndPath, ℓOld, -, -, inI, inOld, inℓ⟩ := W.passSep hi
  have hend : linkEnd (root i) (stem i) = ℓ := W.ends i hi
  rw [hend] at ℓOld inℓ
  set fs := fringe i with hfs'
  set a := hostIn i with ha
  have path : HostPath (hostName (M.name i)) fs b := W.paths i hi
  have ndWords :
      (((fs.flatMap leafOld).map σ) ++ (g :: B :: B' :: (hostName (M.name i) :: pathInternal fs))).Nodup := by
    have ndC := ndPath.sublist ((pathInternal_sublist fs).cons_cons _)
    have e : ((fs.flatMap leafOld).map σ ++ (g :: B :: B' :: (hostName (M.name i) :: pathInternal fs))) =
        (((fs.flatMap leafOld).map σ ++ [g,B,B'])) ++ (hostName (M.name i) :: pathInternal fs) := by simp
    rw [e]
    refine List.nodup_append.mpr ⟨ndFresh, ndC, fun x hx y hy e => ?_⟩
    subst e
    exact freshNew x hx (inI x hy)
  obtain ⟨-, words₁⟩ := T.passOpt_words m (NamesOK.of_wellFormed W.wf) (M.shore i) σ fs ℓ a b (hostName (M.name i))
    g B B' e₀ freshNew ndWords inI inOld inℓ
  obtain ⟨-, leafWords₁⟩ := T.leafPassOpt_words m (NamesOK.of_wellFormed W.wf) (M.shore i) σ fs ℓ a b
    (hostName (M.name i)) g B B' e₀ freshNew ndWords inI inOld inℓ
  set ρ := passSwap g ℓ (hostName (M.name i)) b with hρ
  have injρ : Function.Injective ρ := passSwap_injective _ _ _ _
  -- the names exchanged
  have gNot : ∀ x ∈ m.2.1.map Prod.fst, x ≠ g := fun x hx e => freshNew g (by simp) (e ▸ hx)
  have bMem : b ∈ fs.map FringeLeaf.hostOut := hostPath_finish_mem fs _ _ path hfs
  have bRib : b ∈ fs.flatMap leafRibbons := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp bMem
    exact List.mem_flatMap.mpr ⟨f, hf, e ▸ List.mem_cons_self⟩
  have bIn : b ∈ m.2.1.map Prod.fst := by
    obtain ⟨f, hf, e⟩ := List.mem_map.mp bMem
    exact e ▸ (W.stem_in hi).2 f hf _ List.mem_cons_self
  have hIn : hostName (M.name i) ∈ m.2.1.map Prod.fst := (W.names_of_black T hi).2
  have gh : g ≠ hostName (M.name i) := fun e => gNot _ hIn e.symm
  have gb : g ≠ b := fun e => gNot b bIn e.symm
  have ℓh : ℓ ≠ hostName (M.name i) := fun e => ℓOld (e ▸ List.mem_cons_self)
  have ℓb : ℓ ≠ b := fun e => ℓOld (List.mem_cons_of_mem _ (e ▸ bRib))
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
  have σNe : ∀ x ∈ (fs.flatMap leafOld).map σ, ρ x = x := by
    intro x hx
    have xn : x ∉ m.2.1.map Prod.fst := freshNew x (List.mem_append_left _ hx)
    have xg : x ≠ g := fun e => (List.nodup_append.mp ndFresh).2.2 x hx g (by simp) e
    exact ρoff x xg (fun e => xn (e ▸ inℓ)) (fun e => xn (e ▸ hIn)) (fun e => xn (e ▸ bIn))
  have ndF := ndFresh
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at ndF
  obtain ⟨-, ⟨⟨gB, gB'⟩, -⟩, -⟩ := ndF
  have BNew : B ∉ m.2.1.map Prod.fst := freshNew B (by simp)
  have B'New : B' ∉ m.2.1.map Prod.fst := freshNew B' (by simp)
  have ρB : ρ B = B :=
    ρoff B (Ne.symm gB) (fun e => BNew (e ▸ inℓ)) (fun e => BNew (e ▸ hIn)) (fun e => BNew (e ▸ bIn))
  have ρB' : ρ B' = B' :=
    ρoff B' (Ne.symm gB') (fun e => B'New (e ▸ inℓ)) (fun e => B'New (e ▸ hIn)) (fun e => B'New (e ▸ bIn))
  -- the leaf-labelled words of the new drawing: those of the drawing after the pass, moved by the exchange
  have names' : m'.2.1.map Prod.fst = (m₁.2.1.map Prod.fst).map ρ := by
    show (m₁.2.1.map fun r => (ρ r.1, r.2)).map Prod.fst = _
    simp [Function.comp_def]
  have leafM' : ∀ x, m'.leafWord (ρ x) = m₁.leafWord x := fun x => Macro.leafWord_rename injρ m₁ x
  have namesCls : LeafWordsVia m m' (fun e w => (∃ e' ∈ fs.flatMap leafOld, e = σ e' ∧ w = m.leafWord e') ∨
      (e = g ∧ w = m.leafWord ℓ) ∨
      ((e = B ∨ e = B') ∧ w = (pathCrossings fs).flatMap (crossLabelled m.leafWord)) ∨
      (e = b ∧ w = m.leafWord (hostName (M.name i))) ∨ (e = hostName (M.name i) ∧ w = m.leafWord b)) := by
    intro e he
    rw [names'] at he
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp he
    rcases leafWords₁ e₁ he₁ with ⟨hm, hw⟩ | ⟨e', he', rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨hB, hw⟩
    · by_cases h1 : e₁ = ℓ
      · subst h1; right; right; left; exact ⟨ρℓ, (leafM' _).trans hw⟩
      by_cases h2 : e₁ = hostName (M.name i)
      · subst h2; right; right; right; right; left; exact ⟨ρh, (leafM' _).trans hw⟩
      by_cases h3 : e₁ = b
      · subst h3; right; right; right; right; right; exact ⟨ρb, (leafM' _).trans hw⟩
      · have hρ' := ρoff e₁ (gNot e₁ hm) h1 h2 h3
        left
        exact ⟨by rw [hρ']; exact hm, by rw [leafM', hρ', hw]⟩
    · right; left
      exact ⟨e', he', σNe _ (List.mem_map_of_mem he'), (leafM' _).trans hw⟩
    · left; exact ⟨by rw [ρg]; exact inℓ, by rw [leafM', hw, ρg]⟩
    · rcases hB with rfl | rfl
      · right; right; right; left; exact ⟨Or.inl ρB, (leafM' _).trans hw⟩
      · right; right; right; left; exact ⟨Or.inr ρB', (leafM' _).trans hw⟩
  -- the replay of the step: the renamed ribbons carry letters that are not old
  have wl : macroWord m ℓ = [(T.L.strand (M.shore i),false)] := by
    rw [← hend]; exact (W.chains i hi).1 _ (linkEnd_mem _ _)
  have fiB : M.face i ∈ M.blackDarts :=
    (M.mem_blackDarts _).mpr ⟨col.face_lt i ilt, by rw [col.blackFace i ilt]; exact ib⟩
  have wb₀ : macroWord m b = [(T.L.host,false)] :=
    hostInWord_of T M m hostIn fringe col W.paths W.hostWord W.hostOutWord _ fiB
  have notFresh : ∀ x ∈ m.2.1.map Prod.fst, x ∉ ((fs.flatMap leafOld).map σ ++ [g,B,B']) := fun x hx hf =>
    freshNew x hf hx
  have wordOld : ∀ x ∈ m.2.1.map Prod.fst, x ∈ m₁.2.1.map Prod.fst → macroWord m₁ x = macroWord m x := by
    intro x hx hx₁
    rcases words₁ x hx₁ with ⟨-, hw⟩ | ⟨e', he', rfl, -⟩ | ⟨rfl, -⟩ | ⟨hB, -⟩
    · exact hw
    · exact absurd (List.mem_append_left _ (List.mem_map_of_mem he')) (notFresh _ hx)
    · exact absurd (by simp) (notFresh _ hx)
    · rcases hB with rfl | rfl
      · exact absurd (by simp) (notFresh _ hx)
      · exact absurd (by simp) (notFresh _ hx)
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
  have replay' : ∀ tmp : ℕ → ℕ, Function.Injective tmp → ∀ L : ℕ → LabelledWord, LeafReplaysOn T.oldLetters m L →
      (∀ j, L (tmp j) = []) → L B = [] → L B' = [] → (∀ e ∈ fs.flatMap leafOld, L (σ e) = []) →
      (∀ j, tmp j ∉ m.2.1.map Prod.fst ∧ tmp j ≠ B ∧ tmp j ≠ B' ∧ ∀ e ∈ fs.flatMap leafOld, tmp j ≠ σ e) →
      LeafReplaysOn T.oldLetters m'
        (replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ fs B B')) ∧
      ∀ x, x ≠ B → x ≠ B' → x ∉ (fs.flatMap leafOld).map σ → (∀ j, x ≠ tmp j) →
        replayRecord L (passEvents (fun e => (macroWord m e).length) tmp σ fs B B') x = L x := by
    intro tmp inj L rep freshT freshB freshB' freshσ tmpOut
    have ℓWord : ∃ x ∈ macroWord m ℓ, x.1 ∉ T.oldLetters :=
      ⟨_, by rw [wl]; exact List.mem_singleton_self _, T.strand_notOld _⟩
    obtain ⟨rep₁, off⟩ := T.leafReplaysOn_passOpt m (NamesOK.of_wellFormed W.wf) (M.shore i) σ fs ℓ a b
      (hostName (M.name i)) g B B' e₀ freshNew ndWords inI inOld inℓ ℓWord oldOld tmp inj L rep freshT freshB freshB'
      freshσ tmpOut
    have e₂ : (if fs = [] then ([] : List WiringEvent) else
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B') =
        passEvents (fun e => (macroWord m e).length) tmp σ fs B B' := by simp [hfs]
    rw [e₂] at rep₁ off
    exact ⟨rep₁.rename ρ injρ fixOld, off⟩
  exact ⟨v, W', namesCls, namesSub, progs, planar, progEq, opp, replay', typed⟩

end ReplayTable

end SymPlGH.Record.Direct
