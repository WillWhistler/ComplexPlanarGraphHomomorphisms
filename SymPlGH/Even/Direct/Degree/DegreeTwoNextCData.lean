module

public import SymPlGH.Even.Direct.Degree.DegreeTwoNextBData

/-!
# The data written after a degree-two move whose neighbour `x'` has degree two

See Section 14. In case C the neighbour `x'` after `z` in the black face has
degree two: the stems of `x'` and `z` contract and the corner of `x` takes over the leg and host names of the
corner of `x'` (`tag0WriteC`). The dart `dx'` survives the cut, and its corner, stem and COPY legs are those of
`dx`; so the physical data after the move are read on `dx` at the survivor `dx'` (`physC`) and renamed by the
two contractions followed by the exchange of the names (`renameC`).

* `swapC`, `renameC`, `physC`, `srcC`, `hostInC`, `rootC`, `stemC`, `legsC`, `fringeC`, `physicalC`.
* `KeptC`, `keptC_of_written`: the ribbons untouched by the two contractions, and those fixed by the renaming.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Source SymPlGH.NativeOwner SymPlGH.Record.Direct.LiveMap SymPlGH.Record.Direct.ReplayTable

/-! ## The data after the move -/

/-- The exchange of the leg and host names of the corners of `dx` and `dx'`. -/
def swapC (M : LiveMap) (d : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) (legName (M.name (M.face (M.degreeTwoBlack d))))).trans
    (Equiv.swap (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
      (hostName (M.name (M.face (M.degreeTwoBlack d)))))

/-- The renaming of case C: the contraction of the stem of `dx'`, that of `dz`, then the exchange of names. -/
def renameC (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (d : ℕ) : ℕ → ℕ :=
  swapC M d ∘ mergeRename (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))) ∘
    mergeRename (stemPairs (hostIn (M.face (M.degreeTwoBlack d))) (hostName (M.name (M.face (M.degreeTwoBlack d))))
      (stem (M.face (M.degreeTwoBlack d))))

/-- The dart whose physical material a surviving dart carries after the move of case C: `dx` at `dx'`. -/
def physC (M : LiveMap) (d o : ℕ) : ℕ :=
  if o = M.face (M.degreeTwoBlack d) then M.pair (M.rot (M.degreeTwoBlack d)) else o

/-- The source dart of the dart `k` after the cut, for the material of case C. -/
def srcC (M : LiveMap) (d k : ℕ) : ℕ := physC M d ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)

/-- The host ribbon read by the corner of a dart after the move of case C. -/
def hostInC (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (d k : ℕ) : ℕ :=
  renameC M hostIn stem d (hostIn (srcC M d k))

/-- The root of the stem of a dart after the move of case C. -/
def rootC (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d k : ℕ) : ℕ :=
  renameC M hostIn stem d (root (srcC M d k))

/-- The stem of a dart after the move of case C. -/
def stemC (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (d k : ℕ) : List StripLink :=
  (stem (srcC M d k)).map fun l =>
    (renameC M hostIn stem d l.1,renameC M hostIn stem d l.2.1,renameC M hostIn stem d l.2.2.1,l.2.2.2)

/-- The legs of the COPY nodes after the move of case C: the merged vertex keeps the legs of `x`. -/
def legsC (M : LiveMap) (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (stem : ℕ → List StripLink) (d v : ℕ) : List ℕ :=
  (if M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0) = M.vertex (M.pair d) then
    legs (M.vertex (M.pair (M.rot (M.degreeTwoBlack d))))
  else legs (M.cutClass d ((dartCrosswalk M.count (M.vertexErased d)).getD v 0))).map (renameC M hostIn stem d)

/-- The fringe leaves after the move of case C: the survivor `dx'` carries the fringe leaves of `dx`, `dz` and
`dx'` in this order, all renamed. -/
def fringeC (M : LiveMap) (hostIn : ℕ → ℕ) (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (d k : ℕ) : List FringeLeaf :=
  (if (dartCrosswalk M.count (M.vertexErased d)).getD k 0 = M.face (M.degreeTwoBlack d) then
    fringe (M.pair (M.rot (M.degreeTwoBlack d))) ++ fringe (M.degreeTwoBlack d) ++ fringe (M.face (M.degreeTwoBlack d))
  else fringe ((dartCrosswalk M.count (M.vertexErased d)).getD k 0)).map (FringeLeaf.renameAll (renameC M hostIn stem d))

/-- The physical material after the move of case C. -/
def physicalC {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M M' : LiveMap) (hostIn root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf) (d : ℕ) : List MacroVertex :=
  M'.blackDarts.flatMap fun k => linkNodes (T.strip (M'.shore k)) (rootC M hostIn root stem d k)
    (stemC M hostIn stem d k) ++ (fringeC M hostIn stem fringe d k).flatMap (FringeLeaf.nodes T)

/-- A ribbon untouched by the two contractions of case C: no leg of the stems of `dz` and `dx'`, and no
ribbon renamed by them. -/
def KeptC (M : LiveMap) (hostIn root : ℕ → ℕ) (stem : ℕ → List StripLink) (d e : ℕ) : Prop :=
  e ∉ linkLegs (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d)) ∧
    e ∉ (stemPairs (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))
      (stem (M.degreeTwoBlack d))).map Prod.snd ∧
    e ∉ linkLegs (root (M.face (M.degreeTwoBlack d))) (stem (M.face (M.degreeTwoBlack d))) ∧
    e ∉ (stemPairs (hostIn (M.face (M.degreeTwoBlack d)))
      (hostName (M.name (M.face (M.degreeTwoBlack d)))) (stem (M.face (M.degreeTwoBlack d)))).map Prod.snd

/-- The renaming of the move of case C acts on kept ribbons by its swap. -/
theorem KeptC.rename {M : LiveMap} {hostIn root : ℕ → ℕ} {stem : ℕ → List StripLink} {d e : ℕ}
    (h : KeptC M hostIn root stem d e) : renameC M hostIn stem d e = swapC M d e := by
  show swapC M d (mergeRename _ (mergeRename _ e)) = _
  rw [mergeRename_off_snd _ e h.2.2.2,mergeRename_off_snd _ e h.2.1]

/-- The renaming is injective on the kept ribbons. -/
theorem KeptC.inj {M : LiveMap} {hostIn root : ℕ → ℕ} {stem : ℕ → List StripLink} {d a b : ℕ}
    (ha : KeptC M hostIn root stem d a) (hb : KeptC M hostIn root stem d b)
    (e : renameC M hostIn stem d a = renameC M hostIn stem d b) : a = b := by
  rw [ha.rename,hb.rename] at e
  exact (swapC M d).injective e

/-- A kept ribbon other than the leg and host ribbons of `dx` and `dx'` is fixed by the renaming. -/
theorem KeptC.fix {M : LiveMap} {hostIn root : ℕ → ℕ} {stem : ℕ → List StripLink} {d e : ℕ}
    (h : KeptC M hostIn root stem d e) (a₁ : e ≠ legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (a₂ : e ≠ legName (M.name (M.face (M.degreeTwoBlack d))))
    (h₁ : e ≠ hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
    (h₂ : e ≠ hostName (M.name (M.face (M.degreeTwoBlack d)))) : renameC M hostIn stem d e = e := by
  rw [h.rename]
  unfold swapC
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne a₁ a₂,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

/-- The swap of case C exchanges the legs of the two neighbours. -/
theorem swapC_leg (M : LiveMap) (d : ℕ) :
    swapC M d (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) = legName (M.name (M.face (M.degreeTwoBlack d))) := by
  unfold swapC
  rw [Equiv.trans_apply,Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne (by unfold legName hostName; omega) (by unfold legName hostName; omega)

/-- The swap of case C exchanges the host ribbons of the two neighbours. -/
theorem swapC_host (M : LiveMap) (d : ℕ) :
    swapC M d (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) =
      hostName (M.name (M.face (M.degreeTwoBlack d))) := by
  unfold swapC
  have h₁ : (Equiv.swap (legName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))))
      (legName (M.name (M.face (M.degreeTwoBlack d))))) (hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d))))) =
      hostName (M.name (M.pair (M.rot (M.degreeTwoBlack d)))) :=
    Equiv.swap_apply_of_ne_of_ne (by unfold legName hostName; omega) (by unfold legName hostName; omega)
  rw [Equiv.trans_apply,h₁,Equiv.swap_apply_left]

/-- The drawing of case C before the exchange of names. -/
theorem tag0WriteC_eq {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (hostIn root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (d : ℕ) (m : Macro) :
    T.tag0WriteC M hostIn root stem d m =
      (T.degreeTwoWriteLeaf (m.extendWords [.empty]) (M.shore (M.degreeTwoBlack d)) (root (M.face (M.degreeTwoBlack d)))
        (stem (M.face (M.degreeTwoBlack d))) (hostIn (M.face (M.degreeTwoBlack d)))
        (hostName (M.name (M.face (M.degreeTwoBlack d)))) (root (M.degreeTwoBlack d)) (stem (M.degreeTwoBlack d))
        (hostIn (M.degreeTwoBlack d)) (hostName (M.name (M.degreeTwoBlack d)))).rename (swapC M d) := rfl

/-- A ribbon kept by the move of case C keeps its word under the renaming. -/
theorem KeptC.word {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M : LiveMap} {hostIn root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {d e : ℕ} (m : Macro) (wf : m.WellFormed) (h : KeptC M hostIn root stem d e) :
    macroWord (T.tag0WriteC M hostIn root stem d m) (renameC M hostIn stem d e) = macroWord m e := by
  rw [h.rename,tag0WriteC_eq,macroWord_rename (swapC M d).injective,
    macroWord_degreeTwoWriteLeaf T _ _ _ _ _ _ _ _ _ _ e h.2.2.1 h.2.2.2 h.1 h.2.1,macroWord_extendEmpty m wf e]

/-- Renaming all names of the links renames their legs. -/
theorem linkLegs_renameAll (ρ : ℕ → ℕ) : ∀ (prev : ℕ) (links : List StripLink),
    linkLegs (ρ prev) (links.map fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)) = (linkLegs prev links).map ρ
  | _, [] => rfl
  | _, (_,_,next,_) :: rest => by
      simp only [List.map_cons,linkLegs]
      rw [linkLegs_renameAll ρ next rest]

/-- Renaming all names of the links renames their `y`-names. -/
theorem chainYs_renameAll (ρ : ℕ → ℕ) (links : List StripLink) :
    chainYs (links.map fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)) = (chainYs links).map ρ := by
  simp [chainYs,List.flatMap_map,List.map_flatMap]

/-- **A renamed chain keeps its words** when the renamed ribbons carry the words of the ribbons they rename. -/
theorem ChainWords.renameAll {word word' : ℕ → Word} {oldLetters : List ℕ} {letterPath : ℕ → ℕ × ℕ} {x r : ℕ}
    {links : List StripLink} (ρ : ℕ → ℕ) (h : ∀ e ∈ linkLegs r links ++ chainYs links, word' (ρ e) = word e)
    (cw : ChainWords word oldLetters letterPath x r links) :
    ChainWords word' oldLetters letterPath x (ρ r) (links.map fun l => (ρ l.1,ρ l.2.1,ρ l.2.2.1,l.2.2.2)) := by
  refine ⟨fun e he => ?_,fun l hl => ?_⟩
  · rw [linkLegs_renameAll] at he
    obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he
    rw [h e₀ (List.mem_append_left _ he₀)]
    exact cw.1 e₀ he₀
  · obtain ⟨l₀,hl₀,rfl⟩ := List.mem_map.mp hl
    have y₁ : l₀.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩
    have y₂ : l₀.2.1 ∈ chainYs links := List.mem_flatMap.mpr ⟨l₀,hl₀,by simp⟩
    show word' (ρ l₀.2.1) = word' (ρ l₀.1) ∧ (∀ a ∈ word' (ρ l₀.1), a.1 ∈ oldLetters) ∧
      PathChain letterPath 1 (word' (ρ l₀.1))
    rw [h _ (List.mem_append_right _ y₁),h _ (List.mem_append_right _ y₂)]
    exact cw.2 l₀ hl₀

/-- A chain of kept ribbons keeps its chain words under the renaming. -/
theorem KeptC.chain {K : Type} [Field K] [StarRing K] (T : ReplayTable K) {M : LiveMap} {hostIn root : ℕ → ℕ}
    {stem : ℕ → List StripLink} {d : ℕ} (m : Macro) (wf : m.WellFormed) (r : ℕ) (links : List StripLink) (x : ℕ)
    (hk : ∀ e ∈ linkLegs r links ++ chainYs links, KeptC M hostIn root stem d e)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath x r links) :
    ChainWords (macroWord (T.tag0WriteC M hostIn root stem d m)) T.oldLetters T.letterPath x
      (renameC M hostIn stem d r) (links.map fun l =>
        (renameC M hostIn stem d l.1,renameC M hostIn stem d l.2.1,renameC M hostIn stem d l.2.2.1,l.2.2.2)) :=
  ChainWords.renameAll _ (fun e he => (hk e he).word T m wf) cw

/-! ## The ribbons kept by the move -/

/-- **The ribbons kept by the move of case C**: the ribbons of every fringe leaf, the legs and `Y` ribbons
of every stem other than those of `dz` and `dx'`, and the names of every black dart other than `dz` and `dx'`
are untouched by the two contractions; all of them but the stem and names of `dx` are fixed by the renaming. -/
theorem keptC_of_written {K : Type} [Field K] [StarRing K] (T : ReplayTable K) (M : LiveMap) (m : Macro)
    (hostIn : ℕ → ℕ) (legs : ℕ → List ℕ) (physical old : List MacroVertex) (root : ℕ → ℕ)
    (stem : ℕ → List StripLink) (fringe : ℕ → List FringeLeaf)
    (W : WrittenData T M m hostIn legs physical old root stem fringe) (d : ℕ) (z : M.DegreeTwoAt d)
    (one : (legs (M.vertex (M.face (M.degreeTwoBlack d)))).length = 1) :
    (∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ e ∈ leafRibbons f,
      KeptC M hostIn root stem d e ∧ renameC M hostIn stem d e = e) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d → o ≠ M.face (M.degreeTwoBlack d) →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptC M hostIn root stem d e ∧
        (o ≠ M.pair (M.rot (M.degreeTwoBlack d)) → renameC M hostIn stem d e = e)) ∧
    (∀ o ∈ M.blackDarts, o ≠ M.degreeTwoBlack d → o ≠ M.face (M.degreeTwoBlack d) →
      KeptC M hostIn root stem d (legName (M.name o)) ∧ KeptC M hostIn root stem d (hostName (M.name o)) ∧
        (o ≠ M.pair (M.rot (M.degreeTwoBlack d)) → renameC M hostIn stem d (legName (M.name o)) = legName (M.name o) ∧
          renameC M hostIn stem d (hostName (M.name o)) = hostName (M.name o))) := by
  have col := W.coloured
  have D := tagB_darts col z
  dsimp only at D
  obtain ⟨dzB,dxB,dx'B,-,-,-,-,-,-,rr,-,-⟩ := D
  set dz := M.degreeTwoBlack d with hdz
  set dx := M.pair (M.rot dz) with hdx
  set dx' := M.face dz with hdx'
  have onlyX := tagB_onlyX col legs root W.copyLegs dx'B one
  have onlyZ : ∀ o ∈ M.blackDarts, M.vertex o = M.vertex dz → o = dz := fun o ho vo =>
    col.blackAt_degreeTwo dz ((M.mem_blackDarts _).mp dzB).1 rr ((M.mem_blackDarts _).mp dzB).2 o
      ((M.mem_blackDarts o).mp ho).1 vo ((M.mem_blackDarts o).mp ho).2
  obtain ⟨ndG,sepG⟩ := shape_separation T M m W.wf hostIn legs physical old root stem fringe col W.nodes W.phys
    W.ends W.copyLegs W.paths
  set P := shapePiece M root stem fringe with hP
  set SL := shapeSlots M with hSL
  set O := M.blackDarts.flatMap (shapeOld stem fringe) with hO
  have slotIn : ∀ k j, k < 3 → j ∈ M.blackDarts → (k,j) ∈ SL := fun k j hk hj => mem_shapeSlots M k j hk hj
  have apart : ∀ k j k' j' e, k < 3 → j ∈ M.blackDarts → k' < 3 → j' ∈ M.blackDarts → (k,j) ≠ (k',j') →
      e ∈ P (k,j) → e ∈ P (k',j') → False := fun k j k' j' _ hk hj hk' hj' ne he he' =>
    slot_apart P SL ndG (slotIn k j hk hj) (slotIn k' j' hk' hj') ne he he'
  have pieceNd : ∀ k j, k < 3 → j ∈ M.blackDarts → (P (k,j)).Nodup := fun k j hk hj =>
    (List.nodup_flatMap.mp ndG).1 _ (slotIn k j hk hj)
  have GO : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → e ∉ O := fun k j e hk hj he =>
    sepG e (List.mem_flatMap.mpr ⟨(k,j),slotIn k j hk hj,he⟩)
  have ysO : ∀ j ∈ M.blackDarts, ∀ y ∈ chainYs (stem j), y ∈ O := fun j hj y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_left _ hy⟩
  have leafO : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ y ∈ leafOld f, y ∈ O := fun j hj f hf y hy =>
    List.mem_flatMap.mpr ⟨j,hj,List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,hf,hy⟩)⟩
  have P1 : ∀ j, P (1,j) = hostName (M.name j) :: (fringe j).map FringeLeaf.hostOut := fun j => rfl
  have outMem : ∀ j, ∀ f ∈ fringe j, f.hostOut ∈ P (1,j) := fun j f hf =>
    List.mem_cons_of_mem _ (List.mem_map_of_mem hf)
  have legMem : ∀ j, ∀ f ∈ fringe j, ∀ e ∈ linkLegs f.leg f.links, e ∈ P (2,j) := fun j f hf e he =>
    List.mem_flatMap.mpr ⟨f,hf,he⟩
  have headMem : ∀ j, hostName (M.name j) ∈ P (1,j) := fun j => List.mem_cons_self
  have leg0 : ∀ j ∈ M.blackDarts, legName (M.name j) ∈ P (0,j) := fun j hj => by
    show legName (M.name j) ∈ linkLegs (root j) (stem j)
    rw [← W.ends j hj]; exact linkEnd_mem _ _
  have pairsMem : ∀ j e, e ∈ (stemPairs (hostIn j) (hostName (M.name j)) (stem j)).map Prod.snd →
      e = hostName (M.name j) ∨ e ∈ chainYs (stem j) := by
    intro j e he
    simp only [stemPairs,List.map_cons,List.map_map,List.mem_cons,List.mem_map,Function.comp_def] at he
    rcases he with h | ⟨l,hl,rfl⟩
    · exact Or.inl h
    · exact Or.inr (List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have keepG : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → (k,j) ≠ (0,dz) → (k,j) ≠ (0,dx') →
      e ≠ hostName (M.name dz) → e ≠ hostName (M.name dx') → KeptC M hostIn root stem d e := by
    intro k j e hk hj he n₁ n₂ h₁ h₂
    refine ⟨fun h => apart k j 0 dz e hk hj (by omega) dzB n₁ he h,fun h => ?_,
      fun h => apart k j 0 dx' e hk hj (by omega) dx'B n₂ he h,fun h => ?_⟩
    · rcases pairsMem dz e h with h | h
      · exact h₁ h
      · exact GO k j e hk hj he (ysO dz dzB e h)
    · rcases pairsMem dx' e h with h | h
      · exact h₂ h
      · exact GO k j e hk hj he (ysO dx' dx'B e h)
  have keepO : ∀ e ∈ O, e ∉ chainYs (stem dz) → e ∉ chainYs (stem dx') → KeptC M hostIn root stem d e := by
    intro e eO n₁ n₂
    refine ⟨fun h => GO 0 dz e (by omega) dzB h eO,fun h => ?_,fun h => GO 0 dx' e (by omega) dx'B h eO,fun h => ?_⟩
    · rcases pairsMem dz e h with h | h
      · exact GO 1 dz e (by omega) dzB (h ▸ headMem dz) eO
      · exact n₁ h
    · rcases pairsMem dx' e h with h | h
      · exact GO 1 dx' e (by omega) dx'B (h ▸ headMem dx') eO
      · exact n₂ h
  have headNe : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → ∀ i ∈ M.blackDarts, (k,j) ≠ (1,i) →
      e ≠ hostName (M.name i) := fun k j e hk hj he i hi n h =>
    apart k j 1 i e hk hj (by omega) hi n he (h ▸ headMem i)
  have legNe : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → ∀ i ∈ M.blackDarts, (k,j) ≠ (0,i) →
      e ≠ legName (M.name i) := fun k j e hk hj he i hi n h =>
    apart k j 0 i e hk hj (by omega) hi n he (h ▸ leg0 i hi)
  have fixG : ∀ k j e, k < 3 → j ∈ M.blackDarts → e ∈ P (k,j) → KeptC M hostIn root stem d e →
      (k,j) ≠ (0,dx) → (k,j) ≠ (0,dx') → (k,j) ≠ (1,dx) → (k,j) ≠ (1,dx') → renameC M hostIn stem d e = e :=
    fun k j e hk hj he ke n₁ n₂ n₃ n₄ =>
      ke.fix (legNe k j e hk hj he dx dxB n₁) (legNe k j e hk hj he dx' dx'B n₂)
        (headNe k j e hk hj he dx dxB n₃) (headNe k j e hk hj he dx' dx'B n₄)
  have fixO : ∀ e ∈ O, KeptC M hostIn root stem d e → renameC M hostIn stem d e = e := fun e eO ke =>
    ke.fix (fun h => GO 0 dx _ (by omega) dxB (leg0 dx dxB) (h ▸ eO))
      (fun h => GO 0 dx' _ (by omega) dx'B (leg0 dx' dx'B) (h ▸ eO))
      (fun h => GO 1 dx _ (by omega) dxB (headMem dx) (h ▸ eO))
      (fun h => GO 1 dx' _ (by omega) dx'B (headMem dx') (h ▸ eO))
  have outNe : ∀ j ∈ M.blackDarts, ∀ f ∈ fringe j, ∀ i ∈ M.blackDarts, f.hostOut ≠ hostName (M.name i) := by
    intro j hj f hf i hi h
    by_cases ji : j = i
    · subst ji
      have := pieceNd 1 j (by omega) hj
      rw [P1] at this
      exact (List.nodup_cons.mp this).1 (h ▸ List.mem_map_of_mem hf)
    · exact headNe 1 j _ (by omega) hj (outMem j f hf) i hi (by simp [ji]) h
  have stemKeep : ∀ o ∈ M.blackDarts, o ≠ dz → o ≠ dx' →
      ∀ e ∈ linkLegs (root o) (stem o) ++ chainYs (stem o), KeptC M hostIn root stem d e ∧
        (o ≠ dx → renameC M hostIn stem d e = e) := by
    intro o oB oz ox e he
    have voz : M.vertex o ≠ M.vertex dz := fun v => oz (onlyZ o oB v)
    have vox : M.vertex o ≠ M.vertex dx' := fun v => ox (onlyX o oB v)
    rcases List.mem_append.mp he with he | he
    · have ke := keepG 0 o e (by omega) oB he (by simp [oz]) (by simp [ox])
        (headNe 0 o e (by omega) oB he dz dzB (by simp)) (headNe 0 o e (by omega) oB he dx' dx'B (by simp))
      exact ⟨ke,fun odx => fixG 0 o e (by omega) oB he ke (by simp [odx]) (by simp [ox]) (by simp) (by simp)⟩
    · have ke := keepO e (ysO o oB e he) (W.stemsApart o oB dz dzB voz e he) (W.stemsApart o oB dx' dx'B vox e he)
      exact ⟨ke,fun _ => fixO e (ysO o oB e he) ke⟩
  refine ⟨?_,stemKeep,fun o oB oz ox => ?_⟩
  · intro j hj f hf e he
    rcases mem_leafRibbons he with rfl | he | he
    · have ke := keepG 1 j _ (by omega) hj (outMem j f hf) (by simp) (by simp) (outNe j hj f hf dz dzB)
        (outNe j hj f hf dx' dx'B)
      exact ⟨ke,ke.fix (legNe 1 j _ (by omega) hj (outMem j f hf) dx dxB (by simp))
        (legNe 1 j _ (by omega) hj (outMem j f hf) dx' dx'B (by simp)) (outNe j hj f hf dx dxB)
        (outNe j hj f hf dx' dx'B)⟩
    · have ke := keepG 2 j e (by omega) hj (legMem j f hf e he) (by simp) (by simp)
        (headNe 2 j e (by omega) hj (legMem j f hf e he) dz dzB (by simp))
        (headNe 2 j e (by omega) hj (legMem j f hf e he) dx' dx'B (by simp))
      exact ⟨ke,fixG 2 j e (by omega) hj (legMem j f hf e he) ke (by simp) (by simp) (by simp) (by simp)⟩
    · have ke := keepO e (leafO j hj f hf e he) (fun hY => W.stemOld dz dzB j hj f hf e hY he)
        (fun hY => W.stemOld dx' dx'B j hj f hf e hY he)
      exact ⟨ke,fixO e (leafO j hj f hf e he) ke⟩
  · have kl : KeptC M hostIn root stem d (legName (M.name o)) := by
      rw [← W.ends o oB]
      exact (stemKeep o oB oz ox _ (List.mem_append_left _ (linkEnd_mem _ _))).1
    have kh := keepG 1 o _ (by omega) oB (headMem o) (by simp) (by simp)
      (fun h => headNe 1 o _ (by omega) oB (headMem o) dz dzB (by simp [oz]) h)
      (fun h => headNe 1 o _ (by omega) oB (headMem o) dx' dx'B (by simp [ox]) h)
    refine ⟨kl,kh,fun odx => ⟨?_,?_⟩⟩
    · exact fixG 0 o _ (by omega) oB (leg0 o oB) kl (by simp [odx]) (by simp [ox]) (by simp) (by simp)
    · exact fixG 1 o _ (by omega) oB (headMem o) kh (by simp) (by simp) (by simp [odx]) (by simp [ox])

end SymPlGH.Record.Direct
