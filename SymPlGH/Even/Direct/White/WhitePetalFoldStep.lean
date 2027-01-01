module

public import SymPlGH.Even.Direct.White.WhitePetalFold
public import SymPlGH.Even.Direct.CrossStep
public import SymPlGH.Even.Direct.Typed.TypedSteps

/-!
# The fold of the petal as one step of a writer

See Lemma 14.11. On the drawing after the loop of Lemma 14.11 has formed, one
region replacement takes the COPY node of the hub with the two ends of the loop, the vacuum `ω_N` of the interior, the
bare corner `P_x` of the hub, the loop strip and the old-only interior `O` to `d_Q^(1/2)` times the COPY node without
the loop, the interior, the decoder `d_(N^v)` on its leg `ℓd`, the corner `(ℓd; a → h)` of the decoder and the corner
`P_x` (`foldLoop_region`). The rest of the drawing keeps its names: the new vacuum ribbon of the region is renamed
back, so that the decoder reads the vacuum ribbon `r`, and the interior reads the outer ribbon `vo` of the loop strip in
place of its loop ribbon `u` (`petalFold`, `foldOut`).

* `ReplayTable.foldRegion`, `ReplayTable.foldNew`, `ReplayTable.foldOut`, `ReplayTable.petalFoldRaw`,
  `ReplayTable.petalFold`.
* `ReplayTable.petalFoldRaw_spec`, `ReplayTable.petalFold_spec`, `ReplayTable.petalFold_typed`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- The region of the fold: the COPY node of the hub with the two ends `la`, `ℓ₁` of the loop, the vacuum on `r`, the
bare corner `(ℓ₂; a → b)` of the hub, the loop strip from `la` to `ℓ₁` (`Y in` on `vo`, `Y out` on `u`) and the
interior `O`. -/
def foldRegion (s : Bool) (ω ℓ₁ ℓ₂ la u vo r a b : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) : List MacroVertex :=
  [copyNode T.L (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)),vacuumNode ω r,cornerNode (T.L.corner s) ℓ₂ a b] ++
    (stripNode (T.strip s) la vo u ℓ₁ :: O)

/-- The region written by the fold: the interior read through `foldRename`, the COPY node without the loop, the
decoder `d_(N^v)` on `rs` with its leg `ℓd`, the corner of the decoder and the bare corner. -/
def foldNew (s : Bool) (X : T.FoldedExtraction) (ω ℓ₂ u vo r rs ℓd h a b : ℕ) (X₁ X₂ : List ℕ)
    (O : List MacroVertex) : List MacroVertex :=
  O.map (renameNode (foldRename u vo r rs)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),decoderNode (X.vacDecoder ω) rs ℓd,
    cornerNode (T.L.corner s) ℓd a h,cornerNode (T.L.corner s) ℓ₂ h b]

/-- The fold on the drawing, with the new ribbons `rs`, `ℓd`, `h` (the words of `r`, `ℓ₁` and `a`). -/
def petalFoldRaw (m : Macro) (s : Bool) (X : T.FoldedExtraction) (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ)
    (X₁ X₂ IO : List ℕ) (O : List MacroVertex) : Macro :=
  m.replaceRegion (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O) (T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O)
    ([ℓ₁,la,r] ++ ([u] ++ IO))
    ([(rs,m.address r)] ++ IO.map (fun e => (e,m.address e)) ++ [(ℓd,m.address ℓ₁),(h,m.address a)])

/-- The nodes written by the fold under the names they keep (Lemma 14.11): the interior `O` reading the outer ribbon
`vo` of the loop strip in place of its loop ribbon `u`, the COPY node of the hub without the loop, the decoder
`d_(N^v)` on the vacuum ribbon `r` with its leg `ℓd`, the corner `(ℓd; a → h)` of the decoder and the bare corner
`(ℓ₂; h → b)`. -/
def foldOut (s : Bool) (X : T.FoldedExtraction) (ω ℓ₂ u vo r ℓd h a b : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) :
    List MacroVertex :=
  O.map (renameNode (loopRename u vo)) ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),decoderNode (X.vacDecoder ω) r ℓd,
    cornerNode (T.L.corner s) ℓd a h,cornerNode (T.L.corner s) ℓ₂ h b]

/-- **The fold of the petal** (Lemma 14.11): the region replacement, then the new vacuum ribbon `rs` renamed back to
`r`. -/
def petalFold (m : Macro) (s : Bool) (X : T.FoldedExtraction) (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ)
    (X₁ X₂ IO : List ℕ) (O : List MacroVertex) : Macro :=
  (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).rename (Equiv.swap r rs)


/-- The port list of the fold region, in closed form. -/
theorem portList_foldRegion (s : Bool) (ω ℓ₁ ℓ₂ la u vo r a b : ℕ) (X₁ X₂ : List ℕ) (O : List MacroVertex) :
    portList (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O) =
      (ℓ₁ :: ℓ₂ :: (X₁ ++ la :: X₂)) ++ [r] ++ [ℓ₂,a,b] ++ [la,vo,ℓ₁,u] ++ portList O := by
  simp only [foldRegion,portList_append,portList_cons,ports_copyNode,vacuumNode,cornerNode,stripNode,List.map_cons,
    List.map_nil]
  simp [portList,List.append_assoc]

/-- The port list of renamed nodes is the renamed port list. -/
theorem portList_map_renameNode (σ : ℕ → ℕ) (O : List MacroVertex) :
    portList (O.map (renameNode σ)) = (portList O).map σ := by
  simp [portList,renameNode,List.map_flatMap,List.flatMap_map,Function.comp_def]

/-- The port list of the new region of the fold, in closed form. -/
theorem portList_foldNew (s : Bool) (X : T.FoldedExtraction) (ω ℓ₂ u vo r rs ℓd h a b : ℕ) (X₁ X₂ : List ℕ)
    (O : List MacroVertex) :
    portList (T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O) =
      (portList O).map (foldRename u vo r rs) ++ ((ℓ₂ :: (X₁ ++ X₂)) ++ [rs,ℓd] ++ [ℓd,a,h] ++ [ℓ₂,h,b]) := by
  simp only [foldNew,portList_append,portList_map_renameNode,portList_cons,ports_copyNode,decoderNode,cornerNode,
    List.map_cons,List.map_nil]
  simp [portList,List.append_assoc]


/-- **The fold of the petal as a region replacement** (Lemma 14.11): value, well-formedness, nodes and words. The
interior `O` has internal ribbons `IO` and exactly the two outer ports `u` (on the loop strip) and `r` (on the vacuum), and
it is natural for the passage of the strand of the hub as a map from `r` to `u` (Lemma 14.11, `ψ' = L ω_N`). -/
theorem petalFoldRaw_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (X : T.FoldedExtraction) (ω : ℕ)
    (hω : ω ∈ T.vacua s) (ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst)
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wr : macroWord m r = [(X.vacLetter ω,true)]) (wu : macroWord m u = Y) (wvo : macroWord m vo = Y)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)])
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass s) [(X.vacLetter ω,true)] Y
      (fun y x => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c u y) r x))) :
    macroDenote T.alphabet m =
        (X.vacScale ω : K) * macroDenote T.alphabet (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) ∧
      (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).WellFormed ∧
      (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.2.Perm
        (Z ++ T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O) ∧
      (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).1 = m.1 ∧
      (∀ e, e ∈ (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,r] ++ ([u] ++ IO)) ∨ e ∈ [rs] ++ IO ++ [ℓd,h]) ∧
      (∀ e, macroWord (T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) e =
        if e ∈ [ℓ₁,la,r,u] then m.1.word 0 else if e = rs then macroWord m r else if e = ℓd then macroWord m ℓ₁
        else if e = h then macroWord m a else macroWord m e) := by
  set R := T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O with hR
  set R' := T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O with hR'
  set I := [ℓ₁,la,r] ++ ([u] ++ IO) with hI
  set fresh := [(rs,m.address r)] ++ IO.map (fun e => (e,m.address e)) ++ [(ℓd,m.address ℓ₁),(h,m.address a)] with hfresh
  set m' := T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O with hm'
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have cntO := List.perm_iff_count.mp oPorts
  have ioNe : ∀ e ∈ IO, ∀ x ∈ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b], e ≠ x := fun e he x hx h' => ioApart e he (h' ▸ hx)
  have freshMap : fresh.map Prod.fst = [rs] ++ IO ++ [ℓd,h] := by simp [hfresh,Function.comp_def]
  have inPorts : ∀ x ∈ I, x ∈ portList R := by
    intro x hx
    rw [hR,portList_foldRegion]
    simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (h' | h' | h') | h' | h'
    · simp [h']
    · simp [h']
    · simp [h']
    · simp [h']
    · exact List.mem_append_right _ (oPorts.symm.subset (List.mem_append_left _ h'))
  -- the counts of the ports
  have Bd := (ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo]
  have portsR : (portList R).Perm (I ++ (I ++ ((ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo]))) := by
    rw [hR,portList_foldRegion,List.perm_iff_count]; intro x
    have := cntO x
    simp only [hI,List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have σO : ((portList O).map (foldRename u vo r rs)).Perm (IO ++ (IO ++ [vo,rs])) := by
    refine (oPorts.map _).trans (List.Perm.of_eq ?_)
    have fix : ∀ e ∈ IO, foldRename u vo r rs e = e := fun e he => by
      simp [foldRename,ioNe e he u (by simp),ioNe e he r (by simp)]
    have ur : u ≠ r := fun e => by simp [e] at distinct
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_congr_left fix,List.map_id']
    simp [foldRename,Ne.symm ur]
  have portsR' : (portList R').Perm (fresh.map Prod.fst ++ (fresh.map Prod.fst ++
      ((ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo]))) := by
    rw [hR',portList_foldNew,freshMap,List.perm_iff_count]; intro x
    have := List.perm_iff_count.mp σO x
    simp only [List.count_append,List.count_cons,List.count_nil] at this ⊢
    omega
  have ndI : I.Nodup := by
    have ndFirst : [ℓ₁,la,r,u].Nodup :=
      distinct.sublist (List.sublist_append_left [ℓ₁,la,r,u] [ℓd,h,rs,vo,ℓ₂,a,b])
    have e : I = [ℓ₁,la,r,u] ++ IO := by simp [hI]
    rw [e]
    refine List.nodup_append.mpr ⟨ndFirst,ioNd,fun x hx y hy he => ?_⟩
    subst he
    exact ioNe x hy x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hx ⊢; rcases hx with h' | h' | h' | h' <;>
      simp [h']) rfl
  have ndFresh : (fresh.map Prod.fst).Nodup := by
    rw [freshMap]
    have nd3 : [rs,ℓd,h].Nodup := by
      refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,List.nodup_singleton _⟩⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro (h' | h') <;> simp [h'] at distinct
      · simp only [List.mem_singleton]; intro h'; simp [h'] at distinct
    have p : ([rs] ++ IO ++ [ℓd,h]).Perm (IO ++ [rs,ℓd,h]) := by
      rw [List.perm_iff_count]; intro v
      simp only [List.count_append,List.count_cons,List.count_nil]; omega
    refine p.nodup_iff.mpr (List.nodup_append.mpr ⟨ioNd,nd3,fun x hx y hy he => ?_⟩)
    subst he
    exact ioNe x hx x (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hy ⊢; rcases hy with h' | h' | h' <;>
      simp [h']) rfl
  have bdMem : ∀ x ∈ (ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo], x ∈ X₁ ++ X₂ ∨ x = ℓ₂ ∨ x = a ∨ x = b ∨ x = vo := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (h' | h' | h') | (h' | h' | h')
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inl h')
    · exact Or.inl (List.mem_append.mpr h')
    · exact Or.inr (Or.inr (Or.inl h'))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  have IBd : ∀ x ∈ I, x ∉ (ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo] := by
    intro x hx hb
    simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases bdMem x hb with h₁ | h₁ | h₁ | h₁ | h₁
    · rcases hx with (h' | h' | h') | h' | h'
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).2 h'
    · rcases hx with (h' | h' | h') | h' | h' <;> (try rw [h'] at h₁) <;> (try simp [h₁] at distinct)
      exact ioNe x h' ℓ₂ (by simp) h₁
    · rcases hx with (h' | h' | h') | h' | h' <;> (try rw [h'] at h₁) <;> (try simp [h₁] at distinct)
      exact ioNe x h' a (by simp) h₁
    · rcases hx with (h' | h' | h') | h' | h' <;> (try rw [h'] at h₁) <;> (try simp [h₁] at distinct)
      exact ioNe x h' b (by simp) h₁
    · rcases hx with (h' | h' | h') | h' | h' <;> (try rw [h'] at h₁) <;> (try simp [h₁] at distinct)
      exact ioNe x h' vo (by simp) h₁
  have FBd : ∀ x ∈ fresh.map Prod.fst, x ∉ (ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo] := by
    rw [freshMap]
    intro x hx hb
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases bdMem x hb with h₁ | h₁ | h₁ | h₁ | h₁
    · rcases hx with (h' | h') | h' | h'
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).2 h'
      · exact (apart x h₁).1 (by simp [h'])
      · exact (apart x h₁).1 (by simp [h'])
    all_goals
      rcases hx with (h' | h') | h' | h'
      all_goals first
        | exact ioNe x h' _ (by simp) h₁
        | (rw [h'] at h₁; simp [h₁] at distinct)
  have freshOut' : ∀ e ∈ fresh.map Prod.fst, e ∈ m.2.1.map Prod.fst → e ∈ I := by
    rw [freshMap]
    intro e he hN
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with (h' | h') | h' | h'
    · exact absurd hN (h' ▸ freshOut rs (by simp))
    · simp [hI,h']
    · exact absurd hN (h' ▸ freshOut ℓd (by simp))
    · exact absurd hN (h' ▸ freshOut h (by simp))
  have addresses : ∀ q ∈ fresh, q.2 < m.1.length := by
    intro q hq
    simp only [hfresh,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at hq
    rcases hq with (rfl | ⟨e,he,rfl⟩) | rfl | rfl
    · exact m.address_lt wf r (regionPorts r (inPorts r (by simp [hI])))
    · exact m.address_lt wf e (regionPorts e (inPorts e (by simp [hI,he])))
    · exact m.address_lt wf ℓ₁ (regionPorts ℓ₁ (inPorts ℓ₁ (by simp [hI])))
    · exact m.address_lt wf a (regionPorts a (by rw [hR,portList_foldRegion]; simp))
  have recipes' : ∀ v ∈ R', ∀ recipe, v.1 = .inr recipe → recipe.Within m.1.length := by
    intro v hv recipe hr
    simp only [hR',foldNew,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with ⟨v₀,hv₀,rfl⟩ | (rfl | rfl | rfl | rfl)
    · exact wf.recipes v₀ (sub.subset (by rw [hR]; simp [foldRegion,hv₀])) recipe hr
    · simp [copyNode] at hr
    · simp [decoderNode] at hr
    · simp [cornerNode] at hr
    · simp [cornerNode] at hr
  have wf' : m'.WellFormed :=
    Macro.wellFormed_replaceRegion_ports m wf R R' I fresh sub _ portsR portsR' ndI ndFresh IBd FBd freshOut' addresses
      recipes'
  have count2 : ∀ x ∈ I, (portList R).count x = 2 := by
    intro x hx
    rw [List.perm_iff_count.mp portsR x,List.count_append (l₁ := I),List.count_append (l₁ := I),
      List.count_eq_one_of_mem ndI hx,List.count_eq_zero_of_not_mem (IBd x hx)]
  have m'fresh : ∀ e q, (e,q) ∈ fresh → macroWord (m.replaceRegion R R' I fresh) e = m.1.word q := fun e q hq =>
    macroWord_replaceRegion_fresh m R R' I fresh ndFresh e q hq
      (fun hN => freshOut' e (List.mem_map_of_mem (f := Prod.fst) hq) hN)
  have namesRaw : ∀ e, e ∈ m'.2.1.map Prod.fst ↔ (e ∈ m.2.1.map Prod.fst ∧ e ∉ I) ∨ e ∈ [rs] ++ IO ++ [ℓd,h] := by
    intro e
    rw [← freshMap]
    exact mem_names_replaceRegion m R R' I fresh e
  have wordsRaw : ∀ e, macroWord m' e = if e ∈ [ℓ₁,la,r,u] then m.1.word 0 else if e = rs then macroWord m r
      else if e = ℓd then macroWord m ℓ₁ else if e = h then macroWord m a else macroWord m e := by
    intro e
    show macroWord (m.replaceRegion R R' I fresh) e = _
    by_cases e4 : e ∈ [ℓ₁,la,r,u]
    · simp only [e4,↓reduceIte]
      have eI : e ∈ I := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at e4
        rcases e4 with h' | h' | h' | h' <;> simp [hI,h']
      have eF : e ∉ fresh.map Prod.fst := by
        rw [freshMap]
        simp only [List.mem_cons,List.not_mem_nil,or_false] at e4
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
        rintro ((h' | h') | h' | h')
        · rcases e4 with h'' | h'' | h'' | h'' <;> (rw [h''] at h'; simp [h'] at distinct)
        · rcases e4 with h'' | h'' | h'' | h'' <;> (rw [h''] at h'; exact ioApart _ h' (by simp))
        · rcases e4 with h'' | h'' | h'' | h'' <;> (rw [h''] at h'; simp [h'] at distinct)
        · rcases e4 with h'' | h'' | h'' | h'' <;> (rw [h''] at h'; simp [h'] at distinct)
      unfold macroWord Macro.replaceRegion
      simp only
      rw [lookup_append_of_none _ _ e ?_,lookup_eq_none_of_not_mem _ e eF]
      · rfl
      · refine lookup_eq_none_of_not_mem _ e fun hm => ?_
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
        have := (List.mem_filter.mp hq).2
        simp only [decide_eq_true_eq] at this
        exact this eI
    · simp only [e4,↓reduceIte]
      by_cases ers : e = rs
      · simp only [ers,↓reduceIte]
        rw [m'fresh rs (m.address r) (by simp [hfresh])]; rfl
      · by_cases eld : e = ℓd
        · have : ℓd ≠ rs := fun e => by simp [e] at distinct
          simp only [eld,this,↓reduceIte]
          rw [m'fresh ℓd (m.address ℓ₁) (by simp [hfresh])]; rfl
        · by_cases eh : e = h
          · have e1 : h ≠ rs := fun e => by simp [e] at distinct
            have e2 : h ≠ ℓd := fun e => by simp [e] at distinct
            simp only [eh,e1,e2,↓reduceIte]
            rw [m'fresh h (m.address a) (by simp [hfresh])]; rfl
          · simp only [ers,eld,eh,↓reduceIte]
            by_cases eIO : e ∈ IO
            · rw [m'fresh e (m.address e) (by simp [hfresh,eIO])]; rfl
            · have eI : e ∉ I := by
                simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at e4
                simp only [hI,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
                exact ⟨⟨e4.1,e4.2.1,e4.2.2.1⟩,e4.2.2.2,eIO⟩
              have eF : e ∉ fresh.map Prod.fst := by
                rw [freshMap]
                simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
                exact ⟨⟨ers,eIO⟩,eld,eh⟩
              exact macroWord_replaceRegion m R R' I fresh e eI eF
  refine ⟨?_,wf',Macro.replaceRegion_nodes m R R' I fresh Z hn,rfl,namesRaw,wordsRaw⟩
  refine macroDenote_replaceRegion T.alphabet m R R' I fresh _ sub wf.names
    (fun x hx => regionPorts x (inPorts x hx)) ndI freshOut' ndFresh
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun hI' => eraseAll_away m wf R sub p.1 (count2 p.1 hI') v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  -- one word function for both sides
  set W : ℕ → Word := fun e => if e = rs then macroWord m r else if e = ℓd then macroWord m ℓ₁
    else if e = h then macroWord m a else macroWord m e with hW
  have Wold : ∀ e ∈ m.2.1.map Prod.fst, W e = macroWord m e := by
    intro e he
    have e1 : e ≠ rs := fun h' => freshOut rs (by simp) (h' ▸ he)
    have e2 : e ≠ ℓd := fun h' => freshOut ℓd (by simp) (h' ▸ he)
    have e3 : e ≠ h := fun h' => freshOut h (by simp) (h' ▸ he)
    simp [hW,e1,e2,e3]
  have left : regionValue T.alphabet m.1 (macroWord m) I R c = regionValue T.alphabet m.1 W I R c := by
    refine (regionValue_congr_word T.alphabet m.1 _ _ I R (fun e he => ?_) c)
    rcases he with he | he
    · exact (Wold e (regionPorts e (inPorts e he))).symm
    · exact (Wold e (regionPorts e he)).symm
  have right : regionValue T.alphabet m.1 (macroWord (m.replaceRegion R R' I fresh)) (fresh.map Prod.fst) R' c =
      regionValue T.alphabet m.1 W (fresh.map Prod.fst) R' c := by
    refine regionValue_congr_word T.alphabet m.1 _ _ _ R' (fun e he => ?_) c
    by_cases hf : e ∈ fresh.map Prod.fst
    · rw [freshMap] at hf
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hf
      rcases hf with (h' | h') | h' | h'
      · rw [h',m'fresh rs (m.address r) (by simp [hfresh])]; simp [hW]; rfl
      · rw [m'fresh e (m.address e) (by simp [hfresh,h'])]
        have := Wold e (regionPorts e (inPorts e (by simp [hI,h'])))
        rw [this]; rfl
      · rw [h',m'fresh ℓd (m.address ℓ₁) (by simp [hfresh])]
        have e1 : ℓd ≠ rs := fun e => by simp [e] at distinct
        simp [hW,e1]; rfl
      · rw [h',m'fresh h (m.address a) (by simp [hfresh])]
        have e1 : h ≠ rs := fun e => by simp [e] at distinct
        have e2 : h ≠ ℓd := fun e => by simp [e] at distinct
        simp [hW,e1,e2]; rfl
    · rcases he with he | he
      · exact absurd he hf
      · rw [hR',portList_foldNew] at he
        have hb : e ∈ (ℓ₂ :: ℓ₂ :: (X₁ ++ X₂)) ++ [a,b,vo] := by
          have := List.perm_iff_count.mp portsR' e
          have pos : 0 < (portList R').count e := List.count_pos_iff.mpr (by rw [hR',portList_foldNew]; exact he)
          rw [List.count_append,List.count_append,List.count_eq_zero_of_not_mem hf] at this
          exact List.count_pos_iff.mp (by omega)
        have hI' : e ∉ I := fun h' => IBd e h' hb
        have eN : e ∈ m.2.1.map Prod.fst := by
          rcases bdMem e hb with h₁ | h₁ | h₁ | h₁ | h₁
          · exact regionPorts e (by rw [hR,portList_foldRegion]; rcases List.mem_append.mp h₁ with h₂ | h₂ <;> simp [h₂])
          all_goals exact regionPorts e (by rw [hR,portList_foldRegion]; simp [h₁])
        rw [macroWord_replaceRegion m R R' I fresh e hI' hf,Wold e eN]
  rw [left,right,freshMap]
  have vW : ∀ e, e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) → Valid T.alphabet.dim (W e) (c e) := by
    intro e he
    rw [Wold e (List.mem_filter.mp he).1]
    exact valid e he
  have inFilter : ∀ e ∈ portList R, e ∉ I → e ∈ (m.2.1.map Prod.fst).filter (fun e => decide (e ∉ I)) := fun e he hI' =>
    List.mem_filter.mpr ⟨regionPorts e he,by simpa using hI'⟩
  have ℓ₂R : ℓ₂ ∈ portList R := by rw [hR,portList_foldRegion]; simp
  have voR : vo ∈ portList R := by rw [hR,portList_foldRegion]; simp
  have aR : a ∈ portList R := by rw [hR,portList_foldRegion]; simp
  have bR : b ∈ portList R := by rw [hR,portList_foldRegion]; simp
  have notI : ∀ e ∈ [ℓ₂,vo,a,b], e ∉ I := fun e he h' => IBd e h' (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp)
  have WI : ∀ e ∈ m.2.1.map Prod.fst, W e = macroWord m e := Wold
  exact T.foldLoop_region s X ω hω m.1 W ℓ₁ ℓ₂ la u vo r rs ℓd h a b X₁ X₂ IO O Y distinct apart ioApart ioNd
    (fun e he => by
      have := oPorts.subset he
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h'))
    (by rw [WI ℓ₁ (regionPorts ℓ₁ (inPorts ℓ₁ (by simp [hI])))]; exact w₁)
    (by rw [WI la (regionPorts la (inPorts la (by simp [hI])))]; exact wla)
    (by rw [WI ℓ₂ (regionPorts ℓ₂ ℓ₂R)]; exact w₂)
    (by have e1 : ℓd ≠ rs := fun e => by simp [e] at distinct
        simp [hW,e1]; exact w₁)
    (by rw [WI r (regionPorts r (inPorts r (by simp [hI])))]; exact wr)
    (by simp [hW]; exact wr)
    (by rw [WI u (regionPorts u (inPorts u (by simp [hI])))]; exact wu)
    (by rw [WI vo (regionPorts vo voR)]; exact wvo) oldY
    (by rw [WI a (regionPorts a aR)]; exact wa)
    (by rw [WI b (regionPorts b bR)]; exact wb)
    (by have e1 : h ≠ rs := fun e => by simp [e] at distinct
        have e2 : h ≠ ℓd := fun e => by simp [e] at distinct
        simp [hW,e1,e2]; exact wa)
    (fun c' => by
      have eq : (fun y x => regionValue T.alphabet m.1 W IO O (Function.update (Function.update c' u y) r x)) =
          (fun y x => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c' u y) r x)) := by
        funext y x
        refine regionValue_congr_word T.alphabet m.1 _ _ IO O (fun e he => ?_) _
        rcases he with he | he
        · exact Wold e (regionPorts e (inPorts e (by simp [hI,he])))
        · exact Wold e (regionPorts e (by rw [hR,portList_foldRegion]; exact List.mem_append_right _ he))
      rw [eq]; exact natural c')
    c (vW ℓ₂ (inFilter ℓ₂ ℓ₂R (notI ℓ₂ (by simp)))) (vW vo (inFilter vo voR (notI vo (by simp))))
    (vW a (inFilter a aR (notI a (by simp)))) (vW b (inFilter b bR (notI b (by simp))))

/-- **The nodes of the fold of the petal** (Lemma 14.11): the rest `Z` of the drawing is kept, and the region is
replaced by the nodes `foldOut`. -/
theorem petalFold_nodes (m : Macro) (wf : m.WellFormed) (s : Bool) (X : T.FoldedExtraction)
    (ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b])
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst) :
    (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.2.Perm
      (Z ++ T.foldOut s X ω ℓ₂ u vo r ℓd h a b X₁ X₂ O) := by
  set R := T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O with hR
  have rrs : r ≠ rs := fun e => by simp [e] at distinct
  have ℓ₁r : ℓ₁ ≠ r := fun e => by simp [e] at distinct
  have lar : la ≠ r := fun e => by simp [e] at distinct
  have ur : u ≠ r := fun e => by simp [e] at distinct
  have ℓdr : ℓd ≠ r := fun e => by simp [e] at distinct
  have hr : h ≠ r := fun e => by simp [e] at distinct
  have vor : vo ≠ r := fun e => by simp [e] at distinct
  have ℓ₂r : ℓ₂ ≠ r := fun e => by simp [e] at distinct
  have ar : a ≠ r := fun e => by simp [e] at distinct
  have br : b ≠ r := fun e => by simp [e] at distinct
  have ℓdrs : ℓd ≠ rs := fun e => by simp [e] at distinct
  have hrs : h ≠ rs := fun e => by simp [e] at distinct
  have vors : vo ≠ rs := fun e => by simp [e] at distinct
  have ℓ₂rs : ℓ₂ ≠ rs := fun e => by simp [e] at distinct
  have ars : a ≠ rs := fun e => by simp [e] at distinct
  have brs : b ≠ rs := fun e => by simp [e] at distinct
  have rIO : r ∉ IO := fun h' => ioApart r h' (by simp)
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have rsN : rs ∉ m.2.1.map Prod.fst := freshOut rs (by simp)
  -- a node apart from `r` and `rs` is kept by the renaming
  have rnSelf : ∀ v : MacroVertex, (∀ p ∈ v.2, p.1 ≠ r ∧ p.1 ≠ rs) → renameNode (Equiv.swap r rs) v = v := by
    intro v hv
    unfold renameNode
    obtain ⟨l,ps⟩ := v
    simp only [Prod.mk.injEq,true_and]
    conv_rhs => rw [← List.map_id ps]
    exact List.map_congr_left fun p hp => by rw [Equiv.swap_apply_of_ne_of_ne (hv p hp).1 (hv p hp).2]; rfl
  -- the rest does not meet `r` (both ends in the region) nor `rs` (new)
  have countR : (portList R).count r = 2 := by
    have hO := List.perm_iff_count.mp oPorts r
    have rX₁ : r ∉ X₁ := fun h' => (apart r (List.mem_append_left _ h')).1 (by simp)
    have rX₂ : r ∉ X₂ := fun h' => (apart r (List.mem_append_right _ h')).1 (by simp)
    rw [hR,portList_foldRegion]
    simp only [List.count_append,List.count_cons,List.count_nil,List.count_eq_zero_of_not_mem rIO,
      List.count_eq_zero_of_not_mem rX₁,List.count_eq_zero_of_not_mem rX₂,beq_iff_eq] at hO ⊢
    simp [ℓ₁r,lar,ur,vor,ℓ₂r,ar,br] at hO ⊢
    omega
  have zFix : ∀ v ∈ Z, ∀ p ∈ v.2, p.1 ≠ r ∧ p.1 ≠ rs := by
    intro v hv p hp
    have hvE : v ∈ eraseAll m.2.2 R := by
      have := eraseAll_perm R hn
      rw [eraseAll_append_left] at this
      exact this.symm.subset hv
    refine ⟨fun e => eraseAll_away m wf R sub r countR v hvE (by rw [← e]; exact List.mem_map_of_mem hp),
      fun e => rsN ?_⟩
    rw [← e]
    exact wf.ports v (hn.symm.subset (List.mem_append_right _ hv)) p hp
  have rnZ : Z.map (renameNode (Equiv.swap r rs)) = Z := by
    conv_rhs => rw [← List.map_id Z]
    exact List.map_congr_left fun v hv => rnSelf v (zFix v hv)
  have rnNew : (T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O).map (renameNode (Equiv.swap r rs)) =
      T.foldOut s X ω ℓ₂ u vo r ℓd h a b X₁ X₂ O := by
    simp only [foldNew,foldOut,List.map_append,List.map_map,List.map_cons,List.map_nil]
    congr 1
    · refine List.map_congr_left fun v hv => ?_
      simp only [Function.comp_apply,renameNode,List.map_map,Prod.mk.injEq,true_and]
      refine List.map_congr_left fun p hp => ?_
      have pO : p.1 ∈ portList O := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
      have := oPorts.subset pO
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at this
      simp only [Function.comp_apply,Prod.mk.injEq,and_true]
      have io : ∀ e ∈ IO, Equiv.swap r rs (foldRename u vo r rs e) = loopRename u vo e := by
        intro e he
        have e1 : e ≠ u := fun h' => ioApart e he (by simp [h'])
        have e2 : e ≠ r := fun h' => ioApart e he (by simp [h'])
        have e3 : e ≠ rs := fun h' => ioApart e he (by simp [h'])
        simp only [foldRename,loopRename,e1,e2,↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne e2 e3
      rcases this with h' | h' | h' | h'
      · exact io _ h'
      · exact io _ h'
      · rw [h']
        simp only [foldRename,loopRename,↓reduceIte]
        exact Equiv.swap_apply_of_ne_of_ne vor vors
      · rw [h']
        simp only [foldRename,loopRename,Ne.symm ur,↓reduceIte]
        exact Equiv.swap_apply_right r rs
    · have cp : renameNode (Equiv.swap r rs) (copyNode T.L (ℓ₂ :: (X₁ ++ X₂))) = copyNode T.L (ℓ₂ :: (X₁ ++ X₂)) := by
        refine rnSelf _ fun p hp => ?_
        simp only [copyNode,List.mem_map] at hp
        obtain ⟨x,hx,rfl⟩ := hp
        rcases List.mem_cons.mp hx with hx | hx
        · rw [hx]; exact ⟨ℓ₂r,ℓ₂rs⟩
        · exact ⟨fun e => (apart x hx).1 (by rw [show x = r from e]; simp),
            fun e => (apart x hx).1 (by rw [show x = rs from e]; simp)⟩
      have dc : renameNode (Equiv.swap r rs) (decoderNode (X.vacDecoder ω) rs ℓd) =
          decoderNode (X.vacDecoder ω) r ℓd := by
        simp only [renameNode,decoderNode,List.map_cons,List.map_nil,Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne ℓdr ℓdrs]
      have c₁ : renameNode (Equiv.swap r rs) (cornerNode (T.L.corner s) ℓd a h) = cornerNode (T.L.corner s) ℓd a h := by
        refine rnSelf _ fun p hp => ?_
        simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨ℓdr,ℓdrs⟩
        · exact ⟨ar,ars⟩
        · exact ⟨hr,hrs⟩
      have c₂ : renameNode (Equiv.swap r rs) (cornerNode (T.L.corner s) ℓ₂ h b) = cornerNode (T.L.corner s) ℓ₂ h b := by
        refine rnSelf _ fun p hp => ?_
        simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨ℓ₂r,ℓ₂rs⟩
        · exact ⟨hr,hrs⟩
        · exact ⟨br,brs⟩
      rw [cp,dc,c₁,c₂]
  have nodes' := Macro.replaceRegion_nodes m R (T.foldNew s X ω ℓ₂ u vo r rs ℓd h a b X₁ X₂ O)
    ([ℓ₁,la,r] ++ ([u] ++ IO))
    ([(rs,m.address r)] ++ IO.map (fun e => (e,m.address e)) ++ [(ℓd,m.address ℓ₁),(h,m.address a)]) Z hn
  show ((T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.2.map (renameNode (Equiv.swap r rs))).Perm _
  refine (nodes'.map _).trans (List.Perm.of_eq ?_)
  rw [List.map_append,rnZ,rnNew]

/-- **The fold of the petal** (Lemma 14.11): value `d_Q^(1/2)`-scaled, well-formedness, nodes, ribbons and words. The
rest `Z` of the drawing is kept; the interior `O` reads the outer ribbon `vo` of the loop strip in place of its loop
ribbon `u`; the decoder reads the vacuum ribbon `r`; the ribbons `ℓ₁`, `la`, `u` of the loop leave and the leg `ℓd` of the
decoder and the host ribbon `h` between the two corners enter. -/
theorem petalFold_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (X : T.FoldedExtraction) (ω : ℕ)
    (hω : ω ∈ T.vacua s) (ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ X₂ IO : List ℕ) (O Z : List MacroVertex) (Y : Word)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst)
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wr : macroWord m r = [(X.vacLetter ω,true)]) (wu : macroWord m u = Y) (wvo : macroWord m vo = Y)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)])
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass s) [(X.vacLetter ω,true)] Y
      (fun y x => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c u y) r x))) :
    macroDenote T.alphabet m =
        (X.vacScale ω : K) * macroDenote T.alphabet (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) ∧
      (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).WellFormed ∧
      (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.2.Perm
        (Z ++ T.foldOut s X ω ℓ₂ u vo r ℓd h a b X₁ X₂ O) ∧
      (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).1 = m.1 ∧
      (∀ e, e ∈ (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O).2.1.map Prod.fst ↔
        (e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,la,u]) ∨ e = ℓd ∨ e = h) ∧
      (∀ e, e ∉ [ℓ₁,la,u,ℓd,h] → macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) e =
        macroWord m e) ∧
      macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) ℓd = macroWord m ℓ₁ ∧
      macroWord (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) h = macroWord m a := by
  obtain ⟨val,wf',nodes',ws',names',words'⟩ := T.petalFoldRaw_spec m wf s X ω hω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂
    IO O Z Y hn distinct apart ioApart ioNd oPorts freshOut w₁ wla w₂ wr wu wvo oldY wa wb natural
  set raw := T.petalFoldRaw m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O with hraw
  have foldEq : T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O = raw.rename (Equiv.swap r rs) := rfl
  rw [foldEq]
  set R := T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O with hR
  -- the names of the region apart from `r` and `rs`
  have rrs : r ≠ rs := fun e => by simp [e] at distinct
  have ℓ₁r : ℓ₁ ≠ r := fun e => by simp [e] at distinct
  have lar : la ≠ r := fun e => by simp [e] at distinct
  have ur : u ≠ r := fun e => by simp [e] at distinct
  have ℓdr : ℓd ≠ r := fun e => by simp [e] at distinct
  have hr : h ≠ r := fun e => by simp [e] at distinct
  have vor : vo ≠ r := fun e => by simp [e] at distinct
  have ℓ₂r : ℓ₂ ≠ r := fun e => by simp [e] at distinct
  have ar : a ≠ r := fun e => by simp [e] at distinct
  have br : b ≠ r := fun e => by simp [e] at distinct
  have ℓ₁rs : ℓ₁ ≠ rs := fun e => by simp [e] at distinct
  have lars : la ≠ rs := fun e => by simp [e] at distinct
  have urs : u ≠ rs := fun e => by simp [e] at distinct
  have ℓdrs : ℓd ≠ rs := fun e => by simp [e] at distinct
  have hrs : h ≠ rs := fun e => by simp [e] at distinct
  have vors : vo ≠ rs := fun e => by simp [e] at distinct
  have ℓ₂rs : ℓ₂ ≠ rs := fun e => by simp [e] at distinct
  have ars : a ≠ rs := fun e => by simp [e] at distinct
  have brs : b ≠ rs := fun e => by simp [e] at distinct
  have ℓdℓ₁ : ℓd ≠ ℓ₁ := fun e => by simp [e] at distinct
  have ℓdla : ℓd ≠ la := fun e => by simp [e] at distinct
  have ℓdu : ℓd ≠ u := fun e => by simp [e] at distinct
  have hℓ₁ : h ≠ ℓ₁ := fun e => by simp [e] at distinct
  have hla : h ≠ la := fun e => by simp [e] at distinct
  have hu : h ≠ u := fun e => by simp [e] at distinct
  have hℓd : h ≠ ℓd := fun e => by simp [e] at distinct
  have rIO : r ∉ IO := fun h' => ioApart r h' (by simp)
  have rsIO : rs ∉ IO := fun h' => ioApart rs h' (by simp)
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have rN : r ∈ m.2.1.map Prod.fst := m.portList_mem wf sub (by rw [hR,portList_foldRegion]; simp)
  have rsN : rs ∉ m.2.1.map Prod.fst := freshOut rs (by simp)
  -- the names and words after the renaming
  have memSwap : ∀ (L : List ℕ) (e : ℕ), e ∈ L.map (Equiv.swap r rs) ↔ Equiv.swap r rs e ∈ L := by
    intro L e
    constructor
    · intro he
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
      rwa [Equiv.swap_apply_self]
    · intro he
      exact List.mem_map.mpr ⟨_,he,Equiv.swap_apply_self r rs e⟩
  have namesEq : (raw.rename (Equiv.swap r rs)).2.1.map Prod.fst = (raw.2.1.map Prod.fst).map (Equiv.swap r rs) := by
    simp [Macro.rename,Function.comp_def]
  have wordSwap : ∀ e, macroWord (raw.rename (Equiv.swap r rs)) e = macroWord raw (Equiv.swap r rs e) := by
    intro e
    have := macroWord_rename (Equiv.swap r rs).injective raw (Equiv.swap r rs e)
    rwa [Equiv.swap_apply_self] at this
  have ioN : ∀ e ∈ IO, e ∈ m.2.1.map Prod.fst := fun e he =>
    m.portList_mem wf sub (by
      rw [hR,portList_foldRegion]
      exact List.mem_append_right _ (oPorts.symm.subset (List.mem_append_left _ he)))
  refine ⟨?_,Macro.wellFormed_rename raw wf' _ (Equiv.swap r rs).injective,?_,ws',?_,?_,?_,?_⟩
  · rw [macroDenote_rename T.alphabet (Equiv.swap r rs).injective]
    exact val
  · exact T.petalFold_nodes m wf s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O Z hn distinct apart ioApart oPorts
      freshOut
  · intro e
    rw [namesEq,memSwap,names']
    by_cases er : e = r
    · rw [er,Equiv.swap_apply_left]
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro _
        exact Or.inl ⟨rN,by simp [Ne.symm ℓ₁r,Ne.symm lar,Ne.symm ur]⟩
      · intro _
        simp
    · by_cases ers : e = rs
      · rw [ers,Equiv.swap_apply_right]
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
        constructor
        · rintro (⟨-,hI⟩ | ((h' | h') | h' | h'))
          · exact absurd (by simp) hI
          · exact absurd h' rrs
          · exact absurd h' rIO
          · exact absurd h' (Ne.symm ℓdr)
          · exact absurd h' (Ne.symm hr)
        · rintro (⟨h',-⟩ | h' | h')
          · exact absurd h' rsN
          · exact absurd h' (Ne.symm ℓdrs)
          · exact absurd h' (Ne.symm hrs)
      · rw [Equiv.swap_apply_of_ne_of_ne er ers]
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
        constructor
        · rintro (⟨hN,⟨e1,e2,e3⟩,e4,eIO⟩ | ((h' | h') | h' | h'))
          · exact Or.inl ⟨hN,e1,e2,e4⟩
          · exact absurd h' ers
          · exact Or.inl ⟨ioN e h',fun h'' => ioApart e h' (by simp [h'']),fun h'' => ioApart e h' (by simp [h'']),
              fun h'' => ioApart e h' (by simp [h''])⟩
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr h')
        · rintro (⟨hN,e1,e2,e4⟩ | h' | h')
          · by_cases eIO : e ∈ IO
            · exact Or.inr (Or.inl (Or.inr eIO))
            · exact Or.inl ⟨hN,⟨e1,e2,er⟩,e4,eIO⟩
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr h'))
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at he
    obtain ⟨e1,e2,e3,e4,e5⟩ := he
    rw [wordSwap,words']
    by_cases er : e = r
    · rw [er,Equiv.swap_apply_left]
      simp only [List.mem_cons,List.not_mem_nil,or_false,Ne.symm ℓ₁rs,Ne.symm lars,Ne.symm rrs,Ne.symm urs,
        or_self,↓reduceIte]
    · by_cases ers : e = rs
      · rw [ers,Equiv.swap_apply_right]
        simp only [List.mem_cons,List.not_mem_nil,or_false,true_or,or_true,↓reduceIte]
        unfold macroWord
        rw [lookup_eq_none_of_not_mem _ rs rsN]
        rfl
      · rw [Equiv.swap_apply_of_ne_of_ne er ers]
        simp only [List.mem_cons,List.not_mem_nil,or_false,e1,e2,er,e3,ers,e4,e5,or_self,↓reduceIte]
  · rw [wordSwap,Equiv.swap_apply_of_ne_of_ne ℓdr ℓdrs,words']
    simp only [List.mem_cons,List.not_mem_nil,or_false,ℓdℓ₁,ℓdla,ℓdr,ℓdu,ℓdrs,or_self,↓reduceIte]
  · rw [wordSwap,Equiv.swap_apply_of_ne_of_ne hr hrs,words']
    simp only [List.mem_cons,List.not_mem_nil,or_false,hℓ₁,hla,hr,hu,hrs,hℓd,or_self,↓reduceIte]

/-- **The fold of the petal keeps the typing of the route** (Lemma 14.34): the rest of the drawing and the
interior are carried (the interior reads the word `Y` of its loop ribbon on the outer ribbon `vo`), the COPY node and
the two corners are physical coupons of list `1`, and the decoder of the vacuum is written at its type `[Nᵛ, A]`, its
input on the vacuum ribbon and its leg on the strand (`vacDec`, Section 14). -/
theorem petalFold_typed (R : RouteTyping) (one : T.PhysicalOne R) (m : Macro) (wf : m.WellFormed) (s : Bool)
    (X : T.FoldedExtraction) (ω : ℕ) (hω : ω ∈ T.vacua s) (ℓ₁ ℓ₂ la u vo r a b rs ℓd h : ℕ) (X₁ X₂ IO : List ℕ)
    (O Z : List MacroVertex) (Y : Word)
    (hn : m.2.2.Perm (T.foldRegion s ω ℓ₁ ℓ₂ la u vo r a b X₁ X₂ O ++ Z))
    (distinct : [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b].Nodup)
    (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,la,r,u,ℓd,h,rs] ∧ e ∉ IO)
    (ioApart : ∀ e ∈ IO, e ∉ [ℓ₁,la,r,u,ℓd,h,rs,vo,ℓ₂,a,b]) (ioNd : IO.Nodup)
    (oPorts : (portList O).Perm (IO ++ (IO ++ [u,r])))
    (freshOut : ∀ e ∈ [rs,ℓd,h], e ∉ m.2.1.map Prod.fst)
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (wla : macroWord m la = [(T.L.strand s,false)])
    (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wr : macroWord m r = [(X.vacLetter ω,true)]) (wu : macroWord m u = Y) (wvo : macroWord m vo = Y)
    (oldY : ∀ x ∈ Y, x.1 ∈ T.oldLetters)
    (wa : macroWord m a = [(T.L.host,false)]) (wb : macroWord m b = [(T.L.host,false)])
    (natural : ∀ c : ℕ → List ℕ, IsNaturalMap T.old.dim T.q (T.pass s) [(X.vacLetter ω,true)] Y
      (fun y x => regionValue T.alphabet m.1 (macroWord m) IO O (Function.update (Function.update c u y) r x)))
    (vacDec : R.listOne (X.vacDecoder ω) = false →
      (([] : Word), [(X.vacLetter ω,true), (T.L.strand s,false)]) ∈ R.types (X.vacDecoder ω) ∧
        (X.vacDecoder ω ∈ T.oldLabels ∨ X.vacDecoder ω ∈ R.extraLabels)) :
    TypedStep T R m (T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O) := by
  obtain ⟨-,wf',nodes,ws,names,words,wℓd,-⟩ := T.petalFold_spec m wf s X ω hω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO
    O Z Y hn distinct apart ioApart ioNd oPorts freshOut w₁ wla w₂ wr wu wvo oldY wa wb natural
  set pf := T.petalFold m s X ω ℓ₁ ℓ₂ la u vo r a b rs ℓd h X₁ X₂ IO O with hpf
  have wrPf : macroWord pf r = [(X.vacLetter ω,true)] := by
    rw [words r fun hk => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
      rcases hk with h'' | h'' | h'' | h'' | h'' <;> (rw [h''] at distinct; simp at distinct)]
    exact wr
  have ℓdN : ℓd ∉ m.2.1.map Prod.fst := freshOut ℓd (by simp)
  have hN : h ∉ m.2.1.map Prod.fst := freshOut h (by simp)
  refine ⟨⟨[],by rw [ws]; simp⟩,fun v' hv' => ?_⟩
  rcases List.mem_append.mp (nodes.subset hv') with hZ | hNew
  · have hm : v' ∈ m.2.2 := hn.symm.subset (List.mem_append_right _ hZ)
    refine Or.inl ⟨v',hm,rfl,portWords_congr v' fun p hp => words p.1 ?_⟩
    have inM := wf.ports v' hm p hp
    have inPf := wf'.ports v' hv' p hp
    rcases (names p.1).mp inPf with ⟨-,hk⟩ | e | e
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hk ⊢
      exact ⟨hk.1,hk.2.1,hk.2.2,fun e => ℓdN (e ▸ inM),fun e => hN (e ▸ inM)⟩
    · exact absurd (e ▸ inM) ℓdN
    · exact absurd (e ▸ inM) hN
  · simp only [foldOut,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at hNew
    rcases hNew with ⟨v,hv,rfl⟩ | rfl | rfl | rfl | rfl
    · refine Or.inl ⟨v,hn.symm.subset (List.mem_append_left _ (by simp [foldRegion,hv])),rfl,?_⟩
      simp only [portWords,renameNode,List.flatMap_map]
      refine List.flatMap_congr fun p hp => ?_
      have key : macroWord pf (loopRename u vo p.1) = macroWord m p.1 := by
        have pO : p.1 ∈ portList O := List.mem_flatMap.mpr ⟨v,hv,List.mem_map_of_mem hp⟩
        have := oPorts.subset pO
        simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at this
        have io : ∀ e ∈ IO, macroWord pf (loopRename u vo e) = macroWord m e := by
          intro e he
          have e1 : e ≠ u := fun h' => ioApart e he (by simp [h'])
          simp only [loopRename,e1,↓reduceIte]
          refine words e fun hk => ioApart e he ?_
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hk ⊢
          rcases hk with h' | h' | h' | h' | h' <;> simp [h']
        rcases this with h' | h' | h' | h'
        · exact io _ h'
        · exact io _ h'
        · rw [h']
          simp only [loopRename,↓reduceIte]
          rw [words vo (fun hk => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
            rcases hk with h'' | h'' | h'' | h'' | h'' <;> (rw [h''] at distinct; simp at distinct)),wvo,wu]
        · rw [h']
          have ur : r ≠ u := fun e => by simp [e] at distinct
          simp only [loopRename,ur,↓reduceIte]
          exact words r fun hk => by
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
            rcases hk with h'' | h'' | h'' | h'' | h'' <;> (rw [h''] at distinct; simp at distinct)
      simp only [Function.comp_apply,portWord,key]
    · exact Or.inr (one.copy _ _)
    · refine Or.inr (nodeTypedIn_decoder T R _ (X.vacDecoder ω) r ℓd fun hl => ?_)
      rw [wrPf, wℓd, w₁]
      exact vacDec hl
    · exact Or.inr (one.corner _ s _ _ _)
    · exact Or.inr (one.corner _ s _ _ _)

end ReplayTable

end SymPlGH.Record.Direct
