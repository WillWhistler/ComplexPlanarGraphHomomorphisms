module

public import SymPlGH.Even.Direct.StemBundle

/-!
# A corner passes a host path, with one bundled strip on its stem

See Section 14 and Lemma 14.23 (grouping
junctions). The drawing identity of `shorePass_region` with the
crossings of the path carried by one strip on their concatenated word between a bundling and an
unbundling junction (`bundle_region`): the corner `C (ℓ; a → h₀)` before a host path `fs` from `h₀`
to `b` equals the bundling junction, the strip from `ℓ` to the new leg `g`, the unbundling junction,
the renamed path `fs'` from `a` to `h₀` and the corner `C (g; h₀ → b)`.

* `ReplayTable.bundlePass_region`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The ports of the bundled strip of the crossings `ξ`. -/
theorem bundleNodes_ports (label e₀ w B B' ℓ g : ℕ) (σ : ℕ → ℕ) (ξ : List (ℕ × Bool)) :
    ∀ v ∈ [bundleNode e₀ w B' ξ,stripNode label ℓ B B' g,unbundleNode e₀ w B σ ξ], ∀ p ∈ v.2,
      p.1 ∈ [ℓ,g,B,B'] ∨ p.1 ∈ ξ.map Prod.fst ∨ p.1 ∈ (ξ.map Prod.fst).map σ := by
  intro v hv p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl
  · simp only [bundleNode,List.mem_cons,List.mem_map,List.mem_reverse] at hp
    rcases hp with rfl | ⟨q,hq,rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl (List.mem_map.mpr ⟨q,hq,rfl⟩))
  · simp only [stripNode,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp
  · simp only [unbundleNode,List.mem_append,List.mem_map,List.mem_singleton] at hp
    rcases hp with ⟨q,hq,rfl⟩ | rfl
    · exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_map_of_mem hq)))
    · exact Or.inl (by simp)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The corner of the shore `s` passes a host path, with one bundled strip** (Section 14). -/
theorem bundlePass_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (σ : ℕ → ℕ) (fs fs' : List FringeLeaf)
    (ℓ a b h₀ g B B' e₀ w : ℕ) (c : ℕ → List ℕ) (i a₀ b₀ : ℕ) (hi : i < T.q) (ha₀ : a₀ < T.q) (hb₀ : b₀ < T.q)
    (cℓ : c ℓ = [i]) (ca : c a = [a₀]) (cb : c b = [b₀]) (fs'ne : fs' ≠ [])
    (pathOld : HostPath h₀ fs b) (ndOld : (h₀ :: fs.flatMap leafRibbons).Nodup)
    (goodOld : ∀ f ∈ fs, T.LeafGood word c f) (hostsOld : ∀ f ∈ fs, word f.hostOut = [(T.L.host,false)])
    (wh₀ : word h₀ = [(T.L.host,false)]) (ℓOld : ℓ ∉ h₀ :: fs.flatMap leafRibbons)
    (aOld : a ∉ h₀ :: fs.flatMap leafRibbons) (bh₀ : b ≠ h₀)
    (oldNd : (fs.flatMap leafOld).Nodup) (validOld : ∀ e ∈ fs.flatMap leafOld, Valid T.alphabet.dim (word e) (c e))
    (pathNew : HostPath a fs' h₀) (ndNew : (a :: fs'.flatMap leafRibbons).Nodup)
    (goodNew : ∀ c₁ : ℕ → List ℕ, (∀ e ∈ (fs.flatMap leafOld).map σ, Valid T.alphabet.dim (word e) (c₁ e)) →
      ∀ f ∈ fs', T.LeafGood word c₁ f)
    (hostsNew : ∀ f ∈ fs', word f.hostOut = [(T.L.host,false)]) (h₀PI : h₀ ∉ pathInternal fs')
    (h₀Old : ∀ f ∈ fs', ∀ e ∈ leafOld f, e ≠ h₀)
    (mats : ∀ c₁ : ℕ → List ℕ, fs'.map (T.leafMat word c₁) = fs.map (T.leafMat word (relabel σ (fs.flatMap leafOld) c₁)))
    (gOut : g ∉ a :: fs'.flatMap leafRibbons) (bNew : b ∉ a :: fs'.flatMap leafRibbons)
    (ndStem : [ℓ,g,B,B'].Nodup)
    (apart : ∀ e ∈ fs.flatMap leafOld, e ∉ [ℓ,g,B,B'] ∧ σ e ∉ [ℓ,g,B,B'])
    (σinj : ∀ e ∈ fs.flatMap leafOld, ∀ e' ∈ fs.flatMap leafOld, σ e = σ e' → e = e')
    (σapart : ∀ e ∈ fs.flatMap leafOld, ∀ e' ∈ fs.flatMap leafOld, σ e ≠ e')
    (wℓ : word ℓ = [(T.L.strand s,false)]) (wg : word g = [(T.L.strand s,false)])
    (wσ : ∀ e ∈ fs.flatMap leafOld, word (σ e) = word e)
    (hw : ws.word w = crossWord word (pathCrossings fs)) (empty : ws.word e₀ = []) (wB : word B = crossWord word (pathCrossings fs))
    (wB' : word B' = crossWord word (pathCrossings fs))
    (mates : ∀ e ∈ fs.flatMap leafOld, T.MatesOn (word e))
    (stemSep : ∀ e ∈ h₀ :: pathInternal fs', e ∉ [ℓ,g,B,B'] ∧ e ∉ fs.flatMap leafOld ∧ e ∉ (fs.flatMap leafOld).map σ)
    (bundleSep : ∀ e ∈ [B,B'], e ∉ a :: fs'.flatMap leafRibbons ∧ e ≠ b ∧ e ≠ h₀)
    (σOut : ∀ e ∈ (fs.flatMap leafOld).map σ, e ≠ g ∧ e ∉ h₀ :: pathInternal fs' ∧ e ≠ ℓ ∧ e ≠ a ∧ e ≠ b)
    (bLeg : b ≠ g) :
    regionValue T.alphabet ws word (h₀ :: pathInternal fs) (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) c =
      regionValue T.alphabet ws word ((fs.flatMap leafOld).map σ ++ (g :: ([B,B'] ++ (h₀ :: pathInternal fs'))))
        ([bundleNode e₀ w B' (pathCrossings fs),stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ (pathCrossings fs)] ++
          (fs'.flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) g h₀ b])) c := by
  set es := fs.flatMap leafOld with hes
  set ξ := pathCrossings fs with hξ
  have permξ : (ξ.map Prod.fst).Perm es := pathCrossings_perm fs
  set G : (ℕ → List ℕ) → K := fun c' => ∑ u : Fin T.q, T.shoreCross s word (negCross ξ) i u.val c c' *
    ((fs.map (T.leafMat word c')).prod * T.cornerMat s u.val) ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ with hG
  have left : regionValue T.alphabet ws word (h₀ :: pathInternal fs)
      (cornerNode (T.L.corner s) ℓ a h₀ :: fs.flatMap (FringeLeaf.nodes T)) c = sumCol T.alphabet.dim word es G c := by
    rw [T.shoreCornerPath_region s ws word fs ℓ a b h₀ c i a₀ b₀ ha₀ hb₀ cℓ ca cb pathOld ndOld goodOld hostsOld wh₀
      ℓOld aOld bh₀]
    have law := T.shoreLaw_path s word fs oldNd fun f hf => ⟨(goodOld f hf).member,(goodOld f hf).oldInput,
      fun link hl => ⟨((goodOld f hf).chain.2 link hl).1,((goodOld f hf).chain.2 link hl).2.1,
        ((goodOld f hf).chain.2 link hl).2.2⟩⟩
    rw [law c (fun e he => validOld e (permξ.subset (by rwa [negCross_fst] at he))) ⟨i,hi⟩,Matrix.sum_apply]
    simp only [sumColM_apply,Matrix.smul_apply,smul_eq_mul,negCross_fst]
    rw [← sumCol_finset_sum,sumCol_perm T.alphabet.dim word permξ ((permξ.nodup_iff).mpr oldNd)]
  rw [left]
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at ndStem
  obtain ⟨⟨ℓg,ℓB,ℓB'⟩,⟨gB,gB'⟩,BB'₀⟩ := ndStem
  have BB' : B ≠ B' := by simpa using BB'₀
  have inner : ∀ c₁ : ℕ → List ℕ, (∀ e ∈ es.map σ, Valid T.alphabet.dim (word e) (c₁ e)) →
      (∀ e ∉ es.map σ, c₁ e = c e) →
      sumCol T.alphabet.dim word (g :: ([B,B'] ++ (h₀ :: pathInternal fs')))
        (fun c' => (([bundleNode e₀ w B' ξ,stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ ξ] ++
          (fs'.flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) g h₀ b])).map
            (vertexTensor T.alphabet ws word c')).prod) c₁ = G (relabel σ es c₁) := by
    intro c₁ v₁ out₁
    set X := h₀ :: pathInternal fs' with hX
    rw [sumCol_cons_single T.alphabet.dim word g (T.L.strand s) wg]
    have each : ∀ u : Fin (T.alphabet.dim (T.L.strand s)),
        sumCol T.alphabet.dim word ([B,B'] ++ X)
          (fun c' => (([bundleNode e₀ w B' ξ,stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ ξ] ++
            (fs'.flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) g h₀ b])).map
              (vertexTensor T.alphabet ws word c')).prod) (Function.update c₁ g [u.val]) =
        T.shoreCross s word (negCross ξ) i u.val c (relabel σ es c₁) *
          ((fs.map (T.leafMat word (relabel σ es c₁))).prod * T.cornerMat s u.val) ⟨a₀,ha₀⟩ ⟨b₀,hb₀⟩ := by
      intro u
      have hu : u.val < T.q := (T.dim_strand s) ▸ u.isLt
      set c₂ := Function.update c₁ g [u.val] with hc₂
      have split := regionValue_append T.alphabet ws word [B,B'] X
        [bundleNode e₀ w B' ξ,stripNode (T.strip s) ℓ B B' g,unbundleNode e₀ w B σ ξ]
        (fs'.flatMap (FringeLeaf.nodes T) ++ [cornerNode (T.L.corner s) g h₀ b])
        (by simp [BB'])
        (fun v hv e he hp => by
          obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
          have sep := stemSep p.1 he
          rcases bundleNodes_ports (T.strip s) e₀ w B B' ℓ g σ ξ v hv p hp' with h | h | h
          · exact sep.1 h
          · exact sep.2.1 (permξ.subset h)
          · obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
            exact sep.2.2 (eq ▸ List.mem_map_of_mem (permξ.subset hx)))
        (fun v hv e he hp => by
          obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
          have bs := bundleSep p.1 he
          rcases List.mem_append.mp hv with hv | hv
          · exact bs.1 (path_ports T fs' a h₀ pathNew v hv p hp')
          · simp only [List.mem_singleton] at hv
            subst hv
            simp only [cornerNode,List.mem_cons,List.not_mem_nil,or_false] at hp'
            simp only [List.mem_cons,List.not_mem_nil,or_false] at he
            rcases hp' with h | h | h <;> rw [h] at bs he
            · rcases he with he | he
              · exact gB (by simp at he; exact he)
              · exact gB' (by simp at he; exact he)
            · exact bs.2.2 rfl
            · exact bs.2.1 rfl)
        c₂
      unfold regionValue at split
      rw [split]
      have ℓσ : ℓ ∉ es.map σ := fun h => (σOut ℓ h).2.2.1 rfl
      have readOut : ∀ e ∈ ξ.map Prod.fst, c₂ e = c e := fun e he => by
        have eEs := permξ.subset he
        have eσ : e ∉ es.map σ := fun h => by
          obtain ⟨x,hx,hσ⟩ := List.mem_map.mp h
          exact σapart x hx e eEs hσ
        have eg : e ≠ g := fun h => (apart e eEs).1 (by simp [h])
        rw [hc₂,Function.update_of_ne eg,out₁ e eσ]
      have stem := T.bundle_region s ws word e₀ w B B' ℓ g σ ξ c₂ i u.val hi hu hw empty wB wB' wℓ wg
        (by rw [hc₂,Function.update_of_ne ℓg,out₁ ℓ ℓσ]; exact cℓ) (Function.update_self ..)
        BB' (Ne.symm ℓB) (Ne.symm gB) (Ne.symm ℓB') (Ne.symm gB')
        (fun e he => by
          have ap := apart e (permξ.subset he)
          simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ap
          exact ⟨ap.1.2.2.1,ap.1.2.2.2,ap.2.2.2.1,ap.2.2.2.2⟩)
        (fun e he => mates e (permξ.subset he))
        (fun e he => by
          have eEs := permξ.subset he
          have σeg : σ e ≠ g := fun h => (apart e eEs).2 (by simp [h])
          refine ⟨by rw [readOut e he]; exact validOld e eEs,?_⟩
          rw [hc₂,Function.update_of_ne σeg,← wσ e eEs]
          exact v₁ _ (List.mem_map_of_mem eEs))
      unfold regionValue at stem
      rw [stem,T.shoreCross_congr_outer s word c c₂ _ (negCross ξ) (fun e he => readOut e (by rwa [negCross_fst] at he)),
        T.shoreCross_congr s word c (relabel σ es c₁) _ (negCross ξ) (fun e he => by
          rw [negCross_fst] at he
          have eEs := permξ.subset he
          have σeg : σ e ≠ g := fun h => (apart e eEs).2 (by simp [h])
          simp only [relabel,eEs,↓reduceIte,hc₂,Function.update_of_ne σeg])]
      congr 1
      have glA : a ≠ g := fun h => gOut (h ▸ List.mem_cons_self)
      have aσ : a ∉ es.map σ := fun h => (σOut a h).2.2.2.1 rfl
      have bσ : b ∉ es.map σ := fun h => (σOut b h).2.2.2.2 rfl
      have goodC₂ := goodNew c₂ fun e he => by
        have eg : e ≠ g := (σOut e he).1
        rw [hc₂,Function.update_of_ne eg]
        exact v₁ e he
      have pc := T.shorePathCorner_region s ws word fs' g a b h₀ c₂ u.val a₀ b₀ ha₀ hb₀ (Function.update_self ..)
        (by rw [hc₂,Function.update_of_ne glA,out₁ a aσ]; exact ca)
        (by rw [hc₂,Function.update_of_ne bLeg,out₁ b bσ]; exact cb)
        pathNew ndNew fs'ne goodC₂ hostsNew wh₀ gOut bNew h₀PI h₀Old
      unfold regionValue at pc
      rw [pc,← mats c₁,show fs'.map (T.leafMat word c₂) = fs'.map (T.leafMat word c₁) from
        List.map_congr_left fun f hf => T.leafMat_congr word c₁ c₂ f fun e he =>
          Function.update_of_ne (fun h => gOut (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
            ⟨f,hf,by rw [← h]; exact leafOld_mem_ribbons f e he⟩))) _ _]
    simp only [each,hG]
    exact Fintype.sum_equiv (finCongr (T.dim_strand s)) _ _ fun u => rfl
  unfold regionValue
  rw [sumCol_append,sumCol_congr T.alphabet.dim word (es.map σ) (List.Nodup.map_on σinj oldNd) _
    (fun c₁ => G (relabel σ es c₁)) c fun c₁ v₁ out₁ => inner c₁ v₁ out₁]
  refine (sumCol_relabel T.alphabet.dim word σ es G c oldNd (List.Nodup.map_on σinj oldNd) wσ σapart
    fun c₁ c₂ out => ?_).symm
  have agree : ∀ e ∈ es, c₂ e = c₁ e := fun e he => out e fun h => by
    obtain ⟨x,hx,hσ⟩ := List.mem_map.mp h
    exact σapart x hx e he hσ
  simp only [hG]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [T.shoreCross_congr s word c c₁ c₂ (negCross ξ) (fun e he => agree e (permξ.subset (by rwa [negCross_fst] at he))) _ _,
    show fs.map (T.leafMat word c₂) = fs.map (T.leafMat word c₁) from
      List.map_congr_left fun f hf => T.leafMat_congr word c₁ c₂ f fun e he => agree e (List.mem_flatMap.mpr ⟨f,hf,he⟩)]

end ReplayTable

end SymPlGH.Record.Direct
