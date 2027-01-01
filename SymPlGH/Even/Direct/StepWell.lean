module

public import SymPlGH.Even.Direct.PassWell
public import SymPlGH.Even.Direct.FuseStep
/-!
# The strip move, the corner fusion and the renaming keep the drawing well formed

See Section 14.
Moving a strip through a COPY node (`macroDenote_moveStrip`) replaces the COPY node and the strip by
the COPY node on the new legs and a chain of strips: the old leg is the one internal ribbon, the new
legs and the inner `Y` ribbons of the chain are the new ribbons, and the boundary (the other legs, the
two `Y` ribbons of the strip and the corner leg) is kept. Fusing two adjacent corners
(`macroDenote_fuse`) removes the two legs and the host ribbon between the corners and writes back the
first leg. A renaming by an injective map keeps every count.

* `portList_stripChain`.
* `ReplayTable.wellFormed_moveStrip`, `ReplayTable.wellFormed_fuse`, `Macro.wellFormed_rename`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The ports of a chain of strips: the old legs, the new legs, the `Y` ribbons read in (the input and
every output but the last) and the `Y` ribbons written. -/
theorem portList_stripChain (label : ℕ) : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ),
    (portList (stripChain label yIn ts)).Perm
      (ts.map (·.1) ++ (ts.map (·.2.1) ++ ((yIn :: ts.map (·.2.2)).dropLast ++ ts.map (·.2.2))))
  | [], _ => by simp [stripChain,portList]
  | (o,f,w) :: rest, yIn => by
      have ih := List.perm_iff_count.mp (portList_stripChain label rest w)
      rw [List.perm_iff_count]
      intro x
      have hx := ih x
      have drop : (yIn :: (w :: rest.map (·.2.2))).dropLast = yIn :: (w :: rest.map (·.2.2)).dropLast := by
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _)]
      simp only [stripChain,portList,stripNode,List.flatMap_cons,List.map_cons,List.map_nil,List.cons_append,
        List.nil_append] at hx ⊢
      rw [drop]
      simp only [List.count_append,List.count_cons,List.count_nil] at hx ⊢
      omega

/-- A renaming by an injective map keeps the drawing well formed. -/
theorem Macro.wellFormed_rename (m : Macro) (wf : m.WellFormed) (σ : ℕ → ℕ) (inj : Function.Injective σ) :
    (m.rename σ).WellFormed := by
  have names : (m.rename σ).2.1.map Prod.fst = (m.2.1.map Prod.fst).map σ := by
    simp [Macro.rename,Function.comp_def]
  refine ⟨?_,fun v hv port hp => ?_,fun e he => ?_,fun r hr => ?_,fun v hv recipe hr => ?_⟩
  · show ((m.rename σ).2.1.map Prod.fst).Nodup
    rw [names]; exact wf.names.map inj
  · simp only [Macro.rename,List.mem_map] at hv
    obtain ⟨v₀,hv₀,rfl⟩ := hv
    simp only [renameNode,List.mem_map] at hp
    obtain ⟨p₀,hp₀,rfl⟩ := hp
    show _ ∈ (m.rename σ).2.1.map Prod.fst
    rw [names]
    exact List.mem_map_of_mem (wf.ports v₀ hv₀ p₀ hp₀)
  · have he' : e ∈ (m.rename σ).2.1.map Prod.fst := he
    rw [names] at he'
    obtain ⟨e₀,he₀,rfl⟩ := List.mem_map.mp he'
    have eq : (m.rename σ).2.2.flatMap (fun v => v.2.map Prod.fst) = (m.2.2.flatMap fun v => v.2.map Prod.fst).map σ := by
      simp [Macro.rename,renameNode,List.flatMap_map,List.map_flatMap,Function.comp_def]
    rw [eq,List.count_map_of_injective _ _ inj]
    exact wf.twice e₀ he₀
  · simp only [Macro.rename,List.mem_map] at hr
    obtain ⟨r₀,hr₀,rfl⟩ := hr
    exact wf.addresses r₀ hr₀
  · simp only [Macro.rename,List.mem_map] at hv
    obtain ⟨v₀,hv₀,rfl⟩ := hv
    exact wf.recipes v₀ hv₀ recipe hr

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **Moving a strip through a COPY node keeps the drawing well formed** (Section 14). -/
theorem wellFormed_moveStrip (m : Macro) (wf : m.WellFormed) (s : Bool) (e₀ e y : ℕ) (ts : List (ℕ × ℕ × ℕ))
    (nonempty : ts ≠ [])
    (sub : [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e].Subperm m.2.2)
    (distinct : (e₀ :: e :: y :: chainNames ts).Nodup)
    (freshOut : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst)
    (ndFresh : (ts.map (·.2.1) ++ chainMiddles ts).Nodup) (e₀In : e₀ ∈ m.2.1.map Prod.fst)
    (yIn : y ∈ m.2.1.map Prod.fst) :
    (m.replaceRegion [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y (chainOut y ts) e]
      (copyNode T.L (e :: ts.map (·.2.1)) :: stripChain (T.strip s) y ts) [e₀] (moveStripFresh m e₀ y ts)).WellFormed := by
  have outs := chainOuts_eq y ts nonempty
  set out := chainOut y ts with hout
  set Bd := ts.map (·.1) ++ [y,e,out] with hBd
  have names := moveStripFresh_names m e₀ y ts
  have namesPerm := chainNames_perm ts
  rw [outs] at namesPerm
  have nd₁ := List.nodup_cons.mp distinct
  have nd₂ := List.nodup_cons.mp nd₁.2
  have nd₃ := List.nodup_cons.mp nd₂.2
  have ndC : (ts.map (·.1) ++ (ts.map (·.2.1) ++ (chainMiddles ts ++ [out]))).Nodup := namesPerm.nodup_iff.mp nd₃.2
  have inC : ∀ x, x ∈ ts.map (·.1) ++ (ts.map (·.2.1) ++ (chainMiddles ts ++ [out])) → x ∈ chainNames ts :=
    fun x hx => namesPerm.symm.subset hx
  have portsR : (portList [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y out e]).Perm
      ([e₀] ++ ([e₀] ++ Bd)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [portList,copyNode,stripNode,hBd,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,List.count_append,
      List.count_cons,List.count_nil]
    omega
  have portsR' : (portList (copyNode T.L (e :: ts.map (·.2.1)) :: stripChain (T.strip s) y ts)).Perm
      ((moveStripFresh m e₀ y ts).map Prod.fst ++ ((moveStripFresh m e₀ y ts).map Prod.fst ++ Bd)) := by
    rw [names]
    have chain := List.perm_iff_count.mp (portList_stripChain (T.strip s) ts y)
    rw [outs] at chain
    have drop : (y :: (chainMiddles ts ++ [out])).dropLast = y :: chainMiddles ts := by
      rw [← List.cons_append,List.dropLast_concat]
    rw [drop] at chain
    rw [List.perm_iff_count]
    intro x
    have c := chain x
    simp only [portList,copyNode,List.flatMap_cons,List.map_cons,List.map_map,Function.comp_def,
      List.cons_append,List.count_append,List.count_cons,List.count_nil] at c ⊢
    simp only [hBd,List.count_append,List.count_cons,List.count_nil]
    omega
  have regionNames : ∀ x ∈ portList [copyNode T.L (e₀ :: ts.map (·.1)),stripNode (T.strip s) e₀ y out e],
      x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have BdNames : ∀ x ∈ Bd, x ∈ m.2.1.map Prod.fst := fun x hx =>
    regionNames x (portsR.symm.subset (List.mem_append_right _ (List.mem_append_right _ hx)))
  refine Macro.wellFormed_replaceRegion_ports m wf _ _ [e₀] _ sub Bd portsR portsR' (List.nodup_singleton _)
    (by rw [names]; exact ndFresh) ?_ ?_ ?_ ?_ ?_
  · intro x hx hb
    rw [List.mem_singleton] at hx
    subst hx
    simp only [hBd,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | rfl | rfl | rfl
    · exact nd₁.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inC _ (List.mem_append_left _ h))))
    · exact nd₁.1 (by simp)
    · exact nd₁.1 (by simp)
    · exact nd₁.1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (inC _ (by simp))))
  · intro x hx hb
    rw [names] at hx
    exact freshOut x hx (BdNames x hb)
  · intro x hx hN
    rw [names] at hx
    exact absurd hN (freshOut x hx)
  · intro r hr
    simp only [moveStripFresh,List.mem_append,List.mem_map] at hr
    rcases hr with ⟨t,-,rfl⟩ | ⟨t,-,rfl⟩
    · exact m.address_lt wf e₀ e₀In
    · exact m.address_lt wf y yIn
  · intro v hv recipe hr
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [copyNode] at hr
    · have : ∀ (ts : List (ℕ × ℕ × ℕ)) (yIn : ℕ), ∀ v ∈ stripChain (T.strip s) yIn ts, v.1 = .inl (T.strip s) := by
        intro ts
        induction ts with
        | nil => intro _ v hv; exact absurd hv List.not_mem_nil
        | cons t rest ih =>
            intro yIn v hv
            obtain ⟨o,f,w⟩ := t
            rcases List.mem_cons.mp hv with rfl | hv
            · rfl
            · exact ih w v hv
      rw [this ts y v hv] at hr
      cases hr

/-- **Fusing two adjacent corners keeps the drawing well formed** (Section 14). -/
theorem wellFormed_fuse (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (sub : [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b].Subperm m.2.2)
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h]) :
    (m.replaceRegion
      [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
        cornerNode (T.L.corner s) ℓ₂ h b]
      [copyNode T.L (ℓ₁ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₁ a b] [ℓ₁,ℓ₂,h]
      [(ℓ₁,(m.2.1.lookup ℓ₁).getD 0)]).WellFormed := by
  set Bd := X₁ ++ X₂ ++ [a,b] with hBd
  have portsR : (portList [copyNode T.L (ℓ₁ :: X₁),copyNode T.L (ℓ₂ :: X₂),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b]).Perm ([ℓ₁,ℓ₂,h] ++ ([ℓ₁,ℓ₂,h] ++ Bd)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [portList,copyNode,cornerNode,hBd,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,List.count_append,
      List.count_cons,List.count_nil,List.map_id']
    omega
  have portsR' : (portList [copyNode T.L (ℓ₁ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₁ a b]).Perm
      ([(ℓ₁,(m.2.1.lookup ℓ₁).getD 0)].map Prod.fst ++ ([(ℓ₁,(m.2.1.lookup ℓ₁).getD 0)].map Prod.fst ++ Bd)) := by
    rw [List.perm_iff_count]
    intro x
    simp only [portList,copyNode,cornerNode,hBd,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,List.count_append,
      List.count_cons,List.count_nil,List.map_append,List.map_id']
    omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,l1⟩ := distinct
  have IBd : ∀ x ∈ [ℓ₁,ℓ₂,h], x ∉ Bd := by
    intro x hx hb
    simp only [hBd,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hX | rfl | rfl
    · exact apart x (List.mem_append.mpr hX) hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h <;> [exact n3 h.symm; exact k2 h.symm; exact j1 h.symm]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with h | h | h <;> [exact n4 h.symm; exact k3 h.symm; exact j2 h.symm]
  refine Macro.wellFormed_replaceRegion_ports m wf _ _ [ℓ₁,ℓ₂,h] _ sub Bd portsR portsR'
    (by simp [n1,n2,k1]) (by simp) IBd (fun x hx => IBd x (by simp at hx; simp [hx])) (fun x hx _ => by simp at hx; simp [hx])
    ?_ ?_
  · intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    have inM : ℓ₁ ∈ m.2.1.map Prod.fst :=
      m.portList_mem wf sub (x := ℓ₁) (by simp [portList,copyNode])
    exact m.address_lt wf ℓ₁ inM
  · intro v hv recipe hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · simp [copyNode] at hr
    · simp [cornerNode] at hr

end ReplayTable

end SymPlGH.Record.Direct
