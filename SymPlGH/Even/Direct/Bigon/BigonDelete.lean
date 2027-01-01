module

public import SymPlGH.Even.Direct.Bigon.BigonSlide
public import SymPlGH.Even.Direct.HostLaws
public import SymPlGH.Even.Direct.WellFormedStep

/-!
# Deleting a black face of two bare corners

See Lemma 14.9: at the empty product `Tr(P_k Q_c)=|H_{kc}|^2/q=q^{-1}`; finally the two bigon stems are cleared
through COPY and the bare two-corner trace is deleted for
`q^{-1}`. When the black face `F` of a bigon carries no fringe leaf and the stems
of its two corners are bare, its host cycle is `Tr(C_t C'_u)` with `C`, `C'` the corners of the two
shores, which is `q⁻¹` at all colours (`trace_PQ`, `|U_{xy}|² = q⁻¹`). The legs of the two corners are
then free legs of the COPY nodes of `x` and `y`; summed over their colour they leave the COPY nodes on the
other legs (the vertices keep at least one other corner).

* `sum_allEqual_cons`: summing a free leg of a COPY node.
* `ReplayTable.trace_corner_corner`: `Tr(C_t C'_u) = q⁻¹` at either shore.
* `ReplayTable.deleteFace_region`: the region identity, ratio `q⁻¹`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- A list headed by `k` is constant exactly when every later entry equals `k`. -/
theorem allEqual_cons_iff (k : ℕ) (L : List ℕ) : AllEqual (k :: L) ↔ ∀ d ∈ L, d = k := by
  constructor
  · intro all d hd
    exact all d (List.mem_cons_of_mem _ hd) k List.mem_cons_self
  · intro all a ha b hb
    have ea : a = k := by rcases List.mem_cons.mp ha with rfl | ha; rfl; exact all a ha
    have eb : b = k := by rcases List.mem_cons.mp hb with rfl | hb; rfl; exact all b hb
    rw [ea,eb]

/-- **A free leg of a COPY node** summed over its colour leaves the COPY node on the other legs, when
there is another leg. -/
theorem sum_allEqual_cons {K : Type} [CommRing K] {n : ℕ} (L : List ℕ) (ne : L ≠ []) (lt : ∀ d ∈ L, d < n) :
    ∑ t : Fin n, (if AllEqual (t.val :: L) then (1 : K) else 0) = if AllEqual L then 1 else 0 := by
  obtain ⟨k,L',rfl⟩ := List.exists_cons_of_ne_nil ne
  have hk : k < n := lt k List.mem_cons_self
  rw [Fintype.sum_eq_single ⟨k,hk⟩ fun t ht => by
    split_ifs with all
    · exact absurd (Fin.ext ((allEqual_cons_cons _ _ _).mp all).1.symm) ht
    · rfl]
  simp only [allEqual_cons_cons,allEqual_cons_iff,true_and,List.forall_mem_cons]

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The trace of two corners of opposite shores is `q⁻¹`** (Lemma 14.4, `|U_{xy}|² = q⁻¹`). -/
theorem trace_corner_corner (s : Bool) (t u : Fin T.q) :
    Matrix.trace (T.cornerMat s t.val * T.cornerMat (!s) u.val) = (T.q : K)⁻¹ := by
  cases s
  · simp only [T.cornerMat_false,Bool.not_false,T.cornerMat_true]
    exact T.trace_PQ t u
  · simp only [T.cornerMat_true,Bool.not_true,T.cornerMat_false]
    rw [Matrix.trace_mul_comm]
    exact T.trace_PQ u t

/-- The host cycle of two corners read on two host ribbons. -/
theorem hostCycle_sum (s : Bool) (t u : Fin T.q) :
    ∑ a : Fin (T.alphabet.dim T.L.host), ∑ b : Fin (T.alphabet.dim T.L.host),
      T.cornerMat s t.val ⟨b.val,T.dim_host ▸ b.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ *
        T.cornerMat (!s) u.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨b.val,T.dim_host ▸ b.isLt⟩ = (T.q : K)⁻¹ := by
  rw [← T.trace_corner_corner s t u,Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (finCongr T.dim_host) _ _ fun b => ?_
  exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun a => rfl

/-- **The deletion of a black face with two bare corners** (Lemma 14.9): the COPY node of `x` with the leg
`ℓ_A` of the corner of `A` (shore `s`), the corner `(ℓ_A; h₂ → h₁)`, the corner `(ℓ_Q; h₁ → h₂)` of the
other shore and the COPY node of `y` with the leg `ℓ_Q`, summed over `ℓ_A`, `ℓ_Q`, `h₁`, `h₂`, are `q⁻¹`
times the two COPY nodes on their other legs. -/
theorem deleteFace_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (nd : [ℓA,ℓQ,h₁,h₂].Nodup)
    (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : word ℓA = [(T.L.strand s,false)]) (wℓQ : word ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : word h₁ = [(T.L.host,false)]) (wh₂ : word h₂ = [(T.L.host,false)])
    (c : ℕ → List ℕ) (cx : ∀ o ∈ ox, ∃ k, c o = [k] ∧ k < T.q) (cy : ∀ o ∈ oy, ∃ k, c o = [k] ∧ k < T.q) :
    regionValue T.alphabet ws word [ℓA,ℓQ,h₁,h₂]
        [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h₂ h₁,cornerNode (T.L.corner (!s)) ℓQ h₁ h₂,
          copyNode T.L (ℓQ :: oy)] c =
      (T.q : K)⁻¹ * regionValue T.alphabet ws word [] [copyNode T.L ox,copyNode T.L oy] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨n₁,n₂,n₃⟩,⟨n₄,n₅⟩,n₆,-⟩ := nd
  set X := ox.flatMap c with hX
  set Y := oy.flatMap c with hY
  have Xlt : ∀ d ∈ X, d < T.q := by
    intro d hd
    obtain ⟨o,ho,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨k,ck,lt⟩ := cx o ho
    rw [ck,List.mem_singleton] at hd
    rw [hd]; exact lt
  have Ylt : ∀ d ∈ Y, d < T.q := by
    intro d hd
    obtain ⟨o,ho,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨k,ck,lt⟩ := cy o ho
    rw [ck,List.mem_singleton] at hd
    rw [hd]; exact lt
  have Xne : X ≠ [] := by
    obtain ⟨o,os,rfl⟩ := List.exists_cons_of_ne_nil oxne
    obtain ⟨k,ck,-⟩ := cx o List.mem_cons_self
    simp [hX,ck]
  have Yne : Y ≠ [] := by
    obtain ⟨o,os,rfl⟩ := List.exists_cons_of_ne_nil oyne
    obtain ⟨k,ck,-⟩ := cy o List.mem_cons_self
    simp [hY,ck]
  unfold regionValue
  simp only [sumCol_cons_single T.alphabet.dim word ℓA _ wℓA,sumCol_cons_single T.alphabet.dim word ℓQ _ wℓQ,
    sumCol_cons_single T.alphabet.dim word h₁ _ wh₁,sumCol_cons_single T.alphabet.dim word h₂ _ wh₂]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have flatX : ∀ c' : ℕ → List ℕ, (∀ o ∈ ox, c' o = c o) → ox.flatMap c' = X := fun c' h =>
    List.flatMap_congr fun o ho => h o ho
  have flatY : ∀ c' : ℕ → List ℕ, (∀ o ∈ oy, c' o = c o) → oy.flatMap c' = Y := fun c' h =>
    List.flatMap_congr fun o ho => h o ho
  have each : ∀ (t : Fin (T.alphabet.dim (T.L.strand s))) (u : Fin (T.alphabet.dim (T.L.strand (!s))))
      (a b : Fin (T.alphabet.dim T.L.host)),
      let c₄ := Function.update (Function.update (Function.update (Function.update c ℓA [t.val]) ℓQ [u.val]) h₁ [a.val])
        h₂ [b.val]
      vertexTensor T.alphabet ws word c₄ (copyNode T.L (ℓA :: ox)) *
        (vertexTensor T.alphabet ws word c₄ (cornerNode (T.L.corner s) ℓA h₂ h₁) *
          (vertexTensor T.alphabet ws word c₄ (cornerNode (T.L.corner (!s)) ℓQ h₁ h₂) *
            vertexTensor T.alphabet ws word c₄ (copyNode T.L (ℓQ :: oy)))) =
      ((if AllEqual (t.val :: X) then (1 : K) else 0) * (if AllEqual (u.val :: Y) then (1 : K) else 0)) *
        (T.cornerMat s t.val ⟨b.val,T.dim_host ▸ b.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ *
          T.cornerMat (!s) u.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨b.val,T.dim_host ▸ b.isLt⟩) := by
    intro t u a b c₄
    have off : ∀ o ∈ ox ++ oy, c₄ o = c o := by
      intro o ho
      have := away o ho
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at this
      simp [c₄,this.1,this.2.1,this.2.2.1,this.2.2.2]
    have cA : c₄ ℓA = [t.val] := by simp [c₄,n₁,n₂,n₃]
    have cQ : c₄ ℓQ = [u.val] := by simp [c₄,n₄,n₅]
    have c₁ : c₄ h₁ = [a.val] := by simp [c₄,n₆]
    have c₂ : c₄ h₂ = [b.val] := by simp [c₄]
    rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical,
      T.cornerNode_entry s ws word c₄ ℓA h₂ h₁ t.val b.val a.val (T.dim_host ▸ b.isLt) (T.dim_host ▸ a.isLt) cA c₂ c₁,
      T.cornerNode_entry (!s) ws word c₄ ℓQ h₁ h₂ u.val a.val b.val (T.dim_host ▸ a.isLt) (T.dim_host ▸ b.isLt) cQ c₁ c₂]
    simp only [List.flatMap_cons,cA,cQ,List.singleton_append,
      flatX c₄ fun o ho => off o (List.mem_append_left _ ho),flatY c₄ fun o ho => off o (List.mem_append_right _ ho)]
    ring
  simp only [each]
  simp only [← Finset.mul_sum]
  rw [Fintype.sum_equiv (finCongr (T.dim_strand s)) _ (fun t : Fin T.q => ∑ u : Fin (T.alphabet.dim (T.L.strand (!s))),
      ((if AllEqual (t.val :: X) then (1 : K) else 0) * (if AllEqual (u.val :: Y) then (1 : K) else 0)) * (T.q : K)⁻¹)
    fun t => Finset.sum_congr rfl fun u _ => by
      rw [show t.val = (finCongr (T.dim_strand s) t).val from rfl,T.hostCycle_sum s _ ⟨u.val,T.dim_strand (!s) ▸ u.isLt⟩]]
  rw [Finset.sum_congr rfl fun t _ => Fintype.sum_equiv (finCongr (T.dim_strand (!s))) _
      (fun u : Fin T.q => ((if AllEqual (t.val :: X) then (1 : K) else 0) * (if AllEqual (u.val :: Y) then (1 : K) else 0)) *
        (T.q : K)⁻¹) fun u => rfl]
  rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical,
    ← sum_allEqual_cons X Xne Xlt (n := T.q),← sum_allEqual_cons Y Yne Ylt (n := T.q),Finset.sum_mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- The nodes of a black face with two bare corners and the COPY nodes of its two vertices. -/
def deleteFaceNodes (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) : List MacroVertex :=
  [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h₂ h₁,cornerNode (T.L.corner (!s)) ℓQ h₁ h₂,
    copyNode T.L (ℓQ :: oy)]

/-- The drawing after the deletion of the face. -/
def deleteFace (m : Macro) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ) : Macro :=
  m.replaceRegion (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy) [copyNode T.L ox,copyNode T.L oy] [ℓA,ℓQ,h₁,h₂] []

/-- **The deletion of a black face with two bare corners, on the drawing** (Lemma 14.9): the drawing is
`q⁻¹` times the drawing without the face, the two corner legs removed from the COPY nodes, and the
latter is well formed. -/
theorem macroDenote_deleteFace (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓA ℓQ h₁ h₂ : ℕ) (ox oy : List ℕ)
    (oxne : ox ≠ []) (oyne : oy ≠ []) (sub : (T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy).Subperm m.2.2)
    (nd : [ℓA,ℓQ,h₁,h₂].Nodup) (away : ∀ o ∈ ox ++ oy, o ∉ [ℓA,ℓQ,h₁,h₂])
    (wℓA : macroWord m ℓA = [(T.L.strand s,false)]) (wℓQ : macroWord m ℓQ = [(T.L.strand (!s),false)])
    (wh₁ : macroWord m h₁ = [(T.L.host,false)]) (wh₂ : macroWord m h₂ = [(T.L.host,false)])
    (wox : ∀ o ∈ ox, macroWord m o = [(T.L.strand s,false)]) (woy : ∀ o ∈ oy, macroWord m o = [(T.L.strand (!s),false)]) :
    macroDenote T.alphabet m = (T.q : K)⁻¹ * macroDenote T.alphabet (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) ∧
      (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy).WellFormed := by
  set R := T.deleteFaceNodes s ℓA ℓQ h₁ h₂ ox oy with hR
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have ndAll := nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨n₁,n₂,n₃⟩,⟨n₄,n₅⟩,n₆,-⟩ := nd
  have outX : ∀ o ∈ ox, o ≠ ℓA ∧ o ≠ ℓQ ∧ o ≠ h₁ ∧ o ≠ h₂ := fun o ho => by
    simpa using away o (List.mem_append_left _ ho)
  have outY : ∀ o ∈ oy, o ≠ ℓA ∧ o ≠ ℓQ ∧ o ≠ h₁ ∧ o ≠ h₂ := fun o ho => by
    simpa using away o (List.mem_append_right _ ho)
  have cnt0 : ∀ x ∈ [ℓA,ℓQ,h₁,h₂], (ox ++ oy).count x = 0 := fun x hx =>
    List.count_eq_zero_of_not_mem fun h => away x h hx
  have portsR : (portList R).Perm ([ℓA,ℓQ,h₁,h₂] ++ ([ℓA,ℓQ,h₁,h₂] ++ (ox ++ oy))) := by
    rw [List.perm_iff_count]; intro x
    have hx := cnt0 x
    simp only [hR,deleteFaceNodes,portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,
      List.map_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil,List.mem_cons,List.not_mem_nil,
      or_false] at hx ⊢
    by_cases a : x = ℓA <;> by_cases b : x = ℓQ <;> by_cases c₁ : x = h₁ <;> by_cases c₂ : x = h₂ <;>
      simp_all <;> omega
  have twice : ∀ x ∈ [ℓA,ℓQ,h₁,h₂], (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x,List.count_append,List.count_append,List.count_eq_one_of_mem ndAll hx,
      cnt0 x hx]
  have wf' := m.wellFormed_replaceRegion_ports wf R [copyNode T.L ox,copyNode T.L oy] [ℓA,ℓQ,h₁,h₂] [] sub (ox ++ oy)
    portsR (by simp [portList,ports_copyNode]) ndAll List.nodup_nil (fun x hx h => away x h hx) (by simp) (by simp)
    (by simp) (by simp [copyNode])
  refine ⟨?_,wf'⟩
  refine macroDenote_replaceRegion T.alphabet m R _ [ℓA,ℓQ,h₁,h₂] [] _ sub wf.names
    (fun x hx => regionPorts x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [hR,deleteFaceNodes,portList,ports_copyNode,cornerNode]))
    ndAll (by simp) List.nodup_nil
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,fun h =>
      eraseAll_away m wf R sub p.1 (twice p.1 h) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  have keep : ∀ o ∈ ox ++ oy, macroWord (T.deleteFace m s ℓA ℓQ h₁ h₂ ox oy) o = macroWord m o := fun o ho =>
    macroWord_replaceRegion m R _ _ [] o (away o ho) (by simp)
  have validO : ∀ o ∈ ox ++ oy, Valid T.alphabet.dim (macroWord m o) (c o) := fun o ho =>
    valid o (List.mem_filter.mpr ⟨regionPorts o (by
      rcases List.mem_append.mp ho with h | h
      · simp [hR,deleteFaceNodes,portList,ports_copyNode,h]
      · simp [hR,deleteFaceNodes,portList,ports_copyNode,h]),by simpa using away o ho⟩)
  have single : ∀ (t : Bool) o, macroWord m o = [(T.L.strand t,false)] → Valid T.alphabet.dim (macroWord m o) (c o) →
      ∃ k, c o = [k] ∧ k < T.q := fun t o w v => by
    rw [w] at v
    obtain ⟨k,hk,lt⟩ := valid_single T.alphabet.dim v
    exact ⟨k,hk,T.dim_strand t ▸ lt⟩
  simp only [List.map_nil]
  rw [hR,deleteFaceNodes,T.deleteFace_region s m.1 (macroWord m) ℓA ℓQ h₁ h₂ ox oy oxne oyne ndAll away wℓA wℓQ wh₁ wh₂ c
    (fun o ho => single s o (wox o ho) (validO o (List.mem_append_left _ ho)))
    (fun o ho => single (!s) o (woy o ho) (validO o (List.mem_append_right _ ho)))]
  congr 1
  refine (regionValue_congr_word T.alphabet m.1 _ _ [] _ (fun x hx => ?_) c).symm
  rcases hx with hx | hx
  · simp at hx
  · refine keep x ?_
    simpa [portList,ports_copyNode] using hx

end ReplayTable

end SymPlGH.Record.Direct
