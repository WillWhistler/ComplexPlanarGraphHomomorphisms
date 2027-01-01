module

public import SymPlGH.Even.Direct.Bigon.BigonDelete

/-!
# The deletion of a petal without grafts at its leaf

See Lemma 14.9. When no fringe leaf of the shore of the leaf `v` lies on the black petal, the
corner leaf of `v` (its one-leg COPY node, its stem and its corner) is the host identity summed over its colours
(`mergeStem_spec`, Lemma 14.8): the host ribbons on either side of it are merged, and the corner of the hub reads the
host ribbon it writes. That corner, summed over its colour and its host loop, is the trace `Tr P = 1` of a rank one
projector, and it is deleted with its COPY leg (`loopCorner_region`, `macroDenote_deleteLoop`); the root tree of `v`
leaves no node.

* `ReplayTable.trace_cornerMat`, `ReplayTable.loopCorner_region`, `ReplayTable.deleteLoop`,
  `ReplayTable.macroDenote_deleteLoop`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.CopyPartition
open scoped BigOperators

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A corner coupon has trace one** (Lemma 14.4): both corners are rank one projectors. -/
theorem trace_cornerMat (hq : (T.q : K) ≠ 0) (s : Bool) (t : Fin T.q) : Matrix.trace (T.cornerMat s t.val) = 1 := by
  cases s
  · rw [T.cornerMat_false]
    simp only [Matrix.trace,Matrix.diag]
    unfold ReplayTable.Pm
    simp only [checkerboardRowProjection_apply,and_self]
    rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · rw [T.cornerMat_true]
    simp only [Matrix.trace,Matrix.diag]
    unfold ReplayTable.Qm
    simp only [checkerboardColumnProjection_apply,Fintype.card_fin,T.unit_entry,mul_one,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    field_simp

/-- **A corner reading its own host ribbon, deleted with its COPY leg** (Lemma 14.9): summed over its leg and the host
loop, the COPY node on `ℓA :: ox` with the corner from `h` to `h` is the COPY node on `ox`. -/
theorem loopCorner_region (s : Bool) (hq : (T.q : K) ≠ 0) (ws : WordProgram) (word : ℕ → Word) (ℓA h : ℕ)
    (ox : List ℕ) (oxne : ox ≠ []) (nd : ℓA ≠ h) (away : ∀ o ∈ ox, o ≠ ℓA ∧ o ≠ h)
    (wℓA : word ℓA = [(T.L.strand s,false)]) (wh : word h = [(T.L.host,false)])
    (c : ℕ → List ℕ) (cx : ∀ o ∈ ox, ∃ k, c o = [k] ∧ k < T.q) :
    regionValue T.alphabet ws word [ℓA,h] [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h] c =
      regionValue T.alphabet ws word [] [copyNode T.L ox] c := by
  set X := ox.flatMap c with hX
  have Xlt : ∀ d ∈ X, d < T.q := by
    intro d hd
    obtain ⟨o,ho,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨k,ck,lt⟩ := cx o ho
    rw [ck,List.mem_singleton] at hd
    rw [hd]; exact lt
  have Xne : X ≠ [] := by
    obtain ⟨o,os,rfl⟩ := List.exists_cons_of_ne_nil oxne
    obtain ⟨k,ck,-⟩ := cx o List.mem_cons_self
    simp [hX,ck]
  unfold regionValue
  simp only [sumCol_cons_single T.alphabet.dim word ℓA _ wℓA,sumCol_cons_single T.alphabet.dim word h _ wh]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have each : ∀ (t : Fin (T.alphabet.dim (T.L.strand s))) (a : Fin (T.alphabet.dim T.L.host)),
      vertexTensor T.alphabet ws word (Function.update (Function.update c ℓA [t.val]) h [a.val])
          (copyNode T.L (ℓA :: ox)) *
        vertexTensor T.alphabet ws word (Function.update (Function.update c ℓA [t.val]) h [a.val])
          (cornerNode (T.L.corner s) ℓA h h) =
      (if AllEqual (t.val :: X) then (1 : K) else 0) *
        T.cornerMat s t.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ := by
    intro t a
    have off : ∀ o ∈ ox, Function.update (Function.update c ℓA [t.val]) h [a.val] o = c o := fun o ho => by
      simp [(away o ho).1,(away o ho).2]
    have cA : Function.update (Function.update c ℓA [t.val]) h [a.val] ℓA = [t.val] := by simp [nd]
    have ch : Function.update (Function.update c ℓA [t.val]) h [a.val] h = [a.val] := by simp
    rw [vertexTensor_copyNode T.physical,
      T.cornerNode_entry s ws word _ ℓA h h t.val a.val a.val (T.dim_host ▸ a.isLt) (T.dim_host ▸ a.isLt) cA ch ch]
    simp only [List.flatMap_cons,cA,List.singleton_append,List.flatMap_congr fun o ho => off o ho]
    rfl
  simp only [each,← Finset.mul_sum]
  have tr : ∀ t : Fin (T.alphabet.dim (T.L.strand s)), ∑ a : Fin (T.alphabet.dim T.L.host),
      T.cornerMat s t.val ⟨a.val,T.dim_host ▸ a.isLt⟩ ⟨a.val,T.dim_host ▸ a.isLt⟩ = 1 := by
    intro t
    rw [← T.trace_cornerMat hq s ⟨t.val,T.dim_strand s ▸ t.isLt⟩,Matrix.trace]
    exact Fintype.sum_equiv (finCongr T.dim_host) _ _ fun a => rfl
  simp only [tr,mul_one]
  rw [vertexTensor_copyNode T.physical,← sum_allEqual_cons X Xne Xlt (n := T.q)]
  exact Fintype.sum_equiv (finCongr (T.dim_strand s)) _ _ fun t => rfl

/-- The drawing after the deletion of a corner that reads its own host ribbon, with its COPY leg. -/
def deleteLoop (m : Macro) (s : Bool) (ℓA h : ℕ) (ox : List ℕ) : Macro :=
  m.replaceRegion [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h] [copyNode T.L ox] [ℓA,h] []


/-- **The deletion of a corner that reads its own host ribbon, on the drawing** (Lemma 14.9): the value is kept and the
drawing stays well formed. -/
theorem macroDenote_deleteLoop (m : Macro) (wf : m.WellFormed) (hq : (T.q : K) ≠ 0) (s : Bool) (ℓA h : ℕ)
    (ox : List ℕ) (oxne : ox ≠ [])
    (sub : [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h].Subperm m.2.2) (nd : ℓA ≠ h)
    (away : ∀ o ∈ ox, o ≠ ℓA ∧ o ≠ h) (wℓA : macroWord m ℓA = [(T.L.strand s,false)])
    (wh : macroWord m h = [(T.L.host,false)]) (wox : ∀ o ∈ ox, macroWord m o = [(T.L.strand s,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.deleteLoop m s ℓA h ox) ∧
      (T.deleteLoop m s ℓA h ox).WellFormed := by
  set R := [copyNode T.L (ℓA :: ox),cornerNode (T.L.corner s) ℓA h h] with hR
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := by
    intro x hx
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact inM v (sub.subset hv) p hp'
  have ndAll : [ℓA,h].Nodup := by simp [nd]
  have away' : ∀ o ∈ ox, o ∉ [ℓA,h] := fun o ho hm => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with hm | hm
    · exact (away o ho).1 hm
    · exact (away o ho).2 hm
  have cnt0 : ∀ x ∈ [ℓA,h], ox.count x = 0 := fun x hx => List.count_eq_zero_of_not_mem fun hm => away' x hm hx
  have portsR : (portList R).Perm ([ℓA,h] ++ ([ℓA,h] ++ ox)) := by
    rw [List.perm_iff_count]; intro x
    have c0 := cnt0
    simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,
      List.map_nil,List.append_nil,List.count_append,List.count_cons,List.count_nil]
    omega
  have twice : ∀ x ∈ [ℓA,h], (portList R).count x = 2 := by
    intro x hx
    rw [(List.perm_iff_count.mp portsR) x,List.count_append,List.count_append,List.count_eq_one_of_mem ndAll hx,
      cnt0 x hx]
  have wf' := m.wellFormed_replaceRegion_ports wf R [copyNode T.L ox] [ℓA,h] [] sub ox
    portsR (by simp [portList,ports_copyNode]) ndAll List.nodup_nil (fun x hx hm => away' x hm hx) (by simp) (by simp)
    (by simp) (by simp [copyNode])
  refine ⟨?_,wf'⟩
  rw [← one_mul (macroDenote T.alphabet (T.deleteLoop m s ℓA h ox))]
  refine macroDenote_replaceRegion T.alphabet m R _ [ℓA,h] [] _ sub wf.names
    (fun x hx => regionPorts x (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> simp [hR,portList,ports_copyNode,cornerNode]))
    ndAll (by simp) List.nodup_nil
    (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,fun hm =>
      eraseAll_away m wf R sub p.1 (twice p.1 hm) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  have keep : ∀ o ∈ ox, macroWord (T.deleteLoop m s ℓA h ox) o = macroWord m o := fun o ho =>
    macroWord_replaceRegion m R _ _ [] o (away' o ho) (by simp)
  have single : ∀ o ∈ ox, ∃ k, c o = [k] ∧ k < T.q := fun o ho => by
    have v := valid o (List.mem_filter.mpr ⟨regionPorts o (by simp [hR,portList,ports_copyNode,ho]),
      by simpa using away' o ho⟩)
    rw [wox o ho] at v
    obtain ⟨k,hk,lt⟩ := valid_single T.alphabet.dim v
    exact ⟨k,hk,T.dim_strand s ▸ lt⟩
  simp only [List.map_nil,one_mul]
  rw [hR,T.loopCorner_region s hq m.1 (macroWord m) ℓA h ox oxne nd away wℓA wh c single]
  refine (regionValue_congr_word T.alphabet m.1 _ _ [] _ (fun x hx => ?_) c).symm
  rcases hx with hx | hx
  · simp at hx
  · refine keep x ?_
    simpa [portList,ports_copyNode] using hx

end ReplayTable

end SymPlGH.Record.Direct
