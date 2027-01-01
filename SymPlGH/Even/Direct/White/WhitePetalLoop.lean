module

public import SymPlGH.Even.Direct.CopyRange
public import SymPlGH.Even.Direct.FuseStep
public import SymPlGH.Even.Direct.StepWell
public import SymPlGH.Even.Direct.CrossStep

/-!
# Two corners of the hub fuse into a loop

Lemma 14.11 (the strand of the loop leaves the hub through `V` and comes back
through `F`, the identity `P_i F(y) P_x = F(h^Y_(xi) y) P_x`). After the corner `P_i` of the hub has passed the interval
`F` (the corner pass of Lemma 14.8) and the stem of the other occurrence `P_j` of the hub has been cleared through the
COPY node of the hub (Section 14), the two corners of the hub stand next to each other on the host path: `(ℓ₁; a → h)`
at the end of the stem of `P_i` and `(ℓ₂; h → b)` on the bare leg `ℓ₂` of the COPY node. Since both corners belong to
one root tree, `P_t P_x = [t = x] P_x` identifies the colour `t` at the end of the stem of `P_i` with the colour `x`
of the hub: the end leg `ℓ₁` becomes a leg of the COPY node and the stem of `P_i` closes into the loop of Lemma 14.11,
whose passage is the ordered composite of the passages on that stem (`loopFuse_region`). When that stem carries no
strip, `ℓ₁` is itself a leg of the COPY node and the corner `P_i` is removed with it (`bareLoop_region`).

* `ReplayTable.loopFuse_region`, `ReplayTable.loopFuse_spec`.
* `ReplayTable.bareLoop_region`, `ReplayTable.bareLoop_spec`.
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

/-- A list with a middle entry has all entries equal when that entry equals the head and the rest
are equal. -/
theorem allEqual_cons_middle_iff (j i : ℕ) (u v : List ℕ) :
    AllEqual (j :: (u ++ i :: v)) ↔ i = j ∧ AllEqual (j :: (u ++ v)) := by
  have p : (j :: (u ++ i :: v)).Perm (i :: j :: (u ++ v)) := by
    rw [List.perm_iff_count]; intro x
    simp only [List.count_cons,List.count_append]; omega
  have e : AllEqual (j :: (u ++ i :: v)) ↔ AllEqual (i :: j :: (u ++ v)) := by
    unfold AllEqual
    exact ⟨fun h a ha b hb => h a (p.symm.subset ha) b (p.symm.subset hb),
      fun h a ha b hb => h a (p.subset ha) b (p.subset hb)⟩
  rw [e,allEqual_cons_cons_iff]

/-- **Two corners of the hub fuse into a loop** (Lemma 14.11): the COPY node on `ℓ₂ :: X` with the corners `(ℓ₁; a → h)`
and `(ℓ₂; h → b)` of the shore `s`, summed over `h`, equals the COPY node on `ℓ₁ :: ℓ₂ :: X` with the corner
`(ℓ₂; a → b)` (`P_t P_x = [t = x] P_x`, the end leg `ℓ₁` of the stem of the first corner joining the root). -/
theorem loopFuse_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ)
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (w₂ : word ℓ₂ = [(T.L.strand s,false)])
    (wh : word h = [(T.L.host,false)]) (c : ℕ → List ℕ)
    (v₁ : Valid T.alphabet.dim (word ℓ₁) (c ℓ₁)) (v₂ : Valid T.alphabet.dim (word ℓ₂) (c ℓ₂))
    (va : Valid T.alphabet.dim (word a) (c a)) (vb : Valid T.alphabet.dim (word b) (c b))
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) :
    regionValue T.alphabet ws word [h]
        [copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] c =
      regionValue T.alphabet ws word []
        [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨m1,m2,m3⟩,⟨k1,k2⟩,l1⟩ := distinct
  obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim (w₁ ▸ v₁)
  obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim (w₂ ▸ v₂)
  obtain ⟨a₀,ca,ha⟩ := valid_single T.alphabet.dim (wa ▸ va)
  obtain ⟨b₀,cb,hb⟩ := valid_single T.alphabet.dim (wb ▸ vb)
  have iq : i < T.q := (dim_strand T s) ▸ hi
  have jq : j < T.q := (dim_strand T s) ▸ hj
  have keepX : ∀ m : List ℕ, X.flatMap (Function.update c h m) = X.flatMap c := fun m =>
    List.flatMap_congr fun e he => Function.update_of_ne (fun h' => apart e he (by simp [h'])) _ _
  unfold regionValue
  simp only [sumCol,wh,sumOver,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    vertexTensor_corner,vertexTensor_copyNode T.physical,List.flatMap_cons,Function.update_apply,
    Ne.symm k1,Ne.symm k2,Ne.symm m1,Ne.symm n2,m1,n2,↓reduceIte,ci,cj,ca,cb,List.singleton_append,List.cons_append,
    List.nil_append,keepX]
  have re := corner_pair_sum T s i j a₀ b₀ iq jq (if AllEqual (j :: X.flatMap c) then (1 : K) else 0)
  rw [show (∑ m : Fin (T.alphabet.dim T.L.host),
      (if AllEqual (j :: X.flatMap c) then (1 : K) else 0) *
        ((if s then cornerQEntry T.H [i,a₀,m.val] else cornerPEntry [i,a₀,m.val]) *
          (if s then cornerQEntry T.H [j,m.val,b₀] else cornerPEntry [j,m.val,b₀]))) =
      ∑ m : Fin (T.alphabet.dim T.L.host),
        (if s then cornerQEntry T.H [i,a₀,m.val] else cornerPEntry [i,a₀,m.val]) *
          ((if s then cornerQEntry T.H [j,m.val,b₀] else cornerPEntry [j,m.val,b₀]) *
            (if AllEqual (j :: X.flatMap c) then (1 : K) else 0)) from
    Finset.sum_congr rfl fun m _ => by ring,re]
  by_cases same : i = j
  · subst same
    simp only [↓reduceIte,allEqual_cons_cons_iff,true_and]
    ring
  · simp only [same,↓reduceIte,allEqual_cons_cons_iff,false_and]
    ring

/-- **The corner of the hub on a bare leg leaves the root** (Lemma 14.11, when the stem of `P_i` carries no strip): the
COPY node on `ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)` with the corners `(ℓ₁; a → h)` and `(ℓ₂; h → b)`, summed over `ℓ₁` and `h`,
equals the COPY node on `ℓ₂ :: (X₁ ++ X₂)` with the corner `(ℓ₂; a → b)` (`P_x P_x = P_x`). -/
theorem bareLoop_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : word ℓ₁ = [(T.L.strand s,false)]) (w₂ : word ℓ₂ = [(T.L.strand s,false)])
    (wh : word h = [(T.L.host,false)]) (c : ℕ → List ℕ)
    (v₂ : Valid T.alphabet.dim (word ℓ₂) (c ℓ₂))
    (va : Valid T.alphabet.dim (word a) (c a)) (vb : Valid T.alphabet.dim (word b) (c b))
    (wa : word a = [(T.L.host,false)]) (wb : word b = [(T.L.host,false)]) :
    regionValue T.alphabet ws word [ℓ₁,h]
        [copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] c =
      regionValue T.alphabet ws word []
        [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₂ a b] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨m1,m2,m3⟩,⟨k1,k2⟩,l1⟩ := distinct
  obtain ⟨j,cj,hj⟩ := valid_single T.alphabet.dim (w₂ ▸ v₂)
  obtain ⟨a₀,ca,ha⟩ := valid_single T.alphabet.dim (wa ▸ va)
  obtain ⟨b₀,cb,hb⟩ := valid_single T.alphabet.dim (wb ▸ vb)
  have jq : j < T.q := (dim_strand T s) ▸ hj
  have keep : ∀ (Y : List ℕ), (∀ e ∈ Y, e ∉ [ℓ₁,ℓ₂,h]) → ∀ (i m : List ℕ),
      Y.flatMap (Function.update (Function.update c ℓ₁ i) h m) = Y.flatMap c := by
    intro Y hY i m
    refine List.flatMap_congr fun e he => ?_
    have e1 : e ≠ ℓ₁ := fun h' => hY e he (by simp [h'])
    have e3 : e ≠ h := fun h' => hY e he (by simp [h'])
    rw [Function.update_of_ne e3,Function.update_of_ne e1]
  have k₁ := keep X₁ fun e he => apart e (List.mem_append_left _ he)
  have k₂ := keep X₂ fun e he => apart e (List.mem_append_right _ he)
  unfold regionValue
  simp only [sumCol,w₁,wh,sumOver,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    vertexTensor_corner,vertexTensor_copyNode T.physical,List.flatMap_cons,List.flatMap_append,Function.update_apply,
    Ne.symm k1,Ne.symm k2,Ne.symm m1,Ne.symm m2,Ne.symm m3,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,n1,n2,n3,n4,
    m1,m2,m3,k1,k2,↓reduceIte,cj,ca,cb,List.singleton_append,List.cons_append,List.nil_append,k₁,k₂]
  have lt : ∀ i : Fin (T.alphabet.dim (T.L.strand s)), i.val < T.q := fun i => (dim_strand T s) ▸ i.isLt
  have inner : ∀ i : Fin (T.alphabet.dim (T.L.strand s)),
      (∑ m : Fin (T.alphabet.dim T.L.host),
        (if AllEqual (j :: (X₁.flatMap c ++ i.val :: X₂.flatMap c)) then (1 : K) else 0) *
          ((if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
            (if s then cornerQEntry T.H [j,m.val,b₀] else cornerPEntry [j,m.val,b₀]))) =
        if i.val = j then (if AllEqual (j :: (X₁.flatMap c ++ X₂.flatMap c)) then (1 : K) else 0) *
          (if s then cornerQEntry T.H [j,a₀,b₀] else cornerPEntry [j,a₀,b₀]) else 0 := by
    intro i
    rw [show (∑ m : Fin (T.alphabet.dim T.L.host),
        (if AllEqual (j :: (X₁.flatMap c ++ i.val :: X₂.flatMap c)) then (1 : K) else 0) *
          ((if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
            (if s then cornerQEntry T.H [j,m.val,b₀] else cornerPEntry [j,m.val,b₀]))) =
        ∑ m : Fin (T.alphabet.dim T.L.host),
          (if s then cornerQEntry T.H [i.val,a₀,m.val] else cornerPEntry [i.val,a₀,m.val]) *
            ((if s then cornerQEntry T.H [j,m.val,b₀] else cornerPEntry [j,m.val,b₀]) *
              (if AllEqual (j :: (X₁.flatMap c ++ i.val :: X₂.flatMap c)) then (1 : K) else 0)) from
      Finset.sum_congr rfl fun m _ => by ring,corner_pair_sum T s i.val j a₀ b₀ (lt i) jq]
    by_cases same : i.val = j
    · rw [same]
      simp only [↓reduceIte,allEqual_cons_middle_iff,true_and]
      ring
    · simp [same]
  simp only [inner]
  rw [sum_fin_single j hj _ fun x hx => by simp [hx]]
  simp only [↓reduceIte]


/-- The drawing after the two corners of the hub fuse into a loop. -/
def loopFuse (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ) : Macro :=
  m.replaceRegion [copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b]
    [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b] [h] []

/-- **The two corners of the hub fuse into a loop, on the drawing** (Lemma 14.11): value, well-formedness, nodes, names
and words of the fused drawing. -/
theorem loopFuse_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X : List ℕ) (Y : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] ++ Y))
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wh : macroWord m h = [(T.L.host,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.loopFuse m s ℓ₁ ℓ₂ h a b X) ∧
      (T.loopFuse m s ℓ₁ ℓ₂ h a b X).WellFormed ∧
      (T.loopFuse m s ℓ₁ ℓ₂ h a b X).2.2.Perm
        (Y ++ [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b]) ∧
      (T.loopFuse m s ℓ₁ ℓ₂ h a b X).1 = m.1 ∧
      (∀ e, e ∈ (T.loopFuse m s ℓ₁ ℓ₂ h a b X).2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ≠ h) ∧
      (∀ e, e ≠ h → macroWord (T.loopFuse m s ℓ₁ ℓ₂ h a b X) e = macroWord m e) := by
  set R := [copyNode T.L (ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₁ a h,cornerNode (T.L.corner s) ℓ₂ h b] with hR
  set R' := [copyNode T.L (ℓ₁ :: ℓ₂ :: X),cornerNode (T.L.corner s) ℓ₂ a b] with hR'
  set m' := T.loopFuse m s ℓ₁ ℓ₂ h a b X with hm'
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have distinct₀ := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,l1⟩ := distinct
  have hX : h ∉ X := fun hx => apart h hx (by simp)
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have countH : (portList R).count h = 2 := by
    simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
      cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,List.count_eq_zero_of_not_mem hX]
    simp [Ne.symm n2,Ne.symm k1,j1,j2,Ne.symm j1,Ne.symm j2,n2,k1]
  have keepW : ∀ e, e ≠ h → macroWord m' e = macroWord m e := fun e he =>
    macroWord_replaceRegion m R R' [h] [] e (by simp [he]) (by simp)
  have names' : ∀ e, e ∈ m'.2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ≠ h := by
    intro e
    rw [hm',loopFuse,mem_names_replaceRegion]
    simp
  have Bd := (ℓ₂ :: X) ++ [ℓ₁,a] ++ [ℓ₂,b]
  have portsR : (portList R).Perm ([h] ++ ([h] ++ ((ℓ₂ :: X) ++ [ℓ₁,a] ++ [ℓ₂,b]))) := by
    rw [List.perm_iff_count]; intro x
    simp only [hR,portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,List.count_append,
      List.count_cons,List.count_nil,List.map_id']
    omega
  have portsR' : (portList R').Perm (([] : List (ℕ × ℕ)).map Prod.fst ++
      (([] : List (ℕ × ℕ)).map Prod.fst ++ ((ℓ₂ :: X) ++ [ℓ₁,a] ++ [ℓ₂,b]))) := by
    rw [List.perm_iff_count]; intro x
    simp only [hR',portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,List.count_append,
      List.count_cons,List.count_nil,List.map_id']
    omega
  have hBd : h ∉ (ℓ₂ :: X) ++ [ℓ₁,a] ++ [ℓ₂,b] := by
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,not_or]
    exact ⟨⟨⟨Ne.symm k1,hX⟩,Ne.symm n2,j1⟩,Ne.symm k1,j2⟩
  have wf' : m'.WellFormed :=
    Macro.wellFormed_replaceRegion_ports m wf R R' [h] [] sub _ portsR portsR' (by simp) (by simp)
      (fun x hx => by simp at hx; subst hx; exact hBd) (by simp) (by simp) (by simp)
      (fun v hv recipe hr => by
        simp only [hR',List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · simp [copyNode] at hr
        · simp [cornerNode] at hr)
  refine ⟨?_,wf',Macro.replaceRegion_nodes m R R' [h] [] Y hn,rfl,names',keepW⟩
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R R' [h] [] 1 sub wf.names
    (fun x hx => by simp at hx; subst hx; exact regionPorts _ (by simp [hR,portList,cornerNode]))
    (by simp) (fun x hx _ => by simp at hx) (by simp)
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun hI => by
        simp only [List.mem_singleton] at hI
        exact eraseAll_away m wf R sub p.1 (hI ▸ countH) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul]
  have mem : ∀ x ∈ portList R, x ≠ h → Valid T.alphabet.dim (macroWord m x) (c x) := fun x hx hxh =>
    valid x (List.mem_filter.mpr ⟨regionPorts x hx,by simp [hxh]⟩)
  have v₁ := mem ℓ₁ (by simp [hR,portList,cornerNode]) n2
  have v₂ := mem ℓ₂ (by simp [hR,portList,copyNode]) k1
  have va := mem a (by simp [hR,portList,cornerNode]) (Ne.symm j1)
  have vb := mem b (by simp [hR,portList,cornerNode]) (Ne.symm j2)
  rw [T.loopFuse_region s m.1 (macroWord m) ℓ₁ ℓ₂ h a b X distinct₀ apart w₁ w₂ wh c v₁ v₂ va vb wa wb]
  simp only [List.map_nil]
  refine (regionValue_congr_word T.alphabet m.1 _ _ [] R' (fun x hx => ?_) c).symm
  rcases hx with hx | hx
  · simp at hx
  · refine keepW x fun hxh => ?_
    subst hxh
    simp only [hR',portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Function.comp_def,
      List.map_id'] at hx
    rcases hx with (h' | h' | h') | (h' | h' | h')
    · exact n2 h'.symm
    · exact k1 h'.symm
    · exact hX h'
    · exact k1 h'.symm
    · exact j1 h'
    · exact j2 h'

/-- The drawing after the corner of the hub on a bare leg leaves the root. -/
def bareLoop (m : Macro) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ) : Macro :=
  m.replaceRegion [copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b]
    [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₂ a b] [ℓ₁,h] []

/-- **The corner of the hub on a bare leg leaves the root, on the drawing** (Lemma 14.11 with a bare stem): value,
well-formedness, nodes, names and words. -/
theorem bareLoop_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (ℓ₁ ℓ₂ h a b : ℕ) (X₁ X₂ : List ℕ)
    (Y : List MacroVertex)
    (hn : m.2.2.Perm ([copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
      cornerNode (T.L.corner s) ℓ₂ h b] ++ Y))
    (distinct : [ℓ₁,ℓ₂,h,a,b].Nodup) (apart : ∀ e ∈ X₁ ++ X₂, e ∉ [ℓ₁,ℓ₂,h])
    (w₁ : macroWord m ℓ₁ = [(T.L.strand s,false)]) (w₂ : macroWord m ℓ₂ = [(T.L.strand s,false)])
    (wh : macroWord m h = [(T.L.host,false)]) (wa : macroWord m a = [(T.L.host,false)])
    (wb : macroWord m b = [(T.L.host,false)]) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂) ∧
      (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂).WellFormed ∧
      (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂).2.2.Perm
        (Y ++ [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₂ a b]) ∧
      (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂).1 = m.1 ∧
      (∀ e, e ∈ (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂).2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,h]) ∧
      (∀ e, e ∉ [ℓ₁,h] → macroWord (T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂) e = macroWord m e) := by
  set R := [copyNode T.L (ℓ₂ :: (X₁ ++ ℓ₁ :: X₂)),cornerNode (T.L.corner s) ℓ₁ a h,
    cornerNode (T.L.corner s) ℓ₂ h b] with hR
  set R' := [copyNode T.L (ℓ₂ :: (X₁ ++ X₂)),cornerNode (T.L.corner s) ℓ₂ a b] with hR'
  set m' := T.bareLoop m s ℓ₁ ℓ₂ h a b X₁ X₂ with hm'
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have distinct₀ := distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at distinct
  obtain ⟨⟨n1,n2,n3,n4⟩,⟨k1,k2,k3⟩,⟨j1,j2⟩,l1⟩ := distinct
  have hX₁ : ∀ e ∈ [ℓ₁,h], e ∉ X₁ := fun e he hx => apart e (List.mem_append_left _ hx) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢; tauto)
  have hX₂ : ∀ e ∈ [ℓ₁,h], e ∉ X₂ := fun e he hx => apart e (List.mem_append_right _ hx) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢; tauto)
  have regionPorts : ∀ x ∈ portList R, x ∈ m.2.1.map Prod.fst := fun x hx => m.portList_mem wf sub hx
  have count2 : ∀ e ∈ [ℓ₁,h], (portList R).count e = 2 := by
    intro e he
    have c₁ := List.count_eq_zero_of_not_mem (hX₁ e he)
    have c₂ := List.count_eq_zero_of_not_mem (hX₂ e he)
    simp only [hR,portList,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.count_append,ports_copyNode,
      cornerNode,List.map_cons,List.map_nil,List.count_cons,List.count_nil,c₁,c₂]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> simp [*,Ne.symm n1,Ne.symm n2,Ne.symm n3,Ne.symm n4,Ne.symm k1,Ne.symm k2,Ne.symm k3,
      Ne.symm j1,Ne.symm j2]
  have keepW : ∀ e, e ∉ [ℓ₁,h] → macroWord m' e = macroWord m e := fun e he =>
    macroWord_replaceRegion m R R' [ℓ₁,h] [] e he (by simp)
  have names' : ∀ e, e ∈ m'.2.1.map Prod.fst ↔ e ∈ m.2.1.map Prod.fst ∧ e ∉ [ℓ₁,h] := by
    intro e
    rw [hm',bareLoop,mem_names_replaceRegion]
    simp
  have portsR : (portList R).Perm ([ℓ₁,h] ++ ([ℓ₁,h] ++ ((ℓ₂ :: (X₁ ++ X₂)) ++ [a] ++ [ℓ₂,b]))) := by
    rw [List.perm_iff_count]; intro x
    simp only [hR,portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.map_append,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,
      List.count_append,List.count_cons,List.count_nil,List.map_id']
    omega
  have portsR' : (portList R').Perm (([] : List (ℕ × ℕ)).map Prod.fst ++
      (([] : List (ℕ × ℕ)).map Prod.fst ++ ((ℓ₂ :: (X₁ ++ X₂)) ++ [a] ++ [ℓ₂,b]))) := by
    rw [List.perm_iff_count]; intro x
    simp only [hR',portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.map_append,List.append_nil,List.cons_append,List.nil_append,Function.comp_def,
      List.count_append,List.count_cons,List.count_nil,List.map_id']
    omega
  have IBd : ∀ x ∈ [ℓ₁,h], x ∉ (ℓ₂ :: (X₁ ++ X₂)) ++ [a] ++ [ℓ₂,b] := by
    intro x hx hm
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · rcases hm with ((h' | h' | h') | h') | (h' | h')
      · exact n1 h'
      · exact hX₁ _ (by simp) h'
      · exact hX₂ _ (by simp) h'
      · exact n3 h'
      · exact n1 h'
      · exact n4 h'
    · rcases hm with ((h' | h' | h') | h') | (h' | h')
      · exact k1 h'.symm
      · exact hX₁ _ (by simp) h'
      · exact hX₂ _ (by simp) h'
      · exact j1 h'
      · exact k1 h'.symm
      · exact j2 h'
  have wf' : m'.WellFormed :=
    Macro.wellFormed_replaceRegion_ports m wf R R' [ℓ₁,h] [] sub _ portsR portsR' (by simp [n2]) (by simp)
      IBd (by simp) (by simp) (by simp)
      (fun v hv recipe hr => by
        simp only [hR',List.mem_cons,List.not_mem_nil,or_false] at hv
        rcases hv with rfl | rfl
        · simp [copyNode] at hr
        · simp [cornerNode] at hr)
  refine ⟨?_,wf',Macro.replaceRegion_nodes m R R' [ℓ₁,h] [] Y hn,rfl,names',keepW⟩
  rw [← one_mul (macroDenote T.alphabet m')]
  refine macroDenote_replaceRegion T.alphabet m R R' [ℓ₁,h] [] 1 sub wf.names
    (fun x hx => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact regionPorts _ (by simp [hR,portList,cornerNode])
      · exact regionPorts _ (by simp [hR,portList,cornerNode]))
    (by simp [n2]) (fun x hx _ => by simp at hx) (by simp)
    (fun v hv p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,
      fun hI => eraseAll_away m wf R sub p.1 (count2 p.1 hI) v hv (List.mem_map_of_mem hp)⟩)
    (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) recipe hr)
    ?_
  intro c valid
  rw [one_mul]
  have mem : ∀ x ∈ portList R, x ∉ [ℓ₁,h] → Valid T.alphabet.dim (macroWord m x) (c x) := fun x hx hxh =>
    valid x (List.mem_filter.mpr ⟨regionPorts x hx,by simpa using hxh⟩)
  have v₂ := mem ℓ₂ (by simp [hR,portList,copyNode]) (by simp [Ne.symm n1,k1])
  have va := mem a (by simp [hR,portList,cornerNode]) (by simp [Ne.symm n3,Ne.symm j1])
  have vb := mem b (by simp [hR,portList,cornerNode]) (by simp [Ne.symm n4,Ne.symm j2])
  rw [T.bareLoop_region s m.1 (macroWord m) ℓ₁ ℓ₂ h a b X₁ X₂ distinct₀ apart w₁ w₂ wh c v₂ va vb wa wb]
  simp only [List.map_nil]
  refine (regionValue_congr_word T.alphabet m.1 _ _ [] R' (fun x hx => ?_) c).symm
  rcases hx with hx | hx
  · simp at hx
  · refine keepW x fun hxI => ?_
    simp only [hR',portList,copyNode,cornerNode,List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_map,
      List.map_nil,List.map_append,List.append_nil,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      Function.comp_def,List.map_id'] at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hxI
    rcases hxI with rfl | rfl
    · rcases hx with (h' | h' | h') | (h' | h' | h')
      · exact n1 h'
      · exact hX₁ _ (by simp) h'
      · exact hX₂ _ (by simp) h'
      · exact n1 h'
      · exact n3 h'
      · exact n4 h'
    · rcases hx with (h' | h' | h') | (h' | h' | h')
      · exact k1 h'.symm
      · exact hX₁ _ (by simp) h'
      · exact hX₂ _ (by simp) h'
      · exact k1 h'.symm
      · exact j1 h'
      · exact j2 h'

end ReplayTable

end SymPlGH.Record.Direct
