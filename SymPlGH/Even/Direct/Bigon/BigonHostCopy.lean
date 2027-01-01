module

public import SymPlGH.Even.Direct.ClearOpt
public import SymPlGH.Even.Direct.PassWell
public import SymPlGH.Even.Direct.CopyPassage
public import SymPlGH.Even.Direct.Degree.DegreeTwoMove

/-!
# A two-leg COPY node on a host ribbon

See Section 14. A COPY node with two legs is the identity: a corner may read its host
ribbon through it (`insertHostCopy_spec`). Before the sweep of a black bigon each bare corner reads a fresh ribbon
this way, so that the host ribbons of the two bare corners are distinct even when the bare corners are adjacent on a
host ribbon; the COPY node is contracted again afterwards (`removeHostCopy_spec`).

* `ReplayTable.hostCopy_region`, `ReplayTable.insertHostCopy`, `ReplayTable.insertHostCopy_spec`.
* `ReplayTable.removeHostCopy_spec`: the two-leg COPY node is merged away after the sweep.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A corner reading through a two-leg COPY node** (Section 14): the corner reading `u`, with the COPY node on `bin`
and `u`, summed over `u`, is the corner reading `bin`. -/
theorem hostCopy_region (ws : WordProgram) (word : ℕ → Word) (label r bin u bout : ℕ)
    (wbin : word bin = [(T.L.host,false)]) (wu : word u = [(T.L.host,false)]) (nd : [r,bin,u,bout].Nodup)
    (c : ℕ → List ℕ) (i : ℕ) (hi : i < T.q) (ci : c bin = [i]) :
    regionValue T.alphabet ws word [u] [cornerNode label r u bout,copyNode T.L [bin,u]] c =
      regionValue T.alphabet ws word [] [cornerNode label r bin bout] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨n₁,n₂,n₃⟩,⟨n₄,n₅⟩,n₆,-⟩ := nd
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word u _ wu]
  simp only [sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have term : ∀ k : Fin (T.alphabet.dim T.L.host),
      vertexTensor T.alphabet ws word (Function.update c u [k.val]) (cornerNode label r u bout) *
        vertexTensor T.alphabet ws word (Function.update c u [k.val]) (copyNode T.L [bin,u]) =
      if k.val = i then vertexTensor T.alphabet ws word c (cornerNode label r bin bout) else 0 := by
    intro k
    rw [vertexTensor_copyNode T.physical]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,Function.update_self,
      Function.update_of_ne n₄,ci]
    by_cases e : k.val = i
    · have all : AllEqual ([i] ++ [k.val]) := by rw [e]; exact (allEqual_cons_cons _ _ _).mpr ⟨rfl,by simp [AllEqual]⟩
      simp only [all,↓reduceIte,mul_one,e]
      unfold vertexTensor cornerNode
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,portWord,portColour,Bool.false_eq_true,↓reduceIte,
        Function.update_self,Function.update_of_ne n₂,Function.update_of_ne (Ne.symm n₆),wu,wbin,ci,e]
      have all' : AllEqual ([i] ++ [i]) := by rw [e] at all; exact all
      simp only [all',↓reduceIte,mul_one]
    · have nall : ¬ AllEqual ([i] ++ [k.val]) := fun h => e ((allEqual_cons_cons _ _ _).mp h).1
      simp only [nall,↓reduceIte,mul_zero,e]
  rw [Finset.sum_congr rfl fun k _ => term k]
  rw [Finset.sum_eq_single (⟨i,by rw [T.dim_host]; exact hi⟩ : Fin (T.alphabet.dim T.L.host))
    (fun b _ hb => by simp only [show ¬ (b.val = i) from fun h => hb (Fin.ext h),↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp


/-- The drawing in which the corner on `r` reads the fresh ribbon `u` through a two-leg COPY node on `bin` and `u`. -/
def insertHostCopy (m : Macro) (label r bin bout u : ℕ) : Macro :=
  m.replaceRegion [cornerNode label r bin bout] [cornerNode label r u bout,copyNode T.L [bin,u]] [] [(u,m.address bin)]

/-- **The insertion of a two-leg COPY node before a corner, on the drawing** (Section 14): the value
is kept, the drawing
stays well formed, the old ribbons keep their words and the new ribbon reads the word of `bin`. -/
theorem insertHostCopy_spec (m : Macro) (wf : m.WellFormed) (label r bin bout u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (cornerNode label r bin bout :: X)) (wbin : macroWord m bin = [(T.L.host,false)])
    (nd : [r,bin,bout].Nodup) (new : u ∉ m.2.1.map Prod.fst) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.insertHostCopy m label r bin bout u) ∧
      (T.insertHostCopy m label r bin bout u).WellFormed ∧
      (T.insertHostCopy m label r bin bout u).2.2.Perm (X ++ [cornerNode label r u bout,copyNode T.L [bin,u]]) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ (T.insertHostCopy m label r bin bout u).2.1.map Prod.fst ∧
        macroWord (T.insertHostCopy m label r bin bout u) e = macroWord m e) ∧
      (∀ e ∈ (T.insertHostCopy m label r bin bout u).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e = u) ∧
      macroWord (T.insertHostCopy m label r bin bout u) u = [(T.L.host,false)] ∧
      (T.insertHostCopy m label r bin bout u).1 = m.1 := by
  set R := [cornerNode label r bin bout] with hR
  set R' := [cornerNode label r u bout,copyNode T.L [bin,u]] with hR'
  set fr := [(u,m.address bin)] with hfr
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have port_in : ∀ x ∈ [r,bin,bout], x ∈ m.2.1.map Prod.fst := fun x hx => by
    have hv : cornerNode label r bin bout ∈ m.2.2 := hn.symm.subset List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact inM _ hv (x,false) (by simp [cornerNode])
    · exact inM _ hv (x,false) (by simp [cornerNode])
    · exact inM _ hv (x,false) (by simp [cornerNode])
  have away : u ∉ [r,bin,bout] := fun h => new (port_in u h)
  have frNames : fr.map Prod.fst = [u] := rfl
  have ndFr : (fr.map Prod.fst).Nodup := by rw [frNames]; exact List.nodup_singleton u
  have m'eq : T.insertHostCopy m label r bin bout u = m.replaceRegion R R' [] fr := rfl
  rw [m'eq]
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∈ (m.replaceRegion R R' [] fr).2.1.map Prod.fst ∧
      macroWord (m.replaceRegion R R' [] fr) e = macroWord m e := fun e he =>
    Macro.keep_replaceRegion m R R' [] fr e he (by simp) (by
      rw [frNames]; intro h; rw [List.mem_singleton] at h; subst h; exact new he)
  have wu : macroWord (m.replaceRegion R R' [] fr) u = [(T.L.host,false)] := by
    rw [macroWord_replaceRegion_fresh m R R' [] fr ndFr u (m.address bin) (by simp [hfr]) (fun h => absurd h new)]
    exact wbin
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd away
  obtain ⟨⟨n₁,n₂⟩,n₃,-⟩ := nd
  obtain ⟨a₁,a₂,a₃⟩ := away
  have portsR : (portList R).Perm ([] ++ ([] ++ [r,bin,bout])) := by simp [hR,portList,cornerNode]
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ [r,bin,bout])) := by
    rw [frNames,List.perm_iff_count]; intro x
    simp only [hR',portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,cornerNode,List.map_cons,List.map_nil,
      List.append_nil,List.cons_append,List.nil_append,List.count_cons,List.count_nil]
    by_cases h₁ : u = x <;> by_cases h₂ : r = x <;> by_cases h₃ : bin = x <;> by_cases h₄ : bout = x <;>
      simp_all
  have wf' := m.wellFormed_replaceRegion_ports wf R R' [] fr sub [r,bin,bout] portsR portsR' List.nodup_nil ndFr
    (by simp) (by rw [frNames]; intro x hx; rw [List.mem_singleton] at hx; subst hx; simp [a₁,a₂,a₃]) (fun e he h => by rw [frNames,List.mem_singleton] at he; subst he; exact absurd h new)
    (fun r' hr => by
      simp only [hfr,List.mem_cons,List.not_mem_nil,or_false] at hr
      subst hr; exact m.address_lt wf bin (port_in bin (by simp)))
    (by simp [hR',copyNode,cornerNode])
  refine ⟨?_,wf',?_,keep,fun e he => ?_,wu,rfl⟩
  · rw [← one_mul (macroDenote T.alphabet (m.replaceRegion R R' [] fr))]
    refine macroDenote_replaceRegion T.alphabet m R R' [] fr 1 sub wf.names (by simp) List.nodup_nil
      (fun e he h => by rw [frNames,List.mem_singleton] at he; subst he; exact absurd h new) ndFr
      (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,by simp⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    have vb := valid bin (List.mem_filter.mpr ⟨port_in bin (by simp),by simp⟩)
    rw [wbin] at vb
    obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim vb
    rw [one_mul,frNames,hR',T.hostCopy_region m.1 _ label r bin u bout
      (by rw [(keep bin (port_in bin (by simp))).2]; exact wbin) wu
      (by simp [n₁,n₂,n₃,a₁,a₂,a₃,Ne.symm a₁,Ne.symm a₂,Ne.symm a₃]) c i (T.dim_host ▸ hi) ci]
    refine regionValue_congr_word T.alphabet m.1 _ _ [] _ (fun x hx => ?_) c
    rcases hx with hx | hx
    · simp at hx
    · exact (keep x (port_in x (by simpa [hR,portList,cornerNode] using hx))).2.symm
  · simp only [Macro.replaceRegion]
    have := eraseAll_perm R hn
    rw [show cornerNode label r bin bout :: X = R ++ X from rfl,eraseAll_append_left] at this
    exact this.append_right _
  · rcases Macro.names_replaceRegion_sub m R R' [] fr e he with h | h
    · exact Or.inl h
    · rw [frNames,List.mem_singleton] at h; exact Or.inr h


/-- **The removal of a two-leg COPY node on a host ribbon** (for Lemma 14.13): the COPY node on `a`
and `u` is contracted, `u`
renamed to `a`; value, well-formedness, nodes and the words of the other ribbons. -/
theorem removeHostCopy_spec (m : Macro) (wf : m.WellFormed) (a u : ℕ) (X : List MacroVertex)
    (hn : m.2.2.Perm (copyNode T.L [a,u] :: X)) (wa : macroWord m a = [(T.L.host,false)])
    (wu : macroWord m u = [(T.L.host,false)]) (au : a ≠ u) :
    macroDenote T.alphabet m = macroDenote T.alphabet (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) ∧
      (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).WellFormed ∧
      (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).2.2.Perm (X.map (renameNode (mergeRename [(a,u)]))) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ≠ u → e ∈ (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]).2.1.map Prod.fst ∧
        macroWord (m.mergeRegion [copyNode T.L [a,u]] [] [(a,u)]) e = macroWord m e) := by
  have sub : [copyNode T.L [a,u]].Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have hv : copyNode T.L [a,u] ∈ m.2.2 := hn.symm.subset List.mem_cons_self
  have aIn : a ∈ m.2.1.map Prod.fst := wf.ports _ hv (a,false) (by simp [copyNode])
  have uIn : u ∈ m.2.1.map Prod.fst := wf.ports _ hv (u,false) (by simp [copyNode])
  have portsR : (portList [copyNode T.L [a,u]]).Perm ([] ++ ([] ++ ([(a,u)].map Prod.fst ++ [(a,u)].map Prod.snd))) := by
    simp [portList,ports_copyNode]
  have nd : (([] : List ℕ) ++ ([(a,u)].map Prod.fst ++ [(a,u)].map Prod.snd)).Nodup := by simp [au]
  refine ⟨?_,m.wellFormed_mergeRegion wf _ [] _ sub portsR nd,m.mergeRegion_nodes _ [] _ X hn,fun e he eu => ?_⟩
  · refine macroDenote_mergeRegion T.alphabet m _ [] [(a,u)] sub wf.names (by simp) (by simpa using uIn) List.nodup_nil
      (by simp) (by simp) (by simp [au]) (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact ⟨aIn,by simp⟩)
      (by simp [wa,wu])
      (fun v hv' p hp => ⟨wf.ports v ((eraseAll_append_perm m.2.2 _ sub).subset (List.mem_append_left _ hv')) p hp,
        by simp⟩) ?_
    intro c valid
    have va := valid a (Or.inl (List.mem_filter.mpr ⟨aIn,by simp [au]⟩))
    have vu := valid u (Or.inr (by simp))
    rw [wa] at va; rw [wu] at vu
    obtain ⟨i,ci,-⟩ := valid_single T.alphabet.dim va
    obtain ⟨j,cj,-⟩ := valid_single T.alphabet.dim vu
    simp only [regionValue,sumCol,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,deltaProd,
      vertexTensor_copyNode T.physical,List.flatMap_cons,List.flatMap_nil,List.append_nil,ci,cj,List.singleton_append,
      allEqual_cons_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,List.cons.injEq]
    by_cases h : j = i
    · simp [h]
    · simp [h,Ne.symm h]
  · rw [Macro.mem_names_mergeRegion]
    exact ⟨⟨he,by simp,by simpa using eu⟩,Macro.macroWord_mergeRegion m _ [] _ e (by simp) (by simpa using eu)⟩

end ReplayTable

end SymPlGH.Record.Direct
