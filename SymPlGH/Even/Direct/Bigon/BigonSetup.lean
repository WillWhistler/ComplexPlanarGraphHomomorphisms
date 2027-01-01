module

public import SymPlGH.Even.Direct.Bigon.BigonClose
public import SymPlGH.Even.Direct.Degree.DegreeTwoMove
public import SymPlGH.Even.Direct.ClearWires

/-!
# The endpoints of the sweep before the sweep: the strip on the empty word and the clearings

See Lemma 14.9. Before the sweep, the stem of the corner of the face and the
stem of the bare corner next to it at the same vertex are cleared through their COPY node (Section 14, `clearOpt`):
the bare corner is then bare and the corner of the face carries one strip, whose wire reads the concatenated word of
the cleared chain (`BigonSides`).

* `ReplayTable.emptyStrip_region`, `ReplayTable.insertStrip_spec`: a strip on the empty word, its wires closed by the
  junctions of the empty word, is a wire; it is inserted at the root of the corner of the face, so that the corner
  carries one strip after the two clearings even when both stems are bare.
* `StepChain`, `clearChainRev`: the chains of the clearings, named in the order in which the moved strip crosses the
  other legs of the COPY node (from the last to the first, `revChain`); `stepChain_rev`, `clearChain_append_single`,
  `chainOut_clearChain`, `stripChain_append_single`: their names, their last strip and their output.
* `ReplayTable.clearChainGen_spec`, `ReplayTable.clearGen_spec`: the clearing of a stem with the fresh names of one
  step.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner SymPlGH.Record.Direct.ReplayTable

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **A strip on the empty word is a wire** (Section 14): the COPY node on `ra' :: others` with a
strip from `ra'` to `ra`
whose wires start and end at the junctions of the empty word, summed over `ra'` and the two wires, is the COPY node
on `ra :: others`. -/
theorem emptyStrip_region (s : Bool) (ws : WordProgram) (word : ℕ → Word) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (wsE : ws.word e₀ = [])
    (wra : word ra = [(T.L.strand s,false)]) (wra' : word ra' = [(T.L.strand s,false)]) (wy : word y = [])
    (wy' : word y' = []) (nd : [ra,ra',y,y'].Nodup) (away : ∀ e ∈ [ra',y,y'], e ∉ others) (c : ℕ → List ℕ)
    (i : ℕ) (hi : i < T.q) (ci : c ra = [i]) :
    regionValue T.alphabet ws word [ra',y,y'] [copyNode T.L (ra' :: others),bundleNode e₀ e₀ y' [],
      stripNode (T.strip s) ra y y' ra',unbundleNode e₀ e₀ y (fun e => e) []] c =
      regionValue T.alphabet ws word [] [copyNode T.L (ra :: others)] c := by
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨n₁,n₂,n₃⟩,⟨n₄,n₅⟩,n₆,-⟩ := nd
  unfold regionValue
  rw [sumCol_cons_single T.alphabet.dim word ra' _ wra']
  simp only [sumCol,wy,wy',sumOver,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  have others' : ∀ (c' : ℕ → List ℕ), (∀ e ∈ others, c' e = c e) →
      (others.flatMap c') = others.flatMap c := fun c' h => List.flatMap_congr fun e he => h e he
  have term : ∀ k : Fin (T.alphabet.dim (T.L.strand s)),
      vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ra' [k.val]) y []) y' [])
          (copyNode T.L (ra' :: others)) *
        (vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ra' [k.val]) y []) y' [])
          (bundleNode e₀ e₀ y' []) *
        (vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ra' [k.val]) y []) y' [])
          (stripNode (T.strip s) ra y y' ra') *
        vertexTensor T.alphabet ws word (Function.update (Function.update (Function.update c ra' [k.val]) y []) y' [])
          (unbundleNode e₀ e₀ y (fun e => e) []))) =
      if k.val = i then vertexTensor T.alphabet ws word c (copyNode T.L (ra :: others)) else 0 := by
    intro k
    set c' := Function.update (Function.update (Function.update c ra' [k.val]) y []) y' [] with hc'
    have c'ra : c' ra = [i] := by simp [hc',n₁,n₂,n₃,ci]
    have c'ra' : c' ra' = [k.val] := by simp [hc',n₄,n₅]
    have c'o : ∀ e ∈ others, c' e = c e := fun e he => by
      have := away
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at this
      have e₁ : e ≠ y' := fun h => this.2.2 (by rw [← h]; exact he)
      have e₂ : e ≠ y := fun h => this.2.1 (by rw [← h]; exact he)
      have e₃ : e ≠ ra' := fun h => this.1 (by rw [← h]; exact he)
      rw [hc',Function.update_of_ne e₁,Function.update_of_ne e₂,Function.update_of_ne e₃]
    have c'y : c' y = [] := by simp only [hc',Function.update_of_ne n₆,Function.update_self]
    have c'y' : c' y' = [] := by simp [hc']
    rw [vertexTensor_bundle T.alphabet ws word e₀ e₀ y' [] c' wsE (by simp [c'y',wsE]),
      vertexTensor_unbundle T.alphabet ws word e₀ e₀ y (fun e => e) [] c' wsE (by simp [crossColour,wsE])]
    simp only [c'y,c'y',crossColour,List.flatMap_nil,List.map_nil,↓reduceIte,one_mul,mul_one]
    rw [T.vertexTensor_strip ws word c' s ra y y' ra' [] i k.val [] [] wra wra' wy wy' c'ra c'ra' c'y c'y' rfl rfl]
    simp only [wordBlock]
    rw [vertexTensor_copyNode T.physical,vertexTensor_copyNode T.physical]
    simp only [List.flatMap_cons,c'ra',ci,others' c' c'o]
    split_ifs with h₁ h₂ h₃ <;> simp_all
  rw [Finset.sum_congr rfl fun k _ => term k]
  rw [Finset.sum_eq_single (⟨i,by rw [T.dim_strand s]; exact hi⟩ : Fin (T.alphabet.dim (T.L.strand s)))
    (fun b _ hb => by simp only [show ¬ (b.val = i) from fun h => hb (Fin.ext h),↓reduceIte])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp


/-- The drawing with a strip on the empty word inserted at the leg `ra` of a COPY node: the COPY node takes the new
leg `ra'`, and the strip joins `ra'` to `ra` with the wires `y → y'` at the empty word `e₀`, which start and end at
the junctions of the empty word. -/
def insertStrip (m : Macro) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ) : Macro :=
  m.replaceRegion [copyNode T.L (ra :: others)] [copyNode T.L (ra' :: others),bundleNode e₀ e₀ y' [],
      stripNode (T.strip s) ra y y' ra',unbundleNode e₀ e₀ y (fun e => e) []] []
    [(ra',m.address ra),(y,e₀),(y',e₀)]

/-- **The insertion of a strip on the empty word, on the drawing** (Section 14): the value is kept,
the drawing stays well
formed, the old ribbons keep their words, the new leg reads the word of `ra` and the wires the empty word. -/
theorem insertStrip_spec (m : Macro) (wf : m.WellFormed) (s : Bool) (ra ra' y y' e₀ : ℕ) (others : List ℕ)
    (X : List MacroVertex) (hn : m.2.2.Perm (copyNode T.L (ra :: others) :: X))
    (wra : macroWord m ra = [(T.L.strand s,false)]) (new : ∀ e ∈ [ra',y,y'], e ∉ m.2.1.map Prod.fst)
    (nd : [ra',y,y'].Nodup) (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length) :
    macroDenote T.alphabet m = macroDenote T.alphabet (T.insertStrip m s ra ra' y y' e₀ others) ∧
      (T.insertStrip m s ra ra' y y' e₀ others).WellFormed ∧
      (T.insertStrip m s ra ra' y y' e₀ others).2.2.Perm
        (X ++ [copyNode T.L (ra' :: others),bundleNode e₀ e₀ y' [],stripNode (T.strip s) ra y y' ra',
      unbundleNode e₀ e₀ y (fun e => e) []]) ∧
      (∀ e ∈ m.2.1.map Prod.fst, e ∈ (T.insertStrip m s ra ra' y y' e₀ others).2.1.map Prod.fst ∧
        macroWord (T.insertStrip m s ra ra' y y' e₀ others) e = macroWord m e) ∧
      (∀ e ∈ (T.insertStrip m s ra ra' y y' e₀ others).2.1.map Prod.fst, e ∈ m.2.1.map Prod.fst ∨ e ∈ [ra',y,y']) ∧
      macroWord (T.insertStrip m s ra ra' y y' e₀ others) ra' = [(T.L.strand s,false)] ∧
      macroWord (T.insertStrip m s ra ra' y y' e₀ others) y = [] ∧
      macroWord (T.insertStrip m s ra ra' y y' e₀ others) y' = [] ∧
      (T.insertStrip m s ra ra' y y' e₀ others).1 = m.1 := by
  set R := [copyNode T.L (ra :: others)] with hR
  set R' := [copyNode T.L (ra' :: others),bundleNode e₀ e₀ y' [],stripNode (T.strip s) ra y y' ra',
      unbundleNode e₀ e₀ y (fun e => e) []] with hR'
  set fr := [(ra',m.address ra),(y,e₀),(y',e₀)] with hfr
  have sub : R.Subperm m.2.2 := (List.sublist_append_left _ _).subperm.trans hn.symm.subperm
  have inM : ∀ v ∈ m.2.2, ∀ p ∈ v.2, p.1 ∈ m.2.1.map Prod.fst := fun v hv p hp => wf.ports v hv p hp
  have port_in : ∀ x ∈ ra :: others, x ∈ m.2.1.map Prod.fst := fun x hx => by
    have hv : copyNode T.L (ra :: others) ∈ m.2.2 := hn.symm.subset List.mem_cons_self
    have hx' : x ∈ (copyNode T.L (ra :: others)).2.map Prod.fst := by rw [ports_copyNode]; exact hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx'
    exact inM _ hv p hp
  have away : ∀ e ∈ [ra',y,y'], e ∉ ra :: others := fun e he h => new e he (port_in e h)
  have frNames : fr.map Prod.fst = [ra',y,y'] := rfl
  have ndFr : (fr.map Prod.fst).Nodup := by rw [frNames]; exact nd
  have m'eq : T.insertStrip m s ra ra' y y' e₀ others = m.replaceRegion R R' [] fr := rfl
  rw [m'eq]
  have keep : ∀ e ∈ m.2.1.map Prod.fst, e ∈ (m.replaceRegion R R' [] fr).2.1.map Prod.fst ∧
      macroWord (m.replaceRegion R R' [] fr) e = macroWord m e := fun e he =>
    Macro.keep_replaceRegion m R R' [] fr e he (by simp) (by rw [frNames]; exact fun h => new e h he)
  have wFr : ∀ r ∈ fr, macroWord (m.replaceRegion R R' [] fr) r.1 = m.1.word r.2 := fun r hr =>
    macroWord_replaceRegion_fresh m R R' [] fr ndFr r.1 r.2 hr fun h =>
      absurd h (new r.1 (by rw [← frNames]; exact List.mem_map_of_mem hr))
  have wra' : macroWord (m.replaceRegion R R' [] fr) ra' = [(T.L.strand s,false)] := by
    rw [wFr (ra',m.address ra) (by simp [hfr])]; exact wra
  have wy : macroWord (m.replaceRegion R R' [] fr) y = [] := by rw [wFr (y,e₀) (by simp [hfr])]; exact empty
  have wy' : macroWord (m.replaceRegion R R' [] fr) y' = [] := by rw [wFr (y',e₀) (by simp [hfr])]; exact empty
  have portsR : (portList R).Perm ([] ++ ([] ++ (ra :: others))) := by
    simp [hR,portList,ports_copyNode]
  have portsR' : (portList R').Perm (fr.map Prod.fst ++ (fr.map Prod.fst ++ (ra :: others))) := by
    rw [frNames,List.perm_iff_count]; intro x
    simp only [hR',portList,List.flatMap_cons,List.flatMap_nil,ports_copyNode,stripNode,bundleNode,unbundleNode,
      List.map_cons,List.map_nil,List.reverse_nil,List.nil_append,
      List.append_nil,List.count_append,List.count_cons,List.count_nil]
    omega
  have wf' := m.wellFormed_replaceRegion_ports wf R R' [] fr sub (ra :: others) portsR portsR' List.nodup_nil ndFr
    (by simp) (by rw [frNames]; exact away) (fun e he h => absurd h (new e (by rwa [frNames] at he)))
    (fun r hr => by
      simp only [hfr,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact m.address_lt wf ra (port_in ra List.mem_cons_self)
      · exact helen
      · exact helen)
    (by simp [hR',copyNode,stripNode,bundleNode,unbundleNode,junctionRecipe,Expr.Within,helen])
  refine ⟨?_,wf',?_,keep,fun e he => ?_,wra',wy,wy',rfl⟩
  · rw [← one_mul (macroDenote T.alphabet (m.replaceRegion R R' [] fr))]
    refine macroDenote_replaceRegion T.alphabet m R R' [] fr 1 sub wf.names (by simp) List.nodup_nil
      (fun e he h => absurd h (new e (by rwa [frNames] at he))) ndFr
      (fun v hv p hp => ⟨inM v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv)) p hp,by simp⟩)
      (fun v hv recipe hr => wf.recipes v ((eraseAll_append_perm m.2.2 R sub).subset (List.mem_append_left _ hv))
        recipe hr) ?_
    intro c valid
    have vra := valid ra (List.mem_filter.mpr ⟨port_in ra List.mem_cons_self,by simp⟩)
    rw [wra] at vra
    obtain ⟨i,ci,hi⟩ := valid_single T.alphabet.dim vra
    rw [one_mul,frNames,hR',T.emptyStrip_region s m.1 _ ra ra' y y' e₀ others empty
      (by rw [(keep ra (port_in ra List.mem_cons_self)).2]; exact wra) wra' wy wy'
      (List.nodup_cons.mpr ⟨fun h => away ra h List.mem_cons_self,nd⟩)
      (fun e he h => away e he (List.mem_cons_of_mem _ h)) c i (T.dim_strand s ▸ hi) ci]
    refine regionValue_congr_word T.alphabet m.1 _ _ [] _ (fun x hx => ?_) c
    rcases hx with hx | hx
    · simp at hx
    · exact (keep x (port_in x (by simpa [hR,portList,ports_copyNode] using hx))).2.symm
  · simp only [Macro.replaceRegion]
    have := eraseAll_perm R hn
    rw [show copyNode T.L (ra :: others) :: X = R ++ X from rfl,eraseAll_append_left] at this
    exact this.append_right _
  · rcases Macro.names_replaceRegion_sub m R R' [] fr e he with h | h
    · exact Or.inl h
    · exact Or.inr (by rwa [frNames] at h)


end ReplayTable

/-! ## The chains of the clearings, named in the order of the crossing

A clearing crosses the other legs of the COPY node from the last to the first (`revChain`). Its chain is named in that
order, `clearChainRev base K os := revChain (clearChain base K os.reverse 0)`: the moved strip crosses first the last
leg of `os`, which gets the strip `(S₀ → S₂; S₁)`, `Sⱼ = sweepName base K j`; the first leg of `os`, crossed last, gets
the strip `(S₂ₖ → S₂ₖ₊₂; S₂ₖ₊₁)`, `k + 1` the number of the legs. -/

/-- The names of a clearing chain of the step `K` (Section 14): the chain runs through the legs `others`, its new legs
and middle wires are distinct names of the step `K`, apart from its input `sweepName base K 0` and its output. -/
structure StepChain (base K : ℕ) (others : List ℕ) (ts : List (ℕ × ℕ × ℕ)) : Prop where
  ne : ts ≠ []
  fst : ts.map (·.1) = others
  outNe : chainOut (sweepName base K 0) ts ≠ sweepName base K 0
  apart : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ≠ sweepName base K 0 ∧ x ≠ chainOut (sweepName base K 0) ts
  nd : (ts.map (·.2.1) ++ chainMiddles ts).Nodup
  names : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, ∃ j, x = sweepName base K j
  out : ∃ j, chainOut (sweepName base K 0) ts = sweepName base K j

/-- The clearing chain is a step chain. -/
theorem stepChain_clearChain (base K : ℕ) (os : List ℕ) (ne : os ≠ []) :
    StepChain base K os (clearChain base K os 0) := by
  obtain ⟨a,b,c,d,e,f,g⟩ := clearChain_props base K os ne
  exact ⟨a,b,c,d,e,f,g⟩

/-- Zipping the three projections of a list of triples gives back the list. -/
theorem zip_unzip₃ : ∀ ts : List (ℕ × ℕ × ℕ), (ts.map (·.1)).zip ((ts.map (·.2.1)).zip (ts.map (·.2.2))) = ts
  | [] => rfl
  | (a,b,c) :: ts => by simp only [List.map_cons,List.zip_cons_cons]; rw [zip_unzip₃ ts]

/-- Reversing a chain twice gives it back. -/
theorem revChain_revChain (ts : List (ℕ × ℕ × ℕ)) : revChain (revChain ts) = ts := by
  have h : revChain (revChain ts) = ((revChain ts).map (·.1)).reverse.zip
      (((revChain ts).map (·.2.1)).reverse.zip ((revChain ts).map (·.2.2))) := rfl
  rw [h,revChain_fst,revChain_new,revChain_out,List.reverse_reverse,List.reverse_reverse,zip_unzip₃]

/-- The chain of a clearing through the legs `os`, named in the order of the crossing (from the last leg of `os`). -/
def clearChainRev (base K : ℕ) (os : List ℕ) : List (ℕ × ℕ × ℕ) := revChain (clearChain base K os.reverse 0)

/-- Reversing the reversed clearing chain gives the clearing chain of the reversed names. -/
theorem revChain_clearChainRev (base K : ℕ) (os : List ℕ) :
    revChain (clearChainRev base K os) = clearChain base K os.reverse 0 := revChain_revChain _

/-- The new names of the reversed clearing chain are those of the clearing chain of the reversed
names, reversed. -/
theorem clearChainRev_new (base K : ℕ) (os : List ℕ) :
    (clearChainRev base K os).map (·.2.1) = ((clearChain base K os.reverse 0).map (·.2.1)).reverse := revChain_new _

/-- The outputs of the reversed clearing chain are those of the clearing chain of the reversed
names. -/
theorem clearChainRev_out (base K : ℕ) (os : List ℕ) :
    (clearChainRev base K os).map (·.2.2) = (clearChain base K os.reverse 0).map (·.2.2) := revChain_out _

/-- The first components of the reversed clearing chain are the given names. -/
theorem clearChainRev_fst (base K : ℕ) (os : List ℕ) : (clearChainRev base K os).map (·.1) = os := by
  unfold clearChainRev; rw [revChain_fst,clearChain_fst,List.reverse_reverse]

/-- The reversed clearing chain is a step chain. -/
theorem stepChain_rev (base K : ℕ) (os : List ℕ) (ne : os ≠ []) : StepChain base K os (clearChainRev base K os) := by
  have sc := stepChain_clearChain base K os.reverse (by simpa using ne)
  have outs := revChain_out (clearChain base K os.reverse 0)
  have out : chainOut (sweepName base K 0) (clearChainRev base K os) =
      chainOut (sweepName base K 0) (clearChain base K os.reverse 0) := chainOut_of_outs _ _ _ outs
  have mid : chainMiddles (clearChainRev base K os) = chainMiddles (clearChain base K os.reverse 0) :=
    chainMiddles_of_outs _ _ outs
  have p : ((clearChainRev base K os).map (·.2.1) ++ chainMiddles (clearChainRev base K os)).Perm
      ((clearChain base K os.reverse 0).map (·.2.1) ++ chainMiddles (clearChain base K os.reverse 0)) := by
    rw [clearChainRev_new,mid]; exact (List.reverse_perm _).append_right _
  refine ⟨fun h => sc.ne ?_,?_,by rw [out]; exact sc.outNe,fun x hx => by rw [out]; exact sc.apart x (p.subset hx),
    p.nodup_iff.mpr sc.nd,fun x hx => sc.names x (p.subset hx),by rw [out]; exact sc.out⟩
  · have := revChain_fst (clearChain base K os.reverse 0)
    rw [show revChain (clearChain base K os.reverse 0) = [] from h] at this
    have h' : (clearChain base K os.reverse 0).map (·.1) = [] := by simpa using this.symm
    simpa using h'
  · show (revChain (clearChain base K os.reverse 0)).map (·.1) = os
    rw [revChain_fst,sc.fst,List.reverse_reverse]

/-- The clearing chain of a list with one more name ends with the step for that name. -/
theorem clearChain_append_single (base K : ℕ) : ∀ (os : List ℕ) (o i : ℕ),
    clearChain base K (os ++ [o]) i = clearChain base K os i ++
      [(o,sweepName base K (i + 2 * os.length + 1),sweepName base K (i + 2 * os.length + 2))]
  | [], o, i => by simp [clearChain]
  | p :: os, o, i => by
      have e₁ : i + 2 * (os.length + 1) + 1 = i + 2 + 2 * os.length + 1 := by omega
      have e₂ : i + 2 * (os.length + 1) + 2 = i + 2 + 2 * os.length + 2 := by omega
      simp only [List.cons_append,clearChain,List.length_cons,e₁,e₂]
      rw [clearChain_append_single base K os o (i+2)]

/-- The output of the clearing chain is the sweep name after twice as many steps as names. -/
theorem chainOut_clearChain (base K : ℕ) : ∀ (os : List ℕ) (i : ℕ),
    chainOut (sweepName base K i) (clearChain base K os i) = sweepName base K (i + 2 * os.length)
  | [], i => by simp [clearChain,chainOut]
  | o :: os, i => by
      simp only [clearChain,chainOut,List.length_cons]
      rw [chainOut_clearChain base K os (i+2)]
      congr 1; omega

/-- The strip chain of a chain with one more triple ends with the strip node of that triple. -/
theorem stripChain_append_single (label : ℕ) : ∀ (yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (t : ℕ × ℕ × ℕ),
    stripChain label yIn (ts ++ [t]) = stripChain label yIn ts ++ [stripNode label t.1 (chainOut yIn ts) t.2.2 t.2.1]
  | yIn, [], t => by simp [stripChain,chainOut]
  | yIn, (o,f,w) :: ts, t => by
      simp only [List.cons_append,stripChain,chainOut]
      rw [stripChain_append_single label w ts t]

/-- The output of a chain is one of its outputs or its input: the input and the outputs of a chain are a permutation
of its output and other names. -/
theorem chainOut_perm : ∀ (y : ℕ) (ts : List (ℕ × ℕ × ℕ)), ∃ Z, (y :: ts.map (·.2.2)).Perm (chainOut y ts :: Z)
  | y, [] => ⟨[],by simp [chainOut]⟩
  | y, (o,f,w) :: ts => by
      obtain ⟨Z,hZ⟩ := chainOut_perm w ts
      refine ⟨y :: Z,?_⟩
      simp only [List.map_cons,chainOut]
      exact (List.Perm.cons y hZ).trans (List.Perm.swap _ _ _)

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The clearing of a stem with fresh names** (Section 14): the clearing of a chain of strips through its COPY node,
along a chain `ts` with the names of the step `K` above the base: value, well-formedness, nodes, kept ribbons, the
bound of the fresh names, the words of the new legs and of the wires, the new names. -/
theorem clearChainGen_spec (m : Macro) (wf : m.WellFormed) (t : Bool) (root : ℕ) (others : List ℕ)
    (links : List StripLink) (Y : List MacroVertex) (base K e₀ : ℕ) (lne : links ≠ []) (ts : List (ℕ × ℕ × ℕ))
    (sc : StepChain base K others ts)
    (hn : m.2.2.Perm ((copyNode T.L (root :: others) :: linkNodes (T.strip t) root links) ++ Y))
    (nd : (others ++ (linkLegs root links ++ chainYs links)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) root links)
    (wO : ∀ o ∈ others, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀
    macroDenote T.alphabet m = macroDenote T.alphabet m' ∧ m'.WellFormed ∧
    m'.2.2.Perm (Y ++ (T.clearExtra m t links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ ++
      [copyNode T.L (linkEnd root links :: ts.map (·.2.1))])) ∧
    (∀ e ∈ m.2.1.map Prod.fst, e ∉ clearRemoved root links →
      e ∈ m'.2.1.map Prod.fst ∧ macroWord m' e = macroWord m e) ∧
    (∀ e ∈ m'.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K + 1 ∧ e = sweepName base k' j) ∧
    (∀ x ∈ ts.map (·.2.1), macroWord m' x = [(T.L.strand t,false)]) ∧
    (∀ y ∈ sweepName base K 0 :: ts.map (·.2.2), macroWord m' y = crossWord (macroWord m) (chainCross links)) ∧
    (∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, ∃ j, x = sweepName base K j) ∧
    (∃ j, chainOut (sweepName base K 0) ts = sweepName base K j) ∧
    m'.1.word e₀ = [] ∧ e₀ < m'.1.length := by
  intro m'
  obtain ⟨tsne,tsO,BB',tsNe,ndts,tsJ,outJ⟩ := sc
  have new : ∀ j, sweepName base K j ∉ m.2.1.map Prod.fst := sweepName_not_mem m base K fresh
  have BNew := new 0
  have B'New : chainOut (sweepName base K 0) ts ∉ m.2.1.map Prod.fst := by
    obtain ⟨j,e⟩ := outJ; rw [e]; exact new j
  have tsFresh : ∀ x ∈ ts.map (·.2.1) ++ chainMiddles ts, x ∉ m.2.1.map Prod.fst ∧ x ≠ sweepName base K 0 ∧
      x ≠ chainOut (sweepName base K 0) ts := fun x hx =>
    ⟨by obtain ⟨j,e⟩ := tsJ x hx; rw [e]; exact new j,(tsNe x hx).1,(tsNe x hx).2⟩
  have spec := T.clearOpt_spec m wf t root others links Y hn nd cw wO
    (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀ BNew B'New BB'.symm empty helen mates ts tsne tsO rfl
    tsFresh ndts
  have inM : ∀ x ∈ portList (copyNode T.L (root :: others) :: linkNodes (T.strip t) root links),
      x ∈ m.2.1.map Prod.fst := fun x hx => by
    obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp hx
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
    exact wf.ports v (hn.symm.subset (List.mem_append_left _ hv)) p hp'
  have rootIn : root ∈ m.2.1.map Prod.fst := inM root (by simp [portList,ports_copyNode])
  have rootNd : (linkLegs root links).Nodup := (List.nodup_append.mp (List.nodup_append.mp nd).2.1).1
  have newLegs := T.clearOpt_newLegs m wf t root links lne ts (sweepName base K 0)
    (chainOut (sweepName base K 0) ts) e₀ rootNd BNew B'New rootIn tsFresh ndts
  have crossIn : ∀ e ∈ (chainCross links).map Prod.fst, e ∈ m.2.1.map Prod.fst := by
    intro e he
    simp only [chainCross,List.map_map,List.mem_map,Function.comp_def] at he
    obtain ⟨l,hl,rfl⟩ := he
    refine inM _ (by
      rw [portList_cons]
      refine List.mem_append_right _ (chainYs_mem_portList _ root links _ ?_)
      rcases linkOuter_mem l with h | h <;> rw [h] <;> exact List.mem_flatMap.mpr ⟨l,hl,by simp⟩)
  have wires := T.clearOpt_wires m wf t root links lne ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀
    tsne rfl BNew B'New BB'.symm rootIn crossIn tsFresh ndts
  have wroot : macroWord m root = [(T.L.strand t,false)] := cw.1 root (by cases links <;> simp [linkLegs])
  refine ⟨spec.1,spec.2.1,?_,spec.2.2.2.1,fun e he => ?_,fun x hx => ?_,wires,tsJ,outJ,?_,?_⟩
  · have := spec.2.2.1
    simpa [clearOthers,lne] using this
  · rcases spec.2.2.2.2.1 e he with h | h
    · rcases fresh e h with h | ⟨k',j,hk,h⟩
      · exact Or.inl h
      · exact Or.inr ⟨k',j,Nat.lt_succ_of_lt hk,h⟩
    · simp only [clearFresh,lne,↓reduceIte,List.mem_cons,List.mem_append] at h
      rcases h with h | h | h
      · exact Or.inr ⟨K,0,Nat.lt_succ_self K,h⟩
      · obtain ⟨j,e⟩ := outJ; exact Or.inr ⟨K,j,Nat.lt_succ_self K,h.trans e⟩
      · obtain ⟨j,e⟩ := tsJ e (List.mem_append.mpr h); exact Or.inr ⟨K,j,Nat.lt_succ_self K,e⟩
  · obtain ⟨t',ht',rfl⟩ := List.mem_map.mp hx
    rw [newLegs t' ht']; exact wroot
  · rw [spec.2.2.2.2.2.2 e₀ helen]; exact empty
  · have := spec.2.2.2.2.2.1
    simp only [lne,↓reduceIte] at this
    show e₀ < (T.clearOpt m t root links ts (sweepName base K 0) (chainOut (sweepName base K 0) ts) e₀).1.length
    omega

/-- **The COPY node read from the root of a stem, before its clearing** (Section 14): reading the COPY node `l₀` in the
order `f :: others` keeps the value, the words and the names; the stem of `f` follows the COPY node and keeps its chain
words. -/
theorem clearRot_steps (m : Macro) (wf : m.WellFormed) (t : Bool) (f : ℕ) (l₀ others : List ℕ) (Lk : List StripLink)
    (Z : List MacroVertex) (base K : ℕ) (pr : l₀.Perm (f :: others))
    (hn : m.2.2.Perm ((copyNode T.L l₀ :: linkNodes (T.strip t) f Lk) ++ Z))
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f Lk)
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j) :
    let m₁ := T.permCopy m l₀ (f :: others)
    macroDenote T.alphabet m = macroDenote T.alphabet m₁ ∧ m₁.WellFormed ∧
    m₁.2.2.Perm ((copyNode T.L (f :: others) :: linkNodes (T.strip t) f Lk) ++ Z) ∧
    ChainWords (macroWord m₁) T.oldLetters T.letterPath (T.L.strand t) f Lk ∧
    (∀ e ∈ m₁.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j) ∧
    ∀ e, macroWord m₁ e = macroWord m e := by
  intro m₁
  obtain ⟨v₁,wf₁,n₁⟩ := T.permCopy_spec m wf l₀ (f :: others) pr (linkNodes (T.strip t) f Lk ++ Z) hn
  have w₁ := T.permCopy_word m l₀ (f :: others)
  refine ⟨v₁,wf₁,n₁.trans ?_,⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩,
    fun e he => fresh e (T.permCopy_names' m _ _ e he),w₁⟩
  rw [List.perm_iff_count]; intro v
  simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
  omega

end ReplayTable

end SymPlGH.Record.Direct
