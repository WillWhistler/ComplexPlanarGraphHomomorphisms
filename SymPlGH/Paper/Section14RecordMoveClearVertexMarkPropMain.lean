module

public import SymPlGH.Paper.Section14RecordMoveClearVertexMarkProp

/-!
# The marks dropped from a normal form, with the values (proof of Theorem 14.10, `Clearing`)

Dropping the two marks of a normal form below a stack (`pushes_dropMarks_V`): the two marks first among the children
of their COPY vertex (`base_first_V`) rename the first sides of the stack, the two marks last (`base_last_V`) rename
its second sides; the rebuilds of `Section14RecordMoveClearVertexMarkProp` carry the result to the root.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner

mutual
/-- **The letters of the sides of the strips of a tree.** -/
def CTree.SideLetters (L : ℕ → Letter) : CTree → Prop
  | .copy cs => CForest.SideLetters L cs
  | .strip W a b c => a.map L = WordNode.dualWord W ∧ b.map L = W ∧ CTree.SideLetters L c
  | .decoder _ _ => True
  | .leaf _ => True

/-- The letters of the sides of the strips of a forest. -/
def CForest.SideLetters (L : ℕ → Letter) : CForest → Prop
  | .nil => True
  | .cons t rest => CTree.SideLetters L t ∧ CForest.SideLetters L rest
end

theorem cupLegs_nil' : cupLegs ([] : List (Word × List ℕ × List ℕ)) = [] := rfl

theorem count_flatten7 (A₁ A₂ A₃ A₄ A₅ A₆ A₇ : List ℕ) (n : ℕ) :
    ([A₁, A₂, A₃, A₄, A₅, A₆, A₇].flatten).count n =
      A₁.count n + A₂.count n + A₃.count n + A₄.count n + A₅.count n + A₆.count n + A₇.count n := by
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.count_append]
  omega

theorem count_map_reverse_flatten (γ : List (List ℕ × List ℕ)) (n : ℕ) :
    ((γ.map fun g => g.2.reverse).flatten).count n = ((γ.map Prod.snd).reverse.flatten).count n := by
  have : (γ.map fun g => g.2.reverse) = (γ.map Prod.snd).map List.reverse := by simp [List.map_map]
  rw [this, flatten_map_reverse_rev, List.count_reverse]

/-- **The two marks first among the children.** -/
theorem base_first_V (L : ℕ → Letter) (dim : ℕ → ℕ) {ps : StripStack} {β γ : List (List ℕ × List ℕ)}
    {m₁ m₂ : ℕ} {X₀ : CTree} {ch₄ : List CTree} {cu₄ : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hγ : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (stackRight ps β) γ)
    (hm₁ : m₁ = markOne ∨ m₁ = markTwo) (hm₂ : m₂ = markOne ∨ m₂ = markTwo)
    (h₄ : Pushes (stackRight (stackRight ps β) γ) X₀ ch₄ cu₄) (hX₀ : X₀.NoMarks)
    (hnd : (nearFlat ps ++ farFlat ps ++ X₀.legs ++
      cupLegs (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄)).Nodup)
    (hL : StackLetters L ps) (hcu : CupLetters L (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄)) :
    DropRes L (fun n => dim (L n).1) ps X₀
      (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
        Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄)
      (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄) := by
  have hl : ps.length = β.length := hb.length_eq
  have hlr : (stackRight ps β).length = ps.length := stackRight_length_cv ps β hl
  have hlg : (stackRight ps β).length = γ.length := hγ.length_eq
  set β₁ := (β.map Prod.fst).reverse.flatten with hβ₁
  set β₂ := (β.map Prod.snd).reverse.flatten with hβ₂
  set γ₁ := (γ.map Prod.fst).reverse.flatten with hγ₁
  set γ₂ := (γ.map Prod.snd).reverse.flatten with hγ₂
  have hle : ∀ n, (nearFlat ps).count n + (farFlat ps).count n + X₀.legs.count n + β₁.count n + β₂.count n +
      γ₁.count n + γ₂.count n + (cupLegs cu₄).count n ≤ 1 := fun n => by
    have := count_le_one_of_nodup hnd n
    simp only [List.count_append, cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂, ← hγ₁, ← hγ₂] at this
    omega
  have hno : ch₄.filter (fun c => !c.isMarkChain) = ch₄ := chains_noMarks h₄ hX₀
  have hnd7 : ([nearFlat ps, farFlat ps, β₁, β₂, γ₁, γ₂, cupLegs ([] : List (Word × List ℕ × List ℕ))]).flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr fun n => by
      rw [count_flatten7]
      have := hle n
      simp only [cupLegs, List.flatMap_nil, List.count_nil]
      omega
  have hcu2 : CupLetters L (cupBlock ps β :: cupBlock (stackRight ps β) γ :: []) := fun y hy =>
    hcu y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto)
  have hV := dropV_first L dim (ch₄ := ch₄) (cu₄ := []) hb hγ hm₁ hm₂ hno hnd7 hL hcu2
  have hlen : (nearFlat ps).length = ((γ.map fun g => g.2.reverse).flatten).length := hV.2.1
  have hgl : ghostLegs (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
      Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) =
      nearFlat ps ++ β₁ ++ (nearFlat (stackRight ps β) ++ γ₁) := by
    have e : (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
        Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) =
        [Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁),
          Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂)] ++ ch₄ := rfl
    rw [e, ghostLegs_append, ghostLegs_nil_of hno, List.append_nil]
    simp only [ghostLegs, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂, ↓reduceIte,
      List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, legs_stackOn_leaf_cv,
      nearFlat_stackLeft ps β hl, farFlat_stackLeft ps β hl,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg, ← hβ₁, ← hγ₁]
  have hgc : ∀ n ∈ ghostLegs (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
      Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄),
      1 ≤ (nearFlat ps).count n + β₁.count n + β₂.count n + γ₁.count n := by
    intro n hn
    rw [hgl] at hn
    have h := one_le_count_of_mem hn
    simp only [List.count_append, count_nearFlat_stackRight ps β hl, ← hβ₂] at h
    omega
  have hfilt : (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
      Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄).filter
      (fun c => !c.isMarkChain) = ch₄ := by
    rw [List.filter_cons, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂]
    exact hno
  have hX : X₀.mapLegs (renameLegs [] []) = X₀ := CTree.mapLegs_fix_cv _ _ fun n _ => renameLegs_nil_cv n
  have hpsγ : ps.length = γ.length := by rw [← hlg, hlr]
  rw [stackRight_stackRight ps β γ hl hpsγ] at h₄
  have hN := (lengths_of_forall₂_block (forall₂_block_stackRight hb hγ)).2
  refine ⟨StripStack.withNear ps (γ.map fun g => g.2.reverse), [], [cupBlock ps β, cupBlock (stackRight ps β) γ], [],
    cu₄, nearFlat ps, (γ.map fun g => g.2.reverse).flatten, [], [], [], .inr (.inl ⟨_, hN, rfl, rfl, rfl, rfl⟩),
    hlen, by simp, rfl, List.nodup_nil, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => by simp at hn⟩
  · rw [hX, hfilt]; simpa using h₄
  · rw [List.append_nil, List.append_nil]; exact hV
  · intro n hn hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · exfalso
      have h₁ := hgc n hn; have h₂ := one_le_count_of_mem hm; have := hle n; omega
  · intro n hn hm
    exfalso
    have h₁ := hgc n hn; have h₂ := one_le_count_of_mem hm; have := hle n; omega
  · intro n hn
    refine List.count_pos_iff.mp ?_
    have := hgc n hn
    simp only [List.count_append, cupLegs_cons', cupBlock, ← hβ₁, ← hβ₂, ← hγ₁, ← hγ₂]
    omega
  · intro n hn
    simp only [List.append_nil] at hn
    refine List.count_pos_iff.mp ?_
    have h := one_le_count_of_mem hn
    rw [count_map_reverse_flatten, ← hγ₂] at h
    simp only [List.count_append, cupLegs_cons', cupBlock, cupLegs_nil', List.count_nil, ← hβ₁, ← hβ₂, ← hγ₁, ← hγ₂]
    omega
  · intro n hn
    simp [cupLegs] at hn
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine mg_of_fst (by simpa [cupBlock, ← hβ₁, ← hβ₂] using block_lengths_eq hb) fun n hn => ?_
      rw [hgl]
      simp only [cupBlock, ← hβ₁] at hn
      simp [hn]
    · refine mg_of_fst (by simpa [cupBlock, ← hγ₁, ← hγ₂] using block_lengths_eq hγ) fun n hn => ?_
      rw [hgl]
      simp only [cupBlock, ← hγ₁] at hn
      simp [hn]
  · intro n hn hng
    refine .inl ?_
    simp only [List.append_nil]
    have hgn : ∀ m, 1 ≤ (nearFlat ps).count m + β₁.count m + β₂.count m + γ₁.count m → m ∈ ghostLegs
        (Decision.Even.Open.stackOn (stackLeft ps β) (.leaf m₁) ::
          Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₂) :: ch₄) := fun m hm => by
      rw [hgl]
      refine List.count_pos_iff.mp ?_
      simp only [List.count_append, count_nearFlat_stackRight ps β hl, ← hβ₂]
      omega
    have h₁ := one_le_count_of_mem hn
    simp only [List.count_append, cupLegs_cons', cupBlock, cupLegs_nil', List.count_nil, ← hβ₁, ← hβ₂, ← hγ₁,
      ← hγ₂] at h₁
    refine List.count_pos_iff.mp ?_
    rw [count_map_reverse_flatten, ← hγ₂]
    by_contra hc
    exact hng (hgn n (by omega))

/-- **The two marks last among the children.** -/
theorem base_last_V (L : ℕ → Letter) (dim : ℕ → ℕ) {ps : StripStack} {β γ : List (List ℕ × List ℕ)}
    {m₁ m₂ : ℕ} {d : CTree} {chd : List CTree} {cud : List (Word × List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β)
    (hγ : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) (stackRight ps β) γ)
    (hm₁ : m₁ = markOne ∨ m₁ = markTwo) (hm₂ : m₂ = markOne ∨ m₂ = markTwo)
    (hd : Pushes (stackLeft ps β) d chd cud) (hdn : d.NoMarks)
    (hnd : (nearFlat ps ++ farFlat ps ++ (CTree.copy (.cons d .nil)).legs ++
      cupLegs (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ])).Nodup)
    (hL : StackLetters L ps) (hcu : CupLetters L (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ])) :
    DropRes L (fun n => dim (L n).1) ps (.copy (.cons d .nil))
      (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
        Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)])
      (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ]) := by
  have hl : ps.length = β.length := hb.length_eq
  have hlr : (stackRight ps β).length = ps.length := stackRight_length_cv ps β hl
  have hlg : (stackRight ps β).length = γ.length := hγ.length_eq
  set β₁ := (β.map Prod.fst).reverse.flatten with hβ₁
  set β₂ := (β.map Prod.snd).reverse.flatten with hβ₂
  set γ₁ := (γ.map Prod.fst).reverse.flatten with hγ₁
  set γ₂ := (γ.map Prod.snd).reverse.flatten with hγ₂
  have hdl : (CTree.copy (.cons d .nil)).legs = d.legs := by simp [CTree.legs, CForest.legs]
  rw [hdl] at hnd
  have hle : ∀ n, (nearFlat ps).count n + (farFlat ps).count n + d.legs.count n + (cupLegs cud).count n +
      β₁.count n + β₂.count n + γ₁.count n + γ₂.count n ≤ 1 := fun n => by
    have := count_le_one_of_nodup hnd n
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, cupLegs_nil', ← hβ₁, ← hβ₂, ← hγ₁, ← hγ₂] at this
    omega
  have hno : chd.filter (fun c => !c.isMarkChain) = chd := chains_noMarks hd hdn
  have hnd7 : ([nearFlat ps, farFlat ps, β₁, β₂, γ₁, γ₂, cupLegs ([] : List (Word × List ℕ × List ℕ))]).flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr fun n => by
      rw [count_flatten7]
      have := hle n
      simp only [cupLegs, List.flatMap_nil, List.count_nil]
      omega
  have hcu2 : CupLetters L ([] ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ]) := fun y hy =>
    hcu y (List.mem_append_right _ hy)
  have hV := dropV_last L dim (chd := chd) (cud := []) hb hγ hm₁ hm₂ hno hnd7 hL hcu2
  have hlen : (farFlat ps).length = β₁.length := hV.2.1
  have hlss : (stackRight ps β).length = γ.length := hlg
  have hgl : ghostLegs (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]) =
      nearFlat (stackRight ps β) ++ γ₁ ++ (nearFlat (stackRight (stackRight ps β) γ) ++ farFlat ps) := by
    rw [ghostLegs_append, ghostLegs_nil_of hno, List.nil_append]
    simp only [ghostLegs, List.filter_cons, markChain_stackOn _ hm₁, markChain_stackOn _ hm₂, ↓reduceIte,
      List.filter_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, legs_stackOn_leaf_cv,
      nearFlat_stackLeft (stackRight ps β) γ hlg, farFlat_stackLeft (stackRight ps β) γ hlg,
      farFlat_stackRight (stackRight ps β) γ hlg, farFlat_stackRight ps β hl, ← hγ₁]
  have hgc : ∀ n ∈ ghostLegs (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]),
      1 ≤ β₂.count n + γ₁.count n + γ₂.count n + (farFlat ps).count n := by
    intro n hn
    rw [hgl] at hn
    have h := one_le_count_of_mem hn
    simp only [List.count_append, count_nearFlat_stackRight ps β hl, count_nearFlat_stackRight _ γ hlg, ← hβ₂,
      ← hγ₂] at h
    omega
  have hfilt : (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
      Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]).filter
      (fun c => !c.isMarkChain) = chd := by
    rw [List.filter_append, hno, List.filter_cons, List.filter_cons, markChain_stackOn _ hm₁,
      markChain_stackOn _ hm₂]
    simp
  have hX : (CTree.copy (.cons d .nil)).mapLegs (renameLegs [] []) = .copy (.cons d .nil) :=
    CTree.mapLegs_fix_cv _ _ fun n _ => renameLegs_nil_cv n
  rw [stackLeft_eq_withFar ps β hl] at hd
  refine ⟨StripStack.withFar ps (β.map Prod.fst), cud, [cupBlock ps β, cupBlock (stackRight ps β) γ], [], [],
    farFlat ps, β₁, [], [], [], .inr (.inr ⟨_, (lengths_of_forall₂_block hb).1, rfl, rfl, rfl, rfl⟩),
    hlen, by simp, rfl, List.nodup_nil, ?_, by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun n hn => by simp at hn⟩
  · rw [hX, hfilt]; simpa using Pushes.one _ d chd cud hd
  · rw [List.append_nil, List.append_nil]; exact hV
  · intro n hn hm
    rcases List.mem_append.mp hm with hm | hm
    · exfalso
      have h₁ := hgc n hn; have h₂ := one_le_count_of_mem hm; have := hle n; omega
    · exact hm
  · intro n hn hm
    exfalso
    rw [hdl] at hm
    have h₁ := hgc n hn; have h₂ := one_le_count_of_mem hm; have := hle n; omega
  · intro n hn
    refine List.count_pos_iff.mp ?_
    have := hgc n hn
    rw [hdl]
    simp only [List.count_append, cupLegs_append', cupLegs_cons', cupBlock, cupLegs_nil', ← hβ₁, ← hβ₂, ← hγ₁, ← hγ₂]
    omega
  · intro n hn
    simp only [List.append_nil] at hn
    refine List.count_pos_iff.mp ?_
    have h := one_le_count_of_mem hn
    simp only [List.count_append, cupLegs_cons', cupBlock, cupLegs_nil', List.count_nil, ← hβ₁, ← hβ₂, ← hγ₁,
      ← hγ₂]
    omega
  · intro n hn
    simp [cupLegs] at hn
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · refine mg_of_snd (by simpa [cupBlock, ← hβ₁, ← hβ₂] using block_lengths_eq hb) fun n hn => ?_
      rw [hgl]
      have hn' : n ∈ (nearFlat (stackRight ps β)).reverse := by
        rw [nearFlat_stackRight ps β hl]; simpa [cupBlock] using hn
      simp [List.mem_reverse.mp hn']
    · refine mg_of_fst (by simpa [cupBlock, ← hγ₁, ← hγ₂] using block_lengths_eq hγ) fun n hn => ?_
      rw [hgl]
      simp only [cupBlock, ← hγ₁] at hn
      simp [hn]
  · intro n hn hng
    refine .inl ?_
    simp only [List.append_nil]
    have hgn : ∀ m, 1 ≤ β₂.count m + γ₁.count m + γ₂.count m + (farFlat ps).count m → m ∈ ghostLegs
        (chd ++ [Decision.Even.Open.stackOn (stackLeft (stackRight ps β) γ) (.leaf m₁),
          Decision.Even.Open.stackOn (stackRight (stackRight ps β) γ) (.leaf m₂)]) := fun m hm => by
      rw [hgl]
      refine List.count_pos_iff.mp ?_
      simp only [List.count_append, count_nearFlat_stackRight ps β hl, count_nearFlat_stackRight _ γ hlg, ← hβ₂,
        ← hγ₂]
      omega
    have h₁ := one_le_count_of_mem hn
    simp only [List.count_append, cupLegs_cons', cupBlock, cupLegs_nil', List.count_nil, ← hβ₁, ← hβ₂, ← hγ₁,
      ← hγ₂] at h₁
    refine List.count_pos_iff.mp ?_
    by_contra hc
    exact hng (hgn n (by omega))

/-! ## The induction -/

mutual
theorem CTree.legs_dropMarks : ∀ t : CTree, t.dropMarks.legs = t.legs
  | .copy cs => by simp only [CTree.dropMarks, CTree.legs, CForest.legs_dropMarks cs]
  | .strip W a b c => by simp only [CTree.dropMarks, CTree.legs, CTree.legs_dropMarks c]
  | .decoder _ _ => rfl
  | .leaf _ => rfl

theorem CForest.legs_dropMarks : ∀ cs : CForest, cs.dropMarks.legs = cs.legs
  | .nil => rfl
  | .cons t rest => by
    unfold CForest.dropMarks
    split
    · rename_i h
      have ht : t.legs = [] := by
        cases t with
        | leaf k => rfl
        | _ => simp [CTree.isMarkLeaf] at h
      rw [CForest.legs_dropMarks rest]
      simp [CForest.legs, ht]
    · simp only [CForest.legs, CTree.legs_dropMarks t, CForest.legs_dropMarks rest]
end

theorem legs_ofList_marks (L₁ L₂ : List CTree) (m₁ m₂ : ℕ) :
    (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).legs = (CForest.ofList (L₁ ++ L₂)).legs := by
  simp [CForest.legs_ofList, CTree.legs]

theorem legs_ofList_child (L₁ L₂ : List CTree) (c : CTree) :
    (CForest.ofList (L₁ ++ c.dropMarks :: L₂)).legs = (CForest.ofList (L₁ ++ c :: L₂)).legs := by
  simp [CForest.legs_ofList, CTree.legs_dropMarks]

theorem dropNd_left {ps : StripStack} {β : List (List ℕ × List ℕ)} (hl : ps.length = β.length) {d : CTree}
    {rest : CForest} {cud cuR : List (Word × List ℕ × List ℕ)}
    (h : DropNd ps (.copy (.cons d rest)) (cud ++ cupBlock ps β :: cuR)) : DropNd (stackLeft ps β) d cud :=
  nodup_of_count h fun n => by
    simp only [List.count_append, nearFlat_stackLeft ps β hl, farFlat_stackLeft ps β hl, CTree.legs, CForest.legs,
      cupLegs_append', cupLegs_cons', cupBlock]
    omega

theorem dropNd_right {ps : StripStack} {β : List (List ℕ × List ℕ)} (hl : ps.length = β.length) {d : CTree}
    {rest : CForest} {cud cuR : List (Word × List ℕ × List ℕ)}
    (h : DropNd ps (.copy (.cons d rest)) (cud ++ cupBlock ps β :: cuR)) : DropNd (stackRight ps β) (.copy rest) cuR :=
  nodup_of_count h fun n => by
    simp only [List.count_append, count_nearFlat_stackRight ps β hl, farFlat_stackRight ps β hl, CTree.legs,
      CForest.legs, cupLegs_append', cupLegs_cons', cupBlock]
    omega

theorem dropNd_strip {ps : StripStack} {W : Word} {a b : List ℕ} {c : CTree} {cu : List (Word × List ℕ × List ℕ)}
    (h : DropNd ps (.strip W a b c) cu) : DropNd (ps ++ [(W, a, b)]) c cu :=
  nodup_of_count h fun n => by
    simp only [List.count_append, nearFlat_append, farFlat_append, CTree.legs]
    omega

theorem cupLetters_left {L : ℕ → Letter} {cud cuR : List (Word × List ℕ × List ℕ)} {c : Word × List ℕ × List ℕ}
    (h : CupLetters L (cud ++ c :: cuR)) : CupLetters L cud := fun y hy => h y (List.mem_append_left _ hy)

theorem cupLetters_right {L : ℕ → Letter} {cud cuR : List (Word × List ℕ × List ℕ)} {c : Word × List ℕ × List ℕ}
    (h : CupLetters L (cud ++ c :: cuR)) : CupLetters L cuR :=
  fun y hy => h y (List.mem_append_right _ (List.mem_cons_of_mem _ hy))

theorem cupLetters_mid {L : ℕ → Letter} {cud cuR : List (Word × List ℕ × List ℕ)} {c : Word × List ℕ × List ℕ}
    (h : CupLetters L (cud ++ c :: cuR)) : c.2.1.map L = c.1 ∧ c.2.2.map L = c.1.map flipLetter :=
  h c (List.mem_append_right _ List.mem_cons_self)

theorem stackLetters_left_of {L : ℕ → Letter} {ps : StripStack} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β) (hL : StackLetters L ps)
    (hc : (cupBlock ps β).2.1.map L = (cupBlock ps β).1) : StackLetters L (stackLeft ps β) :=
  stackLetters_left L (block_fst_letters L hb hc) hL

theorem stackLetters_right_of {L : ℕ → Letter} {ps : StripStack} {β : List (List ℕ × List ℕ)}
    (hb : List.Forall₂ (fun (x : Word × List ℕ × List ℕ) (gp : List ℕ × List ℕ) =>
      gp.1.length = x.1.length ∧ gp.2.length = x.1.length) ps β) (hL : StackLetters L ps)
    (hc : (cupBlock ps β).2.2.map L = (cupBlock ps β).1.map flipLetter) : StackLetters L (stackRight ps β) :=
  stackLetters_right L (block_snd_letters L hb hc) hL

theorem noMarks_ofList {L : List CTree} (h : ∀ c ∈ L, c.NoMarks) : (CTree.copy (CForest.ofList L)).NoMarks := by
  constructor <;>
  · simp only [CTree.leaves, CForest.leaves_ofList, List.mem_flatMap, not_exists, not_and]
    intro c hc
    first | exact (h c hc).1 | exact (h c hc).2

/-- **The node of the marks**, with the values. -/
theorem drop_node_V (L : ℕ → Letter) (dim : ℕ → ℕ) {m₁ m₂ : ℕ} (hm : IsMarkPair m₁ m₂) :
    ∀ (L₁ L₂ : List CTree), L₁ ++ L₂ ≠ [] → (∀ c ∈ L₁ ++ L₂, c.NoMarks) →
    ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂))) ch cu →
    DropNd ps (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂))) cu → StackLetters L ps → CupLetters L cu →
    DropRes L (fun n => dim (L n).1) ps (.copy (CForest.ofList (L₁ ++ L₂))) ch cu
  | [], L₂, hne, hno, ps, ch, cu, h, hnd, hL, hcu => by
    obtain ⟨e, L₂', rfl⟩ := List.exists_cons_of_ne_nil (by simpa using hne)
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    simp only [List.nil_append, CForest.ofList] at h hnd ⊢
    cases h with
    | cons _ _ _ _ β ch₁ ch₂ cu₁ cu₂ hb h₁ h₂ =>
      cases h₁ with
      | leaf =>
        cases h₂ with
        | cons _ _ _ _ γ ch₃ ch₄ cu₃ cu₄ hγ h₃ h₄ =>
          cases h₃ with
          | leaf =>
            have hno' : (CTree.copy (CForest.ofList (e :: L₂'))).NoMarks :=
              noMarks_ofList fun c hc => hno c (by simpa using hc)
            have hnd' : (nearFlat ps ++ farFlat ps ++ (CTree.copy (CForest.ofList (e :: L₂'))).legs ++
                cupLegs (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄)).Nodup := hnd
            have hcu' : CupLetters L (cupBlock ps β :: cupBlock (stackRight ps β) γ :: cu₄) := hcu
            exact base_first_V L dim hb hγ hm₁ hm₂ h₄ hno' hnd' hL hcu'
  | d :: L₁', L₂, _, hno, ps, ch, cu, h, hnd, hL, hcu => by
    have hd : d.NoMarks := hno d List.mem_cons_self
    have hno' : ∀ c ∈ L₁' ++ L₂, c.NoMarks := fun c hc => hno c (List.mem_cons_of_mem _ hc)
    have hm₁ : m₁ = markOne ∨ m₁ = markTwo := by rcases hm with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
    have hm₂ : m₂ = markOne ∨ m₂ = markTwo := by rcases hm with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show L₁' ++ CTree.leaf m₁ :: CTree.leaf m₂ :: L₂ ≠ [] by simp)
    simp only [List.cons_append, CForest.ofList] at h hnd ⊢
    rw [hy, CForest.ofList] at h hnd
    cases h with
    | cons _ _ _ _ β chd chr cud cur hb hd' hr =>
      have hl : ps.length = β.length := hb.length_eq
      rw [← CForest.ofList, ← hy] at hr hnd
      have hcβ := cupLetters_mid hcu
      by_cases hne : L₁' ++ L₂ = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hne
        simp only [List.nil_append, CForest.ofList] at hr hnd ⊢
        cases hr with
        | cons _ _ _ _ γ ch₃ ch₄ cu₃ cu₄ hγ h₃ h₄ =>
          cases h₃ with
          | leaf =>
            cases h₄ with
            | one _ _ _ _ h₅ =>
              cases h₅ with
              | leaf =>
                have hnd' : (nearFlat ps ++ farFlat ps ++ (CTree.copy (.cons d .nil)).legs ++
                    cupLegs (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ])).Nodup := by
                  refine nodup_of_count hnd fun n => ?_
                  simp only [List.count_append, CTree.legs, CForest.legs, cupLegs_append', cupLegs_cons',
                    List.nil_append]
                  omega
                have hcu' : CupLetters L (cud ++ cupBlock ps β :: [cupBlock (stackRight ps β) γ]) := hcu
                exact base_last_V L dim hb hγ hm₁ hm₂ hd' hd hnd' hL hcu'
      · have hndR : DropNd (stackRight ps β) (.copy (CForest.ofList (L₁' ++ .leaf m₁ :: .leaf m₂ :: L₂))) cur :=
          dropNd_right hl hnd
        have ih := drop_node_V L dim hm L₁' L₂ hne hno' hr hndR (stackLetters_right_of hb hL hcβ.2)
          (cupLetters_right hcu)
        have hne' : CForest.ofList (L₁' ++ L₂) ≠ .nil := by
          obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil hne
          rw [hy]; exact fun h => by cases h
        have hnd' : (nearFlat ps ++ farFlat ps ++ (d.legs ++ (CForest.ofList (L₁' ++ L₂)).legs) ++
            cupLegs (cud ++ cupBlock ps β :: cur)).Nodup := by
          have := hnd
          unfold DropNd at this
          rw [show (CTree.copy (CForest.cons d (CForest.ofList (L₁' ++ .leaf m₁ :: .leaf m₂ :: L₂)))).legs =
            d.legs ++ (CForest.ofList (L₁' ++ L₂)).legs by
              simp only [CTree.legs, CForest.legs, legs_ofList_marks]] at this
          exact this
        exact rebuild_right_V hb hd' hd hne' hnd' ih

/-- **A child holding the marks**, with the values. -/
theorem drop_child_V (L : ℕ → Letter) (dim : ℕ → ℕ) {c : CTree}
    (ihc : ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}, Pushes ps c ch cu →
      DropNd ps c cu → StackLetters L ps → CupLetters L cu →
      DropRes L (fun n => dim (L n).1) ps c.dropMarks ch cu) :
    ∀ (L₁ L₂ : List CTree), (∀ c' ∈ L₁ ++ L₂, c'.NoMarks) →
    ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)},
    Pushes ps (.copy (CForest.ofList (L₁ ++ c :: L₂))) ch cu → DropNd ps (.copy (CForest.ofList (L₁ ++ c :: L₂))) cu →
    StackLetters L ps → CupLetters L cu →
    DropRes L (fun n => dim (L n).1) ps (.copy (CForest.ofList (L₁ ++ c.dropMarks :: L₂))) ch cu
  | [], [], _, ps, ch, cu, h, hnd, hL, hcu => by
    simp only [List.nil_append, CForest.ofList] at h hnd ⊢
    cases h with
    | one _ _ _ _ h' =>
      have hnd' : DropNd ps c cu := by
        refine nodup_of_count hnd fun n => ?_
        simp only [List.count_append, CTree.legs, CForest.legs, List.append_nil]
        omega
      exact rebuild_one_V (ihc h' hnd' hL hcu)
  | [], e :: L₂', hno, ps, ch, cu, h, hnd, hL, hcu => by
    simp only [List.nil_append, CForest.ofList] at h hnd ⊢
    cases h with
    | cons _ _ _ _ β chc chr cuc cur hb hc hr =>
      have hl : ps.length = β.length := hb.length_eq
      have hno' : (CTree.copy (CForest.cons e (CForest.ofList L₂'))).NoMarks :=
        noMarks_ofList (L := e :: L₂') fun c' hc' => hno c' (by simpa using hc')
      have hcβ := cupLetters_mid hcu
      have ihd := ihc hc (dropNd_left hl hnd) (stackLetters_left_of hb hL hcβ.1) (cupLetters_left hcu)
      have hnd' : (nearFlat ps ++ farFlat ps ++ (c.dropMarks.legs ++ (CForest.cons e (CForest.ofList L₂')).legs) ++
          cupLegs (cuc ++ cupBlock ps β :: cur)).Nodup := by
        have := hnd
        unfold DropNd at this
        rw [show (CTree.copy (CForest.cons c (CForest.cons e (CForest.ofList L₂')))).legs =
          c.dropMarks.legs ++ (CForest.cons e (CForest.ofList L₂')).legs by
            simp only [CTree.legs, CForest.legs, CTree.legs_dropMarks]] at this
        exact this
      exact rebuild_left_V hb ihd hr hno' hnd'
  | d :: L₁', L₂, hno, ps, ch, cu, h, hnd, hL, hcu => by
    have hd : d.NoMarks := hno d List.mem_cons_self
    have hno' : ∀ c' ∈ L₁' ++ L₂, c'.NoMarks := fun c' hc' => hno c' (List.mem_cons_of_mem _ hc')
    obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (show L₁' ++ c :: L₂ ≠ [] by simp)
    simp only [List.cons_append, CForest.ofList] at h hnd ⊢
    rw [hy, CForest.ofList] at h hnd
    cases h with
    | cons _ _ _ _ β chd chr cud cur hb hd' hr =>
      have hl : ps.length = β.length := hb.length_eq
      rw [← CForest.ofList, ← hy] at hr hnd
      have hcβ := cupLetters_mid hcu
      have ih := drop_child_V L dim ihc L₁' L₂ hno' hr (dropNd_right hl hnd) (stackLetters_right_of hb hL hcβ.2)
        (cupLetters_right hcu)
      have hne : CForest.ofList (L₁' ++ c.dropMarks :: L₂) ≠ .nil := by
        obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil (show L₁' ++ c.dropMarks :: L₂ ≠ [] by simp)
        rw [hz]; exact fun h => by cases h
      have hnd' : (nearFlat ps ++ farFlat ps ++ (d.legs ++ (CForest.ofList (L₁' ++ c.dropMarks :: L₂)).legs) ++
          cupLegs (cud ++ cupBlock ps β :: cur)).Nodup := by
        have := hnd
        unfold DropNd at this
        rw [show (CTree.copy (CForest.cons d (CForest.ofList (L₁' ++ c :: L₂)))).legs =
          d.legs ++ (CForest.ofList (L₁' ++ c.dropMarks :: L₂)).legs by
            simp only [CTree.legs, CForest.legs, legs_ofList_child]] at this
        exact this
      exact rebuild_right_V hb hd' hd hne hnd' ih

theorem sideLetters_ofList_mem {L : ℕ → Letter} : ∀ {Ls : List CTree}, CForest.SideLetters L (CForest.ofList Ls) →
    ∀ c ∈ Ls, c.SideLetters L
  | [], _, c, hc => absurd hc List.not_mem_nil
  | c' :: Ls, h, c, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact sideLetters_ofList_mem h.2 c hc

/-- **The normal form with the marks dropped, with the values** (see the module comment). -/
theorem pushes_dropMarks_V (L : ℕ → Letter) (dim : ℕ → ℕ) : ∀ {X : CTree}, MarkPairIn X →
    ∀ {ps : StripStack} {ch : List CTree} {cu : List (Word × List ℕ × List ℕ)}, Pushes ps X ch cu →
    DropNd ps X cu → StackLetters L ps → CupLetters L cu → X.SideLetters L →
    DropRes L (fun n => dim (L n).1) ps X.dropMarks ch cu
  | _, .node L₁ L₂ m₁ m₂ hm hne hno, ps, ch, cu, h, hnd, hL, hcu, _ => by
    show DropRes L _ ps (.copy (CForest.ofList (L₁ ++ .leaf m₁ :: .leaf m₂ :: L₂)).dropMarks) ch cu
    rw [dropMarks_ofList_pair hm L₁ L₂ hno]
    exact drop_node_V L dim hm L₁ L₂ hne hno h hnd hL hcu
  | _, .strip W a b c ha hb hc, ps, ch, cu, h, hnd, hL, hcu, hS => by
    cases h with
    | strip _ _ _ _ _ _ _ h' =>
      have hL' : StackLetters L (ps ++ [(W, a, b)]) := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact hL y hy
        · rw [List.mem_singleton] at hy
          subst hy
          exact ⟨hS.1, hS.2.1⟩
      have ih := pushes_dropMarks_V L dim hc h' (dropNd_strip hnd) hL' hcu hS.2.2
      have hnd' : (nearFlat ps ++ farFlat ps ++ (a ++ (c.dropMarks.legs ++ b)) ++ cupLegs cu).Nodup := by
        have := hnd
        unfold DropNd at this
        rw [show (CTree.strip W a b c).legs = a ++ (c.dropMarks.legs ++ b) by
          simp only [CTree.legs, CTree.legs_dropMarks]] at this
        exact this
      exact rebuild_strip_V ha hb hnd' ih
  | _, .child L₁ L₂ c hc hno, ps, ch, cu, h, hnd, hL, hcu, hS => by
    show DropRes L _ ps (.copy (CForest.ofList (L₁ ++ c :: L₂)).dropMarks) ch cu
    rw [dropMarks_ofList_child hc.not_markLeaf L₁ L₂ hno]
    have hSc : c.SideLetters L := sideLetters_ofList_mem (Ls := L₁ ++ c :: L₂) hS c (by simp)
    exact drop_child_V L dim (fun h' hnd' hL' hcu' => pushes_dropMarks_V L dim hc h' hnd' hL' hcu' hSc)
      L₁ L₂ hno h hnd hL hcu

end SymPlGH.Decision.Even.Open
