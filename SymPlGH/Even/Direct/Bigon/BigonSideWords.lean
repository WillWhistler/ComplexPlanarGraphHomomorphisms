module

public import SymPlGH.Even.Direct.Bigon.BigonSides

/-!
# The wires of the clearings of the preparation of a black bigon

See Section 14. The second half of the preparation of an endpoint clears
the stem of the bare corner through the COPY node; every wire of the moved chain, its bundle included, reads one word of
old letters based at the source one (`sideBX_words`, `sideBY_words`). The ribbons of a chain of strips are ports of its
nodes (`stripChain_wire_mem`, `stripChain_leg_mem`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The wires of a chain of strips, its input included, are ports of its nodes. -/
theorem stripChain_wire_mem (label yIn : ℕ) (ts : List (ℕ × ℕ × ℕ)) (ne : ts ≠ []) :
    ∀ y ∈ yIn :: ts.map (·.2.2), y ∈ portList (stripChain label yIn ts) := by
  intro y hy
  refine (portList_stripChain label ts yIn).symm.subset ?_
  have drop : (yIn :: ts.map (·.2.2)).dropLast = yIn :: (ts.map (·.2.2)).dropLast :=
    List.dropLast_cons_of_ne_nil (by simpa using ne)
  rcases List.mem_cons.mp hy with rfl | hy
  · refine List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ ?_))
    rw [drop]; exact List.mem_cons_self
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hy))

namespace ReplayTable

variable {K : Type} [Field K] [StarRing K] (T : ReplayTable K)

/-- **The wires of the second half of the preparation of the endpoint `x`** (Section 14): the bundle and the
outputs of the moved chain read one word of old letters based at the source one. -/
theorem sideBX_words (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: (rest ++ [f])) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.sideBX m t ℓ f rest L base K e₀
    (∀ y ∈ sweepName base K 0 :: (clearChain base K (ℓ :: rest).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base K 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base K 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base K 0)) := by
  intro m'
  have pr : (ℓ :: (rest ++ [f])).Perm (f :: ℓ :: rest) := List.perm_append_singleton f (ℓ :: rest)
  obtain ⟨-,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) pr (linkNodes (T.strip t) f L ++ Z)
    hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: (rest ++ [f]))] [copyNode T.L (f :: ℓ :: rest)] [] [] =
    T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest) := rfl
  rw [m₁eq] at wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)).2.2.Perm
      ((copyNode T.L (f :: ℓ :: rest) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)
  have cw₁ : ChainWords (macroWord (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest))) T.oldLetters T.letterPath
      (T.L.strand t) f L := ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
  obtain ⟨-,wf₂,⟨J,n₂⟩,-,-,-,wires₂,oldW,pathW,-,-,-⟩ := T.sideB_core _ wf₁ t f (ℓ :: rest) L
    Z base K e₀ lne (List.cons_ne_nil _ _) hn₁ nd cw₁ (fun o ho => by rw [w₁]; exact wO o ho)
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen) mates
  have wP : ∀ x, macroWord m' x = macroWord (T.clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L
      (clearChainRev base K (ℓ :: rest)) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀) x := fun x => T.permCopy_word _ _ _ x
  have nP : m'.2.1 = (T.clearOpt (T.permCopy m (ℓ :: (rest ++ [f])) (f :: ℓ :: rest)) t f L
      (clearChainRev base K (ℓ :: rest)) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (ℓ :: rest))) e₀).2.1 := T.permCopy_names_eq _ _ _
  have ne : clearChain base K (ℓ :: rest).reverse 0 ≠ [] := clearChain_ne base K _ 0 (by simp)
  refine ⟨fun y hy => ⟨?_,by rw [wP,wP]; exact wires₂ y hy⟩,by rw [wP]; exact oldW,by rw [wP]; exact pathW⟩
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (stripChain_wire_mem (T.strip t) (sweepName base K 0) _ ne y hy)
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  rw [nP]
  exact wf₂.ports v (n₂.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) p hp'

/-- **The wires of the second half of the preparation of the endpoint `y`** (Section 14): the bundle and the
outputs of the moved chain read one word of old letters based at the source one. -/
theorem sideBY_words (m : Macro) (wf : m.WellFormed) (t : Bool) (ℓ f : ℕ) (rest : List ℕ) (L : List StripLink)
    (Z : List MacroVertex) (base K e₀ : ℕ) (lne : L ≠ [])
    (hn : m.2.2.Perm ((copyNode T.L (ℓ :: f :: rest) :: linkNodes (T.strip t) f L) ++ Z))
    (nd : ((ℓ :: rest) ++ (linkLegs f L ++ chainYs L)).Nodup)
    (cw : ChainWords (macroWord m) T.oldLetters T.letterPath (T.L.strand t) f L)
    (wO : ∀ o ∈ ℓ :: rest, macroWord m o = [(T.L.strand t,false)])
    (fresh : ∀ e ∈ m.2.1.map Prod.fst, e < base ∨ ∃ k' j, k' < K ∧ e = sweepName base k' j)
    (empty : m.1.word e₀ = []) (helen : e₀ < m.1.length)
    (mates : ∀ W : Word, (∀ a ∈ W, a.1 ∈ T.oldLetters) → T.MatesOn W) :
    let m' := T.sideBY m t ℓ f rest L base K e₀
    (∀ y ∈ sweepName base K 0 :: (clearChain base K (rest ++ [ℓ]).reverse 0).map (·.2.2),
      y ∈ m'.2.1.map Prod.fst ∧ macroWord m' y = macroWord m' (sweepName base K 0)) ∧
    (∀ a ∈ macroWord m' (sweepName base K 0), a.1 ∈ T.oldLetters) ∧
    PathChain T.letterPath 1 (macroWord m' (sweepName base K 0)) := by
  intro m'
  have pr : (ℓ :: f :: rest).Perm (f :: (rest ++ [ℓ])) := (List.perm_append_singleton ℓ (f :: rest)).symm
  obtain ⟨-,wf₁,n₁⟩ := T.permCopy_spec m wf (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) pr (linkNodes (T.strip t) f L ++ Z)
    hn
  have m₁eq : m.replaceRegion [copyNode T.L (ℓ :: f :: rest)] [copyNode T.L (f :: (rest ++ [ℓ]))] [] [] =
    T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])) := rfl
  rw [m₁eq] at wf₁ n₁
  have hn₁ : (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))).2.2.Perm
      ((copyNode T.L (f :: (rest ++ [ℓ])) :: linkNodes (T.strip t) f L) ++ Z) := by
    refine n₁.trans ?_
    rw [List.perm_iff_count]; intro v
    simp only [List.cons_append,List.count_append,List.count_cons,List.count_nil]
    omega
  have w₁ := T.permCopy_word m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))
  have cw₁ : ChainWords (macroWord (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ])))) T.oldLetters T.letterPath
      (T.L.strand t) f L := ⟨fun e he => by rw [w₁]; exact cw.1 e he,fun l hl => by rw [w₁,w₁]; exact cw.2 l hl⟩
  have nd₁ : ((rest ++ [ℓ]) ++ (linkLegs f L ++ chainYs L)).Nodup :=
    ((List.perm_append_singleton ℓ rest).append_right _).nodup_iff.mpr nd
  obtain ⟨-,wf₂,⟨J,n₂⟩,-,-,-,wires₂,oldW,pathW,-,-,-⟩ := T.sideB_core _ wf₁ t f (rest ++ [ℓ]) L
    Z base K e₀ lne (by simp) hn₁ nd₁ cw₁
    (fun o ho => by rw [w₁]; exact wO o ((List.perm_append_singleton ℓ rest).subset ho))
    (fun e he => fresh e (T.permCopy_names' m _ _ e he)) (by rw [T.permCopy_prog]; exact empty)
    (by rw [T.permCopy_prog]; exact helen) mates
  have wP : ∀ x, macroWord m' x = macroWord (T.clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L
      (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀) x := fun x => T.permCopy_word _ _ _ x
  have nP : m'.2.1 = (T.clearOpt (T.permCopy m (ℓ :: f :: rest) (f :: (rest ++ [ℓ]))) t f L
      (clearChainRev base K (rest ++ [ℓ])) (sweepName base K 0)
      (chainOut (sweepName base K 0) (clearChainRev base K (rest ++ [ℓ]))) e₀).2.1 := T.permCopy_names_eq _ _ _
  have ne : clearChain base K (rest ++ [ℓ]).reverse 0 ≠ [] := clearChain_ne base K _ 0 (by simp)
  refine ⟨fun y hy => ⟨?_,by rw [wP,wP]; exact wires₂ y hy⟩,by rw [wP]; exact oldW,by rw [wP]; exact pathW⟩
  obtain ⟨v,hv,hp⟩ := List.mem_flatMap.mp (stripChain_wire_mem (T.strip t) (sweepName base K 0) _ ne y hy)
  obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hp
  rw [nP]
  exact wf₂.ports v (n₂.symm.subset (List.mem_append_left _ (List.mem_cons_of_mem _ hv))) p hp'

end ReplayTable

end SymPlGH.Record.Direct
