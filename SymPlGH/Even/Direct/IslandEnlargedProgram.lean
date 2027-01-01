module

public import SymPlGH.Even.Direct.RetireTree
public import SymPlGH.Even.Direct.IslandEnlarged

/-!
# The words of the enlarged ports of an island owner

Lemma 14.37 (the enlarged ports `Ptilde_w:= A_0^v P_w A_1` of the disks of
the tree), Lemma 14.23 (the words of an owner are written by its
program). The enlarged recipe of an island owner (`islandJE`) reads, besides the words of the plain recipe
(`islandProgram`), the words of its enlarged ports: the enlarged leg `[Aᵛ, Aᵛ, A]`, the two enlarged legs of a split of
the enlarged COPY, and for every graft the target `Y' [Aᵛ, Aᵛ, A] Y'ᵛ` of the strip coupon of each strip and the source
`[Aᵛ] Z [A]` of its leaf coupon. They are written after the plain words (`islandProgramE`), each read on ribbons of the tree
(`enlargedLists`), so that the plain words keep their addresses; the root `[Aᵛ, A]` is the pair word of the plain
recipe. `enlargedAddrs_fits`: the words at the addresses `enlargedAddrs` are those of `EnlargedAddrs.Fits`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.NativeOwner

/-- The port list of the enlarged leg `[Aᵛ, Aᵛ, A]`, the strand read on the leg ribbon `ℓ`. -/
def enlargedLegPorts (ℓ : ℕ) : List (ℕ × Bool) := [(ℓ,true),(ℓ,true),(ℓ,false)]

/-- The port lists of the enlarged ports of a branch: for each strip the target `Y' [Aᵛ, Aᵛ, A] Y'ᵛ` of its strip
coupon, then the source `[Aᵛ] Z [A]` of the leaf coupon of its decoder. -/
def enlargedBranchLists (ℓ : ℕ) (links : List StripLink) (input : ℕ) : List (List (ℕ × Bool)) :=
  links.map (fun l => [(l.1,!l.2.2.2)] ++ (enlargedLegPorts ℓ ++ [(l.1,l.2.2.2)])) ++
    [[(ℓ,true),(input,false),(ℓ,false)]]

/-- The port lists of the enlarged ports of an island tree: the enlarged leg, the two enlarged legs of a split of the
enlarged COPY, then the enlarged ports of the branches. -/
def enlargedLists (ℓ : ℕ) (t : RootTree) : List (List (ℕ × Bool)) :=
  [enlargedLegPorts ℓ,enlargedLegPorts ℓ ++ enlargedLegPorts ℓ] ++
    t.grafts.flatMap fun g => enlargedBranchLists ℓ g.links g.input

/-- The position of the enlarged ports of the branch `j` among those of the branches. -/
def enlargedOffset (ℓ : ℕ) (gs : List GraftedDecoder) (j : ℕ) : ℕ :=
  ((gs.take j).flatMap fun g => enlargedBranchLists ℓ g.links g.input).length

/-- **The words of the enlarged owner of a root tree** written after a program of length `n`: the words of the plain
owner, then the words of the enlarged ports. -/
def islandProgramE (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) : WordProgram :=
  islandProgram addr n N ℓ t ++ crossNodesSeq addr (n + (islandProgram addr n N ℓ t).length) (enlargedLists ℓ t)

/-- The address of the word `i` of `enlargedLists` in the program. -/
def enlargedAt (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) (i : ℕ) : ℕ :=
  crossSeqAddress addr (n + (islandProgram addr n N ℓ t).length) (enlargedLists ℓ t) i

/-- **The addresses of the enlarged ports** of the owner of a root tree; the root is the pair word of the plain
recipe. -/
def enlargedAddrs (addr : ℕ → ℕ) (n N ℓ : ℕ) (t : RootTree) : EnlargedAddrs where
  root := islandAt addr n ℓ t 3
  leg := enlargedAt addr n N ℓ t 0
  leg2 := enlargedAt addr n N ℓ t 1
  stripOut j k := enlargedAt addr n N ℓ t (2 + enlargedOffset ℓ t.grafts j + k)
  leafIn j := enlargedAt addr n N ℓ t (2 + enlargedOffset ℓ t.grafts j + graftLength t.grafts j)

/-- The enlarged branch lists have one entry per link plus one. -/
theorem length_enlargedBranchLists (ℓ input : ℕ) (links : List StripLink) :
    (enlargedBranchLists ℓ links input).length = links.length + 1 := by
  simp [enlargedBranchLists]

/-- The enlarged list at a branch index is the enlarged branch list there. -/
theorem enlargedLists_branch (ℓ : ℕ) (t : RootTree) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g)
    (r : ℕ) (hr : r < g.links.length + 1) :
    (enlargedLists ℓ t)[2 + enlargedOffset ℓ t.grafts j + r]? = (enlargedBranchLists ℓ g.links g.input)[r]? := by
  unfold enlargedLists enlargedOffset
  rw [Nat.add_assoc,List.getElem?_append_right (by simp),
    show [enlargedLegPorts ℓ,enlargedLegPorts ℓ ++ enlargedLegPorts ℓ].length = 2 from rfl,
    Nat.add_sub_cancel_left]
  exact getElem?_flatMap_offset (fun g => enlargedBranchLists ℓ g.links g.input) t.grafts j g hj r
    (by rw [length_enlargedBranchLists]; exact hr)

/-- The enlarged branch list at a strip is its strip ports. -/
theorem enlargedBranchLists_strip (ℓ input : ℕ) (links : List StripLink) (k : ℕ) (l : StripLink)
    (hk : links[k]? = some l) :
    (enlargedBranchLists ℓ links input)[k]? = some ([(l.1,!l.2.2.2)] ++ (enlargedLegPorts ℓ ++ [(l.1,l.2.2.2)])) := by
  obtain ⟨hlen,-⟩ := List.getElem?_eq_some_iff.mp hk
  unfold enlargedBranchLists
  rw [List.getElem?_append_left (by simpa using hlen),List.getElem?_map,hk]
  rfl

/-- The enlarged branch list at the leaf is the leaf ports. -/
theorem enlargedBranchLists_leaf (ℓ input : ℕ) (links : List StripLink) :
    (enlargedBranchLists ℓ links input)[links.length]? = some [(ℓ,true),(input,false),(ℓ,false)] := by
  unfold enlargedBranchLists
  rw [List.getElem?_append_right (by simp)]
  simp

section Words

variable (ws : WordProgram) (word : ℕ → Word) (addr : ℕ → ℕ) (N ℓ : ℕ) (t : RootTree)

/-- The enlarged island program is the island program followed by the crossing nodes. -/
theorem islandProgramE_eq :
    ws ++ islandProgramE addr ws.length N ℓ t =
      (ws ++ islandProgram addr ws.length N ℓ t) ++
        crossNodesSeq addr (ws ++ islandProgram addr ws.length N ℓ t).length (enlargedLists ℓ t) := by
  simp [islandProgramE]

/-- **The words of the plain owner keep their addresses.** -/
theorem islandProgramE_word_plain {i : ℕ} (hi : i < (ws ++ islandProgram addr ws.length N ℓ t).length) :
    (ws ++ islandProgramE addr ws.length N ℓ t).word i = (ws ++ islandProgram addr ws.length N ℓ t).word i := by
  rw [islandProgramE_eq]
  exact WordProgram.word_append _ _ hi

/-- **The words of the enlarged ports are written at their addresses.** -/
theorem islandProgramE_word_at
    (good : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (i : ℕ) (ξ : List (ℕ × Bool)) (hi : (enlargedLists ℓ t)[i]? = some ξ) :
    (ws ++ islandProgramE addr ws.length N ℓ t).word (enlargedAt addr ws.length N ℓ t i) = crossWord word ξ := by
  rw [islandProgramE_eq]
  set ws₁ := ws ++ islandProgram addr ws.length N ℓ t with hws₁
  have l₁ : ws₁.length = ws.length + (islandProgram addr ws.length N ℓ t).length := by simp [hws₁]
  have good₁ : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws₁.length ∧ ws₁.word (addr e) = word e := by
    intro ξ' hξ' e he
    obtain ⟨lt,w⟩ := good ξ' hξ' e he
    exact ⟨by rw [l₁]; omega,by rw [hws₁,WordProgram.word_append _ _ lt]; exact w⟩
  have key := word_crossNodesSeq word addr (enlargedLists ℓ t) ws₁ good₁ i ξ hi
  rw [l₁] at key
  rw [l₁]
  exact key

/-- The plain words keep their addresses in the enlarged program. -/
theorem islandProgramE_word_island
    (good : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (i : ℕ) (ξ : List (ℕ × Bool)) (hi : (islandLists ℓ t)[i]? = some ξ) :
    (ws ++ islandProgramE addr ws.length N ℓ t).word (islandAt addr ws.length ℓ t i) = crossWord word ξ := by
  have hlen : i < (islandLists ℓ t).length := (List.getElem?_eq_some_iff.mp hi).1
  have bound := (crossSeqAddress_lt addr (ws.length + 2) (islandLists ℓ t) i hlen).2
  have lt : islandAt addr ws.length ℓ t i < (ws ++ islandProgram addr ws.length N ℓ t).length := by
    simp only [List.length_append,islandProgram,List.length_cons,List.length_nil]
    unfold islandAt
    omega
  rw [islandProgramE_word_plain ws addr N ℓ t lt]
  exact islandProgram_word_at ws word addr N ℓ t good i ξ hi

/-- **The words of the enlarged ports of a chain at their addresses** (graft `j`, strips from `k` on). -/
theorem enlargedAddrs_chainFits
    (goodP : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (goodE : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) (j : ℕ) (g : GraftedDecoder) (hj : t.grafts[j]? = some g) :
    ∀ (k : ℕ) (rest : List StripLink), rest = g.links.drop k → k + rest.length = g.links.length →
      (enlargedAddrs addr ws.length N ℓ t).ChainFits (treeAddrs addr ws.length ℓ t)
        (ws ++ islandProgramE addr ws.length N ℓ t) A j k rest
  | k, [], _, hk => by
      have hk' : k = g.links.length := by simpa using hk
      have gl : graftLength t.grafts j = g.links.length := by simp [graftLength,hj]
      have plainA : portWord word (ℓ,false) = [(A,false)] := by simp [portWord,hℓ]
      have dualA : portWord word (ℓ,true) = [(A,true)] := by simp [portWord,hℓ,dualWord_singleton_letter]
      obtain ⟨-,d₂⟩ := branchLists_dec ℓ g.input g.links
      show (ws ++ islandProgramE addr ws.length N ℓ t).word
          (enlargedAt addr ws.length N ℓ t (2 + enlargedOffset ℓ t.grafts j + graftLength t.grafts j)) =
        [(A,true)] ++ ((ws ++ islandProgramE addr ws.length N ℓ t).word
          (islandAt addr ws.length ℓ t (10 + graftOffset ℓ t.grafts j + (4 * graftLength t.grafts j + 1))) ++
            [(A,false)])
      rw [gl,islandProgramE_word_at ws word addr N ℓ t goodE _ _
          ((enlargedLists_branch ℓ t j g hj _ (by omega)).trans (enlargedBranchLists_leaf ℓ g.input g.links)),
        islandProgramE_word_island ws word addr N ℓ t goodP _ _
          ((islandLists_branch ℓ t j g hj _ (by omega)).trans d₂)]
      simp [crossWord,plainA,dualA]
  | k, l :: rest, hrest, hk => by
      have hl : g.links[k]? = some l := by
        have := congrArg (fun L : List StripLink => L[0]?) hrest
        simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at this
        exact this.symm
      have hrest' : rest = g.links.drop (k + 1) := by
        have := congrArg List.tail hrest
        simpa [List.tail_drop] using this
      have hk' : (k + 1) + rest.length = g.links.length := by
        simp only [List.length_cons] at hk
        omega
      have hkl : k < g.links.length := by
        simp only [List.length_cons] at hk
        omega
      have plainA : portWord word (ℓ,false) = [(A,false)] := by simp [portWord,hℓ]
      have dualA : portWord word (ℓ,true) = [(A,true)] := by simp [portWord,hℓ,dualWord_singleton_letter]
      have yF : (ws ++ islandProgramE addr ws.length N ℓ t).word ((treeAddrs addr ws.length ℓ t).yFirst j k) =
          crossWord word [(l.1,!l.2.2.2)] :=
        islandProgramE_word_island ws word addr N ℓ t goodP _ _ ((islandLists_branch ℓ t j g hj _ (by omega)).trans
          ((branchLists_strip ℓ g.input g.links k l hl 2 (by omega)).trans rfl))
      have yL : (ws ++ islandProgramE addr ws.length N ℓ t).word ((treeAddrs addr ws.length ℓ t).yLast j k) =
          crossWord word [(l.1,l.2.2.2)] :=
        islandProgramE_word_island ws word addr N ℓ t goodP _ _ ((islandLists_branch ℓ t j g hj _ (by omega)).trans
          ((branchLists_strip ℓ g.input g.links k l hl 3 (by omega)).trans rfl))
      refine ⟨?_,enlargedAddrs_chainFits goodP goodE A hℓ j g hj (k + 1) rest hrest' hk'⟩
      show (ws ++ islandProgramE addr ws.length N ℓ t).word
          (enlargedAt addr ws.length N ℓ t (2 + enlargedOffset ℓ t.grafts j + k)) = _
      rw [islandProgramE_word_at ws word addr N ℓ t goodE _ _
          ((enlargedLists_branch ℓ t j g hj _ (by omega)).trans (enlargedBranchLists_strip ℓ g.input g.links k l hl)),
        yF,yL]
      simp [crossWord,enlargedLegPorts,plainA,dualA,enlargedLegWord]

/-- **The words of the enlarged ports of the branches at their addresses.** -/
theorem enlargedAddrs_graftsFit
    (goodP : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (goodE : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) :
    ∀ (j : ℕ) (gs : List GraftedDecoder), gs = t.grafts.drop j →
      (enlargedAddrs addr ws.length N ℓ t).GraftsFit (treeAddrs addr ws.length ℓ t)
        (ws ++ islandProgramE addr ws.length N ℓ t) A j gs
  | _, [], _ => trivial
  | j, g :: gs, h => by
      have hj : t.grafts[j]? = some g := by
        have := congrArg (fun L : List GraftedDecoder => L[0]?) h
        simp only [List.getElem?_cons_zero,List.getElem?_drop,Nat.add_zero] at this
        exact this.symm
      have h' : gs = t.grafts.drop (j + 1) := by
        have := congrArg List.tail h
        simpa [List.tail_drop] using this
      exact ⟨enlargedAddrs_chainFits ws word addr N ℓ t goodP goodE A hℓ j g hj 0 g.links (by simp) (by simp),
        enlargedAddrs_graftsFit goodP goodE A hℓ (j + 1) gs h'⟩

/-- **The words of the enlarged ports fit the enlarged recipe** (Lemma 14.37): the root `[Aᵛ, A]`, the enlarged leg,
the two enlarged legs of a split and the enlarged ports of the branches, `A` the strand letter read on the leg
ribbon. -/
theorem enlargedAddrs_fits
    (goodP : ∀ ξ ∈ islandLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (goodE : ∀ ξ ∈ enlargedLists ℓ t, ∀ e ∈ ξ.map Prod.fst, addr e < ws.length ∧ ws.word (addr e) = word e)
    (A : ℕ) (hℓ : word ℓ = [(A,false)]) :
    (enlargedAddrs addr ws.length N ℓ t).Fits (treeAddrs addr ws.length ℓ t)
      (ws ++ islandProgramE addr ws.length N ℓ t) A t.grafts := by
  have plainA : portWord word (ℓ,false) = [(A,false)] := by simp [portWord,hℓ]
  have dualA : portWord word (ℓ,true) = [(A,true)] := by simp [portWord,hℓ,dualWord_singleton_letter]
  refine ⟨?_,?_,?_,enlargedAddrs_graftsFit ws word addr N ℓ t goodP goodE A hℓ 0 t.grafts (by simp)⟩
  · refine (islandProgramE_word_island ws word addr N ℓ t goodP 3 _ rfl).trans ?_
    simp [crossWord,plainA,dualA]
  · refine (islandProgramE_word_at ws word addr N ℓ t goodE 0 _ rfl).trans ?_
    simp [crossWord,enlargedLegPorts,plainA,dualA,enlargedLegWord]
  · refine (islandProgramE_word_at ws word addr N ℓ t goodE 1 _ rfl).trans ?_
    simp [crossWord,enlargedLegPorts,plainA,dualA,enlargedLegWord]

end Words

end SymPlGH.Record.Direct
