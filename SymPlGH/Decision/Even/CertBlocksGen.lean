module

public import SymPlGH.Decision.Even.CertMore
public import SymPlGH.Decision.Spaces.Pair.WordsMap

/-!
# The block maps of the decompositions are generated

Theorem 42.1 (in every region the old content supplies an allowed state `b` on the inputs at that
boundary by planar composition), with Lemma 43.2. The intervals of the trees at the end of the open reduction
are decomposed through the decompositions of the names and of the old letters; their columns are generated as
soon as every block map `R_i ⊗ R_l → R_k` of the decomposition `e_{i,l}` is a generator of the certificate. In
the slot model this is the clause `BlocksGenerated`; on the shape it is the check `blocksGenB`: with no
symmetric letters, every entry `(k, V, idx)` of `s.eblk c l` has the empty symmetric word `V = [0]` and the
generator `([c, l + 1], [k, 0], idx)` is listed (`[c, l + 1]` the word `R_c ⊗ R_l` and `[k, 0]` the word
`R_k ⊗ 1`). The further identities `blockGenOf` require the check; at a model whose data match the shape the
check gives the clause (`blocksGenerated_of`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Run
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even
open SymPlGH.Decision.Branch

/-- **The check of the block maps**: every entry `(k, V, idx)` of a decomposition `e_{c,l}` has the empty
symmetric word and lists the generator `([c, l + 1], [k, 0], idx)`. -/
def blocksGenB (s : Shape) : Bool :=
  (List.range (s.nrem + 1)).all fun c => (List.range s.nrem).all fun l => (s.eblk c l).all fun e =>
    decide (e.2.1 = [0]) && s.catGens.any fun g => decide (g = ([c, l + 1], [e.1, 0], e.2.2))

/-- **The further identities of the block maps**: none when the check passes, an identity that does not
evaluate otherwise. -/
def blockGenOf (_c : SheetCode) (_cc : Option CycCode) (s : Shape) (_lay : EvenLayout) : Ids :=
  if blocksGenB s then [] else [badId]

section Clause

variable {s : Shape} {A : ℕ → FM} {M : Model s A}

/-- The source of a block at a remainder and a letter is the realization of the corresponding
    general word. -/
theorem real_block_src (i : Option s.Rem) (l : s.Rem) :
    real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) i) (.letter (.inr l))) = rem M.R i ⊗ gl M.R M.D (.inr l) := by
  rw [real_tensor, real_wordOf]

/-- The normal word at a remainder and a symmetric word is the realization of the corresponding
    general word. -/
theorem real_block_tgt (k : Option s.Rem) (V : Word s.Sym) :
    normal M.R M.D k V = real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) k) (Pair.symW s.Rem V)) := by
  rw [real_tensor, real_wordOf, Pair.real_symW]

/-- **The block maps of the decompositions are generated** (for Theorem 42.1): every block `x` of `e_{i,l}`, read as
a map from the word `R_i ⊗ R_l` to the word `R_k ⊗ V`, is a generated map of the data. -/
def BlocksGenerated (Dt : M.WData) : Prop :=
  ∀ (i : Option s.Rem) (l : s.Rem), ∀ x ∈ Dt.E.blocks i l,
    Generated M.d Dt.G (X := .tensor (wordOf (Λ := s.Sym) i) (.letter (.inr l)))
      (Y := .tensor (wordOf (Λ := s.Sym) x.1) (Pair.symW s.Rem x.2.1))
      (eqToHom (real_block_src i l) ≫ x.2.2 ≫ eqToHom (real_block_tgt x.1 x.2.1))

/-- Conjugating a map by identifications does not change its reading. -/
theorem read_eqToHom_conj {X X' Y Y' : M.C} (h : X' = X) (h' : Y = Y') (f : X ⟶ Y) :
    M.r.read (eqToHom h ≫ f ≫ eqToHom h') = M.r.read f := by
  subst h h'
  simp

/-- Without symmetric letters, the leaf word of the code of a remainder position is its word. -/
theorem leafO_decG0_ocode (hs : s.nsym = 0) (i : Option s.Rem) :
    leafO (s.decG0 (s.ocode i)) = wordOf (Λ := s.Sym) i := by
  rcases i with _ | ⟨l, hl⟩
  · rfl
  · simp only [Shape.ocode, Shape.decG0, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Shape.decG, hs,
      Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hl, leafO, Option.elim, wordOf]

/-- Without symmetric letters, the leaf word of a code is the word of its decoded remainder
    position. -/
theorem leafO_decG0_odec (hs : s.nsym = 0) (k : ℕ) :
    leafO (s.decG0 k) = wordOf (Λ := s.Sym) (s.odec k) := by
  by_cases hk : k = 0
  · subst hk; rfl
  · by_cases hl : k - 1 < s.nrem
    · simp only [Shape.decG0, hk, ↓reduceIte, Shape.decG, hs, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hl,
        Shape.odec, leafO, Option.elim, wordOf]
    · simp only [Shape.decG0, hk, ↓reduceIte, Shape.decG, hs, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, hl,
        Shape.odec, leafO, Option.elim, wordOf]

/-- The canonical symmetric word of the code `[0]` is the empty word. -/
theorem canonS_zero : s.canonS [0] = .empty :=
  SymPlGH.Decision.Compile.Bal.Shape.canonS_zero ..

/-- **The check of the block maps gives the clause** at data matching the shape, with no symmetric letters. -/
theorem blocksGenerated_of (hs : s.nsym = 0) {Dt : M.WData} (hD : Dt.Matches) (hb : blocksGenB s = true) :
    BlocksGenerated Dt := by
  intro i l x hx
  obtain ⟨e, he, h1, h2, h3⟩ := exists_of_forall₂ (hD.blocks i l) x hx
  simp only [blocksGenB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hb
  have hc : s.ocode i < s.nrem + 1 := by
    rcases i with _ | ⟨l', hl'⟩
    · simp [Shape.ocode]
    · simp only [Shape.ocode]; omega
  obtain ⟨hV, g, hg, rfl⟩ := hb _ hc l.val l.isLt e he
  refine Generated.gen ((hD.G _ _ _).2 ⟨_, hg, ?_, ?_, ?_⟩)
  · simp only [Shape.canonG, List.map_cons, List.map_nil, rnest, leafO_decG0_ocode hs]
    congr 1
    simp only [Shape.decG0, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Shape.decG, hs,
      Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, l.isLt, leafO, Option.elim]
  · simp only [Shape.canonG, List.map_cons, List.map_nil, rnest, h1, h2, hV, canonS_zero,
      leafO_decG0_odec hs]
    rfl
  · rw [read_eqToHom_conj, h3]

end Clause

/-- **The check of the block maps at a passing certificate**: at matrices of the augmented shape with its
further identities, the even checks with identities containing `blockGenOf` pass the check. -/
theorem blocksGenB_of_extra {more : MoreIds}
    (hmore : ∀ c cc s lay, ∀ e ∈ blockGenOf c cc s lay, e ∈ more c cc s lay) {c : SheetCode}
    {cc : Option CycCode} {s : Shape} {A : ℕ → FM} (hv : evenValid more c cc s = true)
    (hex : (evenAug s (layOf s)).Extra A) : blocksGenB s = true := by
  by_contra hok
  have hb : badId ∈ s.extra := evenValid_more hv badId (hmore _ _ _ _ _ (by simp [blockGenOf, hok]))
  have hb' : badId ∈ (evenAug s (layOf s)).extra := by
    rw [evenAug_extra]; exact List.mem_append_left _ (List.mem_append_left _ hb)
  obtain ⟨r, c', F, G, h1, -⟩ := hex badId hb'
  simp [badId, mres, mstep] at h1

end SymPlGH.Decision.Even.Cert
