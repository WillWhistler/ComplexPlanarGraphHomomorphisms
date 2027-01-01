module

public import SymPlGH.Decision.Even.CertBlocksGen
public import SymPlGH.Decision.Even.CertEnc
public import SymPlGH.Decision.Even.ColumnsGen

/-!
# The columns of the encodings are generated

Section 42 (a unitary decomposition of every product of two remainders into names; all
elementary and initial old maps and the other decomposition comparisons belong after encoding) with
Lemma 43.2. Without symmetric letters, the row of every block of the encoding of an old letter `R_l` and of
a word `R_i R_j` of two names is, up to unitors and the maps between the empty symmetric words and the unit, a block
map `R_i R_l → R_k V` of the decompositions or the composite of two of them (`letter_row_gen`, `pair_row_gen`). When the
block maps are generated (`BlocksGenerated`), so are these rows, and the columns are their adjoints: the columns of
the decompositions of the old letters and of the name products are readings of generated maps (`oldColumns_of_blocks`,
`namesGenerated_of_blocks`). These are the hypotheses of `PieceTree.columnsGenerated`, `MTree.columnsGeneratedB` and
`MTree.columnsGeneratedA`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

section Rows

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData}

/-- The reading of an adjoint, with the sizes of the objects. -/
theorem bc_read_adjoint {X Y : M.C} (f : X ⟶ Y) :
    M.r.read (M.d.adjoint f) = fadj (M.r.osz Y) (M.r.osz X) (M.r.read f) := by
  rw [M.r.read_adjoint]; rfl

/-- A generated map keeps its reading when the word of its source is rewritten. -/
theorem bc_gen_cast_src {X₀ X₁ Y : Word (s.Sym ⊕ s.Rem)} (hX : X₀ = X₁)
    (f : real (gl M.R M.D) X₀ ⟶ real (gl M.R M.D) Y) (hf : Generated M.d Dt.G f) :
    ∃ f' : real (gl M.R M.D) X₁ ⟶ real (gl M.R M.D) Y, Generated M.d Dt.G f' ∧ M.r.read f' = M.r.read f := by
  subst hX; exact ⟨f, hf, rfl⟩

/-- A generated map keeps its reading when the word of its target is rewritten. -/
theorem bc_gen_cast_tgt {X Y₀ Y₁ : Word (s.Sym ⊕ s.Rem)} (hY : Y₀ = Y₁)
    (f : real (gl M.R M.D) X ⟶ real (gl M.R M.D) Y₀) (hf : Generated M.d Dt.G f) :
    ∃ f' : real (gl M.R M.D) X ⟶ real (gl M.R M.D) Y₁, Generated M.d Dt.G f' ∧ M.r.read f' = M.r.read f := by
  subst hY; exact ⟨f, hf, rfl⟩

variable [IsEmpty s.Sym] (ht : Cert.TrivFlat M.r)
include ht

/-- A symmetric word (with no letters) is read with size one. -/
theorem bc_osz_symW (V : Word s.Sym) : M.r.osz (real (gl M.R M.D) (Pair.symW s.Rem V)) = 1 := by
  rw [Pair.real_symW]; exact Cert.osz_real ht V

/-- **A symmetric word has a generated map from the unit** reading as the identity of size one (there are no
symmetric letters). -/
theorem sym_unit_gen : ∀ V : Word s.Sym, ∃ σ : real (gl M.R M.D) (.empty : Word (s.Sym ⊕ s.Rem)) ⟶
    real (gl M.R M.D) (Pair.symW s.Rem V), Generated M.d Dt.G σ ∧ M.r.read σ = fid 1
  | .empty => ⟨𝟙 _, Generated.id _, by rw [Cert.read_id' ht, real_empty, Cert.osz_unit' ht]⟩
  | .letter a => isEmptyElim a
  | .tensor V₁ V₂ => by
    obtain ⟨σ₁, g₁, r₁⟩ := sym_unit_gen V₁
    obtain ⟨σ₂, g₂, r₂⟩ := sym_unit_gen V₂
    refine ⟨M.d.adjoint (λ_ (real (gl M.R M.D) (.empty : Word (s.Sym ⊕ s.Rem)))).hom ≫ (σ₁ ⊗ₘ σ₂),
      Generated.comp (Generated.adjoint (Generated.leftUnitor _)) (Generated.tensor g₁ g₂), ?_⟩
    rw [M.d.adjoint_leftUnitor, Cert.read_comp' ht, Cert.read_tensor' ht, r₁, r₂, Cert.read_leftUnitor_inv ht]
    simp only [Cert.osz_tensor' ht, bc_osz_symW ht, Cert.osz_unit' ht, mul_one, fkron_fid]
    exact fmul_fid_left (boxed_fid 1)

/-- **The row of a block map** `R_i R_l → R_k V → R_k`: the block map followed by the map of its symmetric word to
the unit. It is generated when the block maps are, and it reads as the block map. -/
theorem block_row_gen (hB : Cert.BlocksGenerated Dt) (i : Option s.Rem) (l : s.Rem) {x : Block M.R M.D
    (rem M.R i ⊗ gl M.R M.D (.inr l))} (hx : x ∈ Dt.E.blocks i l) :
    ∃ k : real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) i) (.letter (.inr l))) ⟶
      real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1), Generated M.d Dt.G k ∧ M.r.read k = M.r.read x.2.2 := by
  obtain ⟨σ, gσ, rσ⟩ := sym_unit_gen (Dt := Dt) ht x.2.1
  refine ⟨(eqToHom (Cert.real_block_src i l) ≫ x.2.2 ≫ eqToHom (Cert.real_block_tgt x.1 x.2.1)) ≫
      (𝟙 (real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1)) ⊗ₘ M.d.adjoint σ) ≫
      (ρ_ (real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1))).hom,
    Generated.comp (hB i l x hx) (Generated.comp (Generated.tensor (Generated.id _) (Generated.adjoint gσ))
      (Generated.rightUnitor _)), ?_⟩
  have hs1 := bc_osz_symW ht (M := M) x.2.1
  have hm : M.r.read ((𝟙 (real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1)) ⊗ₘ M.d.adjoint σ) ≫
      (ρ_ (real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1))).hom) =
      fid (M.r.osz (real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) x.1) (Pair.symW s.Rem x.2.1)))) := by
    rw [Cert.read_comp_fid_left ht _ _ (by rw [Cert.read_rightUnitor_hom ht, Cert.osz_ru ht])
      (Cert.osz_ru ht _).symm, Cert.read_tensor' ht, Cert.read_id' ht, bc_read_adjoint, rσ]
    simp only [Cert.osz_tensor' ht, hs1, Cert.osz_unit' ht, fadj_fid, fkron_fid, mul_one]
  rw [Cert.read_comp_fid_left ht _ _ hm (by simp only [Cert.osz_tensor' ht, hs1, mul_one]),
    Cert.read_eqToHom_conj]

/-- **The row of a block of the encoding of an old letter** (from `R₀`): the left unitor followed by the row of the
block map. -/
theorem letter_row_gen (hB : Cert.BlocksGenerated Dt) (o : s.Rem) {x : Block M.R M.D
    (rem M.R none ⊗ gl M.R M.D (.inr o))} (hx : x ∈ Dt.E.blocks none o) :
    ∃ k : real (gl M.R M.D) (.letter (.inr o) : Word (s.Sym ⊕ s.Rem)) ⟶
      real (gl M.R M.D) (wordOf (Λ := s.Sym) x.1), Generated M.d Dt.G k ∧ M.r.read k = M.r.read x.2.2 := by
  obtain ⟨k, gk, rk⟩ := block_row_gen ht hB none o hx
  refine ⟨M.d.adjoint (λ_ (real (gl M.R M.D) (.letter (.inr o) : Word (s.Sym ⊕ s.Rem)))).hom ≫ k,
    Generated.comp (Generated.adjoint (Generated.leftUnitor _)) gk, ?_⟩
  have hf : M.r.read (M.d.adjoint (λ_ (real (gl M.R M.D) (.letter (.inr o) : Word (s.Sym ⊕ s.Rem)))).hom) =
      fid (M.r.osz (real (gl M.R M.D) (.letter (.inr o) : Word (s.Sym ⊕ s.Rem)))) := by
    rw [M.d.adjoint_leftUnitor, Cert.read_leftUnitor_inv ht]
  exact (Cert.read_comp_fid_right ht _ k hf (Cert.osz_lu ht _)).trans rk

/-- **The rows of the encoding of an old letter are generated**: every block of the encoding of `R_o` has a
generated row to its name reading as the block. -/
theorem one_row_gen (hB : Cert.BlocksGenerated Dt) (o : s.Rem)
    {p : Block M.R M.D (real (gl M.R M.D) (wordOf (Λ := s.Sym) (some o)))}
    (hp : p ∈ encodings Dt.P Dt.E (wordOf (Λ := s.Sym) (some o))) :
    ∃ k : real (gl M.R M.D) (wordOf (Λ := s.Sym) (some o)) ⟶ real (gl M.R M.D) (wordOf (Λ := s.Sym) p.1),
      Generated M.d Dt.G k ∧ M.r.read k = M.r.read p.2.2 := by
  have heq := Cert.read_encodings_letter ht Dt.P Dt.E o
  have hmem : (p.1, M.r.read p.2.2) ∈ (encodings Dt.P Dt.E (.letter (.inr o) : Word (s.Sym ⊕ s.Rem))).map
      (fun b => (b.1, M.r.read b.2.2)) := List.mem_map.2 ⟨p, hp, rfl⟩
  rw [heq] at hmem
  obtain ⟨x, hx, hxp⟩ := List.mem_map.1 hmem
  simp only [Prod.mk.injEq] at hxp
  obtain ⟨k, gk, rk⟩ := letter_row_gen ht hB o hx
  obtain ⟨k', gk', rk'⟩ := bc_gen_cast_tgt (congrArg (wordOf (Λ := s.Sym)) hxp.1) k gk
  exact ⟨k', gk', rk'.trans (rk.trans hxp.2)⟩

/-- **The rows of the encoding of a word of two names are generated**: every block of the encoding of `R_i R_j` has a
generated row to its name reading as the block (one block map for one letter, two for two letters). -/
theorem pair_row_gen (hB : Cert.BlocksGenerated Dt) (i j : Option s.Rem)
    {p : Block M.R M.D (real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) i) (wordOf j)))}
    (hp : p ∈ encodings Dt.P Dt.E (.tensor (wordOf (Λ := s.Sym) i) (wordOf j))) :
    ∃ k : real (gl M.R M.D) (.tensor (wordOf (Λ := s.Sym) i) (wordOf j)) ⟶
      real (gl M.R M.D) (wordOf (Λ := s.Sym) p.1), Generated M.d Dt.G k ∧ M.r.read k = M.r.read p.2.2 := by
  have heq := Cert.read_encodings_pair ht Dt.P Dt.E i j
  have hmem : (p.1, M.r.read p.2.2) ∈ (encodings Dt.P Dt.E (.tensor (wordOf (Λ := s.Sym) i) (wordOf j))).map
      (fun b => (b.1, M.r.read b.2.2)) := List.mem_map.2 ⟨p, hp, rfl⟩
  rw [heq] at hmem
  rcases i with _ | l <;> rcases j with _ | l'
  · -- `R₀ R₀`: the left unitor
    have hm : (p.1, M.r.read p.2.2) = (none, fid 1) := List.mem_singleton.1 hmem
    simp only [Prod.mk.injEq] at hm
    have hr : M.r.read (λ_ (real (gl M.R M.D) (.empty : Word (s.Sym ⊕ s.Rem)))).hom = fid 1 := by
      rw [Cert.read_leftUnitor_hom ht, real_empty, Cert.osz_unit' ht]
    obtain ⟨k', gk', rk'⟩ := bc_gen_cast_tgt (Dt := Dt) (X := .tensor .empty .empty) (Y₀ := .empty)
      (congrArg (wordOf (Λ := s.Sym)) hm.1).symm
      (λ_ (real (gl M.R M.D) (.empty : Word (s.Sym ⊕ s.Rem)))).hom (Generated.leftUnitor _)
    exact ⟨k', gk', rk'.trans (hr.trans hm.2.symm)⟩
  · -- `R₀ R_l'`: one block map from `R₀`
    obtain ⟨y, hy, hyp⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at hyp
    obtain ⟨k, gk, rk⟩ := block_row_gen ht hB none l' hy
    obtain ⟨k', gk', rk'⟩ := bc_gen_cast_tgt (congrArg (wordOf (Λ := s.Sym)) hyp.1) k gk
    exact ⟨k', gk', rk'.trans (rk.trans hyp.2)⟩
  · -- `R_l R₀`: the right unitor, then one block map from `R₀`
    obtain ⟨x, hx, hxp⟩ := List.mem_map.1 hmem
    simp only [Prod.mk.injEq] at hxp
    obtain ⟨k, gk, rk⟩ := letter_row_gen ht hB l hx
    have hf : M.r.read (ρ_ (real (gl M.R M.D) (.letter (.inr l) : Word (s.Sym ⊕ s.Rem)))).hom =
        fid (M.r.osz (real (gl M.R M.D) (.letter (.inr l) : Word (s.Sym ⊕ s.Rem)) ⊗ 𝟙_ M.C)) := by
      rw [Cert.read_rightUnitor_hom ht, Cert.osz_ru ht]
    obtain ⟨k', gk', rk'⟩ := bc_gen_cast_tgt (X := .tensor (.letter (.inr l)) .empty)
      (congrArg (wordOf (Λ := s.Sym)) hxp.1)
      ((ρ_ (real (gl M.R M.D) (.letter (.inr l) : Word (s.Sym ⊕ s.Rem)))).hom ≫ k)
      (Generated.comp (Generated.rightUnitor _) gk)
    exact ⟨k', gk', rk'.trans ((Cert.read_comp_fid_right ht _ k hf (Cert.osz_ru ht _).symm).trans
      (rk.trans hxp.2))⟩
  · -- `R_l R_l'`: a block map from `R₀`, then a block map from its name
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hmem
    obtain ⟨y, hy, hyp⟩ := List.mem_map.1 hm
    simp only [Prod.mk.injEq] at hyp
    obtain ⟨k₁, gk₁, rk₁⟩ := letter_row_gen ht hB l hx
    obtain ⟨k₂, gk₂, rk₂⟩ := block_row_gen ht hB x.1 l' hy
    have hr : M.r.read ((k₁ ⊗ₘ 𝟙 (real (gl M.R M.D) (.letter (.inr l') : Word (s.Sym ⊕ s.Rem)))) ≫ k₂) =
        M.r.read p.2.2 := by
      rw [← hyp.2, Cert.read_comp' ht, Cert.read_tensor' ht, Cert.read_id' ht, rk₁, rk₂]
      simp only [Cert.osz_tensor' ht, real_wordOf]
    obtain ⟨k', gk', rk'⟩ := bc_gen_cast_tgt (X := .tensor (.letter (.inr l)) (.letter (.inr l')))
      (congrArg (wordOf (Λ := s.Sym)) hyp.1)
      ((k₁ ⊗ₘ 𝟙 (real (gl M.R M.D) (.letter (.inr l') : Word (s.Sym ⊕ s.Rem)))) ≫ k₂)
      (Generated.comp (Generated.tensor gk₁ (Generated.id _)) gk₂)
    exact ⟨k', gk', rk'.trans hr⟩

end Rows

section Columns

variable {s : Shape} {A : ℕ → FM} {M : Model s A} {Dt : M.WData} (h : EvenFlat M.r M.R M.D)

/-- **The columns of an isometric list of blocks are generated** when every block has a generated row to its name
reading as the block: the column of a block is the adjoint of its row. -/
theorem listDecomp_colsGen {X : Word (s.Sym ⊕ s.Rem)} (bl : List (Block M.R M.D (real (gl M.R M.D) X)))
    (iso : IsIsometryList M.d bl)
    (hk : ∀ p ∈ bl, ∃ k : real (gl M.R M.D) X ⟶ real (gl M.R M.D) (wordOf (Λ := s.Sym) p.1),
      Generated M.d Dt.G k ∧ M.r.read k = M.r.read p.2.2) (b : (listDecomp M.r h bl iso).β) :
    ∃ c : real (gl M.R M.D) (wordOf ((listDecomp M.r h bl iso).name b)) ⟶ real (gl M.R M.D) X,
      Generated M.d Dt.G c ∧ ∀ z x, (listDecomp M.r h bl iso).col b z x = matOf M.r c z x := by
  obtain ⟨k, gk, rk⟩ := hk (bl.get b) (List.get_mem bl b)
  refine ⟨M.d.adjoint k, Generated.adjoint gk, fun z x => ?_⟩
  show M.r.read (M.d.adjoint (bl.get b).2.2) z x = M.r.read (M.d.adjoint k) z x
  rw [bc_read_adjoint, bc_read_adjoint, rk, osz_normal M.r h]

variable (hP : Dt.P.Unitary M.d) (hE : Dt.E.Isometric M.d) [IsEmpty s.Sym] (ht : Cert.TrivFlat M.r)
  (hB : Cert.BlocksGenerated Dt)
include ht hB

/-- **The columns of the decompositions of the old letters are generated** (for Theorem 42.1): the
decomposition of `R_o`
into names (the encoding of the letter) has generated columns on the word of the letter. -/
theorem oldColumns_of_blocks (o : s.Rem) :
    ColumnsGenerated M.r Dt.G (listDecomp M.r h (encodings Dt.P Dt.E (wordOf (Λ := s.Sym) (some o)))
      (encodings_isometry hP hE _)) (wordOf (Λ := s.Sym) (some o)) (Equiv.refl _) := by
  intro b
  obtain ⟨c, gc, hc⟩ := listDecomp_colsGen h _ _ (fun p hp => one_row_gen ht hB o hp) b
  exact ⟨c, gc, fun y x => hc y x⟩

/-- **The columns of the decompositions of the name products are generated** (for Theorem 42.1): the hypothesis
`NamesGenerated` of the interval columns. -/
theorem namesGenerated_of_blocks : NamesGenerated h Dt.P Dt.E hP hE Dt.G := by
  intro i j b
  obtain ⟨c, gc, hc⟩ := listDecomp_colsGen h (encodings Dt.P Dt.E (.tensor (wordOf (Λ := s.Sym) i) (wordOf j)))
    (encodings_isometry hP hE _) (fun p hp => pair_row_gen ht hB i j hp) b
  exact ⟨c, gc, fun y x => hc (pairEquiv M.r i j y) x⟩

end Columns

end SymPlGH.Decision.Even.Open
