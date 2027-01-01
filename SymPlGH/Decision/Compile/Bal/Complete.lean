module

public import SymPlGH.Decision.Compile.Bal.Checks

/-!
# Spanning listed diagrams give the listed checks

Lemmas 43.1 and 43.2, completeness direction. When the listed diagrams of the pairs of words
used by the spaces `H` span the symmetric maps between these words (`Model.SpanAt`, the conclusion of
the uniform span lemma of Lemma 43.1), every member of `H` is a listed member (`Model.lmem_of_mem`),
and data passing the checks of the word lemma pass the listed checks (`Model.listed_of_appendChecks`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile

namespace Model

variable {s : Shape} {A : ℕ → FM} (M : Model s A) (Dt : M.WData)

/-- **The listed diagrams of the words `U`, `V` span the symmetric maps.** -/
def SpanAt (U V : Word s.Sym) : Prop :=
  ∀ σ ∈ Dt.sym.S U V, σ ∈ Submodule.span ℂ {f | f ∈ M.lvals U V}

/-- The pairs of words used by the space `H(iU, jV)` are spanned. -/
def SpansH (i : Option s.Rem) (U : Word s.Sym) (j : Option s.Rem) (V : Word s.Sym) : Prop :=
  (∀ b ∈ s.bmaps, b.1 = s.ocode i → b.2.1 = s.ocode j → M.SpanAt Dt U (.tensor (s.canonS b.2.2.1) V)) ∧
    (i = j → M.SpanAt Dt U (.tensor .empty V))

variable {M Dt}

/-- The term `(b 1_V)(1_i σ)` as a linear map of `σ`. -/
def termL {i j : Option s.Rem} {B U V : Word s.Sym} (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j) :
    (real M.D U ⟶ real M.D B ⊗ real M.D V) →ₗ[ℂ] (normal M.R M.D i U ⟶ normal M.R M.D j V) where
  toFun σ := term b σ
  map_add' σ τ := by simp only [term, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
  map_smul' c σ := by simp only [term, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]; rfl

/-- If every term of `b` at members of `T` lies in `S`, then so does its term at every member of
    the span of `T`. -/
theorem term_mem_span {i j : Option s.Rem} {B U V : Word s.Sym} (b : rem M.R i ⊗ real M.D B ⟶ rem M.R j)
    {T : Set (real M.D U ⟶ real M.D B ⊗ real M.D V)} {S : Submodule ℂ (normal M.R M.D i U ⟶ normal M.R M.D j V)}
    (hT : ∀ τ ∈ T, term b τ ∈ S) {σ : real M.D U ⟶ real M.D B ⊗ real M.D V} (hσ : σ ∈ Submodule.span ℂ T) :
    term b σ ∈ S := by
  have h := Submodule.span_le.2 (fun τ hτ => (Submodule.mem_comap (f := termL b)).2 (hT τ hτ)) hσ
  exact h

/-- **Members of `H` are listed members** when the pairs of words of `H` are spanned. -/
theorem lmem_of_mem (hS : M.SlotsRead) (hD : Dt.Matches) {i : Option s.Rem} {U : Word s.Sym}
    {j : Option s.Rem} {V : Word s.Sym} (hsp : M.SpansH Dt i U j V)
    {m : normal M.R M.D i U ⟶ normal M.R M.D j V} (hm : m ∈ H Dt.sym Dt.bs i U j V) : M.LMem i U j V m := by
  have key : ∀ b ∈ s.bmaps, ∀ (h1 : b.1 = s.ocode i) (h2 : b.2.1 = s.ocode j) (W : Word s.Sym)
      (bm : rem M.R i ⊗ real M.D W ⟶ rem M.R j) (σ : real M.D U ⟶ real M.D W ⊗ real M.D V),
      W = s.canonS b.2.2.1 → M.r.read bm = s.mat A b.2.2.2 → σ ∈ Dt.sym.S U (.tensor W V) →
        term bm σ ∈ Submodule.span ℂ {f | f ∈ M.hterms i j U V} := by
    intro b hb h1 h2 W bm σ hW hbm hσ
    subst hW
    have he : bm = M.ofR (s.mat A b.2.2.2) :=
      M.r.read_injective (hbm.trans (M.read_ofR (hS.bmap b hb i j h1 h2).2.2).symm)
    subst he
    refine term_mem_span _ (fun τ hτ => Submodule.subset_span ?_) (hsp.1 b hb h1 h2 σ hσ)
    refine List.mem_append_left _ ?_
    simp only [bterms, List.mem_flatMap]
    exact ⟨b, hb, by rw [ite_of ⟨h1, h2⟩]; exact List.mem_map.2 ⟨τ, hτ, rfl⟩⟩
  refine Submodule.span_le.2 ?_ hm
  rintro _ (⟨x, σ, hσ, rfl⟩ | ⟨rfl, σ, hσ, rfl⟩)
  · obtain ⟨b, hb, h1, h2, hw, hr⟩ := hD.bs_to x
    exact key b hb h1 h2 _ _ σ hw hr hσ
  · refine term_mem_span _ (fun τ hτ => Submodule.subset_span ?_) (hsp.2 rfl σ hσ)
    refine List.mem_append_right _ ?_
    simp only [rterms, dite_true]
    exact List.mem_map.2 ⟨τ, hτ, rfl⟩

variable (M Dt) in
/-- **The pairs of words of all spaces `H` tested by the checks are spanned.** -/
structure SpanChecks : Prop where
  pairs : ∀ {i j k : Option s.Rem} (x : Dt.bs.idx i j) (y : Dt.bs.idx j k),
    M.SpansH Dt i (.tensor (Dt.bs.word x) (Dt.bs.word y)) k .empty
  adjoints : ∀ {i j : Option s.Rem} (x : Dt.bs.idx i j), M.SpansH Dt j .empty i (Dt.bs.word x)
  remainder : ∀ {i j : Option s.Rem} (b : Dt.bs.idx i j) (l : s.Rem),
    ∀ x ∈ Dt.E.blocks i l, ∀ y ∈ Dt.E.blocks j l,
      M.SpansH Dt x.1 (.tensor x.2.1 (Dt.bs.word b)) y.1 (.tensor y.2.1 .empty)
  range : ∀ (i : Option s.Rem) (m : s.Rem), ∀ x ∈ Dt.E.blocks i m, ∀ y ∈ Dt.E.blocks i m,
    M.SpansH Dt x.1 x.2.1 y.1 y.2.1
  pfx : ∀ (i : Option s.Rem) {m m' : s.Rem} (b : Dt.bs.idx (some m) (some m')),
    ∀ x ∈ Dt.E.blocks i m, ∀ y ∈ Dt.E.blocks i m',
      M.SpansH Dt x.1 (.tensor x.2.1 (Dt.bs.word b)) y.1 (.tensor y.2.1 .empty)
  passages : ∀ (l : s.Rem) (U V : Word s.Sym), ∀ g ∈ Dt.gens U V, M.SpansH Dt (some l) U (some l) V
  contexts : ∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y, ∀ (i : Option s.Rem),
    ∀ q₀ ∈ enc Dt.P Dt.E X i .empty, ∀ q₀' ∈ enc Dt.P Dt.E Y i .empty,
      M.SpansH Dt q₀.1 q₀.2.1 q₀'.1 q₀'.2.1

/-- **The checks of the word lemma give the listed checks** when the listed diagrams span the pairs
of words used (completeness direction of Lemmas 43.1 and 43.2). -/
theorem listed_of_appendChecks (hS : M.SlotsRead) (hD : Dt.Matches) (hsp : M.SpanChecks Dt)
    (ch : AppendChecks Dt.sym Dt.bs Dt.P Dt.E Dt.gens)
    (hg : ∀ (X Y : Word (s.Sym ⊕ s.Rem)), ∀ g ∈ Dt.G X Y,
      (∀ a, SlideWord Dt.P (.letter a) g) ∧ ContextTest Dt.sym Dt.bs Dt.P Dt.E g) :
    M.ListedChecksAt Dt where
  slots := hS
  unitary := ch.unitary
  isometric := ch.isometric
  pairs x y := lmem_of_mem hS hD (hsp.pairs x y) (ch.pairs x y)
  adjoints x := lmem_of_mem hS hD (hsp.adjoints x) (ch.adjoints x)
  remainder b l x hx y hy := lmem_of_mem hS hD (hsp.remainder b l x hx y hy) (ch.remainder b l x hx y hy)
  range i m x hx y hy := lmem_of_mem hS hD (hsp.range i m x hx y hy) (ch.range i m x hx y hy)
  pfx i _ _ b x hx y hy := lmem_of_mem hS hD (hsp.pfx i b x hx y hy) (ch.pfx i b x hx y hy)
  slides := ch.slides
  passages l U V g hg' := lmem_of_mem hS hD (hsp.passages l U V g hg') (ch.passages l U V g hg')
  catSlides X Y g hg' := (hg X Y g hg').1
  contexts X Y g hg' i hi q₀ h₀ q₀' h₀' :=
    lmem_of_mem hS hD (hsp.contexts X Y g hg' i q₀ h₀ q₀' h₀') ((hg X Y g hg').2 i hi q₀ h₀ q₀' h₀')

end Model

end SymPlGH.Decision.Compile.Bal
