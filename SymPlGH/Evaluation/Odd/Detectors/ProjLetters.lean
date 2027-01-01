module

public import SymPlGH.Evaluation.Odd.Chains.InlWords
public import SymPlGH.Evaluation.Odd.Chains.BimRange
public import SymPlGH.Evaluation.Odd.Detectors.LiftCoordinates
public import SymPlGH.Evaluation.Odd.Chains.FullSupport
public import SymPlGH.Evaluation.Odd.Chains.ShoreWords

@[expose] public section

attribute [local simp] Function.swap

/-!
# The letters of the actual orthogonal projections (Lemma 15.16)

Lemma 15.16, for the lifts of Lemma 15.16
(the range of the projection that `P_B` induces on the corresponding word in `P`).

On words in range letters over base words with an actual class `act₀` (`RangeLetters`):

* `ProjLetter act₀`: the actual orthogonal projections `G` of base words; `projRead x`, the range of
  `G` (`BimCat.rangeObj`), with the range inclusion `projJ x` as its range-letter isometry
  (`projJ_iso`, `projJ_proj`);
* `extRead`, `extAct`, `extAct_finite`, `extAct_inl`: the words in `L` and the projection letters, their
  supported actual maps, whole finite type from that of `act₀`, and the supported actual maps of the
  words in `L` among them;
* `extSplit`: **every actual orthogonal projection `P` of a word `u` with projection letters splits**
  through the letter of `G = J^* P J` (`J` the isometry of `u` into its base word): the inclusion
  `rangeι G ≫ J^*` is an actual isometry with range projection `P` (`RangeSplit`);
* `ChainData.fullSupport_inl`: full support of the wires is kept on the larger words;
* `ChainData.ext`, `exists_chainData_ext`: the chain data of shores on one wire (the support pair, or the
  shores at every position) on the words with the projection letters, with full support.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces
  SymPlGH.Evaluation.Odd.Detectors

universe u v

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F}
  (act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F))))

/-- **The letters of the actual orthogonal projections on base words** (Lemma 15.16: the ranges of actual
orthogonal projections are objects). -/
def ProjLetter : Type :=
  Σ w₀ : Word L₀, {G : Words.real read₀ w₀ ⟶ Words.real read₀ w₀ //
    (InducedCategory.homMk G : @Quiver.Hom (Words read₀) _ w₀ w₀) ∈ act₀.actual ∧ G ≫ G = G ∧
      BimCat.adj G = G}

variable {act₀}

/-- The base word of a projection letter. -/
def ProjLetter.base (x : ProjLetter act₀) : Word L₀ := x.1

/-- The reading of a projection letter: the range of its projection. -/
def projRead (x : ProjLetter act₀) : BimCat F := BimCat.rangeObj x.2.1 x.2.2.2.1 x.2.2.2.2

/-- The inclusion of the range of a projection letter into its base word. -/
def projJ (x : ProjLetter act₀) : projRead x ⟶ Words.real read₀ x.base :=
  BimCat.rangeι x.2.1 x.2.2.2.1 x.2.2.2.2

/-- The isometry of a projection letter is an isometry. -/
theorem projJ_iso (x : ProjLetter act₀) :
    projJ x ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (projJ x) = 𝟙 _ :=
  BimCat.rangeι_iso _ _ _

/-- The range projection of a projection letter is actual. -/
theorem projJ_proj (x : ProjLetter act₀) :
    (InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (projJ x) ≫ projJ x) :
      @Quiver.Hom (Words read₀) _ x.base x.base) ∈ act₀.actual := by
  have e : (BimCat.bimMonoidalDagger (F := F)).adjoint (projJ x) ≫ projJ x = x.2.1 :=
    BimCat.rangeι_range _ _ _
  rw [e]
  exact x.2.2.1

variable {L : Type} (B : L → BimCat F) (β : L → Word L₀)
  (j : ∀ a, B a ⟶ Words.real read₀ (β a))
  (hj : ∀ a, j a ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (j a) = 𝟙 _)
  (hp : ∀ a, (InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (j a) ≫ j a) :
    @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈ act₀.actual)

variable (act₀) in
/-- The reading of the words in `L` and the projection letters. -/
abbrev extRead : L ⊕ ProjLetter act₀ → BimCat F := Sum.elim B projRead

/-- **The supported actual maps of the words with the projection letters.** -/
def extAct : ActualClass (dagger (extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))) :=
  rangeLetterAct act₀ (Sum.elim B projRead) (Sum.elim β ProjLetter.base) (jSum j projJ)
    (jSum_iso hj projJ_iso) (jSum_proj hp projJ_proj)

/-- The extended actual class has finite actual rays when the original does. -/
theorem extAct_finite (h₀ : ActualFiniteRays act₀) : ActualFiniteRays (extAct B β j hj hp) :=
  rangeLetterAct_finite act₀ _ _ _ _ _ h₀

/-- An actual map of the range-letter class stays actual after inclusion into the extended words. -/
theorem extAct_inl {u w : Words B} (f : u ⟶ w) (hf : f ∈ (rangeLetterAct act₀ B β j hj hp).actual) :
    inlHom (B' := projRead) f ∈ (extAct B β j hj hp).actual :=
  rangeLetterAct_inl hj hp projJ_iso projJ_proj f hf

section Split

variable {B β j}

/-- The isometry of a word with projection letters into its base word. -/
abbrev extJ (j : ∀ a, B a ⟶ Words.real read₀ (β a)) (u : Word (L ⊕ ProjLetter act₀)) :
    Words.real (extRead act₀ B) u ⟶ Words.real read₀ (baseWord (Sum.elim β ProjLetter.base) u) :=
  liftJ (Sum.elim B projRead) (Sum.elim β ProjLetter.base) (jSum j projJ) u

/-- The projection of the base word induced by a map of a word. -/
def extProj (j : ∀ a, B a ⟶ Words.real read₀ (β a)) {u : Words (extRead act₀ B)} (P : u ⟶ u) :
    Words.real read₀ (baseWord (Sum.elim β ProjLetter.base) u) ⟶
      Words.real read₀ (baseWord (Sum.elim β ProjLetter.base) u) :=
  (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ P.hom ≫ extJ j u

include hj in
/-- The extended lifted isometry of every word is an isometry. -/
theorem extJ_iso (u : Word (L ⊕ ProjLetter act₀)) :
    extJ j u ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) = 𝟙 _ :=
  liftJ_iso (jSum_iso hj projJ_iso) u

include hj in
/-- The extended projection of an idempotent is idempotent. -/
theorem extProj_idem {u : Words (extRead act₀ B)} (P : u ⟶ u) (idem : P ≫ P = P) :
    extProj j P ≫ extProj j P = extProj j P := by
  have i : P.hom ≫ P.hom = P.hom := congrArg InducedCategory.Hom.hom idem
  have e := extJ_iso hj u
  simp only [extProj, Category.assoc]
  rw [reassoc_of% e, reassoc_of% i]

/-- The extended projection of a self-adjoint map is self-adjoint. -/
theorem extProj_adjoint {u : Words (extRead act₀ B)} (P : u ⟶ u)
    (sa : (dagger (extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))).adjoint P = P) :
    (BimCat.bimMonoidalDagger (F := F)).adjoint (extProj j P) = extProj j P := by
  have s' : (BimCat.bimMonoidalDagger (F := F)).adjoint P.hom = P.hom := congrArg InducedCategory.Hom.hom sa
  simp only [extProj, (BimCat.bimMonoidalDagger (F := F)).adjoint_comp,
    (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint, s', Category.assoc]

/-- The extended projection of an actual map is actual. -/
theorem extProj_actual {u : Words (extRead act₀ B)} (P : u ⟶ u)
    (hP : P ∈ (extAct B β j hj hp).actual) :
    (InducedCategory.homMk (extProj j P) : @Quiver.Hom (Words read₀) _ _ _) ∈ act₀.actual := by
  obtain ⟨g, hg, e⟩ := hP
  have hPi := liftJ_proj act₀ (jSum_proj hp projJ_proj) u
  have h : (InducedCategory.homMk (extProj j P) : @Quiver.Hom (Words read₀) _ _ _) =
      InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u) ≫ g ≫
        InducedCategory.homMk ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u) := by
    apply InducedCategory.hom_ext
    change (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ P.hom ≫ extJ j u =
      ((BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u) ≫ g.hom ≫
        (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u
    rw [e]
    simp only [Category.assoc]
  rw [h]
  exact act₀.comp_mem hPi (act₀.comp_mem hg hPi)

/-- The projection letter of an actual orthogonal projection of a word. -/
def extLetter {u : Words (extRead act₀ B)} (P : u ⟶ u) (hP : P ∈ (extAct B β j hj hp).actual)
    (idem : P ≫ P = P)
    (sa : (dagger (extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))).adjoint P = P) :
    ProjLetter act₀ :=
  ⟨baseWord (Sum.elim β ProjLetter.base) u, extProj j P, extProj_actual hj hp P hP,
    extProj_idem hj P idem, extProj_adjoint P sa⟩

/-- **Every actual orthogonal projection of a word with projection letters splits** through the letter
of the projection it induces on the base word (Lemma 15.16: the ranges of actual orthogonal projections on
words are objects). -/
def extSplit {u : Words (extRead act₀ B)} (P : u ⟶ u) (hP : P ∈ (extAct B β j hj hp).actual)
    (idem : P ≫ P = P)
    (sa : (dagger (extRead act₀ B) (BimCat.bimMonoidalDagger (F := F))).adjoint P = P) :
    RangeSplit (act := extAct B β j hj hp) P where
  range := .letter (.inr (extLetter hj hp P hP idem sa))
  incl := InducedCategory.homMk
    (BimCat.rangeι (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa) ≫
      (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u))
  incl_actual := ⟨@CategoryStruct.id (Words read₀) _ (baseWord (Sum.elim β ProjLetter.base) u),
    act₀.id_mem _, by
      change BimCat.rangeι (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa) ≫
          (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) =
        BimCat.rangeι (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa) ≫ 𝟙 _ ≫
          (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u)
      rw [Category.id_comp]⟩
  incl_iso := by
    apply InducedCategory.hom_ext
    have r := BimCat.rangeι_range (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa)
    have i := BimCat.rangeι_iso (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa)
    have e := extJ_iso hj u
    set ι := BimCat.rangeι (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa) with hι
    have keep : ι ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u = ι := by
      have g1 : ι = ι ≫ extProj j P := by
        calc ι = (ι ≫ BimCat.adj ι) ≫ ι := by rw [i, Category.id_comp]
          _ = ι ≫ (BimCat.adj ι ≫ ι) := Category.assoc _ _ _
          _ = ι ≫ extProj j P := by rw [r]
      have g2 : extProj j P ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) ≫ extJ j u =
          extProj j P := by
        simp only [extProj, Category.assoc]
        rw [reassoc_of% e]
      rw [g1, Category.assoc, g2]
    change (ι ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u)) ≫
      (BimCat.bimMonoidalDagger (F := F)).adjoint
        (ι ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u)) = 𝟙 _
    rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_comp, (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint,
      Category.assoc, reassoc_of% keep]
    exact i
  incl_proj := by
    apply InducedCategory.hom_ext
    have r := BimCat.rangeι_range (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa)
    have e := extJ_iso hj u
    set ι := BimCat.rangeι (extProj j P) (extProj_idem hj P idem) (extProj_adjoint P sa) with hι
    change (BimCat.bimMonoidalDagger (F := F)).adjoint
        (ι ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u)) ≫
      ι ≫ (BimCat.bimMonoidalDagger (F := F)).adjoint (extJ j u) = P.hom
    have r' : (BimCat.bimMonoidalDagger (F := F)).adjoint ι ≫ ι = extProj j P := r
    rw [(BimCat.bimMonoidalDagger (F := F)).adjoint_comp, (BimCat.bimMonoidalDagger (F := F)).adjoint_adjoint,
      Category.assoc, reassoc_of% r']
    simp only [extProj, Category.assoc]
    rw [reassoc_of% e, e, Category.comp_id]

end Split

section Support

open SymPlGH.Decision.Spaces.Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L Ξ : Type} {B : L → C} {B' : Ξ → C}

/-- The inclusion into words with more letters is injective. -/
theorem inlHom_injective {u w : Words B} {f g : u ⟶ w} (h : inlHom (B' := B') f = inlHom g) : f = g := by
  apply InducedCategory.hom_ext
  have e := congrArg InducedCategory.Hom.hom h
  simp only [inlHom_hom] at e
  have e' := congrArg (fun k => (realIso B B' u).inv ≫ k ≫ (realIso B B' w).hom) e
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e'

/-- The inclusion into words with more letters preserves left actions of unit endomorphisms. -/
theorem inlHom_lact (o : 𝟙_ (Words B) ⟶ 𝟙_ (Words B)) (X : Words B) :
    inlHom (B' := B') (lact o X) = lact (inlHom (B' := B') o) (inlWord X) := by
  simp only [lact, inlHom_comp, inlHom_whiskerRight, inlHom_leftUnitor_inv, inlHom_leftUnitor_hom]
  rfl

/-- The inclusion into words with more letters preserves right actions of unit endomorphisms. -/
theorem inlHom_ract (o : 𝟙_ (Words B) ⟶ 𝟙_ (Words B)) (X : Words B) :
    inlHom (B' := B') (ract o X) = ract (inlHom (B' := B') o) (inlWord X) := by
  simp only [ract, inlHom_comp, inlHom_whiskerLeft, inlHom_rightUnitor_inv, inlHom_rightUnitor_hom]
  rfl

/-- An endomorphism of the empty word of `L ⊕ Ξ` is the image of the same map of the empty word of `L`. -/
theorem inlHom_unitEnd (e : @Quiver.Hom (Words (Sum.elim B B')) _ Word.empty Word.empty) :
    inlHom (B' := B') (InducedCategory.homMk e.hom : @Quiver.Hom (Words B) _ Word.empty Word.empty) = e := by
  apply InducedCategory.hom_ext
  change 𝟙 _ ≫ e.hom ≫ 𝟙 _ = e.hom
  simp

/-- **Full support of the wires is kept on the larger words.** -/
theorem _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.fullSupport_inl {act : ActualClass (dagger B d)} (D : ChainData (dagger B d) act)
    (act' : ActualClass (dagger (Sum.elim B B') d))
    (hact : ∀ {u w : Words B} (f : u ⟶ w), f ∈ act.actual → inlHom (B' := B') f ∈ act'.actual)
    (finite' : ActualFiniteRays act') (h : D.FullSupport) : (D.inl act' hact finite').FullSupport := by
  have key : ∀ (Y : Words B) (c : Fin D.hL × Fin D.hR) (e : @Quiver.Hom (Words (Sum.elim B B')) _ .empty .empty),
      (∀ e₀ : 𝟙_ (Words B) ⟶ 𝟙_ (Words B), e₀ ≫ e₀ = e₀ → (dagger B d).adjoint e₀ = e₀ → e₀ ≠ 0 →
        lact (D.zL c.1 ≫ D.zR c.2) Y ≫ ract e₀ Y ≠ 0) →
      e ≫ e = e → (dagger (Sum.elim B B') d).adjoint e = e → e ≠ 0 →
        lact (inlHom (B' := B') (D.zL c.1) ≫ inlHom (D.zR c.2)) (inlWord Y) ≫ ract e (inlWord Y) ≠ 0 := by
    intro Y c e hY he1 he2 he3 hz
    set e₀ : 𝟙_ (Words B) ⟶ 𝟙_ (Words B) := InducedCategory.homMk e.hom with he₀
    have ie : inlHom (B' := B') e₀ = e := inlHom_unitEnd e
    have i1 : e₀ ≫ e₀ = e₀ := inlHom_injective (B' := B') (by rw [inlHom_comp, ie]; exact he1)
    have i2 : (dagger B d).adjoint e₀ = e₀ :=
      inlHom_injective (B' := B') (by rw [inlHom_adjoint, ie]; exact he2)
    have i3 : e₀ ≠ 0 := fun h0 => he3 (by rw [← ie, h0]; exact inlHom_zero _ _)
    apply hY e₀ i1 i2 i3
    apply inlHom_injective (B' := B')
    rw [inlHom_comp, inlHom_lact, inlHom_ract, inlHom_comp, ie, inlHom_zero]
    exact hz
  exact ⟨fun c e he1 he2 he3 => key D.W c e (h.W c) he1 he2 he3,
    fun c e he1 he2 he3 => key D.Wd c e (h.Wd c) he1 he2 he3⟩

end Support

section Pair

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {L₀ : Type} {read₀ : L₀ → BimCat F} {act₀ : ActualClass (dagger read₀ (BimCat.bimMonoidalDagger (F := F)))}
  {act'' : ActualClass (BimCat.bimMonoidalDagger (F := F))}
  {σ : Type} {Sh : Shores act'' σ}

/-- **The chains of shores on one wire on the words with the projection letters** (Lemma 15.16): the same
chain data, for the supported actual maps of the words in the letters of the shores and the letters of
the actual orthogonal projections of base words. -/
def _root_.SymPlGH.Evaluation.Odd.Chains.ChainData.ext (rl : ∀ a, RangeLetterData act₀ (Sh.read a))
    (h₀ : ActualFiniteRays act₀)
    (D : ChainData (dagger Sh.read (BimCat.bimMonoidalDagger (F := F))) (Sh.rangeAct act₀ rl)) :
    ChainData (dagger (extRead act₀ Sh.read) (BimCat.bimMonoidalDagger (F := F)))
      (extAct Sh.read (fun a => (rl a).base) (fun a => (rl a).j) (fun a => (rl a).iso)
        (fun a => (rl a).proj)) :=
  D.inl _ (fun f hf => extAct_inl _ _ _ _ _ f hf) (extAct_finite _ _ _ _ _ h₀)

end Pair

end SymPlGH.Evaluation.Odd.Chains.ReadWords
