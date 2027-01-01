module

public import SymPlGH.Evaluation.Odd.Record.LineBends
public import SymPlGH.Evaluation.Odd.Chains.WordCasts
public import SymPlGH.Evaluation.Odd.Fine.BaseWordTwist

@[expose] public section

attribute [local simp] Function.swap

/-!
# The twisted cups of the letters on the twisted lines (Section 44)

Section 43 (for `u` on `L_g`, the opened cup is inserted to the right of `L_g`, `L_g` is passed through `F(Y)`, and
`u` is applied on the middle leg), Section 44 (at a join and at a bent passage these maps are used, and the full-power
permutations, product and balanced projections are actual), Lemma 13.19 (the tensorator `F(Y) ⊗ F(Z) → F(YZ)` is
unitary on the balanced range), Lemma 13.27 (the unitary `W_g`).

For a record placement matched with the bank of a frame, on a chain datum whose letters are read on letters of the
record, at a full corner (`V Vᴴ = 1`):

* `cupBase_actual`, `stateMem_cupRec`: **the cup of a letter read on the opened word `b !b` is actual**, and its value
  at the unit is a realized state of the record;
* `Fine.OpenedCarrierData.W_kron_Eb_mulVec`, `W_kron_openedInto_Eb_mulVec`, `cupRec_eq`, `cupPairRec_proj`: **the
  balanced class at a full corner**: in the coordinates `W` of the openings, the balanced class of a vector on two
  words is the adjoint of the multiplication map of the openings on its image in the joined word, so the cup on the
  two words of one letter is the adjoint of the multiplication map of the record after the adjoint of the split of
  the coordinates, on the value of the cup on the joined word;
* `TwistRealized`, `twistedCupRec_eq`, `stateMem_twistedCupRec`: **the twisted cup of a letter is a realized state**
  when its twisted unitary is realized on the opened word of the letter;
* `Fine.LetterTwisted`, `legInto_twist`, `twistRealized_of_letterTwisted`: **the twisted unitaries are realized by the
  slot exchanges** when the letters carry the slot action; `twistRealized_of_readTwist_one`: an identity twisted
  unitary is realized by the identity;
* `realProj_of_twists`, `realProj_of_letterTwisted`: **the column projections are actual up to scale** (the hypothesis
  `RealProj` of the table) from the realization of the leaves.
-/

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Chains.BimCat

open CategoryTheory MonoidalCategory Matrix
open scoped Kronecker

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **A product of maps carries the balanced classes along**: the class of the product of the maps is the Kronecker
product of the maps on the class. -/
theorem Eb_mul_mat_tensorHom {M M' N N' : BimCat F} (f : M ⟶ M') (g : N ⟶ N') :
    Eb M' N' * mat (f ⊗ₘ g) = (mat f ⊗ₖ mat g) * Eb M N := by
  rw [mat_tensor_Eb, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Eb_range,
    RefBimodule.balancing_tensor_comm F.toSeparability f g, Matrix.mul_assoc, bal_Eb]

/-- **The seed of a central vector takes the unit to the vector.** -/
theorem seedHom_mulVec_unitVec (M : BimCat F) (ε : Matrix M.bim.ι Unit ℂ)
    (central : ∀ y : Kᵐᵒᵖ, M.bim.right y * ε = M.bim.left (MulOpposite.unop y) * ε) :
    mat (seedHom M ε central) *ᵥ unitVec F = fun q => ε q () := by
  have e := congrArg (· * ε) (left_expand M 1)
  simp only [map_one, Matrix.one_mul, Matrix.sum_mul, Matrix.smul_mul, mul_one] at e
  funext q
  rw [mat_seedHom]
  simp only [Matrix.mulVec, dotProduct, Fine.unitColumns, Matrix.of_apply, unitVec]
  conv_rhs => rw [e]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A twisted unitary read along an equality of the automorphisms. -/
def TwistIso.cast {a a' : K ≃⋆ₐ[ℂ] K} (h : a = a') {X Y : BimCat F} (u : TwistIso a X Y) : TwistIso a' X Y :=
  h ▸ u

/-- Casting a twist isomorphism along an equality of automorphisms keeps its unitary. -/
theorem TwistIso.cast_U {a a' : K ≃⋆ₐ[ℂ] K} (h : a = a') {X Y : BimCat F} (u : TwistIso a X Y) :
    (TwistIso.cast h u).U = u.U := by
  subst h
  rfl

/-- **Two maps intertwining matrices compose to a map intertwining them.** -/
theorem comm_comp {X Y Z : BimCat F} {f : X ⟶ Y} {g : Y ⟶ Z} {U₁ : Matrix X.bim.ι X.bim.ι ℂ}
    {U₂ : Matrix Y.bim.ι Y.bim.ι ℂ} {U₃ : Matrix Z.bim.ι Z.bim.ι ℂ} (hf : U₂ * mat f = mat f * U₁)
    (hg : U₃ * mat g = mat g * U₂) : U₃ * mat (f ≫ g) = mat (f ≫ g) * U₁ := by
  rw [mat_comp, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, hf, ← Matrix.mul_assoc]

/-- **Twisted unitaries are natural for the inverse of the right unitor.** -/
theorem TwistIso.rightUnitor_inv_comm {a : K ≃⋆ₐ[ℂ] K} {X X' : BimCat F} (u : TwistIso a X X') :
    (u.tensor (TwistIso.unit F a)).U * mat (ρ_ X).inv = mat (ρ_ X').inv * u.U := by
  have h := u.rightUnitor_comm
  have e1 : mat (ρ_ X).hom * mat (ρ_ X).inv = 1 := by rw [← mat_comp, Iso.inv_hom_id, mat_id]
  have e2 : mat (ρ_ X').inv * mat (ρ_ X').hom = 1 := by rw [← mat_comp, Iso.hom_inv_id, mat_id]
  calc (u.tensor (TwistIso.unit F a)).U * mat (ρ_ X).inv
      = mat (ρ_ X').inv * (mat (ρ_ X').hom * (u.tensor (TwistIso.unit F a)).U) * mat (ρ_ X).inv := by
        rw [← Matrix.mul_assoc (mat (ρ_ X').inv), e2, Matrix.one_mul]
    _ = mat (ρ_ X').inv * (u.U * mat (ρ_ X).hom) * mat (ρ_ X).inv := by rw [h]
    _ = mat (ρ_ X').inv * u.U := by rw [Matrix.mul_assoc, Matrix.mul_assoc, e1, Matrix.mul_one]

/-- **A map intertwining twisted unitaries, after the inverse right unitor and beside the unit**, intertwines them. -/
theorem TwistIso.rightUnit_comm {a : K ≃⋆ₐ[ℂ] K} {X Y : BimCat F} (u : TwistIso a X X) (v : TwistIso a Y Y)
    {J : X ⟶ Y} (hJ : v.U * mat J = mat J * u.U) :
    (v.tensor (TwistIso.unit F a)).U * mat ((ρ_ X).inv ≫ (J ⊗ₘ 𝟙 (𝟙_ (BimCat F)))) =
      mat ((ρ_ X).inv ≫ (J ⊗ₘ 𝟙 (𝟙_ (BimCat F)))) * u.U := by
  have h1 : (v.tensor (TwistIso.unit F a)).U * mat (J ⊗ₘ 𝟙 (𝟙_ (BimCat F))) =
      mat (J ⊗ₘ 𝟙 (𝟙_ (BimCat F))) * (u.tensor (TwistIso.unit F a)).U :=
    TwistIso.tensorHom_comm u v (TwistIso.unit F a) (TwistIso.unit F a) hJ
      (by rw [mat_id, Matrix.mul_one, Matrix.one_mul])
  rw [mat_comp, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, u.rightUnitor_inv_comm, ← Matrix.mul_assoc]

end SymPlGH.Evaluation.Odd.Chains.BimCat

namespace SymPlGH.Evaluation.Odd.Chains.ReadWords

open CategoryTheory MonoidalCategory SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Spaces

universe u v

section Range

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {L₀ : Type} {read₀ : L₀ → C} {act₀ : ActualClass (dagger read₀ d)}
  {Lx : Type} {B : Lx → C} {β : Lx → Word L₀} {j : ∀ a, B a ⟶ Words.real read₀ (β a)}

/-- **A supported actual map from the empty word, read on the base word of its target, is actual.** -/
theorem rangeLetterAct_empty_base (hj : ∀ a, j a ≫ d.adjoint (j a) = 𝟙 _)
    (hp : ∀ a, (InducedCategory.homMk (d.adjoint (j a) ≫ j a) : @Quiver.Hom (Words read₀) _ (β a) (β a)) ∈
      act₀.actual)
    {v : Word Lx} {f : @Quiver.Hom (Words B) _ Word.empty v} (hf : f ∈ (rangeLetterAct act₀ B β j hj hp).actual)
    {w : Word L₀} (h : baseWord β v = w) :
    (InducedCategory.homMk (f.hom ≫ liftJ B β j v ≫ eqToHom (congrArg (Words.real read₀) h)) :
      @Quiver.Hom (Words read₀) _ Word.empty w) ∈ act₀.actual := by
  obtain ⟨g, hg, ef⟩ := hf
  subst h
  have e : (InducedCategory.homMk (f.hom ≫ liftJ B β j v ≫ eqToHom (congrArg (Words.real read₀) rfl)) :
      @Quiver.Hom (Words read₀) _ Word.empty (baseWord β v)) =
      g ≫ InducedCategory.homMk (d.adjoint (liftJ B β j v) ≫ liftJ B β j v) := by
    apply InducedCategory.hom_ext
    change f.hom ≫ liftJ B β j v ≫ eqToHom _ = g.hom ≫ d.adjoint (liftJ B β j v) ≫ liftJ B β j v
    rw [ef, eqToHom_refl, Category.comp_id]
    change (𝟙 _ ≫ g.hom ≫ d.adjoint (liftJ B β j v)) ≫ liftJ B β j v = _
    simp only [Category.id_comp, Category.assoc]
  rw [e]
  exact act₀.comp_mem hg (liftJ_proj act₀ hp v)

end Range

variable {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- The realized cup of a chain datum on the words of a reading is the cup of the chain datum. -/
theorem realCup_functor {L : Type} {read : L → BimCat F}
    {act : ActualClass (dagger read (BimCat.bimMonoidalDagger (F := F)))}
    (D : ChainData (dagger read (BimCat.bimMonoidalDagger (F := F))) act) (b : Bool) :
    Pair.TwistLines.realCup D (functor read) b = (Pair.letterCup D b).hom :=
  (Category.id_comp _).trans (Category.comp_id _)

end SymPlGH.Evaluation.Odd.Chains.ReadWords

namespace SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

open CategoryTheory MonoidalCategory Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains
open scoped Kronecker

variable {X : Type} [Fintype X] [DecidableEq X] {m : Matrix X (X × X) ℂ} {η : Matrix X Unit ℂ}
  {laws : SpecialDaggerFrobeniusMatrix m η 1} {std : ∀ a, (ηᴴ * a) () () = (frobeniusLeftAction m a).trace}
  {r : ℕ} {V : Matrix X (Fin r) ℂ} {hV : CornerData (regularAlg m laws) V} {hp : V * Vᴴ ∈ regularAlg m laws}
  (D₁ D₂ : OpenedCarrierData laws std hV hp)

/-- **The comparison of the openings is an isometry on the balanced classes** (Lemma 13.19: the tensorator is unitary
on the balanced range). -/
theorem tensorMapB_adj_mul (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) :
    (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ * tensorMapB D₁ D₂ c₃ hc passMul pass =
      D₁.letter.bim.balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability :=
  D₁.letter.bim.coisometry_balancing D₂.letter.bim (cornerRefFrobenius hV).toSeparability
    (tensorMapB D₁ D₂ c₃ hc passMul pass) (tensorMap_coisometry D₁ D₂)
    (fun a => by
      rw [letter_right, letter_left, MulOpposite.unop_op]
      exact tensorMap_balanced D₁ D₂ (Supported.pre a).2)
    (card_eq_trace_balancing D₁ D₂ c₃ hc passMul pass)

/-- **A balanced class in the coordinates `W` of the two openings is the adjoint of the multiplication map of the
openings on its opened vector**, at a full corner Lemma 13.19: the Kronecker vector of the class is `jMatᴴ` applied to
the class read in the opening of the product. -/
theorem W_kron_Eb_mulVec (h_vv : V * Vᴴ = 1) (c₃ : Matrix ((D₁.Y × D₂.Y) × X) (X × (D₁.Y × D₂.Y)) ℂ)
    (hc : c₃ = successiveCarrierPassage D₁.c D₂.c)
    (passMul : ∀ y' v x y'' y, ∑ t, c₃ (y', v) (t, y) * m t (x, y'') =
      ∑ y₁, ∑ s, ∑ t, c₃ (y₁, s) (y'', y) * c₃ (y', t) (x, y₁) * m v (t, s))
    (pass : PassesCarrier m η c₃ (V * Vᴴ)) (x : (BimCat.tensorObj D₁.letter D₂.letter).bim.ι → ℂ) :
    (D₁.W ⊗ₖ D₂.W) *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x) =
      (jMat D₁ D₂)ᴴ *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ
        (openedInto (tensor D₁ D₂ c₃ hc passMul pass) (tensorIso D₁ D₂ c₃ hc passMul pass).hom *ᵥ x)) := by
  have hWW : (D₁.W ⊗ₖ D₂.W) * (D₁.W ⊗ₖ D₂.W)ᴴ = 1 := by
    rw [kron_W_proj, h_vv, one_kronecker_one, one_kronecker_one, one_kronecker_one]
  have hVa : (Vᴴ ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ))ᴴ =
      V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_conjTranspose, conjTranspose_one]
  have hWT : (D₁.W ⊗ₖ D₂.W) * (tensorMap D₁ D₂)ᴴ =
      (jMat D₁ D₂)ᴴ * (V ⊗ₖ (1 : Matrix (D₁.Y × D₂.Y) (D₁.Y × D₂.Y) ℂ)) := by
    unfold tensorMap
    rw [conjTranspose_mul, conjTranspose_mul, hVa, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have hF : ∀ z : (tensor D₁ D₂ c₃ hc passMul pass).letter.bim.ι → ℂ,
      (D₁.W ⊗ₖ D₂.W) *ᵥ ((tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ *ᵥ z) =
        (jMat D₁ D₂)ᴴ *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ z) := fun z => by
    have h := congrArg (fun M : Matrix ((X × D₁.Y) × (X × D₂.Y)) (Fin r × (D₁.Y × D₂.Y)) ℂ => M *ᵥ z) hWT
    exact (Matrix.mulVec_mulVec _ _ _).trans (h.trans (Matrix.mulVec_mulVec _ _ _).symm)
  have hEE : (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ * tensorMapB D₁ D₂ c₃ hc passMul pass *
      BimCat.Eb D₁.letter D₂.letter = BimCat.Eb D₁.letter D₂.letter := by
    rw [tensorMapB_adj_mul D₁ D₂ c₃ hc passMul pass, BimCat.bal_Eb]
  have hbal : BimCat.Eb D₁.letter D₂.letter *ᵥ x = (tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ *ᵥ
      (tensorMapB D₁ D₂ c₃ hc passMul pass *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hEE]
  have hmat : openedInto (tensor D₁ D₂ c₃ hc passMul pass) (tensorIso D₁ D₂ c₃ hc passMul pass).hom *ᵥ x =
      tensorMapB D₁ D₂ c₃ hc passMul pass *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x) :=
    (Matrix.mulVec_mulVec _ _ _).symm
  calc (D₁.W ⊗ₖ D₂.W) *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x)
      = (D₁.W ⊗ₖ D₂.W) *ᵥ ((tensorMapB D₁ D₂ c₃ hc passMul pass)ᴴ *ᵥ
          (tensorMapB D₁ D₂ c₃ hc passMul pass *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x))) := congrArg _ hbal
    _ = (jMat D₁ D₂)ᴴ *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ
          (tensorMapB D₁ D₂ c₃ hc passMul pass *ᵥ (BimCat.Eb D₁.letter D₂.letter *ᵥ x))) := hF _
    _ = _ := congrArg (fun w => (jMat D₁ D₂)ᴴ *ᵥ ((tensor D₁ D₂ c₃ hc passMul pass).W *ᵥ w)) hmat.symm

/-- **The compression of a bimodule matrix, read in the coordinates `W`, is the bimodule matrix**, at a full
corner. -/
theorem W_mat_cmpHom_mulVec (h_vv : V * Vᴴ = 1) (g : Matrix (X × D₂.Y) (X × D₁.Y) ℂ) (hg : IsBimMat D₁ D₂ g)
    (s : Fin r × D₁.Y → ℂ) :
    D₂.W *ᵥ (BimCat.mat (cmpHom g hg) *ᵥ s) = g *ᵥ (D₁.W *ᵥ s) :=
  calc D₂.W *ᵥ (BimCat.mat (cmpHom g hg) *ᵥ s) = (D₂.W * (D₂.Wᴴ * g * D₁.W)) *ᵥ s := Matrix.mulVec_mulVec _ _ _
    _ = (g * D₁.W) *ᵥ s := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, W_proj, h_vv, one_kronecker_one, Matrix.one_mul]
    _ = g *ᵥ (D₁.W *ᵥ s) := (Matrix.mulVec_mulVec _ _ _).symm

end SymPlGH.Evaluation.Odd.Fine.OpenedCarrierData

namespace SymPlGH.Evaluation.Odd.Fine

open CategoryTheory MonoidalCategory Matrix SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
  SymPlGH.Evaluation.Odd.Chains SymPlGH.Decision.Spaces
open scoped Kronecker

section LetterTwist

variable {σs : Type} [Fintype σs] [DecidableEq σs] {F : CodeFamily σs} {n : ℕ} {sort : Fin (n + 2) → σs}
  {k : ℕ} {R : F.SlotResolution sort k} {r : ℕ} {V : Matrix (Fin k) (Fin r) ℂ}
  {hV : CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (wordCar P w) sort R.ι) (V * Vᴴ)}
  {B : FrameBank (sort := sort) (Y := Y) P}
  {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (frameAct R hV hp P pass B) rl)}
  (Tl : Pair.TwistLines (Dc.ext rl h₀) (ReadWords.functor (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read)))

/-- The twisted unitary of a letter of the lines, on the reading of the letter. -/
def readTwist (b : Bool) (g : Tl.Gl) :
    Matrix (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b)).bim.ι
      (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b)).bim.ι ℂ :=
  (Tl.twist g b).U

/-- **The letters of the lines carry the slot action** (Lemma 13.27): the twisted unitary of each letter is the slot
action on its base word, through the isometry of the letter into its base word. -/
def LetterTwisted (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort)) : Prop :=
  ∀ (b : Bool) (g : Tl.Gl),
    (baseWordTwist R hV hp h_vv (σg g) P pass (ReadWords.baseWord (Sum.elim (fun a => (rl a).base)
      ReadWords.ProjLetter.base) ((Dc.ext rl h₀).letter b))).U *
        BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b)) =
      BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b)) * readTwist Tl b g

/-- The twisted unitary of a letter of the lines, read under the slot action of the corner. -/
def letterTwist (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort))
    (haut : ∀ g, Tl.aut g = cornerSlotAut R hV h_vv (σg g)) (b : Bool) (g : Tl.Gl) :
    BimCat.TwistIso (cornerSlotAut R hV h_vv (σg g))
      (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b))
      (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b)) :=
  BimCat.TwistIso.cast (haut g) (Tl.twist g b)

/-- The unitary of the twist of a letter is the read twist of its slot permutation. -/
theorem letterTwist_U (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort))
    (haut : ∀ g, Tl.aut g = cornerSlotAut R hV h_vv (σg g)) (b : Bool) (g : Tl.Gl) :
    (letterTwist Tl h_vv σg haut b g).U = readTwist Tl b g :=
  BimCat.TwistIso.cast_U _ _

/-- **The map of a letter into the opening of a word of the one base letter is natural for the slot
action** (Lemma 13.27): when the letters carry the slot action, the slot action on the opened
carrier of the word is the twisted unitary
of the letter, through the unit on the right, the isometry into the base letter and the comparison with the opening. -/
theorem letterOpen_twist (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort))
    (haut : ∀ g, Tl.aut g = cornerSlotAut R hV h_vv (σg g)) (hJ : LetterTwisted Tl h_vv σg) (b : Bool) (g : Tl.Gl)
    {x : Word Lt}
    (hx : ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base)
      ((Dc.ext rl h₀).letter b) = x) :
    (carrierTwist R hV hp h_vv (σg g) (wordCar P (.tensor x .empty)) (pass (.tensor x .empty))).U *
        BimCat.mat (((ρ_ (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read)
          ((Dc.ext rl h₀).letter b))).inv ≫ ((ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b) ≫
            eqToHom (congrArg (Words.real (letterRead R hV hp P pass)) hx)) ⊗ₘ 𝟙 (𝟙_ _))) ≫
          (wordIso R hV hp P pass (.tensor x .empty)).hom) =
      BimCat.mat (((ρ_ (Words.real (ReadWords.extRead (frameAct R hV hp P pass B) Sh.read)
          ((Dc.ext rl h₀).letter b))).inv ≫ ((ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b) ≫
            eqToHom (congrArg (Words.real (letterRead R hV hp P pass)) hx)) ⊗ₘ 𝟙 (𝟙_ _))) ≫
          (wordIso R hV hp P pass (.tensor x .empty)).hom) * readTwist Tl b g := by
  subst hx
  have hJt : (baseWordTwist R hV hp h_vv (σg g) P pass (ReadWords.baseWord (Sum.elim (fun a => (rl a).base)
      ReadWords.ProjLetter.base) ((Dc.ext rl h₀).letter b))).U *
        BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b)) =
      BimCat.mat (ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b)) *
        (letterTwist Tl h_vv σg haut b g).U := by
    rw [letterTwist_U]
    exact hJ b g
  have hL := BimCat.TwistIso.rightUnit_comm (letterTwist Tl h_vv σg haut b g)
    (baseWordTwist R hV hp h_vv (σg g) P pass (ReadWords.baseWord (Sum.elim (fun a => (rl a).base)
      ReadWords.ProjLetter.base) ((Dc.ext rl h₀).letter b))) hJt
  rw [letterTwist_U] at hL
  simp only [eqToHom_refl, Category.comp_id]
  exact BimCat.comm_comp hL (wordIso_twist R hV hp h_vv (σg g) P pass _)

end LetterTwist

end SymPlGH.Evaluation.Odd.Fine

namespace SymPlGH.Evaluation.Odd.Record

open CategoryTheory MonoidalCategory Matrix SymPlGH.TwoSorted SymPlGH.Decision.Spaces SymPlGH.Evaluation.Frames
  SymPlGH.Evaluation.Odd SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Structure SymPlGH.CopyPartition
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted.MarkedRectangularOperator SymPlGH.Record.Direct SymPlGH.Decision.Spaces.Word
  SymPlGH.Evaluation.Odd.Typed
open scoped Kronecker

variable {L : ExactFieldPresentation} {D : RecordDatum L} {F : CodeFamily D.sorts} {n : ℕ}
  {sort : Fin (n + 2) → D.sorts} {R : F.SlotResolution sort D.rdim} {r : ℕ} {V : Matrix (Fin D.rdim) (Fin r) ℂ}
  {hV : Fine.CornerData R.refAlg V} {hp : V * Vᴴ ∈ R.refAlg} {Lt : Type} {Y : Lt → Type} [∀ a, Fintype (Y a)]
  [∀ a, DecidableEq (Y a)] {P : ∀ a, F.Carrier (Y a)}
  {pass : ∀ w : Word Lt, Fine.PassesCarrier (F.compMulOf sort R.ι) R.unitCol
    (F.compPass (Fine.wordCar P w) sort R.ι) (V * Vᴴ)}

section FullCorner

/-- **Maps into the openings of two words on a balanced class, in the coordinates `W`, are the adjoint of the
multiplication map of the openings on the class read in the opening of the product word**, at a full corner. -/
theorem W_kron_openedInto_Eb_mulVec (h_vv : V * Vᴴ = 1) {u v : Word Lt} {X₁ X₂ : BimCat (Fine.cornerRefFrobenius hV)}
    (A₁ : X₁ ⟶ Fine.wordOpen R hV hp P pass u) (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass v)
    (x : (X₁ ⊗ X₂).bim.ι → ℂ) :
    (((Fine.wordData R hV hp P pass u).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
      ((Fine.wordData R hV hp P pass v).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x) =
      (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v))ᴴ *ᵥ
        ((Fine.wordData R hV hp P pass (.tensor u v)).W *ᵥ
          (Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (.tensor u v))
            ((A₁ ⊗ₘ A₂) ≫ (Fine.wordTensorIso R hV hp P pass u v).hom) *ᵥ x)) := by
  have h1 : (((Fine.wordData R hV hp P pass u).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
      ((Fine.wordData R hV hp P pass v).W *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x) =
      ((Fine.wordData R hV hp P pass u).W ⊗ₖ (Fine.wordData R hV hp P pass v).W) *ᵥ
        ((BimCat.mat A₁ ⊗ₖ BimCat.mat A₂) *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x)) := by
    rw [Matrix.mul_kronecker_mul, ← Matrix.mulVec_mulVec]
  have h2 : (BimCat.mat A₁ ⊗ₖ BimCat.mat A₂) *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x) =
      BimCat.Eb (Fine.wordOpen R hV hp P pass u) (Fine.wordOpen R hV hp P pass v) *ᵥ
        (BimCat.mat (A₁ ⊗ₘ A₂) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, BimCat.Eb_mul_mat_tensorHom]
  refine h1.trans ((congrArg _ h2).trans ((Fine.OpenedCarrierData.W_kron_Eb_mulVec
    (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) h_vv
    (F.compPass ((Fine.wordCar P u).tensor (Fine.wordCar P v)) sort R.ι) (CodeFamily.compPass_tensor R _ _)
    (R.compPass_mul' _) (pass (.tensor u v)) _).trans ?_))
  exact congrArg (fun w => (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u)
    (Fine.wordData R hV hp P pass v))ᴴ *ᵥ ((Fine.wordData R hV hp P pass (.tensor u v)).W *ᵥ w))
    (BimCat.mat_comp_mulVec _ _ _).symm

/-- **The multiplication map of the openings, followed by its adjoint, fixes the maps into the openings of two words
on a balanced class**, at a full corner. -/
theorem jMat_adj_mulVec_jMat_kron (h_vv : V * Vᴴ = 1) {u v : Word Lt}
    {X₁ X₂ : BimCat (Fine.cornerRefFrobenius hV)} (A₁ : X₁ ⟶ Fine.wordOpen R hV hp P pass u)
    (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass v) (x : (X₁ ⊗ X₂).bim.ι → ℂ) :
    (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v))ᴴ *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
          ((((Fine.wordData R hV hp P pass u).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
            ((Fine.wordData R hV hp P pass v).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ
            (BimCat.Eb X₁ X₂ *ᵥ x))) =
      (((Fine.wordData R hV hp P pass u).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₁) ⊗ₖ
        ((Fine.wordData R hV hp P pass v).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₂)) *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x) := by
  have e3 : (BimCat.Eb X₁ X₂)ᴴ *ᵥ (BimCat.Eb X₁ X₂ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, BimCat.Eb_iso, Matrix.one_mulVec]
  have e2 := W_tensorHom_wordTensorIso_mulVec A₁ A₂ (BimCat.Eb X₁ X₂ *ᵥ x)
  rw [e3] at e2
  rw [← e2]
  exact (W_kron_openedInto_Eb_mulVec h_vv A₁ A₂ x).symm

/-- **A cup followed by maps of its legs into the openings of two words, the comparison of the openings and the
opening of a natural map**, at the unit, in the coordinates `W`: `1 ⊗ g` after the multiplication map of the openings
on the class of the cup. -/
theorem W_mat_cup_comp_mulVec (h_vv : V * Vᴴ = 1) {u v w : Word Lt} {X₂ X₃ : BimCat (Fine.cornerRefFrobenius hV)}
    (c : 𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶ X₂ ⊗ X₃)
    (A₂ : X₂ ⟶ Fine.wordOpen R hV hp P pass u) (A₃ : X₃ ⟶ Fine.wordOpen R hV hp P pass v)
    {g : Matrix (Fine.wordTy Y w) (Fine.wordTy Y (.tensor u v)) ℂ}
    (hg : CodeFamily.Carrier.Hom (Fine.wordCar P (.tensor u v)) (Fine.wordCar P w) g) :
    (Fine.wordData R hV hp P pass w).W *ᵥ (BimCat.mat (c ≫ ((A₂ ⊗ₘ A₃) ≫
        (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg)) *ᵥ
        BimCat.unitVec (Fine.cornerRefFrobenius hV)) =
      ((1 : Matrix (Fin D.rdim) (Fin D.rdim) ℂ) ⊗ₖ g) *ᵥ
        (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass u) (Fine.wordData R hV hp P pass v) *ᵥ
          ((((Fine.wordData R hV hp P pass u).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass u) A₂) ⊗ₖ
            ((Fine.wordData R hV hp P pass v).W *
              Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass v) A₃)) *ᵥ
            (BimCat.Eb X₂ X₃ *ᵥ (BimCat.mat c *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV))))) := by
  have e2 : BimCat.mat c *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV) = (BimCat.Eb X₂ X₃)ᴴ *ᵥ
      (BimCat.Eb X₂ X₃ *ᵥ (BimCat.mat c *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV))) := by
    rw [Matrix.mulVec_mulVec, BimCat.Eb_iso, Matrix.one_mulVec]
  refine (congrArg _ (BimCat.mat_comp_mulVec _ _ _)).trans ?_
  refine (congrArg (fun x => (Fine.wordData R hV hp P pass w).W *ᵥ (BimCat.mat ((A₂ ⊗ₘ A₃) ≫
    (Fine.wordTensorIso R hV hp P pass u v).hom ≫ Fine.wordHom R hV hp P pass hg) *ᵥ x)) e2).trans ?_
  exact (Matrix.mulVec_mulVec _ _ _).trans (W_comp_tensorHom_mulVec h_vv A₂ A₃ hg _)

/-- **The slot action on an opened carrier, in the coordinates `W`, is the slot exchange of the reference**, at a full
corner. -/
theorem W_cornerSlotMat (h_vv : V * Vᴴ = 1) (g : SlotPerm (F.slotCount sort)) (w : Word Lt) :
    (Fine.wordData R hV hp P pass w).W * (Fine.cornerSlotMat R V g ⊗ₖ
        (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ)) =
      (R.α g ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ)) *
        (Fine.wordData R hV hp P pass w).W := by
  change (V ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ)) *
      ((Vᴴ * R.α g * V) ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ)) =
    (R.α g ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ)) *
      (V ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass w).Y (Fine.wordData R hV hp P pass w).Y ℂ))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_vv,
    Matrix.one_mul, Matrix.mul_one]

/-- **The opened unit of the empty word, in the coordinates `W`, is the unit of the reference**, at a full corner. -/
theorem W_wordIso_empty_mulVec_unitVec (h_vv : V * Vᴴ = 1) :
    (Fine.wordData R hV hp P pass .empty).W *ᵥ (BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ
      BimCat.unitVec (Fine.cornerRefFrobenius hV)) = fun p => R.unitCol p.1 () := by
  have h1 : BimCat.mat (Fine.wordIso R hV hp P pass .empty).hom *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV) =
      fun q => (Fine.wordData R hV hp P pass .empty).seedCol (1 : Matrix Unit Unit ℂ) q () :=
    BimCat.seedHom_mulVec_unitVec _ _ (Fine.OpenedCarrierData.seedVec_central
      (Fine.compPass_unitC_passesLiterally R hV hp (pass .empty)))
  refine (congrArg (fun v => (Fine.wordData R hV hp P pass .empty).W *ᵥ v) h1).trans ?_
  funext p
  have h2 := congrFun (congrFun (Fine.OpenedCarrierData.W_seedCol (Fine.wordData R hV hp P pass .empty)
    (1 : Matrix Unit Unit ℂ)) p) ()
  rw [h_vv, Matrix.one_mul, Matrix.mul_apply] at h2
  simp only [Matrix.mulVec, dotProduct]
  rw [h2]
  change R.unitCol p.1 () * (1 : Matrix Unit Unit ℂ) () () = R.unitCol p.1 ()
  rw [Matrix.one_apply_eq, mul_one]

end FullCorner

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A product of identifications of equal objects is the identification of the products. -/
alias eqToHom_tensorHom_eqToHom' := SymPlGH.Evaluation.Odd.Chains.ReadWords.eqToHom_tensorHom'

/-- **A cup followed by maps of its legs, the right unitors, a coherence and an opening**, through the coherence of
the openings of the two legs. -/
theorem cup_post_read {I X₁ X₂ P₁ P₂ O₁ O₂ O W Ow : C} (c : I ⟶ X₁ ⊗ X₂) (Q₁ : X₁ ⟶ P₁) (Q₂ : X₂ ⟶ P₂)
    (ι₁ : P₁ ⊗ 𝟙_ C ⟶ O₁) (ι₂ : P₂ ⊗ 𝟙_ C ⟶ O₂) (BA : (P₁ ⊗ 𝟙_ C) ⊗ (P₂ ⊗ 𝟙_ C) ⟶ W) (ιW : W ⟶ Ow)
    (T : O₁ ⊗ O₂ ⟶ O) (H : O ⟶ Ow) (hout : BA ≫ ιW = (ι₁ ⊗ₘ ι₂) ≫ T ≫ H) :
    (c ≫ (Q₁ ⊗ₘ Q₂) ≫ ((ρ_ P₁).inv ⊗ₘ (ρ_ P₂).inv) ≫ BA) ≫ ιW =
      c ≫ (((Q₁ ≫ (ρ_ P₁).inv) ≫ ι₁) ⊗ₘ ((Q₂ ≫ (ρ_ P₂).inv) ≫ ι₂)) ≫ T ≫ H := by
  simp only [Category.assoc, hout, ← MonoidalCategory.tensorHom_comp_tensorHom]

end Monoidal

section Algebra

variable {I₁ I₃ Z₁ Z₃ : Type} [Fintype I₁] [DecidableEq I₁] [Fintype I₃] [DecidableEq I₃] [Fintype Z₁]
  [Fintype Z₃] [DecidableEq Z₃]

/-- **A matrix on the first leg of a vector, read through a map of the first leg that intertwines it with another
matrix**, is that matrix on the first leg of the read vector. -/
theorem kron_twist_mulVec (L₁ : Matrix I₁ Z₁ ℂ) (L₃ : Matrix I₃ Z₃ ℂ) (U : Matrix Z₁ Z₁ ℂ) (T : Matrix I₁ I₁ ℂ)
    (hT : T * L₁ = L₁ * U) (φ : Z₁ × Z₃ → ℂ) :
    (L₁ ⊗ₖ L₃) *ᵥ ((U ⊗ₖ (1 : Matrix Z₃ Z₃ ℂ)) *ᵥ φ) = (T ⊗ₖ (1 : Matrix I₃ I₃ ℂ)) *ᵥ ((L₁ ⊗ₖ L₃) *ᵥ φ) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, hT]

end Algebra

section Renumber

variable {m₁ n₁ m₂ n₂ κ : Type} [Fintype m₁] [Fintype n₁] [Fintype m₂] [Fintype n₂]

/-- **A vector fixed by a matrix followed by its adjoint stays fixed when the two sides are renumbered.** -/
theorem adj_mul_mul_submatrix_col (J : Matrix m₁ n₁ ℂ) (eR : m₂ ≃ m₁) (eC : n₂ ≃ n₁) (K : n₁ → ℂ)
    (hK : Jᴴ *ᵥ (J *ᵥ K) = K) :
    (J.submatrix eR eC)ᴴ * (J.submatrix eR eC * Matrix.of fun (q : n₂) (_ : κ) => K (eC q)) =
      Matrix.of fun (q : n₂) (_ : κ) => K (eC q) := by
  have hcol : (Matrix.of fun (q : n₂) (_ : κ) => K (eC q)) =
      (Matrix.of fun (x : n₁) (_ : κ) => K x).submatrix eC id := rfl
  rw [hcol, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv J _ eR eC id,
    Matrix.submatrix_mul_equiv Jᴴ _ eC eR id]
  ext q c
  exact congrFun hK (eC q)

/-- **The rows of the identity renumbered by a bijection form an isometry.** -/
theorem submatrix_one_adj_mul {N₁ N₂ : Type} [Fintype N₁] [DecidableEq N₁] [Fintype N₂] (f : N₂ ≃ N₁) :
    ((1 : Matrix N₁ N₁ ℂ).submatrix f id)ᴴ * (1 : Matrix N₁ N₁ ℂ).submatrix f id = 1 := by
  rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one, Matrix.submatrix_mul_equiv, Matrix.one_mul,
    Matrix.submatrix_id_id]

/-- **A matrix beside the identity, on a matrix with renumbered second rows**, is the renumbered product. -/
theorem kronOne_mul_submatrix {X₀ Y₀ Z₀ C₀ : Type} [Fintype X₀] [DecidableEq X₀] [Fintype Y₀] [DecidableEq Y₀]
    [Fintype Z₀] [DecidableEq Z₀] (A : Matrix X₀ X₀ ℂ) (e : Z₀ ≃ Y₀) (M : Matrix (X₀ × Y₀) C₀ ℂ) :
    (A ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) * M.submatrix (Prod.map id e) id =
      ((A ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)) * M).submatrix (Prod.map id e) id := by
  have h : (A ⊗ₖ (1 : Matrix Z₀ Z₀ ℂ)) = (A ⊗ₖ (1 : Matrix Y₀ Y₀ ℂ)).submatrix
      ((Equiv.refl X₀).prodCongr e) ((Equiv.refl X₀).prodCongr e) := by
    ext ⟨x, z⟩ ⟨x', z'⟩
    simp [Matrix.one_apply, e.injective.eq_iff]
  rw [h]
  exact Matrix.submatrix_mul_equiv _ M ((Equiv.refl X₀).prodCongr e) ((Equiv.refl X₀).prodCongr e) id

end Renumber

variable {B : Fine.FrameBank (sort := sort) (Y := Y) P} {qP : ℕ} {Pr : Presentation qP qP} {Rp : ResiduePalette Pr}
  {S : SlotPlacementData D F (Rp := Rp)} (m : PlacementMatch S B)

section Chain

variable {σ : Type} {act'' : ActualClass (BimCat.bimMonoidalDagger (F := Fine.cornerRefFrobenius hV))}
  {Sh : ReadWords.Shores act'' σ}
  {rl : ∀ a, ReadWords.RangeLetterData (Fine.frameAct R hV hp P pass B) (Sh.read a)}
  {h₀ : ActualFiniteRays (Fine.frameAct R hV hp P pass B)}
  {Dc : ChainData (ReadWords.dagger Sh.read BimCat.bimMonoidalDagger)
    (Sh.rangeAct (Fine.frameAct R hV hp P pass B) rl)}
  (recLetter : Bool → Fin D.letters)
  (hletter : ∀ b, ReadWords.baseWord (fun a => (rl a).base) (Dc.letter b) = .letter (m.letter (recLetter b)))

section Cup

/-- **The cup of a letter read on the base word of the word `b !b`**: the realized cup of the chain, the letters read on
their letters of the record, and the coherence of the words of letters. -/
def cupBase (b : Bool) :
    𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶
      Words.real (Fine.letterRead R hV hp P pass) (m.word (recWord recLetter ([b] ++ [!b]))) :=
  Pair.TwistLines.realCup (Dc.ext rl h₀)
      (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)) b ≫
    (Qletter m recLetter hletter b ⊗ₘ Qletter m recLetter hletter (!b)) ≫
      ((ρ_ (Words.real (Fine.letterRead R hV hp P pass) (.letter (m.letter (recLetter b))))).inv ⊗ₘ
        (ρ_ (Words.real (Fine.letterRead R hV hp P pass) (.letter (m.letter (recLetter (!b)))))).inv) ≫
      baseAppend m recLetter [b] [!b]

/-- **The cup of a letter read on the base word is actual** (Section 44: the full-power permutations, product and
balanced projections are actual): the cup of the chain is the restriction of an actual map of the base words to the
ranges of the letters, followed by the coherence of the words. -/
theorem cupBase_actual (b : Bool) :
    (InducedCategory.homMk (cupBase m recLetter hletter (h₀ := h₀) b) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (m.word [])
        (m.word (recWord recLetter ([b] ++ [!b])))) ∈ (Fine.frameAct R hV hp P pass B).actual := by
  have hword : ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base)
      (Word.tensor ((Dc.ext rl h₀).letter b) ((Dc.ext rl h₀).letter (!b))) =
      Word.tensor (.letter (m.letter (recLetter b))) (.letter (m.letter (recLetter (!b)))) := by
    change Word.tensor (ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base)
      ((Dc.ext rl h₀).letter b)) (ReadWords.baseWord (Sum.elim (fun a => (rl a).base) ReadWords.ProjLetter.base)
      ((Dc.ext rl h₀).letter (!b))) = _
    rw [baseWord_extLetter m rl h₀ recLetter hletter b, baseWord_extLetter m rl h₀ recLetter hletter (!b)]
  have h₁ := ReadWords.rangeLetterAct_empty_base (act₀ := Fine.frameAct R hV hp P pass B)
    (ReadWords.jSum_iso (fun a => (rl a).iso) ReadWords.projJ_iso)
    (ReadWords.jSum_proj (fun a => (rl a).proj) ReadWords.projJ_proj)
    (Pair.letterCup_actual (Dc.ext rl h₀) b) hword
  have h2 : Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ Qletter m recLetter hletter (h₀ := h₀) (!b) =
      ReadWords.extJ (fun a => (rl a).j) (Word.tensor ((Dc.ext rl h₀).letter b) ((Dc.ext rl h₀).letter (!b))) ≫
        eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass)) hword) := by
    unfold Qletter
    rw [← MonoidalCategory.tensorHom_comp_tensorHom, eqToHom_tensorHom_eqToHom']
    rfl
  let Z : @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _
      (Word.tensor (.letter (m.letter (recLetter b))) (.letter (m.letter (recLetter (!b)))))
      (m.word (recWord recLetter ([b] ++ [!b]))) :=
    ((ρ_ (show ReadWords.Words (Fine.letterRead R hV hp P pass) from .letter (m.letter (recLetter b)))).inv ⊗ₘ
      (ρ_ (show ReadWords.Words (Fine.letterRead R hV hp P pass) from
        .letter (m.letter (recLetter (!b))))).inv) ≫ (α_ _ _ _).hom ≫ (_ ◁ (λ_ _).hom)
  have hρ : ∀ X : ReadWords.Words (Fine.letterRead R hV hp P pass),
      (ρ_ X).inv ∈ (Fine.frameAct R hV hp P pass B).actual := fun X => by
    rw [← (ReadWords.dagger (Fine.letterRead R hV hp P pass) BimCat.bimMonoidalDagger).adjoint_rightUnitor]
    exact (Fine.frameAct R hV hp P pass B).adjoint_mem ((Fine.frameAct R hV hp P pass B).rightUnitor_mem X)
  have hZ : Z ∈ (Fine.frameAct R hV hp P pass B).actual := by
    refine (Fine.frameAct R hV hp P pass B).comp_mem ?_ ((Fine.frameAct R hV hp P pass B).comp_mem
      ((Fine.frameAct R hV hp P pass B).associator_mem _ _ _)
      ((Fine.frameAct R hV hp P pass B).whiskerLeft_mem _ ((Fine.frameAct R hV hp P pass B).leftUnitor_mem _)))
    rw [MonoidalCategory.tensorHom_def]
    exact (Fine.frameAct R hV hp P pass B).comp_mem ((Fine.frameAct R hV hp P pass B).whiskerRight_mem _ (hρ _))
      ((Fine.frameAct R hV hp P pass B).whiskerLeft_mem _ (hρ _))
  have key : (InducedCategory.homMk (cupBase m recLetter hletter (h₀ := h₀) b) :
      @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ (m.word [])
        (m.word (recWord recLetter ([b] ++ [!b])))) =
      (InducedCategory.homMk ((Pair.letterCup (Dc.ext rl h₀) b).hom ≫
        ReadWords.extJ (fun a => (rl a).j) (Word.tensor ((Dc.ext rl h₀).letter b) ((Dc.ext rl h₀).letter (!b))) ≫
          eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass)) hword)) :
        @Quiver.Hom (ReadWords.Words (Fine.letterRead R hV hp P pass)) _ Word.empty
          (Word.tensor (.letter (m.letter (recLetter b))) (.letter (m.letter (recLetter (!b)))))) ≫ Z := by
    apply InducedCategory.hom_ext
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ Z.hom) ?_
    refine (congrArg (· ≫ (Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ Qletter m recLetter hletter (h₀ := h₀) (!b)))
      (ReadWords.realCup_functor (Dc.ext rl h₀) b)).trans ?_
    exact congrArg (fun t => (Pair.letterCup (Dc.ext rl h₀) b).hom ≫ t) h2
  rw [key]
  exact (Fine.frameAct R hV hp P pass B).comp_mem h₁ hZ

/-- **The realized cup of a letter**, between the readings of the letters. -/
def cupRead (b : Bool) :
    𝟙_ (BimCat (Fine.cornerRefFrobenius hV)) ⟶
      Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b) ⊗
        Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter (!b)) :=
  Pair.TwistLines.realCup (Dc.ext rl h₀)
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)) b

/-- **The map of a letter of the chain into the opening of its word of one letter**: the unit on the right, the
letter read on its letter of the record, and the comparison of the reading with the opening. -/
def legInto (b : Bool) :
    Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b) ⟶
      Fine.wordOpen R hV hp P pass (m.word (recWord recLetter [b])) :=
  ((ρ_ (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b))).inv ≫
    Qw m recLetter hletter (h₀ := h₀) [b]) ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [b]))).hom

/-- **The cup of a letter read on the opening of the word `b !b`**: the realized cup, the maps of the letters into
the openings of their words of one letter, the comparison of the openings and the coherence of the words of letters. -/
theorem cupBase_eq (b : Bool) :
    cupBase m recLetter hletter (h₀ := h₀) b ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).hom =
      cupRead (Dc := Dc) (h₀ := h₀) b ≫
        (legInto m recLetter hletter (h₀ := h₀) b ⊗ₘ legInto m recLetter hletter (h₀ := h₀) (!b)) ≫
        (Fine.wordTensorIso R hV hp P pass (m.word (recWord recLetter [b])) (m.word (recWord recLetter [!b]))).hom ≫
        Fine.wordHom R hV hp P pass (appendMat_hom (P := P) m recLetter [b] [!b]) := by
  have hq : ∀ c : Bool, legInto m recLetter hletter (h₀ := h₀) c =
      (Qletter m recLetter hletter (h₀ := h₀) c ≫ (ρ_ _).inv) ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [c]))).hom := fun c => by
    have e : Qw m recLetter hletter (h₀ := h₀) [c] = Qletter m recLetter hletter (h₀ := h₀) c ⊗ₘ 𝟙 _ := by
      rw [Qw_cons, Qw_nil]
      rfl
    unfold legInto
    rw [e, MonoidalCategory.tensorHom_id]
    exact congrArg (· ≫ (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [c]))).hom)
      (MonoidalCategory.rightUnitor_inv_naturality _).symm
  have hout := (Fine.wordTransport_eq_iff _ _).mp
    (wordTransport_baseAppend (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) m recLetter [b] [!b])
  rw [hq b, hq (!b)]
  exact cup_post_read _ _ _ _ _ _ _ _ _ (hout.trans (Category.assoc _ _ _))

/-- **The value at the unit of the cup of a letter** in the regular coordinates of the record, on the word `b !b`. -/
def cupRec (b : Bool) :
    Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter ([b] ++ [!b]))) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun p _ => ((Fine.wordData R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).W *ᵥ
    (BimCat.mat (cupBase m recLetter hletter (h₀ := h₀) b ≫
      (Fine.wordIso R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).hom) *ᵥ
      BimCat.unitVec (Fine.cornerRefFrobenius hV)))
    (p.1, lettersEquiv m.letter m.coord (recWord recLetter ([b] ++ [!b])) p.2)

variable (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))

include unitC in
/-- **The value at the unit of the cup of a letter is a realized state** (Section 44): the realized map of the actual
cup, applied to the unit of the reference. -/
theorem stateMem_cupRec (h_vv : V * Vᴴ = 1) (b : Bool) :
    S.StateMem sort R (.prod .ref (.word (recWord recLetter ([b] ++ [!b]))))
      (cupRec m recLetter hletter (h₀ := h₀) b) := by
  obtain ⟨T, hb, hT, hf⟩ := m.realized_of_actual R hV hp pass (cupBase_actual m recLetter hletter (h₀ := h₀) b)
  refine (SlotPlacementData.StateMem.of_realized hT (SlotPlacementData.stateMem_unit unitC)).congr ?_
  have hcomp := (Fine.wordTransport_eq_iff _ _).mp hf
  have hv : (Fine.wordData R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).W *ᵥ
      (BimCat.mat (cupBase m recLetter hletter (h₀ := h₀) b ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).hom) *ᵥ
        BimCat.unitVec (Fine.cornerRefFrobenius hV)) =
      m.reindex [] (recWord recLetter ([b] ++ [!b])) T *ᵥ fun q => R.unitCol q.1 () := by
    have e1 : BimCat.mat (cupBase m recLetter hletter (h₀ := h₀) b ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).hom) *ᵥ
          BimCat.unitVec (Fine.cornerRefFrobenius hV) =
        BimCat.mat (Fine.OpenedCarrierData.cmpHom _ hb) *ᵥ
          (BimCat.mat (Fine.wordIso R hV hp P pass (m.word [])).hom *ᵥ
            BimCat.unitVec (Fine.cornerRefFrobenius hV)) := by
      refine (congrArg (fun g => BimCat.mat g *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)) hcomp).trans ?_
      exact BimCat.mat_comp_mulVec _ _ _
    refine (congrArg _ e1).trans ((Fine.OpenedCarrierData.W_mat_cmpHom_mulVec _ _ h_vv _ hb _).trans ?_)
    exact congrArg _ (W_wordIso_empty_mulVec_unitVec h_vv)
  ext ⟨p, y⟩ c
  change _ = ((Fine.wordData R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).W *ᵥ
    (BimCat.mat (cupBase m recLetter hletter (h₀ := h₀) b ≫
      (Fine.wordIso R hV hp P pass (m.word (recWord recLetter ([b] ++ [!b])))).hom) *ᵥ
      BimCat.unitVec (Fine.cornerRefFrobenius hV)))
    (p, lettersEquiv m.letter m.coord (recWord recLetter ([b] ++ [!b])) y)
  rw [hv]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, SlotPlacementData.unitState,
    Matrix.reindex_apply, lettersEquiv]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Eq.trans ?_ (Fintype.sum_eq_single () (fun z hz => absurd rfl hz)).symm
  exact congrArg (· * R.unitCol x ())
    (congrArg (fun z => T (p, z) (x, ())) (Equiv.symm_apply_apply _ y)).symm

end Cup

section Twist

/-- **The map of a letter into the opening of its word of one letter**, in the regular coordinates of the record. -/
def letterInto (b : Bool) :
    Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [b]))
      (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b)).bim.ι ℂ :=
  ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).W *
    Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
      (legInto m recLetter hletter (h₀ := h₀) b)).submatrix
    (Prod.map id (lettersEquiv m.letter m.coord (recWord recLetter [b]))) id

/-- **The cup of a letter on the openings of its two words of one letter**, in the regular coordinates of the
record. -/
def cupPairRec (b : Bool) :
    Matrix ((D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ×
      (D.Reg × WordIdx D.letterDim (recWord recLetter [!b]))) (WordIdx D.letterDim []) ℂ :=
  Matrix.of fun q _ => ((letterInto m recLetter hletter (h₀ := h₀) b ⊗ₖ
      letterInto m recLetter hletter (h₀ := h₀) (!b)) *ᵥ
    (BimCat.Eb (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b))
        (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter (!b))) *ᵥ
      (BimCat.mat (cupRead (Dc := Dc) (h₀ := h₀) b) *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)))) q

/-- **The value at the unit of the cup on the word `b !b` is the multiplication map of the record on the cup on the
two words of one letter**, through the split of the coordinates of the joined word. -/
theorem cupRec_eq (h_vv : V * Vᴴ = 1) (b : Bool) :
    cupRec m recLetter hletter (h₀ := h₀) b =
      (1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
          WordIdx D.letterDim (recWord recLetter [!b])))
        (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
          WordIdx D.letterDim (recWord recLetter [!b]))) ℂ).submatrix
          ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter [b] [!b])) id *
        (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
          ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
            (lettersEquiv m.letter m.coord (recWord recLetter [b])))
          (WordIdx D.letterDim (recWord recLetter [!b])) * cupPairRec m recLetter hletter (h₀ := h₀) b) := by
  have h2 := W_mat_cup_comp_mulVec h_vv (cupRead (Dc := Dc) (h₀ := h₀) b)
      (legInto m recLetter hletter (h₀ := h₀) b) (legInto m recLetter hletter (h₀ := h₀) (!b))
      (appendMat_hom (P := P) m recLetter [b] [!b])
  rw [← cupBase_eq m recLetter hletter (h₀ := h₀) b] at h2
  refine Matrix.ext fun i c => ?_
  refine ((congrFun h2 (i.1, lettersEquiv m.letter m.coord (recWord recLetter ([b] ++ [!b])) i.2)).trans
    (appendJoin_apply_flat m recLetter [b] [!b] _ i.1 i.2)).trans ?_
  refine Eq.trans ?_ ((submatrixOne_mul_apply _ _ i c).trans Matrix.mul_apply).symm
  exact Finset.sum_congr rfl fun q _ => rfl

/-- **The cup on the two words of one letter is fixed by the multiplication map of the record followed by its
adjoint** (Lemma 13.19: the comparison of the openings is unitary on the balanced range), at a full corner. -/
theorem cupPairRec_proj (h_vv : V * Vᴴ = 1) (b : Bool) :
    (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
        ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
          (lettersEquiv m.letter m.coord (recWord recLetter [b])))
        (WordIdx D.letterDim (recWord recLetter [!b])))ᴴ *
      (jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
        ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
          (lettersEquiv m.letter m.coord (recWord recLetter [b])))
        (WordIdx D.letterDim (recWord recLetter [!b])) * cupPairRec m recLetter hletter (h₀ := h₀) b) =
      cupPairRec m recLetter hletter (h₀ := h₀) b := by
  have hJT : jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
      ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
        (lettersEquiv m.letter m.coord (recWord recLetter [b])))
      (WordIdx D.letterDim (recWord recLetter [!b])) =
      (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
        (Fine.wordData R hV hp P pass (m.word (recWord recLetter [!b])))).submatrix
        ((Equiv.refl D.Reg).prodCongr ((lettersEquiv m.letter m.coord (recWord recLetter [b])).prodCongr
          (lettersEquiv m.letter m.coord (recWord recLetter [!b]))))
        (((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord (recWord recLetter [b]))).prodCongr
          ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord (recWord recLetter [!b])))) :=
    Matrix.ext fun p q => jt_reindex_apply _ _ _ _ p q
  have hK := jMat_adj_mulVec_jMat_kron h_vv (legInto m recLetter hletter (h₀ := h₀) b)
    (legInto m recLetter hletter (h₀ := h₀) (!b))
    (BimCat.mat (cupRead (Dc := Dc) (h₀ := h₀) b) *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV))
  have key := adj_mul_mul_submatrix_col (κ := WordIdx D.letterDim [])
    (Fine.OpenedCarrierData.jMat (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
      (Fine.wordData R hV hp P pass (m.word (recWord recLetter [!b]))))
    ((Equiv.refl D.Reg).prodCongr ((lettersEquiv m.letter m.coord (recWord recLetter [b])).prodCongr
      (lettersEquiv m.letter m.coord (recWord recLetter [!b]))))
    (((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord (recWord recLetter [b]))).prodCongr
      ((Equiv.refl D.Reg).prodCongr (lettersEquiv m.letter m.coord (recWord recLetter [!b])))) _ hK
  rw [hJT]
  exact key

variable (Tl : Pair.TwistLines (Dc.ext rl h₀)
  (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))

/-- **The twisted unitary of a letter is realized** (Lemma 13.27 rule 2): a realized map of the
opened word of the letter
that the map of the letter into the opening intertwines with the twisted unitary. -/
def TwistRealized (b : Bool) (g : Tl.Gl) : Prop :=
  ∃ T : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [b]))
      (D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ℂ,
    S.Realized sort R (.prod .ref (.word (recWord recLetter [b]))) (.prod .ref (.word (recWord recLetter [b]))) T ∧
      T * letterInto m recLetter hletter (h₀ := h₀) b =
        letterInto m recLetter hletter (h₀ := h₀) b * Fine.readTwist Tl b g

/-- **The map of a letter into the opening of its word of one letter is natural for the slot
action** (Lemma 13.27): when
the letters carry the slot action, the slot action on the opened carrier of the word of one letter is the twisted
unitary of the letter, through the map. -/
theorem legInto_twist (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort))
    (haut : ∀ g, Tl.aut g = Fine.cornerSlotAut R hV h_vv (σg g)) (hJ : Fine.LetterTwisted Tl h_vv σg)
    (b : Bool) (g : Tl.Gl) :
    (Fine.cornerSlotMat R V (σg g) ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).Y
        (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).Y ℂ)) *
        Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
          (legInto m recLetter hletter (h₀ := h₀) b) =
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
          (legInto m recLetter hletter (h₀ := h₀) b) * Fine.readTwist Tl b g := by
  have e : Qw m recLetter hletter (h₀ := h₀) [b] = Qletter m recLetter hletter (h₀ := h₀) b ⊗ₘ 𝟙 _ := by
    rw [Qw_cons, Qw_nil]
    rfl
  have hleg : legInto m recLetter hletter (h₀ := h₀) b =
      ((ρ_ (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b))).inv ≫
        ((ReadWords.extJ (fun a => (rl a).j) ((Dc.ext rl h₀).letter b) ≫
          eqToHom (congrArg (Words.real (Fine.letterRead R hV hp P pass))
            (baseWord_extLetter m rl h₀ recLetter hletter b))) ⊗ₘ 𝟙 (𝟙_ _))) ≫
        (Fine.wordIso R hV hp P pass (m.word (recWord recLetter [b]))).hom := by
    unfold legInto
    rw [e]
    rfl
  rw [hleg]
  exact Fine.letterOpen_twist Tl h_vv σg haut hJ b g (baseWord_extLetter m rl h₀ recLetter hletter b)

/-- **The twisted cup of a letter is a realized twist on the first leg of the cup**, when the map of the letter into
the opening intertwines the twisted unitary with a matrix of the opened word. -/
theorem twistedCupRec_eq_kron (b : Bool) (g : Tl.Gl)
    {T : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [b]))
      (D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ℂ}
    (hT : T * letterInto m recLetter hletter (h₀ := h₀) b =
      letterInto m recLetter hletter (h₀ := h₀) b * Fine.readTwist Tl b g) :
    twistedCupRec m Tl recLetter hletter b g =
      (T ⊗ₖ (1 : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [!b]))
        (D.Reg × WordIdx D.letterDim (recWord recLetter [!b])) ℂ)) *
        cupPairRec m recLetter hletter (h₀ := h₀) b := by
  ext q c
  exact congrFun (kron_twist_mulVec (letterInto m recLetter hletter (h₀ := h₀) b)
    (letterInto m recLetter hletter (h₀ := h₀) (!b)) (Fine.readTwist Tl b g) T hT
    (BimCat.Eb (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter b))
        (Words.real (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read) ((Dc.ext rl h₀).letter (!b))) *ᵥ
      (BimCat.mat (cupRead (Dc := Dc) (h₀ := h₀) b) *ᵥ BimCat.unitVec (Fine.cornerRefFrobenius hV)))) q

/-- **The twisted cup of a letter, in the coordinates of the record** (Section 43, Lemmas 13.19 and 13.27): the realized
twist on the first leg after the adjoint of the multiplication map of the record and the adjoint of the split of the
coordinates, on the value at the unit of the cup on the word `b !b`. -/
theorem twistedCupRec_eq (h_vv : V * Vᴴ = 1) (b : Bool) (g : Tl.Gl)
    {T : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [b]))
      (D.Reg × WordIdx D.letterDim (recWord recLetter [b])) ℂ}
    (hT : T * letterInto m recLetter hletter (h₀ := h₀) b =
      letterInto m recLetter hletter (h₀ := h₀) b * Fine.readTwist Tl b g) :
    twistedCupRec m Tl recLetter hletter b g =
      (T ⊗ₖ (1 : Matrix (D.Reg × WordIdx D.letterDim (recWord recLetter [!b]))
        (D.Reg × WordIdx D.letterDim (recWord recLetter [!b])) ℂ)) *
        ((jt (Fine.refRegAlgebra R.specialDaggerFrobenius)
            ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).recPass.reindex
              (lettersEquiv m.letter m.coord (recWord recLetter [b])))
            (WordIdx D.letterDim (recWord recLetter [!b])))ᴴ *
          (((1 : Matrix (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
              WordIdx D.letterDim (recWord recLetter [!b])))
            (D.Reg × (WordIdx D.letterDim (recWord recLetter [b]) ×
              WordIdx D.letterDim (recWord recLetter [!b]))) ℂ).submatrix
              ((Equiv.refl D.Reg).prodCongr (chainAppendEquiv recLetter [b] [!b])) id)ᴴ *
            cupRec m recLetter hletter (h₀ := h₀) b)) := by
  rw [twistedCupRec_eq_kron m recLetter hletter Tl b g hT, cupRec_eq m recLetter hletter (h₀ := h₀) h_vv b,
    ← Matrix.mul_assoc _ ((1 : Matrix _ _ ℂ).submatrix _ id), submatrix_one_adj_mul, Matrix.one_mul,
    cupPairRec_proj m recLetter hletter (h₀ := h₀) h_vv b]

end Twist

section TwistSupply

variable (Tl : Pair.TwistLines (Dc.ext rl h₀)
  (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)))
  {mm : ℕ} {ll : Fin mm → Tl.Gl} {lw : Fin mm → List Bool}
  {lst : ∀ i, BimCat.lineObj (Fine.cornerRefFrobenius hV) (Tl.aut (ll i)) ⟶
    (ReadWords.functor (ReadWords.extRead (Fine.frameAct R hV hp P pass B) Sh.read)).obj
      ((Dc.ext rl h₀).wordObj (lw i))}
  (mul : ∀ s, copyProduct (F.X s) ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord s))) (shores (S.codeWord s))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord s))) (currents (S.codeWord s))
    (orderedProductChart (S.codeChart s) (S.codeChart s)) (S.codeChart s))
  (cross : ∀ s t, F.cross s t ∈ Rp.currentCodeMapBank
    (Fin.append (shores (S.codeWord s)) (shores (S.codeWord t)))
    (Fin.append (shores (S.codeWord t)) (shores (S.codeWord s)))
    (Fin.append (currents (S.codeWord s)) (currents (S.codeWord t)))
    (Fin.append (currents (S.codeWord t)) (currents (S.codeWord s)))
    (orderedProductChart (S.codeChart s) (S.codeChart t)) (orderedProductChart (S.codeChart t) (S.codeChart s)))
  (unitC : ∀ s, unitColumn (F.X s) ∈ Rp.currentCodeMapBank (shores (.empty : Word (Letter Rp)))
    (shores (S.codeWord s)) (currents (.empty : Word (Letter Rp))) (currents (S.codeWord s)) (emptyChart qP)
    (S.codeChart s))
  (passMem : ∀ u : List (Fin D.letters), S.ShapeMem sort (.prod .ref (.word u)) (.prod (.word u) .ref)
    ((F.framePassage (Fine.wordCar P (m.word u)) sort).submatrix (Prod.map (lettersEquiv m.letter m.coord u) id)
      (Prod.map id (lettersEquiv m.letter m.coord u))))

include cross in
/-- **The twisted unitary of a letter is realized when the letters carry the slot action** (Lemma 13.27 rule 2): the
exchange of the slots of the frame beside the opened word of the letter, realized by the slot exchange. -/
theorem twistRealized_of_letterTwisted (h_vv : V * Vᴴ = 1) (σg : Tl.Gl → SlotPerm (F.slotCount sort))
    (haut : ∀ g, Tl.aut g = Fine.cornerSlotAut R hV h_vv (σg g)) (hJ : Fine.LetterTwisted Tl h_vv σg)
    (b : Bool) (g : Tl.Gl) : TwistRealized m recLetter hletter Tl b g := by
  refine ⟨R.α (σg g) ⊗ₖ (1 : Matrix (WordIdx D.letterDim (recWord recLetter [b]))
      (WordIdx D.letterDim (recWord recLetter [b])) ℂ),
    (S.realized_exchange sort R cross (σg g)).kron sort S R
      (SlotPlacementData.Realized.one sort S R (.word (recWord recLetter [b]))), ?_⟩
  have hW := W_cornerSlotMat (R := R) (hV := hV) (hp := hp) (P := P) (pass := pass) h_vv (σg g)
    (m.word (recWord recLetter [b]))
  have hL := legInto_twist m recLetter hletter Tl h_vv σg haut hJ b g
  have hM : (R.α (σg g) ⊗ₖ (1 : Matrix (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).Y
      (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).Y ℂ)) *
        ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
            (legInto m recLetter hletter (h₀ := h₀) b)) =
      ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).W *
          Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
            (legInto m recLetter hletter (h₀ := h₀) b)) * Fine.readTwist Tl b g := by
    rw [← Matrix.mul_assoc, ← hW, Matrix.mul_assoc, hL, Matrix.mul_assoc]
  refine (kronOne_mul_submatrix (R.α (σg g)) (lettersEquiv m.letter m.coord (recWord recLetter [b]))
    ((Fine.wordData R hV hp P pass (m.word (recWord recLetter [b]))).W *
      Fine.OpenedCarrierData.openedInto (Fine.wordData R hV hp P pass (m.word (recWord recLetter [b])))
        (legInto m recLetter hletter (h₀ := h₀) b))).trans ?_
  refine (congrArg (fun N => N.submatrix (Prod.map id (lettersEquiv m.letter m.coord (recWord recLetter [b]))) id)
    hM).trans ?_
  ext q x
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, id]
  rfl

include mul cross unitC passMem in
/-- **The twisted cup of a letter is a realized state when its twisted unitary is realized** (Section 43, Lemma 13.27
and Section 44): the realized twist, after the adjoints of the realized multiplication map of the record and of the
split of the coordinates, on the realized state of the actual cup. -/
theorem stateMem_twistedCupRec (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed) (b : Bool) (g : Tl.Gl)
    (htw : TwistRealized m recLetter hletter Tl b g) :
    S.StateMem sort R (.prod (.prod .ref (.word (recWord recLetter [b]))) (.prod .ref (.word (recWord recLetter [!b]))))
      (twistedCupRec m Tl recLetter hletter b g) := by
  obtain ⟨T, hTr, hT⟩ := htw
  exact (SlotPlacementData.StateMem.of_realized
    (hTr.kron sort S R (SlotPlacementData.Realized.one sort S R (.prod .ref (.word (recWord recLetter [!b])))))
    (SlotPlacementData.StateMem.of_realized
      ((realized_recJt m mul cross passMem adj (recWord recLetter [b]) (recWord recLetter [!b])).adjoint sort S R adj)
      (SlotPlacementData.StateMem.of_realized ((realized_chainAppend recLetter adj [b] [!b]).adjoint sort S R adj)
        (stateMem_cupRec m recLetter hletter (h₀ := h₀) unitC h_vv b)))).congr
    (twistedCupRec_eq m recLetter hletter Tl h_vv b g hT).symm

include mul cross unitC passMem in
/-- **The column projections are actual up to scale** (Section 44, bullets 1–2): the hypothesis `RealProj` of the
table, from the realization of the leaves and of the twisted unitaries of the letters. -/
theorem realProj_of_twists (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i)))
    (htw : ∀ (b : Bool) (g : Tl.Gl), TwistRealized m recLetter hletter Tl b g) :
    Tl.RealProj (m := mm) (ll := ll) (lw := lw) (lst := lst) :=
  realProj_of_leaves m Tl recLetter hletter mul cross unitC passMem h_vv adj hleaf
    fun b g => stateMem_twistedCupRec m recLetter hletter Tl mul cross unitC passMem h_vv adj b g (htw b g)

include mul cross unitC passMem in
/-- **The column projections are actual up to scale when the letters carry the slot action** (Section 44, bullets 1–2;
Lemma 13.27): the hypothesis `RealProj` of the table from the realization of the leaves alone. -/
theorem realProj_of_letterTwisted (h_vv : V * Vᴴ = 1) (adj : Rp.AdjointClosed)
    (σg : Tl.Gl → SlotPerm (F.slotCount sort)) (haut : ∀ g, Tl.aut g = Fine.cornerSlotAut R hV h_vv (σg g))
    (hJ : Fine.LetterTwisted Tl h_vv σg)
    (hleaf : ∀ i, S.Realized sort R (.prod .ref (.word [])) (.prod .ref (.word (recWord recLetter (lw i))))
      (recM m Tl recLetter hletter (Pair.LineExpr.leaf (T := Tl.lineData mm ll lw lst) i))) :
    Tl.RealProj (m := mm) (ll := ll) (lw := lw) (lst := lst) :=
  realProj_of_twists m recLetter hletter Tl mul cross unitC passMem h_vv adj hleaf
    (twistRealized_of_letterTwisted m recLetter hletter Tl cross h_vv σg haut hJ)

end TwistSupply

end Chain

end SymPlGH.Evaluation.Odd.Record
