module

public import SymPlGH.Decision.Compile.Bal.OddCol.NatExtAgree

@[expose] public section

attribute [local simp] Function.swap

/-!
# The carriers as realized ranges of the natural category

See Section 44. The range of a realized projection equal to the identity is unitarily the
realized object, through the inclusion of the range (`rIsoOfId`). The carriers `W`, `Wᵛ` of the odd column inputs
are ranges of the natural category (`natCarrier`: the identity ranges of the letters `W.U`), and their realizations
are unitarily the realized letters of the chain datum (`natCarrierIso`, `natCarrierIso_unitary`): the two inclusions
of the ranges of identities, the identification of the letters `W.U u = E (D.letter (!u))`, and the unitaries `ψ`
of the realization of the ambient on the images of the words.

The words of the carriers are ranges with identity projections (`carrierRng_word`), realized as their underlying
objects of the ambient, which are the images of the words of the chain datum (`carE`, natural for the detectors). On
them the composite tensorator of the realized names, carried to the letters, is the identification `tau` of the
carrier words through `ψ` and its compatibility with the tensorators and the unit comparisons (`car_coh`). Hence a
realized map between carrier words in the balanced word category with outer letters is the realization of a map
natural for the detectors between the images of the words (`natB_carrier`).
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents
open SymPlGH.CompactOpening SymPlGH.ComplexDagger
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair
open SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Loops.Cut SymPlGH.Decision.Compile.Bal.Graded
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Decision.Branch SymPlGH.Decision.Run

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

/-! ### Ranges of identity projections -/

section RangeId

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}

/-- **The range of a realized projection equal to the identity is the realized object**: the inclusion of the
range, with its adjoint as inverse. -/
def rIsoOfId (G : BimFunctor d F) (P : TargetRanges d) (h : G.rq P = 𝟙 _) : G.robj P ≅ G.obj P.obj.X where
  hom := G.rι P
  inv := adj (G.rι P)
  hom_inv_id := G.rι_iso P
  inv_hom_id := (G.rι_range P).trans h

end RangeId

/-! ### The carriers -/

section Carriers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}

/-- **The carrier `b` as a range of the natural category**: the identity range of the letter `W.U (!b)`. -/
def natCarrier (I : OddColumnInputs x c w Od G₀) (b : Bool) : natRanges Od :=
  natUnit Od (incl (naturalDagger Od.Xs) (I.W.U (!b)))

/-- The letter `W.U (!b)` of the natural category is the image of the letter `b` of the chain datum. -/
theorem letter_eq_not (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    (I.W.U (!b)).obj = I.E.obj (I.D.letter b) := by
  rw [I.letter_eq (!b), Bool.not_not]

/-- The realized projection of an identity range of the natural category is the identity. -/
theorem rq_incl_natural (X : NaturalCat Od.Xs) :
    (G₀.toNatural Od.Xs).rq (incl (naturalDagger Od.Xs) X) = 𝟙 _ :=
  BimFunctor.map_id _ _

/-- The realized projection of the identity range of a range of the natural category is the identity. -/
theorem rq_natUnit (Y : TargetRanges (naturalDagger Od.Xs)) :
    ((G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))).rq
      (natUnit Od Y) = 𝟙 _ :=
  BimFunctor.map_id _ _

/-- The realized projection of a carrier is the identity. -/
theorem rq_natCarrier (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    ((G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))).rq
      (natCarrier I b) = 𝟙 _ :=
  rq_natUnit _

/-- **The realized carrier is the realized letter of the natural category**: the inclusions of the two ranges of
identities. -/
def natCarrierRng (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    (natReal Od G₀).obj (natCarrier I b) ≅ G₀.obj (I.W.U (!b)).obj :=
  rIsoOfId ((G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs)))))
      (natCarrier I b) (rq_natCarrier I b) ≪≫
    rIsoOfId (G₀.toNatural Od.Xs) (incl (naturalDagger Od.Xs) (I.W.U (!b))) (rq_incl_natural _)

/-- The isomorphism of the natural carrier range is unitary. -/
theorem natCarrierRng_unitary (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    adj (natCarrierRng I b).hom = (natCarrierRng I b).inv :=
  adj_comp_bim' _ _

/-- **The realized carrier is the realized letter of the chain datum**: the inclusions of the two ranges of
identities, the identification of the letters, and the unitary `ψ` of the realization on the images of the words. -/
def natCarrierIso (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    (natReal Od G₀).obj (natCarrier I b) ≅ I.Gw.obj (I.D.letter b) :=
  natCarrierRng I b ≪≫ eqToIso (congrArg G₀.obj (letter_eq_not I b)) ≪≫ I.ψ (I.D.letter b)

/-- **The identification of the realized carrier is unitary.** -/
theorem natCarrierIso_unitary (I : OddColumnInputs x c w Od G₀) (b : Bool) :
    adj (natCarrierIso I b).hom = (natCarrierIso I b).inv := by
  unfold natCarrierIso
  simp only [Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv, adj_comp_bim', adj_eqToHom_bim,
    I.ψ_unitary, natCarrierRng_unitary, Category.assoc]

end Carriers

/-! ### Ranges of identities and their realizations -/

section RangeAlgebra

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Reassociating a composite of five maps into two pairs on either side of the middle one. -/
theorem comp_assoc_pairs {P Q R S T U : C} (a : P ⟶ Q) (b : Q ⟶ R) (c : R ⟶ S) (d : S ⟶ T) (e : T ⟶ U) :
    a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b) ≫ c ≫ d ≫ e := by
  simp only [Category.assoc]

/-- The inverse inclusions of two ranges of identities composed with an inverse tensorator of the ranges. -/
theorem rng_mu_step {A N₁ N₂ M₁ M₂ L₁ L₂ U V : C} {j' : U ⟶ V} {i' : V ⟶ A} {i : A ⟶ V} {j : V ⟶ U}
    {m₀ : U ⟶ N₁ ⊗ N₂} {jProgram : N₁ ⟶ M₁} {jQ : N₂ ⟶ M₂} {iP : M₁ ⟶ L₁} {iQ : M₂ ⟶ L₂} (hi : i' ≫ i = 𝟙 V)
    (hj : j' ≫ j = 𝟙 U) :
    (j' ≫ i') ≫ i ≫ (j ≫ m₀ ≫ (jProgram ⊗ₘ jQ)) ≫ (iP ⊗ₘ iQ) = m₀ ≫ ((jProgram ≫ iP) ⊗ₘ (jQ ≫ iQ)) := by
  rw [← tensorHom_comp_tensorHom]
  simp only [Category.assoc]
  rw [reassoc_of% hi, reassoc_of% hj]

/-- The inverse inclusions of two ranges of identities composed with an inverse unit comparison. -/
theorem rng_eps_step {A V U E : C} {j' : U ⟶ V} {i' : V ⟶ A} {i : A ⟶ V} {j : V ⟶ U} {ε₀ : U ⟶ E}
    (hi : i' ≫ i = 𝟙 V) (hj : j' ≫ j = 𝟙 U) : (j' ≫ i') ≫ i ≫ j ≫ ε₀ = ε₀ := by
  simp only [Category.assoc]
  rw [reassoc_of% hi, reassoc_of% hj]

end RangeAlgebra

section CarrierRanges

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} (G₀ : BimFunctor d F)

/-- The realization of the symmetric ranges of the natural category whose ranges realize `natReal`. -/
abbrev natPre : BimFunctor (symDagger (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs)))) F :=
  (G₀.toNatural Od.Xs).ranges.restrictFull (SymRange (naturalDagger Od.Xs) (𝟙 (𝟙_ (NaturalCat Od.Xs))))

/-- The underlying object of the ambient of a range of the natural category. -/
abbrev natUnd (P : natRanges Od) : C := P.obj.X.obj.obj.X.obj

/-- **A range of the natural category with identity projections**: its two projections realize to identities. -/
def CarrierRng (P : natRanges Od) : Prop :=
  (natPre G₀).rq P = 𝟙 _ ∧ (G₀.toNatural Od.Xs).rq P.obj.X.obj = 𝟙 _

/-- **The realization of a range with identity projections is the realized underlying object**: the inclusions of
the two ranges. -/
def natRngIso {P : natRanges Od} (h : CarrierRng G₀ P) : (natReal Od G₀).obj P ≅ G₀.obj (natUnd P) :=
  rIsoOfId (natPre G₀) P h.1 ≪≫ rIsoOfId (G₀.toNatural Od.Xs) P.obj.X.obj h.2

/-- The tensor unit is a carrier range. -/
theorem carrierRng_unit : CarrierRng G₀ (𝟙_ (natRanges Od)) :=
  ⟨BimFunctor.rq_unit _, BimFunctor.rq_unit _⟩

/-- Carrier ranges are closed under tensor products. -/
theorem carrierRng_tensor {P Q : natRanges Od} (hP : CarrierRng G₀ P) (hQ : CarrierRng G₀ Q) :
    CarrierRng G₀ (P ⊗ Q) := by
  refine ⟨?_, ?_⟩
  · rw [BimFunctor.rq_tensor, hP.1, hQ.1, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    rfl
  · change (G₀.toNatural Od.Xs).rq (P.obj.X.obj ⊗ Q.obj.X.obj) = 𝟙 _
    rw [BimFunctor.rq_tensor, hP.2, hQ.2, id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]
    rfl

/-- **The realization of a map between ranges with identity projections** is the realization of its underlying map
of the ambient, between the realized underlying objects. -/
theorem natReal_map_rng {P P' : natRanges Od} (hP : CarrierRng G₀ P) (hP' : CarrierRng G₀ P') (f : P ⟶ P') :
    (natReal Od G₀).map f = (natRngIso G₀ hP).hom ≫ G₀.map f.hom.f.hom.hom.f.hom ≫ (natRngIso G₀ hP').inv := by
  change (natPre G₀).rι P ≫ ((G₀.toNatural Od.Xs).rι P.obj.X.obj ≫ G₀.map f.hom.f.hom.hom.f.hom ≫
    adj ((G₀.toNatural Od.Xs).rι P'.obj.X.obj)) ≫ adj ((natPre G₀).rι P') = _
  exact comp_assoc_pairs _ _ _ _ _

/-- **The inverse tensorator of the realized ranges with identity projections** is the inverse tensorator of the
realized underlying objects. -/
theorem natRngIso_μ {P Q : natRanges Od} (hP : CarrierRng G₀ P) (hQ : CarrierRng G₀ Q) :
    (natRngIso G₀ (carrierRng_tensor G₀ hP hQ)).inv ≫ ((natReal Od G₀).μ P Q).inv =
      (G₀.μ (natUnd P) (natUnd Q)).inv ≫ ((natRngIso G₀ hP).inv ⊗ₘ (natRngIso G₀ hQ).inv) :=
  rng_mu_step (((natPre G₀).rι_range _).trans (carrierRng_tensor G₀ hP hQ).1)
    (((G₀.toNatural Od.Xs).rι_range _).trans (carrierRng_tensor G₀ hP hQ).2)

/-- **The inverse unit comparison of the realized ranges** is the inverse unit comparison of the realization. -/
theorem natRngIso_ε :
    (natRngIso G₀ (carrierRng_unit (Od := Od) G₀)).inv ≫ (natReal Od G₀).ε.inv = G₀.ε.inv :=
  rng_eps_step (((natPre G₀).rι_range _).trans (carrierRng_unit G₀).1)
    (((G₀.toNatural Od.Xs).rι_range _).trans (carrierRng_unit G₀).2)

/-- **Along equal ranges the identifications of the realized ranges agree**, up to identifications of equal
objects. -/
theorem natRngIso_transport {P Q : natRanges Od} (hPQ : P = Q) (hP : CarrierRng G₀ P) (hQ : CarrierRng G₀ Q)
    (h : (natReal Od G₀).obj P = (natReal Od G₀).obj Q) :
    (natRngIso G₀ hP).inv ≫ eqToHom h ≫ (natRngIso G₀ hQ).hom =
      eqToHom (congrArg (fun P => G₀.obj (natUnd P)) hPQ) := by
  subst hPQ
  simp only [eqToHom_refl, Category.id_comp, Iso.inv_hom_id]

end CarrierRanges

/-! ### Naturality of identifications -/

section Naturality

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {X : DetectorPassage d}

/-- The inverse of an isomorphism natural for a detector is natural for it. -/
theorem natural_iso_inv {T T' : C} (f : T ≅ T') (hf : X.Natural f.hom) : X.Natural f.inv := by
  unfold DetectorPassage.Natural at hf ⊢
  calc X.obj ◁ f.inv ≫ X.pass T = X.obj ◁ f.inv ≫ X.pass T ≫ f.hom ▷ X.obj ≫ f.inv ▷ X.obj := by
        rw [← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
    _ = X.obj ◁ f.inv ≫ X.obj ◁ f.hom ≫ X.pass T' ≫ f.inv ▷ X.obj := by
        rw [← Category.assoc (X.pass T), ← hf, Category.assoc]
    _ = X.pass T' ≫ f.inv ▷ X.obj := by
        rw [← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- An identification of equal objects is natural for every detector. -/
theorem detNatural_eqToHom {T T' : C} (h : T = T') : X.Natural (eqToHom h) := by
  subst h
  rw [eqToHom_refl]
  exact DetectorPassage.natural_id _

end Naturality

/-! ### Identifications read on words -/

section WordIso

universe u' v'

variable {K' : Type u'} [Category.{v'} K'] [MonoidalCategory K'] [Preadditive K'] [Linear ℂ K']
  [MonoidalPreadditive K'] [MonoidalLinear ℂ K'] {dK : MonoidalDagger K'}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (Gk : BimFunctor dK F) {L : Type}
  (V : L → K')

/-- **An identification of a realized word, read on the word.** -/
def isoWord (W : Word L) {B : BimCat F} (i : Gk.obj (real V W) ≅ B) : (Gk.toWord V).obj W ≅ B := i

/-- The inverse tensorator of the realized words through identifications read on the words. -/
theorem isoWord_μ (X Y : Word L) {BX BY BXY : BimCat F} (iX : Gk.obj (real V X) ≅ BX)
    (iY : Gk.obj (real V Y) ≅ BY) (iXY : Gk.obj (real V X ⊗ real V Y) ≅ BXY) (m : BXY ⟶ BX ⊗ BY)
    (h : iXY.inv ≫ (Gk.μ (real V X) (real V Y)).inv = m ≫ (iX.inv ⊗ₘ iY.inv)) :
    (isoWord Gk V (.tensor X Y) iXY).inv ≫ ((Gk.toWord V).μ X Y).inv =
      m ≫ ((isoWord Gk V X iX).inv ⊗ₘ (isoWord Gk V Y iY).inv) :=
  h

/-- The inverse unit comparison of the realized words through an identification read on the empty word. -/
theorem isoWord_ε {B : BimCat F} (i : Gk.obj (𝟙_ K') ≅ B) (m : B ⟶ 𝟙_ (BimCat F)) (h : i.inv ≫ Gk.ε.inv = m) :
    (isoWord Gk V .empty i).inv ≫ (Gk.toWord V).ε.inv = m :=
  h

/-- The realization of a map of words through identifications read on the words. -/
theorem isoWord_map (X Y : Word L) {BX BY : BimCat F} (iX : Gk.obj (real V X) ≅ BX) (iY : Gk.obj (real V Y) ≅ BY)
    (f : real V X ⟶ real V Y) (m : BX ⟶ BY) (h : Gk.map f = iX.hom ≫ m ≫ iY.inv) :
    (Gk.toWord V).map f = (isoWord Gk V X iX).hom ≫ m ≫ (isoWord Gk V Y iY).inv :=
  h

/-- A map of the balanced word category between identified objects, as a map of bimodules. -/
theorem balObj_hom_conj {A : L → BimCat F} {X Y X' Y' : BalObj A} (h₁ : X = X') (h₂ : Y' = Y) (φ : X' ⟶ Y') :
    BalObj.hom (eqToHom h₁ ≫ φ ≫ eqToHom h₂) =
      eqToHom (congrArg BalObj.bo h₁) ≫ BalObj.hom φ ≫ eqToHom (congrArg BalObj.bo h₂) := by
  subst h₁ h₂
  rfl

end WordIso

/-! ### Coherence of composite identifications -/

section CoherenceAlgebra

variable {M : Type*} [Category M]

/-- **The empty word**: the inverse unit comparisons on both sides. -/
theorem wordCoh_nil {A B U N P : M} (gε : U ≅ A) (wε : U ≅ N) {ninv : A ⟶ B} {t : B ⟶ U} {s : U ⟶ U}
    {gm : A ⟶ P} {ψh : P ⟶ N} {l : N ⟶ U} (q : U = U) (hs : s = 𝟙 U) (hl : l = wε.inv)
    (hε : ninv ≫ t = gε.inv) (hψ : gε.hom ≫ gm ≫ ψh = wε.hom) :
    ninv ≫ t ≫ s ≫ eqToHom q = gm ≫ ψh ≫ l := by
  subst hs hl
  simp only [eqToHom_refl, Category.comp_id]
  rw [hε]
  calc gε.inv = gε.inv ≫ (gε.hom ≫ gm ≫ ψh) ≫ wε.inv := by rw [hψ, Iso.hom_inv_id, Category.comp_id]
    _ = gm ≫ ψh ≫ wε.inv := by simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- **A letter**: the identifications of equal objects on either side of the identification of a realized
carrier. -/
theorem letterCoh_casts {A B B' N N' Z P P' : M} {ninv : A ⟶ B} {t : B ⟶ B} {vh : B ⟶ N'} {r : B' ⟶ P}
    {ψh : P' ⟶ N} {gm : A ⟶ P'} {ι : N ⟶ Z} (h₁ : B = B') (c : P = P') (h₂ : N = N') (q : N' = Z) (t₀ : A = P)
    (k : A = P') (q₂ : N = Z) (ht : t = 𝟙 B) (hv : vh = eqToHom h₁ ≫ (r ≫ eqToHom c ≫ ψh) ≫ eqToHom h₂)
    (hn : ninv ≫ eqToHom h₁ ≫ r = eqToHom t₀) (hgm : gm = eqToHom k) (hι : ι = eqToHom q₂) :
    ninv ≫ t ≫ vh ≫ eqToHom q = gm ≫ ψh ≫ ι := by
  subst ht hv hgm hι
  simp only [Category.id_comp, Category.assoc]
  rw [reassoc_of% hn]
  simp

/-- **The comparison of the realized words**: from the comparisons of two composites of identifications at the
words of the domain and the codomain, a realized map is the conjugate of its underlying map. -/
theorem conj_of_wordCoh {S X S' X' B B' P P' U U' GE GE' Wd Wd' : M} {φ : X ⟶ X'} {Φf : S ⟶ S'} {k : S = X}
    {k' : X' = S'} (hf : Φf = eqToHom k ≫ φ ≫ eqToHom k') (s : B ≅ S) (t : P ≅ B) (s' : B' ≅ S') (t' : P' ≅ B')
    {gn : P ⟶ P'} (hΦ : Φf = s.inv ≫ t.inv ≫ gn ≫ t'.hom ≫ s'.hom) (n : P ≅ U) (n' : P' ≅ U') {g : U ⟶ U'}
    (hG : gn = n.hom ≫ g ≫ n'.inv) (c : GE ≅ U) (c' : GE' ≅ U') (ψ : GE ≅ Wd) (ψ' : GE' ≅ Wd') (l : Wd ≅ X)
    (l' : Wd' ≅ X') (q : S = X) (q' : S' = X') (hT : n.inv ≫ t.hom ≫ s.hom ≫ eqToHom q = c.inv ≫ ψ.hom ≫ l.hom)
    (hT₀ : n'.inv ≫ t'.hom ≫ s'.hom ≫ eqToHom q' = c'.inv ≫ ψ'.hom ≫ l'.hom) {m : GE ⟶ GE'}
    (hm : m = c.hom ≫ g ≫ c'.inv) :
    φ = l.inv ≫ (ψ.inv ≫ m ≫ ψ'.hom) ≫ l'.hom := by
  subst hm hG k k'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf hT hT₀
  subst hf
  have hT' : l.inv ≫ ψ.inv ≫ c.hom = s.inv ≫ t.inv ≫ n.hom := by
    have h := congrArg Iso.inv (Iso.ext hT : n.symm ≪≫ t ≪≫ s = c.symm ≪≫ ψ ≪≫ l)
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc] at h
    exact h.symm
  rw [hΦ]
  calc s.inv ≫ t.inv ≫ (n.hom ≫ g ≫ n'.inv) ≫ t'.hom ≫ s'.hom =
        (s.inv ≫ t.inv ≫ n.hom) ≫ g ≫ (n'.inv ≫ t'.hom ≫ s'.hom) := by simp only [Category.assoc]
    _ = (l.inv ≫ ψ.inv ≫ c.hom) ≫ g ≫ (c'.inv ≫ ψ'.hom ≫ l'.hom) := by rw [hT', hT₀]
    _ = l.inv ≫ (ψ.inv ≫ (c.hom ≫ g ≫ c'.inv) ≫ ψ'.hom) ≫ l'.hom := by simp only [Category.assoc]

end CoherenceAlgebra

/-! ### The comparisons of a realization with the images of words -/

section WordCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} (G : BimFunctor d F)

/-- **A word of one letter**: the realized inverse identification of a letter with the image of the word of one
letter, through the tensorator, the unit comparison and the comparisons `ψ`, is the identification of the letter
beside the unit. -/
theorem wordCoh_single {Y El Eu Ew : C} (k : Y ⟶ El) (εE : 𝟙_ C ⟶ Eu) (μE : El ⊗ Eu ⟶ Ew)
    {Wl Wu Wlu Al X X' X'' : BimCat F} {ninv : G.obj Y ⟶ X} {t : X ⟶ X'} {s : X' ⟶ X''} {q : X'' = Al}
    (ψw : G.obj Ew ⟶ Wlu) (ψl : G.obj El ⟶ Wl) (ψu : G.obj Eu ⟶ Wu) (wμ : Wl ⊗ Wu ≅ Wlu) (ι : Wl ⟶ Al)
    (wε : 𝟙_ (BimCat F) ≅ Wu) (hψμ : (G.μ El Eu).hom ≫ G.map μE ≫ ψw = (ψl ⊗ₘ ψu) ≫ wμ.hom)
    (hψε : G.ε.hom ≫ G.map εE ≫ ψu = wε.hom) (hL : ninv ≫ t ≫ s ≫ eqToHom q = G.map k ≫ ψl ≫ ι) :
    ninv ≫ t ≫ s ≫ eqToHom q =
      G.map (((ρ_ Y).inv ≫ (k ⊗ₘ εE)) ≫ μE) ≫ ψw ≫ (wμ.inv ≫ (ι ⊗ₘ wε.inv) ≫ (ρ_ Al).hom) := by
  rw [hL, G.map_comp, G.map_comp, map_rightUnitor_inv G, G.map_tensor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hψμ]
  rw [← MonoidalCategory.id_tensorHom, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc]
  simp only [Category.id_comp, Category.assoc, reassoc_of% hψε, Iso.hom_inv_id, MonoidalCategory.tensorHom_id,
    MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]

/-- **A word of at least two letters**: the realized inverse identification of a tensor product, through the
tensorators and the comparisons `ψ`, is the tensor product of the identifications of the factors. -/
theorem wordCoh_cons {Y₁ Y₂ El Ew Elw : C} (k : Y₁ ⟶ El) (c : Y₂ ⟶ Ew) (μE : El ⊗ Ew ⟶ Elw)
    {B X₁ X₂ T₁ T₂ S₁ S₂ Z₁ Z₂ Wl Ww Wlw : BimCat F} {ninv : G.obj (Y₁ ⊗ Y₂) ⟶ B} {m : B ⟶ X₁ ⊗ X₂}
    {n₁ : G.obj Y₁ ⟶ X₁} {n₂ : G.obj Y₂ ⟶ X₂} {t₁ : X₁ ⟶ T₁} {t₂ : X₂ ⟶ T₂} {s₁ : T₁ ⟶ S₁} {s₂ : T₂ ⟶ S₂}
    {q₁ : S₁ = Z₁} {q₂ : S₂ = Z₂} {q : S₁ ⊗ S₂ = Z₁ ⊗ Z₂} (ψw : G.obj Elw ⟶ Wlw) (ψl : G.obj El ⟶ Wl)
    (ψr : G.obj Ew ⟶ Ww) (wμ : Wl ⊗ Ww ≅ Wlw) (ι : Wl ⟶ Z₁) (l₂ : Ww ⟶ Z₂)
    (hμ : ninv ≫ m = (G.μ Y₁ Y₂).inv ≫ (n₁ ⊗ₘ n₂)) (hq : eqToHom q₁ ⊗ₘ eqToHom q₂ = eqToHom q)
    (hψμ : (G.μ El Ew).hom ≫ G.map μE ≫ ψw = (ψl ⊗ₘ ψr) ≫ wμ.hom)
    (h₁ : n₁ ≫ t₁ ≫ s₁ ≫ eqToHom q₁ = G.map k ≫ ψl ≫ ι) (h₂ : n₂ ≫ t₂ ≫ s₂ ≫ eqToHom q₂ = G.map c ≫ ψr ≫ l₂) :
    ninv ≫ (m ≫ (t₁ ⊗ₘ t₂)) ≫ (s₁ ⊗ₘ s₂) ≫ eqToHom q = G.map ((k ⊗ₘ c) ≫ μE) ≫ ψw ≫ (wμ.inv ≫ (ι ⊗ₘ l₂)) := by
  rw [← hq, G.map_comp, G.map_tensor]
  simp only [Category.assoc, reassoc_of% hμ, reassoc_of% hψμ, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom, h₁,
    h₂]

/-- The realization of an isomorphism. -/
def bimMapIso {X Y : C} (i : X ≅ Y) : G.obj X ≅ G.obj Y where
  hom := G.map i.hom
  inv := G.map i.inv
  hom_inv_id := by rw [← G.map_comp, Iso.hom_inv_id, G.map_id]
  inv_hom_id := by rw [← G.map_comp, Iso.inv_hom_id, G.map_id]

end WordCoherence

/-! ### The carrier words -/

section CarrierWords

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}
  (I : OddColumnInputs x c w Od G₀)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)) (Ob : List (natRanges Od))

/-- The code of the carrier `b` among the letters of the shape with outer letters. -/
abbrev carCode (b : Bool) : ℕ := (bimDims (tcSymReal Od G₀ e) R D z).length + (if b then 1 else 0)

/-- The word of codes of a carrier word: the right-nested word of its carrier letters. -/
abbrev carWordN (T : List Bool) : Word ℕ := canonW (T.map fun b => carCode (G₀ := G₀) e R D z b + 1)

/-- **The name of a carrier letter is the carrier.** -/
theorem natLetter_carCode (b : Bool) :
    natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b) = natCarrier I b := by
  unfold natLetter
  cases b <;> simp

/-- **At a carrier letter the identification of the realized name with the letter is the identification of the
realized carrier**, up to identifications of equal objects. -/
theorem natLetterIso_carCode (b : Bool)
    (h₁ : (natReal Od G₀).obj (natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b)) =
      (natReal Od G₀).obj (natCarrier I b))
    (h₂ : I.Gw.obj (I.D.letter b) = extA (tcSymReal Od G₀ e) R D z
      (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob) (carCode (G₀ := G₀) e R D z b)) :
    (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
        (carCode (G₀ := G₀) e R D z b)).hom = eqToHom h₁ ≫ (natCarrierIso I b).hom ≫ eqToHom h₂ := by
  unfold natLetterIso
  cases b
  · have k₁ : ¬ carCode (G₀ := G₀) e R D z false < (bimDims (tcSymReal Od G₀ e) R D z).length := by simp [carCode]
    have k₂ : carCode (G₀ := G₀) e R D z false - (bimDims (tcSymReal Od G₀ e) R D z).length = 0 := by
      simp [carCode]
    simp only [k₁, k₂, ↓reduceDIte]
    rfl
  · have k₁ : ¬ carCode (G₀ := G₀) e R D z true < (bimDims (tcSymReal Od G₀ e) R D z).length := by simp [carCode]
    have k₃ : carCode (G₀ := G₀) e R D z true - (bimDims (tcSymReal Od G₀ e) R D z).length = 1 := by
      simp [carCode]
    simp only [k₁, k₃, ↓reduceDIte]
    rfl

/-- Each natural carrier is a carrier range. -/
theorem carrierRng_natCarrier (b : Bool) : CarrierRng G₀ (natCarrier I b) :=
  ⟨rq_natCarrier I b, rq_incl_natural _⟩

/-- **The carrier letters have identity projections.** -/
theorem carrierRng_letter (b : Bool) :
    CarrierRng G₀ (natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b)) := by
  rw [natLetter_carCode]
  exact carrierRng_natCarrier I b

/-- **The carrier words have identity projections.** -/
theorem carrierRng_word : ∀ T : List Bool,
    CarrierRng G₀ (real (natLetter Od G₀ e R D z (natCarrier I) Ob) (carWordN (G₀ := G₀) e R D z T))
  | [] => carrierRng_unit G₀
  | [b] => carrierRng_letter I e R D z Ob b
  | b :: b' :: T => carrierRng_tensor G₀ (carrierRng_letter I e R D z Ob b) (carrierRng_word (b' :: T))

/-- The image of a letter of the chain datum is the underlying object of the name of its carrier letter. -/
theorem carEl_eq (b : Bool) :
    I.E.obj (I.D.letter b) = natUnd (natLetter Od G₀ e R D z (natCarrier I) Ob (carCode (G₀ := G₀) e R D z b)) :=
  (letter_eq_not I b).symm.trans (congrArg natUnd (natLetter_carCode I e R D z Ob b).symm)

/-- **The image of a word of the chain datum is the underlying object of its carrier word**: the tensorators and the
unit comparison of the embedding of the words, and the identifications of the letters. -/
def carE : ∀ T : List Bool,
    I.E.obj (I.D.wordObj T) ≅ natUnd (real (natLetter Od G₀ e R D z (natCarrier I) Ob) (carWordN (G₀ := G₀) e R D z T))
  | [] => (Functor.Monoidal.εIso I.E).symm
  | [b] => (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj [])).symm ≪≫
      tensorIso (eqToIso (carEl_eq I e R D z Ob b)) (Functor.Monoidal.εIso I.E).symm ≪≫ ρ_ _
  | b :: b' :: T => (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj (b' :: T))).symm ≪≫
      tensorIso (eqToIso (carEl_eq I e R D z Ob b)) (carE (b' :: T))

/-- **The identifications of the images of the words are natural for the detectors.** -/
theorem carE_natural (y : Od.Γ) : ∀ T : List Bool,
    (Od.Xs y).Natural (carE I e R D z Ob T).hom ∧ (Od.Xs y).Natural (carE I e R D z Ob T).inv
  | [] => ⟨natural_iso_inv _ (I.εE_natural y), I.εE_natural y⟩
  | [b] => by
    refine ⟨?_, ?_⟩
    · show (Od.Xs y).Natural ((Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj [])).inv ≫
        (eqToHom (carEl_eq I e R D z Ob b) ⊗ₘ (Functor.Monoidal.εIso I.E).inv) ≫ (ρ_ _).hom)
      exact DetectorPassage.natural_comp (natural_iso_inv _ (I.μE_natural y _ _))
        (DetectorPassage.natural_comp (DetectorPassage.natural_tensorHom
          (detNatural_eqToHom (carEl_eq I e R D z Ob b)) (natural_iso_inv _ (I.εE_natural y)))
          (DetectorPassage.natural_rightUnitor _))
    · show (Od.Xs y).Natural (((ρ_ _).inv ≫ (eqToHom (carEl_eq I e R D z Ob b).symm ⊗ₘ
        (Functor.Monoidal.εIso I.E).hom)) ≫ (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj [])).hom)
      exact DetectorPassage.natural_comp (DetectorPassage.natural_comp
        (natural_iso_inv (ρ_ _) (DetectorPassage.natural_rightUnitor _))
        (DetectorPassage.natural_tensorHom (detNatural_eqToHom (carEl_eq I e R D z Ob b).symm)
          (I.εE_natural y))) (I.μE_natural y _ _)
  | b :: b' :: T => by
    obtain ⟨h₁, h₂⟩ := carE_natural y (b' :: T)
    refine ⟨?_, ?_⟩
    · show (Od.Xs y).Natural ((Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj (b' :: T))).inv ≫
        (eqToHom (carEl_eq I e R D z Ob b) ⊗ₘ (carE I e R D z Ob (b' :: T)).hom))
      exact DetectorPassage.natural_comp (natural_iso_inv _ (I.μE_natural y _ _))
        (DetectorPassage.natural_tensorHom (detNatural_eqToHom (carEl_eq I e R D z Ob b)) h₁)
    · show (Od.Xs y).Natural ((eqToHom (carEl_eq I e R D z Ob b).symm ⊗ₘ (carE I e R D z Ob (b' :: T)).inv) ≫
        (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj (b' :: T))).hom)
      exact DetectorPassage.natural_comp
        (DetectorPassage.natural_tensorHom (detNatural_eqToHom (carEl_eq I e R D z Ob b).symm) h₂)
        (I.μE_natural y _ _)

/-- **The identification of a realized carrier word with the realization of its underlying object**, read on the
word. -/
def carWordIso (T : List Bool) :
    ((natReal Od G₀).toWord (natLetter Od G₀ e R D z (natCarrier I) Ob)).obj (carWordN (G₀ := G₀) e R D z T) ≅
      G₀.obj (natUnd (real (natLetter Od G₀ e R D z (natCarrier I) Ob) (carWordN (G₀ := G₀) e R D z T))) :=
  isoWord (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob) (carWordN (G₀ := G₀) e R D z T)
    (natRngIso G₀ (carrierRng_word I e R D z Ob T))

end CarrierWords

/-! ### The coherence of the carrier words -/

section CarrierCoherence

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}
  (I : OddColumnInputs x c w Od G₀)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)) (hz : 𝟙 z = 0) (Ob : List (natRanges Od))
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob).length)

local notation "ΛC" => natLetter Od G₀ e R D z (natCarrier I) Ob
local notation "vC" => natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob
  (natCarrierIso I)
local notation "AC" => extA (tcSymReal Od G₀ e) R D z (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob)
local notation "LC" => ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl
local notation "RC" => BimFunctor.toWord (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)

/-- **At a carrier letter the identifications agree**: through the inverse identification of the realized carrier
letter, the identification of its name with the letter is the realized identification of the letters followed by
`ψ` and the identification of the carrier among the letters. -/
theorem carLetter_coh (b : Bool) (q : AC (carCode (G₀ := G₀) e R D z b) = AC (carCode (G₀ := G₀) e R D z b)) :
    (isoWord (natReal Od G₀) ΛC (.letter (carCode (G₀ := G₀) e R D z b))
        (natRngIso G₀ (carrierRng_letter I e R D z Ob b))).inv ≫
        ((RC).tau (.letter (carCode (G₀ := G₀) e R D z b))).hom ≫ (vC (carCode (G₀ := G₀) e R D z b)).hom ≫
          eqToHom q =
      G₀.map (eqToHom (carEl_eq I e R D z Ob b).symm) ≫ (I.ψ (I.D.letter b)).hom ≫ ((LC).ι b).inv :=
  letterCoh_casts (congrArg (natReal Od G₀).obj (natLetter_carCode I e R D z Ob b))
    (congrArg G₀.obj (letter_eq_not I b))
    (extA_natOuter_car Od G₀ e R D z (fun b => I.Gw.obj (I.D.letter b)) Ob b).symm q
    (congrArg (fun P => G₀.obj (natUnd P)) (natLetter_carCode I e R D z Ob b))
    (congrArg G₀.obj (carEl_eq I e R D z Ob b).symm)
    ((extA_natOuter_car Od G₀ e R D z (fun b => I.Gw.obj (I.D.letter b)) Ob b).symm.trans q) rfl
    (natLetterIso_carCode I e R D z Ob b _ _)
    (natRngIso_transport G₀ (natLetter_carCode I e R D z Ob b) _ (carrierRng_natCarrier I b) _)
    (bimMap_eqToHom G₀ _) rfl

/-- **The coherence of a carrier word**: through the identification of the realized carrier word with the
realization of its underlying object, the composite tensorator of the realized names followed by the identifications
of the names with the letters is the realized inverse identification of the image of the word, followed by `ψ` and
the identification `tau` of the carrier word. -/
def CarCoh (T : List Bool) : Prop :=
  ∀ q : (real (cLet id AC) (carWordN (G₀ := G₀) e R D z T)).bo = ((LC).bw T).bo,
    (carWordIso I e R D z Ob T).inv ≫ ((RC).tau (carWordN (G₀ := G₀) e R D z T)).hom ≫
        (swapIso id vC (carWordN (G₀ := G₀) e R D z T)).hom ≫ eqToHom q =
      G₀.map (carE I e R D z Ob T).inv ≫ (I.ψ (I.D.wordObj T)).hom ≫ ((LC).tau T).hom

/-- The carrier comparisons cohere at the empty word. -/
theorem carCoh_nil : CarCoh I e R D z hz Ob hO2 [] := fun q =>
  wordCoh_nil G₀.ε I.Gw.ε q rfl rfl
    (isoWord_ε (natReal Od G₀) ΛC (natRngIso G₀ (carrierRng_unit (Od := Od) G₀)) G₀.ε.inv (natRngIso_ε G₀)) I.ψ_ε

/-- The carrier comparisons cohere at every one-letter word. -/
theorem carCoh_single (b : Bool) : CarCoh I e R D z hz Ob hO2 [b] := fun q =>
  wordCoh_single G₀ (eqToHom (carEl_eq I e R D z Ob b).symm) (Functor.Monoidal.εIso I.E).hom
    (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj [])).hom (I.ψ _).hom (I.ψ _).hom (I.ψ _).hom
    (I.Gw.μ _ _) ((LC).ι b).inv I.Gw.ε (I.ψ_μ _ _) I.ψ_ε (carLetter_coh I e R D z hz Ob hO2 b q)

/-- If the carrier comparisons cohere at a nonempty word, they cohere after prepending a letter. -/
theorem carCoh_cons (b b' : Bool) (T : List Bool) (ih : CarCoh I e R D z hz Ob hO2 (b' :: T)) :
    CarCoh I e R D z hz Ob hO2 (b :: b' :: T) := fun q =>
  wordCoh_cons G₀ (eqToHom (carEl_eq I e R D z Ob b).symm) (carE I e R D z Ob (b' :: T)).inv
    (Functor.Monoidal.μIso I.E (I.D.letter b) (I.D.wordObj (b' :: T))).hom (I.ψ _).hom (I.ψ _).hom (I.ψ _).hom
    (I.Gw.μ _ _) ((LC).ι b).inv ((LC).tau (b' :: T)).hom
    (isoWord_μ (natReal Od G₀) ΛC (.letter (carCode (G₀ := G₀) e R D z b)) (carWordN (G₀ := G₀) e R D z (b' :: T))
      (natRngIso G₀ (carrierRng_letter I e R D z Ob b)) (natRngIso G₀ (carrierRng_word I e R D z Ob (b' :: T)))
      (natRngIso G₀ (carrierRng_tensor G₀ (carrierRng_letter I e R D z Ob b)
        (carrierRng_word I e R D z Ob (b' :: T))))
      _ (natRngIso_μ G₀ (carrierRng_letter I e R D z Ob b) (carrierRng_word I e R D z Ob (b' :: T))))
    (eqToHom_tensorHom_bim rfl (congrArg BalObj.bo (real_cLet (A := AC) (carWordN (G₀ := G₀) e R D z (b' :: T)))) q)
    (I.ψ_μ _ _) (carLetter_coh I e R D z hz Ob hO2 b rfl) (ih _)

/-- **The carrier words are coherent.** -/
theorem car_coh : ∀ T : List Bool, CarCoh I e R D z hz Ob hO2 T
  | [] => carCoh_nil I e R D z hz Ob hO2
  | [b] => carCoh_single I e R D z hz Ob hO2 b
  | b :: b' :: T => carCoh_cons I e R D z hz Ob hO2 b b' T (car_coh (b' :: T))

end CarrierCoherence

/-! ### The realized maps between carrier words -/

section CarrierMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  {Od : OddDetectorData d} {G₀ : BimFunctor d F} {x : OddInts} {c : SheetCode} {w : PrimCert}
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))

/-- **The carrier coherence** (Section 44): a realized map between carrier words in the balanced word category with
outer letters is the realization of a map natural for the detectors between the images of the words, through the
identifications `tau` of the carrier words and the unitaries `ψ`. -/
theorem natB_carrier (I : OddColumnInputs x c w Od G₀) {z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e)}
    (hz : 𝟙 z = 0) (Ob : List (natRanges Od))
    (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) Ob).length) {T T₀ : List Bool}
    (φ : (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T ⟶
      (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).bw T₀)
    (hφ : NatB (natReal Od G₀) (natLetter Od G₀ e R D z (natCarrier I) Ob)
      (natLetterIso Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I))
      (natLetterIso_unitary Od G₀ e R D z (natCarrier I) (fun b => I.Gw.obj (I.D.letter b)) Ob (natCarrierIso I)
        (natCarrierIso_unitary I)) φ) :
    ∃ f₀ : I.E.obj (I.D.wordObj T) ⟶ I.E.obj (I.D.wordObj T₀), (∀ y, (Od.Xs y).Natural f₀) ∧
      BalObj.hom φ = ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T).inv ≫
        ((I.ψ _).inv ≫ G₀.map f₀ ≫ (I.ψ _).hom) ≫
          ((ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl).tau T₀).hom := by
  obtain ⟨f, hf⟩ := hφ
  refine ⟨(carE I e R D z Ob T).hom ≫ f.hom.f.hom.hom.f.hom ≫ (carE I e R D z Ob T₀).inv, fun y => ?_, ?_⟩
  · exact DetectorPassage.natural_comp (carE_natural I e R D z Ob y T).1
      (DetectorPassage.natural_comp (f.hom.f.hom.hom.f.property y) (carE_natural I e R D z Ob y T₀).2)
  · exact conj_of_wordCoh ((congrArg BalObj.hom hf).trans (balObj_hom_conj _ _ φ)) _ _ _ _
      (natΦ_map_word (natReal Od G₀) _ _ _ f) (carWordIso I e R D z Ob T) (carWordIso I e R D z Ob T₀)
      (isoWord_map (natReal Od G₀) _ (carWordN (G₀ := G₀) e R D z T) (carWordN (G₀ := G₀) e R D z T₀) _ _ f _
        (natReal_map_rng G₀ (carrierRng_word I e R D z Ob T) (carrierRng_word I e R D z Ob T₀) f))
      (bimMapIso G₀ (carE I e R D z Ob T)) (bimMapIso G₀ (carE I e R D z Ob T₀)) (I.ψ (I.D.wordObj T))
      (I.ψ (I.D.wordObj T₀)) _ _ (congrArg BalObj.bo (real_cLet _)) (congrArg BalObj.bo (real_cLet _))
      (car_coh I e R D z hz Ob hO2 T _) (car_coh I e R D z hz Ob hO2 T₀ _)
      ((G₀.map_comp _ _).trans (congrArg (G₀.map (carE I e R D z Ob T).hom ≫ ·) (G₀.map_comp _ _)))

end CarrierMaps

end SymPlGH.Decision.Compile.Bal.OddCol
